/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HarelTarjan84SchieberVishkin88LCACore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Time Constant-Query `±1`-RMQ & Cartesian Trees (Vuillemin '80, GBT '84, Bender–Farach-Colton '00)

This module formalizes exact Range Minimum Queries (`RMQ`) via canonical `(A[i], i)` Cartesian
trees and the `Bender–Farach-Colton '00` Euler-tour `±1`-RMQ algorithm:

1. **Canonical `(A[i], i)` Lexicographic Order & Exact RMQ (`Section 1`):**
   - Strict total order `rmqLt A i j := A i < A j ∨ (A i = A j ∧ i < j)` breaking ties at
     the leftmost minimum index, `IsRMQIndex A l r idx`, uniqueness (`isRMQIndex_unique`), and
     the computable specification `rangeMinIdx` (`rangeMinIdx_spec`).
2. **Vuillemin '80 & Gabow–Bentley–Tarjan '84 Canonical Cartesian Trees (`Section 2`):**
   - Inductive `CTree`, min-heap predicate `MinHeapOn A`, and `IsCanonicalCartesian A xs t`.
   - Proves **Vuillemin '80 Uniqueness** (`cartesian_unique_of_inorder_and_minHeap`): inorder
     sequence plus strict min-heap ordering uniquely determines the Cartesian tree.
   - Proves the `O(n)` **Gabow–Bentley–Tarjan '84** monotone right-spine stack algorithm
     (`buildCartesianStack`) equals top-down recursive construction (`buildCartesianRec`) with
     exact amortized work identity `cartesianStackWork A n + finalStackLen = 2 * n`
     (`gbt84_stack_linear_work`, `gbt84_cartesian_equivalence`).
   - Proves **Cartesian-Tree LCA = RMQ Equivalence** (`rmq_eq_cartesianTree_lca`), directly
     connecting `HTTable` (`htQuery`) and `SVTable` (`svQuery`) from Module 1 to arbitrary `RMQ`.
3. **Bender–Farach-Colton '00 `(2n - 1)` Euler-Tour `±1`-RMQ & `b = ⌊(1/2) log₂ N⌋` (`Section 3`):**
   - Connects any valid tree's `(2n - 1)` `depthTour` (`depthTour_plus_minus_one`) to `IsPlusMinusOne`.
   - Defines exact block size `bfcBlockSize N = max 1 (Nat.log2 N / 2)`, proving
     `Nat.log2 N / 2 = Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N)` (`bfcBlockSize_eq_floor_half_log2`)
     and `2 ^ b ≤ Real.sqrt N` (`two_pow_bfcBlockSize_le_sqrt`).
   - Formalizes the macro Sparse Table over block minima (`sparseTableIdx`, `sparseTableQuery`,
     `O(N)` words/preprocessing) and micro normalized `(b - 1)`-bit `±1`-block Four-Russians
     lookup table (`blockSignMask`, `microRMQ`), proving `bfcQuery_rmq_correct`,
     `bfc_cartesian_rmq_lca_correct`, and total `O(N)` space/work (`bfc_linear_preprocessing_bound`).
   - Proves the exact contrast (`bfc_half_log_vs_full_log_blowup_witness`): for `N = 2 ^ 17 = 131072`,
     `b = 8` needs `3584` Four-Russians entries (`7 / 256 ≈ 0.0273 N`), whereas invalid
     `b' = ⌈log₂ N⌉ = 17` triggers a `Θ(N log² N)` blowup of `8912896 = 68.0 N` entries.

## Primary References

- Jean Vuillemin (1980), *A Unifying Look at Data Structures*, *Communications of the ACM*
  23(4):229–239, `doi:10.1145/358841.358852`.
- Harold N. Gabow, Jon Louis Bentley, and Robert Endre Tarjan (1984), *Scaling and Related
  Techniques for Geometry Problems*, *STOC 1984*, pp. 135–143, `doi:10.1145/800057.808675`.
- Michael A. Bender and Martin Farach-Colton (2000), *The LCA Problem Revisited*, *LATIN 2000*,
  LNCS 1776, pp. 88–94, `doi:10.1007/10719839_9`.
-/

set_option autoImplicit false

namespace PNP.BenderFarachColton00PlusMinusRMQCore

open PNP.HarelTarjan84SchieberVishkin88LCACore
open PNP.HarelTarjan84SchieberVishkin88LCACore.Tree

/-- Local alias for the rooted tree inductive from `HarelTarjan84SchieberVishkin88LCACore`. -/
abbrev LTree := PNP.HarelTarjan84SchieberVishkin88LCACore.Tree

/-! ## Section 1: Canonical `(A[i], i)` Lexicographic Order & Exact RMQ -/

/-- Canonical `(A[i], i)` strict lexicographic comparison breaking ties to the smaller index. -/
def rmqLt (A : Nat → Nat) (i j : Nat) : Prop :=
  A i < A j ∨ (A i = A j ∧ i < j)

/-- Canonical `(A[i], i)` reflexive partial order. -/
def rmqLe (A : Nat → Nat) (i j : Nat) : Prop :=
  i = j ∨ rmqLt A i j

/-- Decidable `Bool` comparator for `rmqLt A i j`. -/
def rmqLtB (A : Nat → Nat) (i j : Nat) : Bool :=
  decide (A i < A j) || (decide (A i = A j) && decide (i < j))

/-- Exact equivalence between `rmqLtB A i j = true` and `rmqLt A i j`. -/
@[simp]
theorem rmqLtB_eq_true (A : Nat → Nat) (i j : Nat) :
    rmqLtB A i j = true ↔ rmqLt A i j := by
  simp only [rmqLtB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, rmqLt]

/-- `rmqLt A` is irreflexive. -/
theorem rmqLt_irrefl (A : Nat → Nat) (i : Nat) : ¬ rmqLt A i i := by
  intro h; rcases h with h | ⟨_, h⟩ <;> omega

/-- `rmqLt A` is transitive. -/
theorem rmqLt_trans {A : Nat → Nat} {i j k : Nat}
    (hij : rmqLt A i j) (hjk : rmqLt A j k) : rmqLt A i k := by
  rcases hij with h1 | ⟨e1, l1⟩ <;> rcases hjk with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans l1 l2⟩

/-- `rmqLt A` is asymmetric. -/
theorem rmqLt_asymm {A : Nat → Nat} {i j : Nat}
    (hij : rmqLt A i j) (hji : rmqLt A j i) : False :=
  rmqLt_irrefl A i (rmqLt_trans hij hji)

/-- `rmqLt A` is total on distinct indices (`i ≠ j`). -/
theorem rmqLt_total (A : Nat → Nat) {i j : Nat} (hne : i ≠ j) :
    rmqLt A i j ∨ rmqLt A j i := by
  rcases Nat.lt_trichotomy (A i) (A j) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases Nat.lt_trichotomy i j with ilt | ieq | igt
    · exact Or.inl (Or.inr ⟨heq, ilt⟩)
    · exact absurd ieq hne
    · exact Or.inr (Or.inr ⟨heq.symm, igt⟩)
  · exact Or.inr (Or.inl hgt)

/-- `rmqLe A` is reflexive. -/
theorem rmqLe_refl (A : Nat → Nat) (i : Nat) : rmqLe A i i := Or.inl rfl

/-- `rmqLe A` is transitive. -/
theorem rmqLe_trans {A : Nat → Nat} {i j k : Nat}
    (hij : rmqLe A i j) (hjk : rmqLe A j k) : rmqLe A i k := by
  rcases hij with rfl | hij'
  · exact hjk
  · rcases hjk with rfl | hjk'
    · exact Or.inr hij'
    · exact Or.inr (rmqLt_trans hij' hjk')

/-- `rmqLe A` is antisymmetric. -/
theorem rmqLe_antisymm {A : Nat → Nat} {i j : Nat}
    (hij : rmqLe A i j) (hji : rmqLe A j i) : i = j := by
  rcases hij with rfl | hij'
  · rfl
  · rcases hji with rfl | hji'
    · rfl
    · exact absurd hij' (fun h => rmqLt_asymm h hji')

/-- `rmqLt A` composes with `rmqLe A` on the right to yield `rmqLt A`. -/
theorem rmqLt_of_rmqLt_of_rmqLe {A : Nat → Nat} {i j k : Nat}
    (hij : rmqLt A i j) (hjk : rmqLe A j k) : rmqLt A i k := by
  rcases hjk with rfl | hjk'
  · exact hij
  · exact rmqLt_trans hij hjk'

/-- Predicate asserting `idx` is the canonical `(A[idx], idx)` minimum over `[l, r]`. -/
def IsRMQIndex (A : Nat → Nat) (l r idx : Nat) : Prop :=
  l ≤ idx ∧ idx ≤ r ∧ ∀ j : Nat, l ≤ j → j ≤ r → rmqLe A idx j

/-- Uniqueness of the canonical `(A[idx], idx)` minimum on `[l, r]`. -/
theorem isRMQIndex_unique {A : Nat → Nat} {l r idx₁ idx₂ : Nat}
    (h₁ : IsRMQIndex A l r idx₁) (h₂ : IsRMQIndex A l r idx₂) : idx₁ = idx₂ :=
  rmqLe_antisymm (h₁.2.2 idx₂ h₂.1 h₂.2.1) (h₂.2.2 idx₁ h₁.1 h₁.2.1)

/-- In `[l, r]`, `A (idx) ≤ A j` for any `j ∈ [l, r]` when `IsRMQIndex A l r idx`. -/
theorem isRMQIndex_val_le {A : Nat → Nat} {l r idx j : Nat}
    (h : IsRMQIndex A l r idx) (hl : l ≤ j) (hr : j ≤ r) : A idx ≤ A j := by
  rcases h.2.2 j hl hr with rfl | hlt
  · exact le_rfl
  · rcases hlt with h1 | ⟨h1, _⟩ <;> omega

/-- Computable exact range minimum index over `[l, r]` (leftmost minimum on ties). -/
def rangeMinIdx (A : Nat → Nat) (l r : Nat) : Nat :=
  if r ≤ l then l
  else
    let m := rangeMinIdx A l (r - 1)
    if rmqLtB A r m then r else m
termination_by r - l

/-- Exact specification of `rangeMinIdx A l r` for all `l ≤ r`. -/
theorem rangeMinIdx_spec (A : Nat → Nat) {l r : Nat} (hlr : l ≤ r) :
    IsRMQIndex A l r (rangeMinIdx A l r) := by
  induction d : r - l using Nat.strongRecOn generalizing l r with
  | ind n ih =>
      by_cases hrl : r ≤ l
      · have heq : r = l := by omega
        rw [heq, show rangeMinIdx A l l = l by unfold rangeMinIdx; simp]
        exact ⟨le_rfl, le_rfl, fun j hj1 hj2 => Or.inl (by omega)⟩
      · have hrm : l ≤ r - 1 := by omega
        have ih' := ih (r - 1 - l) (by omega) hrm rfl
        set m := rangeMinIdx A l (r - 1)
        have hdef : rangeMinIdx A l r = if rmqLtB A r m then r else m := by
          conv_lhs => unfold rangeMinIdx
          simp only [eq_false hrl, ↓reduceIte]
          rfl
        rw [hdef]
        by_cases hcmp : rmqLtB A r m = true
        · simp only [eq_true hcmp, ↓reduceIte]
          have hrm_lt : rmqLt A r m := (rmqLtB_eq_true A r m).mp hcmp
          refine ⟨by omega, le_rfl, fun j hj1 hj2 => ?_⟩
          by_cases hjr : j = r
          · rw [hjr]; exact rmqLe_refl A r
          · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hrm_lt (ih'.2.2 j hj1 (by omega)))
        · simp only [eq_false hcmp, ↓reduceIte]
          have hnot : ¬ rmqLt A r m := by intro h; exact hcmp ((rmqLtB_eq_true A r m).mpr h)
          have hm_hi : m ≤ r - 1 := ih'.2.1
          have hne_mr : m ≠ r := by omega
          have hmr_lt : rmqLt A m r := by
            rcases rmqLt_total A hne_mr with hm | hr
            · exact hm
            · exact absurd hr hnot
          refine ⟨ih'.1, by omega, fun j hj1 hj2 => ?_⟩
          by_cases hjr : j = r
          · rw [hjr]; exact Or.inr hmr_lt
          · exact ih'.2.2 j hj1 (by omega)

/-- Uniqueness corollary: any index satisfying `IsRMQIndex A l r idx` equals `rangeMinIdx A l r`. -/
theorem rangeMinIdx_eq_of_isRMQIndex {A : Nat → Nat} {l r idx : Nat}
    (hlr : l ≤ r) (h : IsRMQIndex A l r idx) : idx = rangeMinIdx A l r :=
  isRMQIndex_unique h (rangeMinIdx_spec A hlr)

/-! ## Section 2: Vuillemin '80 & Gabow–Bentley–Tarjan '84 Canonical Cartesian Trees -/

/-- Finite binary tree carrying integer indices (`Nat`), used for Cartesian trees. -/
inductive CTree where
  -- Empty binary tree.
  | leaf : CTree
  -- Internal node with index and left/right Cartesian subtrees.
  | node (idx : Nat) (left right : CTree) : CTree
deriving DecidableEq, Repr

namespace CTree

/-- Inorder traversal sequence of indices in a `CTree`. -/
def inorder : CTree → List Nat
  | .leaf => []
  | .node i l r => l.inorder ++ [i] ++ r.inorder

/-- Preorder traversal sequence of indices in a `CTree`. -/
def preorder : CTree → List Nat
  | .leaf => []
  | .node i l r => i :: (l.preorder ++ r.preorder)

/-- Number of nodes in a `CTree`. -/
def size : CTree → Nat
  | .leaf => 0
  | .node _ l r => 1 + l.size + r.size

/-- Inorder length equals `CTree.size`. -/
theorem inorder_length (t : CTree) : t.inorder.length = t.size := by
  induction t with
  | leaf => rfl
  | node i l r ihl ihr => simp [inorder, size, ihl, ihr]; omega

/-- Preorder length equals `CTree.size`. -/
theorem preorder_length (t : CTree) : t.preorder.length = t.size := by
  induction t with
  | leaf => rfl
  | node i l r ihl ihr => simp [preorder, size, ihl, ihr]; omega

/-- Preorder traversal is a permutation of inorder traversal. -/
theorem preorder_perm_inorder (t : CTree) : t.preorder.Perm t.inorder := by
  induction t with
  | leaf => exact List.Perm.refl []
  | node i l r ihl ihr =>
      simp only [preorder, inorder, List.append_assoc, List.singleton_append]
      exact ((List.perm_cons i).mpr (ihl.append ihr)).trans
        (List.perm_middle (a := i) (l₁ := l.inorder) (l₂ := r.inorder)).symm

/-- Membership equivalence between `preorder` and `inorder`. -/
theorem mem_preorder_iff_mem_inorder {t : CTree} {x : Nat} :
    x ∈ t.preorder ↔ x ∈ t.inorder :=
  (preorder_perm_inorder t).mem_iff

/-- Convert a `CTree` to a child list of `LTree Nat` (`[]` for `.leaf`, `[t.toTree]` for `.node`). -/
def toChildList : CTree → List (LTree Nat)
  | .leaf => []
  | .node i l r => [.node i (l.toChildList ++ r.toChildList)]

/-- Convert a `CTree` to a rooted `LTree Nat` (canonical placeholder on `.leaf`). -/
def toTree : CTree → LTree Nat
  | .leaf => .node 0 []
  | .node i l r => .node i (l.toChildList ++ r.toChildList)

/-- Flattening `vertices` across `t.toChildList` recovers `t.preorder`. -/
theorem flatMap_toChildList_vertices (t : CTree) :
    t.toChildList.flatMap vertices = t.preorder := by
  induction t with
  | leaf => rfl
  | node i l r ihl ihr =>
      simp only [toChildList, List.flatMap_singleton, vertices_node,
        List.flatMap_append, ihl, ihr, preorder]

/-- For every non-leaf `CTree`, `(t.toTree).vertices = t.preorder`. -/
theorem toTree_vertices_of_ne_leaf {t : CTree} (hne : t ≠ .leaf) :
    t.toTree.vertices = t.preorder := by
  cases t with
  | leaf => exact absurd rfl hne
  | node i l r =>
      simp only [toTree, vertices_node, List.flatMap_append,
        flatMap_toChildList_vertices, preorder]

end CTree

/-- Strict canonical min-heap invariant over `(A[i], i)`: every node key-index pair `i` is
strictly less than all key-index pairs in its left and right subtrees. -/
inductive MinHeapOn (A : Nat → Nat) : CTree → Prop where
  -- Leaf is trivially min-heap valid.
  | leaf : MinHeapOn A .leaf
  -- Node `i` strictly dominates all elements in `l` and `r`.
  | node (i : Nat) (l r : CTree) :
      MinHeapOn A l → MinHeapOn A r →
      (∀ x ∈ l.inorder, rmqLt A i x) → (∀ x ∈ r.inorder, rmqLt A i x) →
      MinHeapOn A (.node i l r)

/-- Predicate stating that `t` is the canonical Cartesian tree on `A` over inorder sequence `xs`. -/
def IsCanonicalCartesian (A : Nat → Nat) (xs : List Nat) (t : CTree) : Prop :=
  t.inorder = xs ∧ MinHeapOn A t

private theorem list_split_at_unique_elem {α : Type*} {r : α} {L₁ R₁ L₂ R₂ : List α}
    (hr₁ : r ∉ L₁) (hr₂ : r ∉ L₂) (heq : L₁ ++ r :: R₁ = L₂ ++ r :: R₂) :
    L₁ = L₂ ∧ R₁ = R₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => simpa using heq
      | cons y ys =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exfalso; apply hr₂; rw [heq.1]; exact List.mem_cons_self
  | cons x xs ih =>
      cases L₂ with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          exfalso; apply hr₁; rw [← heq.1]; exact List.mem_cons_self
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨hxy, htail⟩ := heq
          subst hxy
          have hr₁' : r ∉ xs := fun hm => hr₁ (List.mem_cons_of_mem x hm)
          have hr₂' : r ∉ ys := fun hm => hr₂ (List.mem_cons_of_mem x hm)
          obtain ⟨hL, hR⟩ := ih hr₁' hr₂' htail
          exact ⟨by rw [hL], hR⟩

/-- **Vuillemin '80 Canonical Cartesian Tree Uniqueness:**
Any two `CTree`s with the same inorder sequence `xs` satisfying `MinHeapOn A` are identical. -/
theorem cartesian_unique_of_inorder_and_minHeap {A : Nat → Nat} {xs : List Nat} {t₁ t₂ : CTree}
    (h₁ : IsCanonicalCartesian A xs t₁) (h₂ : IsCanonicalCartesian A xs t₂) : t₁ = t₂ := by
  obtain ⟨hin₁, hm₁⟩ := h₁
  obtain ⟨hin₂, hm₂⟩ := h₂
  revert xs t₂
  induction hm₁ with
  | leaf =>
      intro xs t₂ hin₁ hin₂ hm₂
      cases t₂ with
      | leaf => rfl
      | node r₂ l₂ r₂' =>
          exfalso
          have h1 : ([] : List Nat) = xs := hin₁
          rw [← hin₂] at h1
          have hlen := congrArg List.length h1
          simp [CTree.inorder] at hlen
  | node r₁ l₁ r₁' hl₁ hr₁ hltl₁ hltr₁ ihl₁ ihr₁ =>
      intro xs t₂ hin₁ hin₂ hm₂
      cases hm₂ with
      | leaf =>
          exfalso
          have : l₁.inorder ++ [r₁] ++ r₁'.inorder = [] := hin₁.trans hin₂.symm
          have hlen := congrArg List.length this
          simp at hlen
      | node r₂ l₂ r₂' hl₂ hr₂ hltl₂ hltr₂ =>
          have hseq : l₁.inorder ++ [r₁] ++ r₁'.inorder = l₂.inorder ++ [r₂] ++ r₂'.inorder :=
            hin₁.trans hin₂.symm
          have hr₁_mem : r₁ ∈ l₂.inorder ++ [r₂] ++ r₂'.inorder := by
            rw [← hseq]; simp
          have hr₂_mem : r₂ ∈ l₁.inorder ++ [r₁] ++ r₁'.inorder := by
            rw [hseq]; simp
          have hle₁ : rmqLe A r₁ r₂ := by
            simp only [List.mem_append, List.mem_singleton] at hr₂_mem
            rcases hr₂_mem with (h | h) | h
            · exact Or.inr (hltl₁ r₂ h)
            · exact Or.inl h.symm
            · exact Or.inr (hltr₁ r₂ h)
          have hle₂ : rmqLe A r₂ r₁ := by
            simp only [List.mem_append, List.mem_singleton] at hr₁_mem
            rcases hr₁_mem with (h | h) | h
            · exact Or.inr (hltl₂ r₁ h)
            · exact Or.inl h.symm
            · exact Or.inr (hltr₂ r₁ h)
          have hr_eq : r₁ = r₂ := rmqLe_antisymm hle₁ hle₂
          subst hr_eq
          have hseq' : l₁.inorder ++ r₁ :: r₁'.inorder = l₂.inorder ++ r₁ :: r₂'.inorder := by
            simpa [List.append_assoc] using hseq
          have hr₁_nl₁ : r₁ ∉ l₁.inorder := fun hm => rmqLt_irrefl A r₁ (hltl₁ r₁ hm)
          have hr₁_nl₂ : r₁ ∉ l₂.inorder := fun hm => rmqLt_irrefl A r₁ (hltl₂ r₁ hm)
          obtain ⟨hL_in, hR_in⟩ := list_split_at_unique_elem hr₁_nl₁ hr₁_nl₂ hseq'
          have hL_eq := ihl₁ rfl hL_in.symm hl₂
          have hR_eq := ihr₁ rfl hR_in.symm hr₂
          rw [hL_eq, hR_eq]

/-- Top-down recursive Cartesian tree construction over `[l, l + len - 1]`. -/
def buildCartesianRec (A : Nat → Nat) (l : Nat) : Nat → CTree
  | 0 => .leaf
  | len + 1 =>
      let m := rangeMinIdx A l (l + len)
      let leftLen := m - l
      let rightLen := l + len - m
      .node m (buildCartesianRec A l leftLen) (buildCartesianRec A (m + 1) rightLen)
termination_by len => len
decreasing_by
  · have hm := (rangeMinIdx_spec A (by omega : l ≤ l + len)).2.1; omega
  · have hm := (rangeMinIdx_spec A (by omega : l ≤ l + len)).1; omega

/-- Helper splitting `List.range' s (k + 1)` at any index `m ∈ [s, s + k]`. -/
private theorem range'_split_at {s k m : Nat} (hms : s ≤ m) (hmk : m ≤ s + k) :
    List.range' s (k + 1) = List.range' s (m - s) ++ [m] ++ List.range' (m + 1) (s + k - m) := by
  have h1 : k + 1 = (m - s) + (1 + (s + k - m)) := by omega
  rw [h1, ← List.range'_append, ← List.range'_append, List.range'_one, List.append_assoc]
  have h2 : s + (m - s) = m := by omega
  simp only [Nat.one_mul, h2]

private theorem mem_range'_one_iff {s n u : Nat} : u ∈ List.range' s n ↔ s ≤ u ∧ u < s + n := by
  induction n generalizing s with
  | zero => simp
  | succ k ih => rw [List.range'_succ, List.mem_cons, ih]; omega

/-- Exact correctness of `buildCartesianRec A l len`: canonical Cartesian tree on `List.range' l len`. -/
theorem buildCartesianRec_spec (A : Nat → Nat) (l len : Nat) :
    IsCanonicalCartesian A (List.range' l len) (buildCartesianRec A l len) := by
  induction len using Nat.strongRecOn generalizing l with
  | ind n ih =>
      cases n with
      | zero => simp [IsCanonicalCartesian, buildCartesianRec, CTree.inorder]; exact MinHeapOn.leaf
      | succ k =>
          unfold buildCartesianRec
          set m := rangeMinIdx A l (l + k)
          have hm_spec := rangeMinIdx_spec A (by omega : l ≤ l + k)
          have hml : l ≤ m := hm_spec.1
          have hmk : m ≤ l + k := hm_spec.2.1
          have ihL := ih (m - l) (by omega) l
          have ihR := ih (l + k - m) (by omega) (m + 1)
          refine ⟨?_, ?_⟩
          · simp only [CTree.inorder, ihL.1, ihR.1]
            exact (range'_split_at hml hmk).symm
          · apply MinHeapOn.node m _ _ ihL.2 ihR.2
            · intro x hx
              rw [ihL.1, mem_range'_one_iff] at hx
              have hne : m ≠ x := by omega
              rcases hm_spec.2.2 x (by omega) (by omega) with rfl | hlt
              · exact absurd rfl hne
              · exact hlt
            · intro x hx
              rw [ihR.1, mem_range'_one_iff] at hx
              have hne : m ≠ x := by omega
              rcases hm_spec.2.2 x (by omega) (by omega) with rfl | hlt
              · exact absurd rfl hne
              · exact hlt

/-- Collapse a bottom-to-top right-spine frame list `st : List (Nat × CTree)` with right
child accumulator `acc`. -/
def zipSpine : CTree → List (Nat × CTree) → CTree
  | acc, [] => acc
  | acc, (i, l) :: rest => zipSpine (.node i l acc) rest

/-- Pop strictly larger right-spine nodes (`rmqLt A i j`) from `st` into left subtree `acc`,
returning `(newLeft, remainingSpine, popCount)`. -/
def popWhile (A : Nat → Nat) (i : Nat) (acc : CTree) :
    List (Nat × CTree) → CTree × List (Nat × CTree) × Nat
  | [] => (acc, [], 0)
  | (j, lj) :: rest =>
      if rmqLtB A i j then
        let res := popWhile A i (.node j lj acc) rest
        (res.1, res.2.1, res.2.2 + 1)
      else
        (acc, (j, lj) :: rest, 0)

/-- State machine stepping `Gabow–Bentley–Tarjan '84` over `0 .. n - 1`, tracking the right spine
and cumulative stack operation count (`push + pop`). -/
def stackLoop (A : Nat → Nat) : Nat → List (Nat × CTree) × Nat
  | 0 => ([], 0)
  | k + 1 =>
      let prev := stackLoop A k
      let res := popWhile A k .leaf prev.1
      ((k, res.1) :: res.2.1, prev.2 + 1 + res.2.2)

/-- **Gabow–Bentley–Tarjan '84** `O(n)` right-spine stack Cartesian tree builder. -/
def buildCartesianStack (A : Nat → Nat) (n : Nat) : CTree :=
  zipSpine .leaf (stackLoop A n).1

/-- Total stack push/pop operation count executed by `buildCartesianStack A n`. -/
def cartesianStackWork (A : Nat → Nat) (n : Nat) : Nat :=
  (stackLoop A n).2

private def spineInorder (st : List (Nat × CTree)) : List Nat :=
  st.reverse.flatMap (fun p => p.2.inorder ++ [p.1])

private theorem zipSpine_inorder (acc : CTree) (st : List (Nat × CTree)) :
    (zipSpine acc st).inorder = spineInorder st ++ acc.inorder := by
  induction st generalizing acc with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨i, l⟩
      simp only [zipSpine, ih, spineInorder, List.reverse_cons, List.flatMap_append,
        List.flatMap_singleton, CTree.inorder, List.append_assoc]

private theorem popWhile_spec (A : Nat → Nat) (i : Nat) (acc : CTree) (st : List (Nat × CTree)) :
    let res := popWhile A i acc st
    res.2.1.length + res.2.2 = st.length ∧
    spineInorder res.2.1 ++ res.1.inorder = spineInorder st ++ acc.inorder := by
  induction st generalizing acc with
  | nil => simp [popWhile]
  | cons p rest ih =>
      rcases p with ⟨j, lj⟩
      simp only [popWhile]
      by_cases h : rmqLtB A i j = true
      · simp only [eq_true h, ↓reduceIte]
        have ihr := ih (.node j lj acc)
        have hlen_c : ((j, lj) :: rest).length = rest.length + 1 := List.length_cons
        refine ⟨by rw [hlen_c]; omega, ?_⟩
        rw [ihr.2]
        simp only [spineInorder, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
          CTree.inorder, List.append_assoc]
      · simp only [eq_false h, ↓reduceIte]
        simp

/-- Exact amortized work law for `Gabow–Bentley–Tarjan '84`:
`cartesianStackWork A n + finalStackLen = 2 * n`, proving at most `2 * n` pushes and pops. -/
theorem gbt84_stack_linear_work (A : Nat → Nat) (n : Nat) :
    cartesianStackWork A n + (stackLoop A n).1.length = 2 * n ∧
    cartesianStackWork A n ≤ 2 * n := by
  have hinv : ∀ k : Nat, (stackLoop A k).2 + (stackLoop A k).1.length = 2 * k := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih =>
        simp only [stackLoop]
        have hp := (popWhile_spec A k' .leaf (stackLoop A k').1).1
        simp only [List.length_cons]
        omega
  exact ⟨hinv n, by have h := hinv n; unfold cartesianStackWork; omega⟩

/-- Right-spine invariant for `Gabow–Bentley–Tarjan '84` stack frames. -/
private inductive SpineValid (A : Nat → Nat) : List (Nat × CTree) → Prop where
  | nil : SpineValid A []
  | cons (i : Nat) (l : CTree) (rest : List (Nat × CTree)) :
      MinHeapOn A l → (∀ x ∈ l.inorder, rmqLt A i x) →
      (∀ p ∈ rest, p.1 < i) →
      (∀ j lj rest', rest = (j, lj) :: rest' → rmqLt A j i) →
      SpineValid A rest → SpineValid A ((i, l) :: rest)

private theorem spineValid_above_gt {A : Nat → Nat} {st : List (Nat × CTree)}
    (hs : SpineValid A st) :
    ∀ (i : Nat) (l : CTree) (rest : List (Nat × CTree)), st = (i, l) :: rest →
      ∀ j lj rest', rest = (j, lj) :: rest' → rmqLt A j i := by
  cases hs with
  | nil => intro _ _ _ h; cases h
  | cons i l rest _ _ _ hadj _ =>
      intro i' l' rest' heq
      cases heq
      exact hadj

private theorem popWhile_preserves_invariant {A : Nat → Nat} {i : Nat} {acc : CTree}
    {st : List (Nat × CTree)}
    (hst : SpineValid A st)
    (hacc_mh : MinHeapOn A acc)
    (hacc_lt_i : ∀ x ∈ acc.inorder, rmqLt A i x)
    (hacc_lt_st : ∀ j lj rest, st = (j, lj) :: rest → ∀ x ∈ acc.inorder, rmqLt A j x)
    (hi_gt_st : ∀ p ∈ st, p.1 < i) :
    let res := popWhile A i acc st
    SpineValid A res.2.1 ∧
    MinHeapOn A res.1 ∧
    (∀ x ∈ res.1.inorder, rmqLt A i x) ∧
    (∀ p ∈ res.2.1, p.1 < i) ∧
    (∀ j lj rest, res.2.1 = (j, lj) :: rest → rmqLt A j i) := by
  induction st generalizing acc with
  | nil =>
      simp only [popWhile]
      exact ⟨SpineValid.nil, hacc_mh, hacc_lt_i, fun _ h => absurd h List.not_mem_nil,
        fun _ _ _ h => by cases h⟩
  | cons p rest ih =>
      rcases p with ⟨j, lj⟩
      cases hst with
      | cons _ _ _ hlj_mh hlj_lt hrest_lt hadj hrest_sv =>
          simp only [popWhile]
          by_cases hcmp : rmqLtB A i j = true
          · simp only [eq_true hcmp, ↓reduceIte]
            have hij : rmqLt A i j := (rmqLtB_eq_true A i j).mp hcmp
            have hnew_mh : MinHeapOn A (.node j lj acc) :=
              MinHeapOn.node j lj acc hlj_mh hacc_mh hlj_lt (hacc_lt_st j lj rest rfl)
            have hnew_lt_i : ∀ x ∈ (CTree.node j lj acc).inorder, rmqLt A i x := by
              intro x hx
              simp only [CTree.inorder, List.mem_append, List.mem_singleton] at hx
              rcases hx with (h | rfl) | h
              · exact rmqLt_trans hij (hlj_lt x h)
              · exact hij
              · exact hacc_lt_i x h
            have hnew_lt_rest : ∀ j' lj' rest', rest = (j', lj') :: rest' →
                ∀ x ∈ (CTree.node j lj acc).inorder, rmqLt A j' x := by
              intro j' lj' rest' hreq x hx
              have hj'j : rmqLt A j' j := hadj j' lj' rest' hreq
              simp only [CTree.inorder, List.mem_append, List.mem_singleton] at hx
              rcases hx with (h | rfl) | h
              · exact rmqLt_trans hj'j (hlj_lt x h)
              · exact hj'j
              · exact rmqLt_trans hj'j (hacc_lt_st j lj rest rfl x h)
            exact ih hrest_sv hnew_mh hnew_lt_i hnew_lt_rest
              (fun q hq => hi_gt_st q (List.mem_cons_of_mem _ hq))
          · simp only [eq_false hcmp, ↓reduceIte]
            have hnot : ¬ rmqLt A i j := fun h => hcmp ((rmqLtB_eq_true A i j).mpr h)
            have hj_lt_i : j < i := hi_gt_st (j, lj) List.mem_cons_self
            have hji : rmqLt A j i := by
              rcases rmqLt_total A (by omega : j ≠ i) with h | h
              · exact h
              · exact absurd h hnot
            refine ⟨SpineValid.cons j lj rest hlj_mh hlj_lt hrest_lt hadj hrest_sv,
              hacc_mh, hacc_lt_i, hi_gt_st, ?_⟩
            intro j' lj' rest' heq; cases heq; exact hji

private theorem zipSpine_minHeap {A : Nat → Nat} {acc : CTree} {st : List (Nat × CTree)}
    (hst : SpineValid A st) (hacc : MinHeapOn A acc)
    (hacc_lt : ∀ j lj rest, st = (j, lj) :: rest → ∀ x ∈ acc.inorder, rmqLt A j x) :
    MinHeapOn A (zipSpine acc st) := by
  induction st generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
      rcases p with ⟨j, lj⟩
      cases hst with
      | cons _ _ _ hlj_mh hlj_lt _ hadj hrest_sv =>
          refine ih hrest_sv (MinHeapOn.node j lj acc hlj_mh hacc hlj_lt (hacc_lt j lj rest rfl)) ?_
          intro j' lj' rest' hreq x hx
          have hj'j := hadj j' lj' rest' hreq
          simp only [CTree.inorder, List.mem_append, List.mem_singleton] at hx
          rcases hx with (h | rfl) | h
          · exact rmqLt_trans hj'j (hlj_lt x h)
          · exact hj'j
          · exact rmqLt_trans hj'j (hacc_lt j lj rest rfl x h)

/-- Exact correctness of `buildCartesianStack A n`: produces `IsCanonicalCartesian A (List.range n)`. -/
theorem buildCartesianStack_spec (A : Nat → Nat) (n : Nat) :
    IsCanonicalCartesian A (List.range n) (buildCartesianStack A n) := by
  have hloop : ∀ k : Nat,
      spineInorder (stackLoop A k).1 = List.range k ∧
      SpineValid A (stackLoop A k).1 ∧
      (∀ p ∈ (stackLoop A k).1, p.1 < k) := by
    intro k; induction k with
    | zero => exact ⟨rfl, SpineValid.nil, fun _ h => absurd h List.not_mem_nil⟩
    | succ k' ih =>
        obtain ⟨hin, hsv, hlt⟩ := ih
        simp only [stackLoop]
        have hp_spec := popWhile_spec A k' .leaf (stackLoop A k').1
        have hp_inv := popWhile_preserves_invariant hsv MinHeapOn.leaf
          (fun _ h => absurd h List.not_mem_nil)
          (fun _ _ _ _ _ h => absurd h List.not_mem_nil) hlt
        refine ⟨?_, ?_, ?_⟩
        · have hmid := hp_spec.2
          simp only [CTree.inorder, List.append_nil] at hmid
          dsimp only [spineInorder]
          rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
          change (spineInorder (popWhile A k' CTree.leaf (stackLoop A k').1).2.1 ++
            (popWhile A k' CTree.leaf (stackLoop A k').1).1.inorder) ++ [k'] = List.range (k' + 1)
          rw [hmid, hin, List.range_succ]
        · exact SpineValid.cons k' _ _ hp_inv.2.1 hp_inv.2.2.1 hp_inv.2.2.2.1 hp_inv.2.2.2.2 hp_inv.1
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Nat.lt_succ_self k'
          · exact Nat.lt_succ_of_lt (hp_inv.2.2.2.1 p hp')
  obtain ⟨hin, hsv, _⟩ := hloop n
  refine ⟨?_, ?_⟩
  · unfold buildCartesianStack
    rw [zipSpine_inorder, hin]
    simp [CTree.inorder]
  · exact zipSpine_minHeap hsv MinHeapOn.leaf (fun _ _ _ _ _ h => absurd h List.not_mem_nil)

/-- **Gabow–Bentley–Tarjan '84 Equivalence Theorem (`gbt84_cartesian_equivalence`):**
The linear-time stack builder `buildCartesianStack A n` returns the exact same canonical Cartesian
tree as the quadratic top-down recursive construction `buildCartesianRec A 0 n`. -/
theorem gbt84_cartesian_equivalence (A : Nat → Nat) (n : Nat) :
    buildCartesianStack A n = buildCartesianRec A 0 n :=
  cartesian_unique_of_inorder_and_minHeap
    (buildCartesianStack_spec A n)
    (by simpa [List.range_eq_range'] using buildCartesianRec_spec A 0 n)

private theorem toChildList_disjoint_root_not_mem (i : Nat) (l r : CTree)
    (hltl : ∀ x ∈ l.inorder, x ≠ i) (hltr : ∀ x ∈ r.inorder, x ≠ i)
    (hdisj : ∀ x ∈ l.inorder, x ∉ r.inorder)
    (hlv : l = .leaf ∨ Valid l.toTree) (hrv : r = .leaf ∨ Valid r.toTree) :
    Valid (CTree.node i l r).toTree := by
  unfold Valid CTree.toTree
  rw [vertices_node, List.flatMap_append,
    CTree.flatMap_toChildList_vertices, CTree.flatMap_toChildList_vertices]
  have hndL : l.preorder.Nodup := by
    rcases hlv with rfl | hv
    · exact List.nodup_nil
    · cases l with
      | leaf => exact List.nodup_nil
      | node _ _ _ => rwa [← CTree.toTree_vertices_of_ne_leaf (by intro hd; cases hd)]
  have hndR : r.preorder.Nodup := by
    rcases hrv with rfl | hv
    · exact List.nodup_nil
    · cases r with
      | leaf => exact List.nodup_nil
      | node _ _ _ => rwa [← CTree.toTree_vertices_of_ne_leaf (by intro hd; cases hd)]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hndL, hndR, ?_⟩⟩
  · intro hm
    rcases List.mem_append.mp hm with hl | hr
    · exact hltl i (CTree.mem_preorder_iff_mem_inorder.mp hl) rfl
    · exact hltr i (CTree.mem_preorder_iff_mem_inorder.mp hr) rfl
  · intro x hxL y hyR heq
    subst heq
    exact hdisj x (CTree.mem_preorder_iff_mem_inorder.mp hxL)
      (CTree.mem_preorder_iff_mem_inorder.mp hyR)

private theorem ctree_lca_eq_rmq_gen (A : Nat → Nat) :
    ∀ (t : CTree) (s : Nat),
      IsCanonicalCartesian A (List.range' s t.size) t →
      (t = .leaf ∨ Valid t.toTree) ∧
      ∀ u v : Nat, u ∈ t.inorder → v ∈ t.inorder → u ≤ v →
        ∃ w : Nat, IsLowestCommonAncestor t.toTree u v w ∧ IsRMQIndex A u v w := by
  intro t; induction t with
  | leaf =>
      intro s _
      exact ⟨Or.inl rfl, fun _ _ hu => absurd hu List.not_mem_nil⟩
  | node m l r ihl ihr =>
      intro s ⟨hin, hm⟩
      cases hm with
      | node _ _ _ hl_mh hr_mh hltl hltr =>
          have hlen : (CTree.node m l r).size = l.size + (1 + r.size) := by
            simp only [CTree.size]; omega
          have hsplit : List.range' s (CTree.node m l r).size =
              List.range' s l.size ++ [s + l.size] ++ List.range' (s + l.size + 1) r.size := by
            rw [hlen, ← List.range'_append, ← List.range'_append, List.range'_one, List.append_assoc]
            simp only [Nat.one_mul]
          have hin_eq : l.inorder ++ [m] ++ r.inorder =
              List.range' s l.size ++ [s + l.size] ++ List.range' (s + l.size + 1) r.size :=
            hin.trans hsplit
          have htake := congrArg (List.take l.size) hin_eq
          have hin_l : l.inorder = List.range' s l.size := by
            rw [List.append_assoc, List.take_left' l.inorder_length,
              List.append_assoc, List.take_left' (List.length_range' ..)] at htake
            exact htake
          have hdrop := congrArg (List.drop l.size) hin_eq
          rw [List.append_assoc, List.drop_left' l.inorder_length,
            List.append_assoc, List.drop_left' (List.length_range' ..),
            List.singleton_append, List.singleton_append, List.cons.injEq] at hdrop
          obtain ⟨hm_eq, hin_r⟩ := hdrop
          obtain ⟨hlv, hl_lca⟩ := ihl s ⟨hin_l, hl_mh⟩
          obtain ⟨hrv, hr_lca⟩ := ihr (s + l.size + 1) ⟨hm_eq ▸ hin_r, hr_mh⟩
          have hdisj : ∀ x ∈ l.inorder, x ∉ r.inorder := by
            intro x hxl hxr
            rw [hin_l, mem_range'_one_iff] at hxl
            rw [hin_r, mem_range'_one_iff] at hxr
            omega
          have hvt : Valid (CTree.node m l r).toTree :=
            toChildList_disjoint_root_not_mem m l r
              (fun x hx => by intro h; subst h; exact rmqLt_irrefl A x (hltl x hx))
              (fun x hx => by intro h; subst h; exact rmqLt_irrefl A x (hltr x hx))
              hdisj hlv hrv
          refine ⟨Or.inr hvt, fun u v hu hv huv => ?_⟩
          have hum : u ∈ List.range' s (CTree.node m l r).size := hin ▸ hu
          have hvm : v ∈ List.range' s (CTree.node m l r).size := hin ▸ hv
          rw [mem_range'_one_iff] at hum hvm
          by_cases hv_lt : v < m
          · have hlu : u ∈ l.inorder := by rw [hin_l, mem_range'_one_iff]; omega
            have hlv_in : v ∈ l.inorder := by rw [hin_l, mem_range'_one_iff]; omega
            have hlne : l ≠ .leaf := fun h => by subst h; exact List.not_mem_nil hlu
            obtain ⟨w, hwl, hwrmq⟩ := hl_lca u v hlu hlv_in huv
            refine ⟨w, ?_, hwrmq⟩
            obtain ⟨pu, pv, hpu, hpv, hwu, hwv, hmax⟩ := hwl
            have hlt_mem : l.toTree ∈ children (CTree.node m l r).toTree := by
              cases hlc : l with
              | leaf => exact absurd hlc hlne
              | node _ _ _ => simp [CTree.toTree, CTree.toChildList, children]
            obtain ⟨pu0, hpu0, hpu0_n⟩ := rootPath_node_child hvt hlt_mem
              (by rw [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder]
                  exact hlu)
            obtain ⟨pv0, hpv0, hpv0_n⟩ := rootPath_node_child hvt hlt_mem
              (by rw [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder]
                  exact hlv_in)
            rw [hpu] at hpu0; cases Option.some.inj hpu0
            rw [hpv] at hpv0; cases Option.some.inj hpv0
            refine ⟨m :: pu, m :: pv, hpu0_n, hpv0_n, List.mem_cons_of_mem m hwu,
              List.mem_cons_of_mem m hwv, fun x hxu hxv => ?_⟩
            rcases List.mem_cons.mp hxu with hx_m | hxu'
            · rw [hx_m]; simp only [List.idxOf_cons_self]
              exact Nat.zero_le _
            · rcases List.mem_cons.mp hxv with hxv_m | hxv'
              · have hbad : m ∈ vertices l.toTree := mem_vertices_of_mem_rootPath hpu _ (hxv_m ▸ hxu')
                rw [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder] at hbad
                exact (rmqLt_irrefl A m (hltl m hbad)).elim
              · have hne_xm : x ≠ m := by
                  intro h; subst h
                  have hbad : x ∈ vertices l.toTree := mem_vertices_of_mem_rootPath hpu _ hxu'
                  rw [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder] at hbad
                  exact rmqLt_irrefl A x (hltl x hbad)
                have hne_wm : w ≠ m := by
                  intro h; subst h
                  have hbad : w ∈ vertices l.toTree := mem_vertices_of_mem_rootPath hpu _ hwu
                  rw [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder] at hbad
                  exact rmqLt_irrefl A w (hltl w hbad)
                rw [List.idxOf_cons_ne _ hne_xm.symm, List.idxOf_cons_ne _ hne_wm.symm]
                exact Nat.succ_le_succ (hmax x hxu' hxv')
          · by_cases hu_gt : m < u
            · have hru : u ∈ r.inorder := by rw [hin_r, mem_range'_one_iff]; omega
              have hrv_in : v ∈ r.inorder := by rw [hin_r, mem_range'_one_iff]; omega
              have hrne : r ≠ .leaf := fun h => by subst h; exact List.not_mem_nil hru
              obtain ⟨w, hwr, hwrmq⟩ := hr_lca u v hru hrv_in huv
              refine ⟨w, ?_, hwrmq⟩
              obtain ⟨pu, pv, hpu, hpv, hwu, hwv, hmax⟩ := hwr
              have hrt_mem : r.toTree ∈ children (CTree.node m l r).toTree := by
                cases hrc : r with
                | leaf => exact absurd hrc hrne
                | node _ _ _ => simp [CTree.toTree, CTree.toChildList, children]
              obtain ⟨pu0, hpu0, hpu0_n⟩ := rootPath_node_child hvt hrt_mem
                (by rw [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder]
                    exact hru)
              obtain ⟨pv0, hpv0, hpv0_n⟩ := rootPath_node_child hvt hrt_mem
                (by rw [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder]
                    exact hrv_in)
              rw [hpu] at hpu0; cases Option.some.inj hpu0
              rw [hpv] at hpv0; cases Option.some.inj hpv0
              refine ⟨m :: pu, m :: pv, hpu0_n, hpv0_n, List.mem_cons_of_mem m hwu,
                List.mem_cons_of_mem m hwv, fun x hxu hxv => ?_⟩
              rcases List.mem_cons.mp hxu with hx_m | hxu'
              · rw [hx_m]; simp only [List.idxOf_cons_self]; exact Nat.zero_le _
              · rcases List.mem_cons.mp hxv with hxv_m | hxv'
                · have hbad : m ∈ vertices r.toTree := mem_vertices_of_mem_rootPath hpu _ (hxv_m ▸ hxu')
                  rw [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder] at hbad
                  exact (rmqLt_irrefl A m (hltr m hbad)).elim
                · have hne_xm : x ≠ m := by
                    intro h; subst h
                    have hbad : x ∈ vertices r.toTree := mem_vertices_of_mem_rootPath hpu _ hxu'
                    rw [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder] at hbad
                    exact rmqLt_irrefl A x (hltr x hbad)
                  have hne_wm : w ≠ m := by
                    intro h; subst h
                    have hbad : w ∈ vertices r.toTree := mem_vertices_of_mem_rootPath hpu _ hwu
                    rw [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder] at hbad
                    exact rmqLt_irrefl A w (hltr w hbad)
                  rw [List.idxOf_cons_ne _ hne_xm.symm, List.idxOf_cons_ne _ hne_wm.symm]
                  exact Nat.succ_le_succ (hmax x hxu' hxv')
            · have hum_le : u ≤ m := by omega
              have hmv_le : m ≤ v := by omega
              have hrmq_m : IsRMQIndex A u v m := by
                refine ⟨hum_le, hmv_le, fun j hj1 hj2 => ?_⟩
                by_cases hjm : j = m
                · rw [hjm]; exact rmqLe_refl A m
                · by_cases hjl : j < m
                  · have hmem : j ∈ l.inorder := by rw [hin_l, mem_range'_one_iff]; omega
                    exact Or.inr (hltl j hmem)
                  · have hmem : j ∈ r.inorder := by rw [hin_r, mem_range'_one_iff]; omega
                    exact Or.inr (hltr j hmem)
              have hum_v : u ∈ vertices (CTree.node m l r).toTree := by
                rw [CTree.toTree_vertices_of_ne_leaf (by intro h; cases h),
                  CTree.mem_preorder_iff_mem_inorder]
                exact hu
              have hvm_v : v ∈ vertices (CTree.node m l r).toTree := by
                rw [CTree.toTree_vertices_of_ne_leaf (by intro h; cases h),
                  CTree.mem_preorder_iff_mem_inorder]
                exact hv
              obtain ⟨pu, hpu⟩ := rootPath_eq_some_of_mem hum_v
              obtain ⟨pv, hpv⟩ := rootPath_eq_some_of_mem hvm_v
              have hmu : m ∈ pu := (rootPath_endpoints hpu).2.1
              have hmv : m ∈ pv := (rootPath_endpoints hpv).2.1
              refine ⟨m, ⟨pu, pv, hpu, hpv, hmu, hmv, fun x hxu hxv => ?_⟩, hrmq_m⟩
              have hx_eq_m : x = m := by
                by_contra hne_xm
                have hpu_sub : ∃ p', pu = m :: p' ∧ (u < m → ∀ y ∈ p', y ∈ l.inorder) ∧ (u = m → p' = []) := by
                  by_cases hum_eq : u = m
                  · subst hum_eq
                    have : rootPath u (CTree.node u l r).toTree = some [u] := by
                      simp [rootPath, CTree.toTree]
                    rw [this] at hpu
                    exact ⟨[], (Option.some.inj hpu).symm, fun h => by omega, fun _ => rfl⟩
                  · have hlu : u ∈ l.inorder := by rw [hin_l, mem_range'_one_iff]; omega
                    have hlne : l ≠ .leaf := fun h => by subst h; exact List.not_mem_nil hlu
                    have hlt_mem : l.toTree ∈ children (CTree.node m l r).toTree := by
                      cases hlc : l with
                      | leaf => exact absurd hlc hlne
                      | node _ _ _ => simp [CTree.toTree, CTree.toChildList, children]
                    obtain ⟨p', hp', hpn'⟩ := rootPath_node_child hvt hlt_mem
                      (by rw [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder]
                          exact hlu)
                    change rootPath u (CTree.node m l r).toTree = some (m :: p') at hpn'
                    rw [hpu] at hpn'; cases Option.some.inj hpn'
                    refine ⟨p', rfl, fun _ y hy => ?_, fun h => absurd h hum_eq⟩
                    have hm_vert := mem_vertices_of_mem_rootPath hp' y hy
                    rwa [CTree.toTree_vertices_of_ne_leaf hlne, CTree.mem_preorder_iff_mem_inorder] at hm_vert
                have hpv_sub : ∃ q', pv = m :: q' ∧ (m < v → ∀ y ∈ q', y ∈ r.inorder) ∧ (v = m → q' = []) := by
                  by_cases hvm_eq : v = m
                  · subst hvm_eq
                    have : rootPath v (CTree.node v l r).toTree = some [v] := by
                      simp [rootPath, CTree.toTree]
                    rw [this] at hpv
                    exact ⟨[], (Option.some.inj hpv).symm, fun h => by omega, fun _ => rfl⟩
                  · have hrv_in : v ∈ r.inorder := by rw [hin_r, mem_range'_one_iff]; omega
                    have hrne : r ≠ .leaf := fun h => by subst h; exact List.not_mem_nil hrv_in
                    have hrt_mem : r.toTree ∈ children (CTree.node m l r).toTree := by
                      cases hrc : r with
                      | leaf => exact absurd hrc hrne
                      | node _ _ _ => simp [CTree.toTree, CTree.toChildList, children]
                    obtain ⟨q', hq', hqn'⟩ := rootPath_node_child hvt hrt_mem
                      (by rw [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder]
                          exact hrv_in)
                    change rootPath v (CTree.node m l r).toTree = some (m :: q') at hqn'
                    rw [hpv] at hqn'; cases Option.some.inj hqn'
                    refine ⟨q', rfl, fun _ y hy => ?_, fun h => absurd h hvm_eq⟩
                    have hm_vert := mem_vertices_of_mem_rootPath hq' y hy
                    rwa [CTree.toTree_vertices_of_ne_leaf hrne, CTree.mem_preorder_iff_mem_inorder] at hm_vert
                obtain ⟨p', hpe, hpl, hpe0⟩ := hpu_sub
                obtain ⟨q', hqe, hqr, hqe0⟩ := hpv_sub
                rw [hpe] at hxu; rw [hqe] at hxv
                rcases List.mem_cons.mp hxu with rfl | hxp'
                · exact absurd rfl hne_xm
                · rcases List.mem_cons.mp hxv with rfl | hxq'
                  · exact absurd rfl hne_xm
                  · have hu_lt : u < m := by
                      by_contra h; have heq : u = m := by omega
                      rw [hpe0 heq] at hxp'; exact List.not_mem_nil hxp'
                    have hv_gt : m < v := by
                      by_contra h; have heq : v = m := by omega
                      rw [hqe0 heq] at hxq'; exact List.not_mem_nil hxq'
                    exact hdisj x (hpl hu_lt x hxp') (hqr hv_gt x hxq')
              subst hx_eq_m; exact le_rfl

/-- **Cartesian-Tree LCA = RMQ Equivalence (`rmq_eq_cartesianTree_lca`):**
For any `n ≥ 1`, `t := (buildCartesianStack A n).toTree` is valid of size `n`, and for all
`0 ≤ i ≤ j < n`, every LCA solver (`treeLCA`, `htQuery`, `svQuery`) returns `rangeMinIdx A i j`. -/
theorem rmq_eq_cartesianTree_lca (A : Nat → Nat) {n : Nat} (hn : 0 < n) :
    let ct := buildCartesianStack A n
    let T := ct.toTree
    Valid T ∧ size T = n ∧
    (∀ i j : Nat, i ≤ j → j < n →
      let w := rangeMinIdx A i j
      IsLowestCommonAncestor T i j w ∧
      treeLCA T i j = w ∧
      htQuery (htPreprocess T) i j = w ∧
      svQuery (svPreprocess T) i j = w) := by
  intro ct T
  have hspec := buildCartesianStack_spec A n
  have hsz : ct.size = n := by rw [← CTree.inorder_length, hspec.1, List.length_range]
  have hspec' : IsCanonicalCartesian A (List.range' 0 ct.size) ct := by
    simpa [hsz, List.range_eq_range'] using hspec
  obtain ⟨hvt_or, hlca_rmq⟩ := ctree_lca_eq_rmq_gen A ct 0 hspec'
  have hct_ne : ct ≠ .leaf := fun h => by
    have : ct.size = 0 := by rw [h]; rfl
    omega
  have hvt : Valid T := by
    rcases hvt_or with h | h
    · exact absurd h hct_ne
    · exact h
  have hTsz : size T = n := by
    rw [← vertices_length, CTree.toTree_vertices_of_ne_leaf hct_ne,
      CTree.preorder_length, hsz]
  refine ⟨hvt, hTsz, fun i j hij hjn => ?_⟩
  have hi_in : i ∈ ct.inorder := by rw [hspec.1, List.mem_range]; omega
  have hj_in : j ∈ ct.inorder := by rw [hspec.1, List.mem_range]; omega
  have hi_v : i ∈ vertices T := by
    rw [CTree.toTree_vertices_of_ne_leaf hct_ne, CTree.mem_preorder_iff_mem_inorder]; exact hi_in
  have hj_v : j ∈ vertices T := by
    rw [CTree.toTree_vertices_of_ne_leaf hct_ne, CTree.mem_preorder_iff_mem_inorder]; exact hj_in
  obtain ⟨w, hwlca, hwrmq⟩ := hlca_rmq i j hi_in hj_in hij
  have hweq : w = rangeMinIdx A i j := rangeMinIdx_eq_of_isRMQIndex hij hwrmq
  subst hweq
  refine ⟨hwlca,
    lca_unique (treeLCA_isLCA T hvt i j hi_v hj_v) hwlca,
    lca_unique (ht84_lca_correct T hvt i j hi_v hj_v) hwlca,
    lca_unique (sv88_lca_correct T hvt i j hi_v hj_v) hwlca⟩

/-! ## Section 3: Bender–Farach-Colton '00 `(2n - 1)` Euler-Tour `±1`-RMQ & `b = ⌊(1/2) log₂ N⌋` -/

/-- Adjacent `±1` step condition for a length-`N` array `D : Nat → Nat`. -/
def IsPlusMinusOne (D : Nat → Nat) (N : Nat) : Prop :=
  ∀ i : Nat, i + 1 < N → D (i + 1) = D i + 1 ∨ D i = D (i + 1) + 1

/-- Euler-tour depth sequence extracted from `Tree.depthTour 0 t`. -/
def eulerDepthArray {V : Type*} (t : LTree V) (i : Nat) : Nat :=
  let E := depthTour 0 t
  if h : i < E.length then (E[i]'h).2 else 0

/-- Exact `(2 * size t - 1)` length and `±1` property for `eulerDepthArray t`, plus direct
reduction of tree LCA to RMQ on `eulerDepthArray t`. -/
theorem euler_tour_plus_minus_one_reduction {V : Type*} [DecidableEq V] (t : LTree V) (hvalid : Valid t)
    (u v : V) (hu : u ∈ vertices t) (hv : v ∈ vertices t) :
    let E := depthTour 0 t
    let N := E.length
    N + 1 = 2 * size t ∧
    IsPlusMinusOne (eulerDepthArray t) N ∧
    let fu := (tour t).idxOf u
    let fv := (tour t).idxOf v
    let a := min fu fv
    let b := max fu fv
    a ≤ b ∧ b < N ∧
      IsLowestCommonAncestor t u v (E[rangeMinIdx (eulerDepthArray t) a b]'(
        lt_of_le_of_lt (rangeMinIdx_spec (eulerDepthArray t) min_le_max).2.1
          (let hs := lowest_common_ancestor_of_depth_minimum t hvalid u v hu hv
           max_lt hs.1 hs.2.1))).1 := by
  intro E N
  have hlen := depthTour_length_add_one 0 t
  have hpm := depthTour_plus_minus_one 0 t
  have hspec := lowest_common_ancestor_of_depth_minimum t hvalid u v hu hv
  dsimp only at hspec
  obtain ⟨hfu, hfv, w, hlca, _, huniq⟩ := hspec
  set a := min ((tour t).idxOf u) ((tour t).idxOf v)
  set b := max ((tour t).idxOf u) ((tour t).idxOf v)
  have hab : a ≤ b := min_le_max
  have hb_lt : b < N := max_lt hfu hfv
  have hm := rangeMinIdx_spec (eulerDepthArray t) hab
  set idx := rangeMinIdx (eulerDepthArray t) a b
  have hidx_lt : idx < N := lt_of_le_of_lt hm.2.1 hb_lt
  have hisMin :
      a ≤ (⟨idx, hidx_lt⟩ : Fin E.length).val ∧ (⟨idx, hidx_lt⟩ : Fin E.length).val ≤ b ∧
      ∀ j : Fin E.length, a ≤ j.val → j.val ≤ b →
        (E.get ⟨idx, hidx_lt⟩).2 ≤ (E.get j).2 := by
    refine ⟨hm.1, hm.2.1, fun j hj1 hj2 => ?_⟩
    have hval := isRMQIndex_val_le hm hj1 hj2
    have hidx_lt' : idx < (depthTour 0 t).length := hidx_lt
    have hj_lt' : (j : Nat) < (depthTour 0 t).length := j.isLt
    dsimp only [eulerDepthArray] at hval
    simp only [hidx_lt', hj_lt', dite_true] at hval
    simpa [E, List.get_eq_getElem] using hval
  have heq_w := huniq ⟨idx, hidx_lt⟩ hisMin
  refine ⟨hlen, fun i hi => ?_, hab, hb_lt, ?_⟩
  · have hi1 : i + 1 < (depthTour 0 t).length := hi
    have hi0 : i < (depthTour 0 t).length := Nat.lt_of_succ_lt hi
    dsimp only [eulerDepthArray]
    simp only [hi1, hi0, dite_true]
    simpa [E, List.get_eq_getElem] using hpm i hi
  · dsimp only [idx] at heq_w
    rw [List.get_eq_getElem] at heq_w
    dsimp only [E, a, b] at heq_w ⊢
    exact (heq_w.symm ▸ hlca)

/-- Right-padding of `D` beyond `N - 1` by `+1` steps, yielding a globally `±1` function. -/
def padPlusOne (D : Nat → Nat) (N i : Nat) : Nat :=
  if N = 0 then i
  else if i < N then D i
  else D (N - 1) + (i - (N - 1))

/-- `padPlusOne D N` agrees with `D` on `[0, N - 1]` and is globally `±1` on all of `Nat`. -/
theorem padPlusOne_spec {D : Nat → Nat} {N : Nat} (hpm : IsPlusMinusOne D N) :
    (∀ i < N, padPlusOne D N i = D i) ∧
    (∀ i : Nat, padPlusOne D N (i + 1) = padPlusOne D N i + 1 ∨
      padPlusOne D N i = padPlusOne D N (i + 1) + 1) := by
  refine ⟨fun i hi => by
    have hne : N ≠ 0 := by omega
    simp [padPlusOne, hne, hi], fun i => ?_⟩
  by_cases hN : N = 0
  · left; simp [padPlusOne, hN]
  · simp only [padPlusOne, hN, ↓reduceIte]
    by_cases h1 : i + 1 < N
    · have hi : i < N := Nat.lt_of_succ_lt h1
      simp only [h1, hi, ↓reduceIte]
      exact hpm i h1
    · by_cases hi : i < N
      · have heq : i = N - 1 := by omega
        subst heq
        simp only [h1, hi, ↓reduceIte]
        left; omega
      · simp only [h1, hi, ↓reduceIte]
        left; omega

/-- Optimal `Bender–Farach-Colton '00` block size `b = max 1 (Nat.log2 N / 2)`
matching `⌊(1/2) log₂ N⌋`. -/
def bfcBlockSize (N : Nat) : Nat :=
  Nat.max 1 (Nat.log2 N / 2)

/-- For every `N ≥ 1`, `Nat.log2 N / 2 = Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N)`; for `N ≥ 4`,
`bfcBlockSize N = Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N)`. -/
theorem bfcBlockSize_eq_floor_half_log2 {N : Nat} (hN : 1 ≤ N) :
    Nat.log2 N / 2 = Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N) ∧
    (4 ≤ N → bfcBlockSize N = Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N)) := by
  set k := Nat.log2 N
  have hN_ne : N ≠ 0 := by omega
  have hlow_nat : 2 ^ k ≤ N := Nat.log2_self_le hN_ne
  have hhi_nat : N < 2 ^ (k + 1) := Nat.lt_log2_self
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2_gt : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hlow_real : ((k : ℕ) : ℝ) ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le h2_gt hN_pos, Real.rpow_natCast]
    exact_mod_cast hlow_nat
  have hhi_real : Real.logb 2 N < ((k + 1 : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow h2_gt hN_pos, Real.rpow_natCast]
    exact_mod_cast hhi_nat
  have hfloor : Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N) = k / 2 := by
    rw [Nat.floor_eq_iff (by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith)]
    constructor
    · have hk_le : (2 * (k / 2) : ℕ) ≤ k := by omega
      have hk_r : ((2 * (k / 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_le
      push_cast at hk_r
      linarith
    · have hk_lt : k + 1 ≤ 2 * (k / 2) + 2 := by omega
      have hk_r : ((k + 1 : ℕ) : ℝ) ≤ ((2 * (k / 2) + 2 : ℕ) : ℝ) := by exact_mod_cast hk_lt
      push_cast at hk_r hhi_real
      linarith
  refine ⟨hfloor.symm, fun h4 => ?_⟩
  have hlog2_ge : 2 ≤ k := by
    by_contra hlt
    have hk_le1 : k + 1 ≤ 2 := by omega
    have hpow4 : 2 ^ (k + 1) ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) hk_le1
    exact absurd (lt_of_lt_of_le hhi_nat hpow4) (by omega)
  have hbfc : bfcBlockSize N = k / 2 := by
    simp only [bfcBlockSize, Nat.max_def]; split <;> omega
  rw [hbfc, hfloor]

/-- **Sublinear `O(√N)` Block-Count Guarantee:**
For every `N ≥ 1`, `2 ^ (bfcBlockSize N - 1) ≤ Real.sqrt N`, and for `N ≥ 4`,
`2 ^ (bfcBlockSize N) ≤ Real.sqrt N` (giving `≤ √N` distinct normalized `±1` blocks). -/
theorem two_pow_bfcBlockSize_le_sqrt {N : Nat} (hN : 1 ≤ N) :
    ((2 ^ (bfcBlockSize N - 1) : Nat) : ℝ) ≤ Real.sqrt N ∧
    (4 ≤ N → ((2 ^ bfcBlockSize N : Nat) : ℝ) ≤ Real.sqrt N) := by
  have hN_ne : N ≠ 0 := by omega
  have hlow := Nat.log2_self_le hN_ne
  have hsq_half : ∀ m : Nat, m ≤ Nat.log2 N / 2 → ((2 ^ m : Nat) : ℝ) ≤ Real.sqrt N := by
    intro m hm
    apply Real.le_sqrt_of_sq_le
    have hexp : 2 * m ≤ Nat.log2 N := by omega
    have hpow : (2 ^ m) ^ 2 ≤ N := by
      calc (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← pow_mul]; ring
        _ ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide) hexp
        _ ≤ N := hlow
    have : ((2 ^ m : Nat) : ℝ) ^ 2 = (((2 ^ m) ^ 2 : Nat) : ℝ) := by push_cast; ring
    rw [this]
    exact_mod_cast hpow
  refine ⟨?_, fun h4 => ?_⟩
  · apply hsq_half
    simp only [bfcBlockSize, Nat.max_def]; split <;> omega
  · apply hsq_half
    have hlog2_ge : 2 ≤ Nat.log2 N := by
      by_contra hlt
      have h1 := Nat.lt_log2_self (n := N)
      have hpow4 : 2 ^ (Nat.log2 N + 1) ≤ 4 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Nat.log2 N + 1 ≤ 2)
      exact absurd (lt_of_lt_of_le h1 hpow4) (by omega)
    simp only [bfcBlockSize, Nat.max_def]; split <;> omega

/-- Generalized computable Sparse Table lookup over an arbitrary strict `Bool` comparator `cmp`. -/
def sparseTableIdxCmp (cmp : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i =>
      let a := sparseTableIdxCmp cmp k i
      let b := sparseTableIdxCmp cmp k (i + 2 ^ k)
      if cmp a b then a else b

/-- Generalized `O(1)` Sparse Table range-minimum query on `[l, r]` (`2` overlapping chunks). -/
def sparseTableQueryCmp (cmp : Nat → Nat → Bool) (l r : Nat) : Nat :=
  let k := Nat.log2 (r - l + 1)
  let a := sparseTableIdxCmp cmp k l
  let b := sparseTableIdxCmp cmp k (r + 1 - 2 ^ k)
  if cmp a b then a else b

/-- Exact correctness of `sparseTableIdxCmp` and `sparseTableQueryCmp` for any key sequence `K`
satisfying `cmp x y = true ↔ rmqLt K x y`. -/
theorem sparseTableQueryCmp_spec (K : Nat → Nat) (cmp : Nat → Nat → Bool)
    (hcmp : ∀ x y : Nat, cmp x y = true ↔ rmqLt K x y) :
    (∀ k i : Nat, IsRMQIndex K i (i + 2 ^ k - 1) (sparseTableIdxCmp cmp k i)) ∧
    (∀ l r : Nat, l ≤ r → IsRMQIndex K l r (sparseTableQueryCmp cmp l r)) := by
  have hpow : ∀ k i : Nat, IsRMQIndex K i (i + 2 ^ k - 1) (sparseTableIdxCmp cmp k i) := by
    intro k; induction k with
    | zero =>
        intro i; simp only [sparseTableIdxCmp, Nat.pow_zero, Nat.add_sub_cancel]
        exact ⟨le_rfl, le_rfl, fun j hj1 hj2 => Or.inl (by omega)⟩
    | succ k' ih =>
        intro i; unfold sparseTableIdxCmp
        set a := sparseTableIdxCmp cmp k' i
        set b := sparseTableIdxCmp cmp k' (i + 2 ^ k')
        have ha := ih i
        have hb := ih (i + 2 ^ k')
        have hp_pos : 0 < 2 ^ k' := Nat.pow_pos (by decide)
        have hlen : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ']; ring
        have hne_ab : a ≠ b := by
          have := ha.2.1; have := hb.1; omega
        by_cases hc : cmp a b = true
        · simp only [eq_true hc, ↓reduceIte]
          have hab : rmqLt K a b := (hcmp a b).mp hc
          refine ⟨by have := ha.1; omega, by have := ha.2.1; omega, fun j hj1 hj2 => ?_⟩
          by_cases hmid : j ≤ i + 2 ^ k' - 1
          · exact ha.2.2 j hj1 hmid
          · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hab (hb.2.2 j (by omega) (by omega)))
        · simp only [eq_false hc, ↓reduceIte]
          have hnot : ¬ rmqLt K a b := fun h => hc ((hcmp a b).mpr h)
          have hba : rmqLt K b a := by
            rcases rmqLt_total K hne_ab with h | h
            · exact absurd h hnot
            · exact h
          refine ⟨by have := hb.1; omega, by have := hb.2.1; omega, fun j hj1 hj2 => ?_⟩
          by_cases hmid : j ≤ i + 2 ^ k' - 1
          · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hba (ha.2.2 j hj1 hmid))
          · exact hb.2.2 j (by omega) (by omega)
  refine ⟨hpow, fun l r hlr => ?_⟩
  unfold sparseTableQueryCmp
  set k := Nat.log2 (r - l + 1)
  have hne0 : r - l + 1 ≠ 0 := by omega
  have hlow : 2 ^ k ≤ r - l + 1 := Nat.log2_self_le hne0
  have hhi : r - l + 1 < 2 ^ (k + 1) := Nat.lt_log2_self
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  have ha := hpow k l
  have hb := hpow k (r + 1 - 2 ^ k)
  have hcov : r + 1 - 2 ^ k ≤ l + 2 ^ k := by omega
  set a := sparseTableIdxCmp cmp k l
  set b := sparseTableIdxCmp cmp k (r + 1 - 2 ^ k)
  change IsRMQIndex K l r (if cmp a b = true then a else b)
  by_cases hc : cmp a b = true
  · simp only [eq_true hc, ↓reduceIte]
    have hab : rmqLt K a b := (hcmp a b).mp hc
    refine ⟨ha.1, by have := ha.2.1; omega, fun j hj1 hj2 => ?_⟩
    by_cases hj_lo : j ≤ l + 2 ^ k - 1
    · exact ha.2.2 j hj1 hj_lo
    · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hab (hb.2.2 j (by omega) (by omega)))
  · simp only [eq_false hc, ↓reduceIte]
    have hnot : ¬ rmqLt K a b := fun h => hc ((hcmp a b).mpr h)
    have hba_le : rmqLe K b a := by
      by_cases heq : a = b
      · exact Or.inl heq.symm
      · rcases rmqLt_total K heq with h | h
        · exact absurd h hnot
        · exact Or.inr h
    refine ⟨by have := hb.1; omega, by have := hb.2.1; omega, fun j hj1 hj2 => ?_⟩
    by_cases hj_hi : r + 1 - 2 ^ k ≤ j
    · exact hb.2.2 j hj_hi (by omega)
    · exact rmqLe_trans hba_le (ha.2.2 j hj1 (by omega))

/-- Encode the `(b - 1)` adjacent `±1` step signs of `f : Nat → Nat` as a `(b - 1)`-bit integer
mask (`bit j = 1` iff `f (j + 1) = f j + 1`). -/
def encodeSignMask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 =>
      let prev := encodeSignMask f (k + 1)
      if f (k + 1) = f k + 1 then prev ||| (1 <<< k) else prev

/-- Relative integer height trajectory decoded from a `(b - 1)`-bit sign mask. -/
def evalNormBlock (mask : Nat) : Nat → Int
  | 0 => 0
  | i + 1 => evalNormBlock mask i + if mask.testBit i then 1 else -1

/-- Exact upper bound `encodeSignMask f b < 2 ^ (b - 1)` and bit-by-bit correctness. -/
theorem encodeSignMask_spec (f : Nat → Nat) (b : Nat) :
    encodeSignMask f b < 2 ^ (b - 1) ∧
    ∀ j : Nat, j + 1 < b →
      (encodeSignMask f b).testBit j = decide (f (j + 1) = f j + 1) := by
  induction b with
  | zero => simp [encodeSignMask]
  | succ b' ih =>
      cases b' with
      | zero => simp [encodeSignMask]
      | succ k =>
          obtain ⟨ih_lt, ih_bit⟩ := ih
          simp only [encodeSignMask, Nat.add_sub_cancel]
          set prev := encodeSignMask f (k + 1)
          have hk_lt : prev < 2 ^ k := by simpa using ih_lt
          have h1k : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
          by_cases hf : f (k + 1) = f k + 1
          · simp only [eq_true hf, ↓reduceIte]
            have hor_lt : prev ||| (1 <<< k) < 2 ^ (k + 1) := by
              rw [h1k]
              exact Nat.or_lt_two_pow (lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)))
                (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
            refine ⟨hor_lt, fun j hj => ?_⟩
            rw [Nat.testBit_or, @Nat.testBit_shiftLeft k j 1]
            by_cases hjk : j = k
            · subst hjk
              have hp_false : prev.testBit j = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hk_lt le_rfl)
              simp [hf, hp_false]
            · have hj_lt : j + 1 < k + 1 := by omega
              have hnot_bit : (decide (j ≥ k) && Nat.testBit 1 (j - k)) = false := by
                by_cases hjk_le : j ≥ k
                · have hne : j - k ≠ 0 := by omega
                  simp [hjk_le, Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hne)]
                · simp [hjk_le]
              rw [hnot_bit, Bool.or_false]
              exact ih_bit j hj_lt
          · simp only [eq_false hf, ↓reduceIte]
            refine ⟨lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)), fun j hj => ?_⟩
            by_cases hjk : j = k
            · subst hjk
              have hp_false : prev.testBit j = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hk_lt le_rfl)
              rw [hp_false]
              exact (decide_eq_false hf).symm
            · exact ih_bit j (by omega)

/-- Exact relative-height reconstruction invariant for any `±1` block of length `b`. -/
theorem evalNormBlock_spec (f : Nat → Nat) (b : Nat)
    (hpm : ∀ j : Nat, j + 1 < b → f (j + 1) = f j + 1 ∨ f j = f (j + 1) + 1) :
    ∀ i : Nat, i < b →
      (f i : Int) - (f 0 : Int) = evalNormBlock (encodeSignMask f b) i := by
  intro i hi; induction i with
  | zero => simp [evalNormBlock]
  | succ k ih =>
      have hk1 : k + 1 < b := hi
      have hbit := (encodeSignMask_spec f b).2 k hk1
      have ihk := ih (Nat.lt_of_succ_lt hi)
      simp only [evalNormBlock]
      rcases hpm k hk1 with hup | hdn
      · have ht : (encodeSignMask f b).testBit k = true := by rw [hbit, decide_eq_true hup]
        simp only [ht, ↓reduceIte]
        have : (f (k + 1) : Int) = (f k : Int) + 1 := by exact_mod_cast hup
        omega
      · have hnot : ¬ (f (k + 1) = f k + 1) := by omega
        have hf : (encodeSignMask f b).testBit k = false := by rw [hbit, decide_eq_false hnot]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have : (f k : Int) = (f (k + 1) : Int) + 1 := by exact_mod_cast hdn
        omega

/-- Precomputable normalized `±1`-block RMQ lookup function indexed only by `(mask, l, r)`. -/
def microRMQ (mask l r : Nat) : Nat :=
  if r ≤ l then l
  else
    let m := microRMQ mask l (r - 1)
    let xr := evalNormBlock mask r
    let xm := evalNormBlock mask m
    if xr < xm || (xr == xm && decide (r < m)) then r else m
termination_by r - l

/-- Four-Russians equivalence: `microRMQ (encodeSignMask f b) l r = rangeMinIdx f l r`
for every `±1`-block `f` of length `b` and `0 ≤ l ≤ r < b`. -/
theorem microRMQ_eq_rangeMinIdx (f : Nat → Nat) (b : Nat)
    (hpm : ∀ j : Nat, j + 1 < b → f (j + 1) = f j + 1 ∨ f j = f (j + 1) + 1)
    {l r : Nat} (hlr : l ≤ r) (hrb : r < b) :
    microRMQ (encodeSignMask f b) l r = rangeMinIdx f l r := by
  set mask := encodeSignMask f b
  have ih : ∀ r' : Nat, l ≤ r' → r' < b → microRMQ mask l r' = rangeMinIdx f l r' := by
    intro r'; induction r' with
    | zero =>
        intro hl0 _
        have : l = 0 := by omega
        subst this
        simp [microRMQ, rangeMinIdx]
    | succ k ihk =>
        intro hlk hk1b
        by_cases hrl : k + 1 ≤ l
        · have hL : microRMQ mask l (k + 1) = l := by
            unfold microRMQ; simp only [eq_true hrl, ↓reduceIte]
          have hR : rangeMinIdx f l (k + 1) = l := by
            unfold rangeMinIdx; simp only [eq_true hrl, ↓reduceIte]
          rw [hL, hR]
        · have hlk' : l ≤ k := by omega
          have hm_eq := ihk hlk' (Nat.lt_of_succ_lt hk1b)
          conv_lhs => unfold microRMQ
          conv_rhs => unfold rangeMinIdx
          simp only [hrl, ↓reduceIte, Nat.add_sub_cancel]
          rw [hm_eq]
          set m := rangeMinIdx f l k
          have hm_lt : m < b := by
            have := (rangeMinIdx_spec f hlk').2.1; omega
          have he_r := evalNormBlock_spec f b hpm (k + 1) hk1b
          have he_m := evalNormBlock_spec f b hpm m hm_lt
          dsimp only [mask] at *
          have hlt_iff :
              (evalNormBlock (encodeSignMask f b) (k + 1) < evalNormBlock (encodeSignMask f b) m ||
                (evalNormBlock (encodeSignMask f b) (k + 1) == evalNormBlock (encodeSignMask f b) m &&
                  decide (k + 1 < m))) =
              rmqLtB f (k + 1) m := by
            rw [Bool.eq_iff_iff]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
              rmqLtB_eq_true, rmqLt]
            constructor
            · rintro (h | ⟨he, hlt⟩)
              · left; omega
              · right; exact ⟨by omega, hlt⟩
            · rintro (h | ⟨he, hlt⟩)
              · left; omega
              · right; exact ⟨by omega, hlt⟩
          rw [hlt_iff]
  exact ih r hlr hrb

/-- Offset-shifted block view of `padPlusOne D N` starting at block `q` of size `b`. -/
def blockSlice (D : Nat → Nat) (N b q i : Nat) : Nat :=
  padPlusOne D N (q * b + i)

/-- Sign mask (`< 2 ^ (b - 1)`) of block `q` for `D` of length `N`. -/
def blockSignMask (D : Nat → Nat) (N b q : Nat) : Nat :=
  encodeSignMask (blockSlice D N b q) b

/-- Canonical global index of the minimum element in block `q`. -/
def blockMinPos (D : Nat → Nat) (N b q : Nat) : Nat :=
  q * b + microRMQ (blockSignMask D N b q) 0 (b - 1)

/-- Exact specification of `blockMinPos D N b q` against `padPlusOne D N`. -/
theorem blockMinPos_spec {D : Nat → Nat} {N : Nat} (hpm : IsPlusMinusOne D N)
    (b q : Nat) (hb : 1 ≤ b) :
    IsRMQIndex (padPlusOne D N) (q * b) (q * b + b - 1) (blockMinPos D N b q) := by
  have hpad := (padPlusOne_spec hpm).2
  have hslice_pm : ∀ j : Nat, j + 1 < b →
      blockSlice D N b q (j + 1) = blockSlice D N b q j + 1 ∨
      blockSlice D N b q j = blockSlice D N b q (j + 1) + 1 := by
    intro j _
    simpa [blockSlice, Nat.add_assoc] using hpad (q * b + j)
  have hm := microRMQ_eq_rangeMinIdx (blockSlice D N b q) b hslice_pm
    (l := 0) (r := b - 1) (Nat.zero_le _) (by omega)
  change microRMQ (blockSignMask D N b q) 0 (b - 1) =
    rangeMinIdx (blockSlice D N b q) 0 (b - 1) at hm
  have hrmq := rangeMinIdx_spec (blockSlice D N b q) (by omega : 0 ≤ b - 1)
  rw [← hm] at hrmq
  have hlo := hrmq.1
  have hhi := hrmq.2.1
  refine ⟨by dsimp only [blockMinPos]; omega, by dsimp only [blockMinPos]; omega, fun j hj1 hj2 => ?_⟩
  have hj_sub : j - q * b ≤ b - 1 := by omega
  have hadd : q * b + (j - q * b) = j := by omega
  have hcmp := hrmq.2.2 (j - q * b) (Nat.zero_le _) hj_sub
  rcases hcmp with heq | hlt
  · exact Or.inl (by dsimp only [blockMinPos]; rw [heq, hadd])
  · right
    rcases hlt with h1 | ⟨h1, h2⟩
    · exact Or.inl (by simpa [blockMinPos, blockSlice, hadd] using h1)
    · refine Or.inr ⟨by simpa [blockMinPos, blockSlice, hadd] using h1, ?_⟩
      dsimp only [blockMinPos]; omega

/-- Packed monotone macro-block comparison key: `padPlusOne D N (blockMinPos q) * (M * b + 1) + q`,
strictly preserving `rmqLt (padPlusOne D N) (blockMinPos q₁) (blockMinPos q₂)` across blocks `q₁ ≠ q₂`. -/
def blockMacroKey (D : Nat → Nat) (N b q : Nat) : Nat :=
  let pos := blockMinPos D N b q
  padPlusOne D N pos * (q * b + pos + 1)

/-- Packed `Bool` comparator between block indices `q₁` and `q₂` using `padPlusOne D N` at
`blockMinPos`. -/
def blockMinCmp (D : Nat → Nat) (N b q₁ q₂ : Nat) : Bool :=
  rmqLtB (padPlusOne D N) (blockMinPos D N b q₁) (blockMinPos D N b q₂)

/-- Complete `Bender–Farach-Colton '00` `O(1)` query on a `±1`-array `D` of length `N`
with block size `b = bfcBlockSize N`: at most 2 micro-table lookups + 1 macro sparse-table query. -/
def bfcQuery (D : Nat → Nat) (N l r : Nat) : Nat :=
  let b := bfcBlockSize N
  let ql := l / b
  let rl := l % b
  let qr := r / b
  let rr := r % b
  let P := padPlusOne D N
  if ql = qr then
    ql * b + microRMQ (blockSignMask D N b ql) rl rr
  else
    let cL := ql * b + microRMQ (blockSignMask D N b ql) rl (b - 1)
    let cR := qr * b + microRMQ (blockSignMask D N b qr) 0 rr
    let cLR := if rmqLtB P cL cR then cL else cR
    if ql + 1 ≤ qr - 1 then
      let qM := sparseTableQueryCmp (blockMinCmp D N b) (ql + 1) (qr - 1)
      let cM := blockMinPos D N b qM
      if rmqLtB P cLR cM then cLR else cM
    else
      cLR

private theorem rmqLt_blockMinPos_iff {D : Nat → Nat} {N b : Nat} (hpm : IsPlusMinusOne D N)
    (hb : 1 ≤ b) {q₁ q₂ : Nat} (hne : q₁ ≠ q₂) :
    rmqLt (padPlusOne D N) (blockMinPos D N b q₁) (blockMinPos D N b q₂) ↔
      padPlusOne D N (blockMinPos D N b q₁) < padPlusOne D N (blockMinPos D N b q₂) ∨
      (padPlusOne D N (blockMinPos D N b q₁) = padPlusOne D N (blockMinPos D N b q₂) ∧ q₁ < q₂) := by
  have h1 := blockMinPos_spec hpm b q₁ hb
  have h2 := blockMinPos_spec hpm b q₂ hb
  unfold rmqLt
  rcases Nat.lt_trichotomy q₁ q₂ with hq | heq | hq
  · have hpos : blockMinPos D N b q₁ < blockMinPos D N b q₂ := by
      have : q₁ + 1 ≤ q₂ := hq
      have hmul : (q₁ + 1) * b ≤ q₂ * b := Nat.mul_le_mul_right b this
      have hqb : (q₁ + 1) * b = q₁ * b + b := by ring
      have := h1.2.1; have := h2.1; omega
    constructor
    · rintro (h | ⟨e, _⟩); exact Or.inl h; exact Or.inr ⟨e, hq⟩
    · rintro (h | ⟨e, _⟩); exact Or.inl h; exact Or.inr ⟨e, hpos⟩
  · exact absurd heq hne
  · have hpos : blockMinPos D N b q₂ < blockMinPos D N b q₁ := by
      have : q₂ + 1 ≤ q₁ := hq
      have hmul : (q₂ + 1) * b ≤ q₁ * b := Nat.mul_le_mul_right b this
      have hqb : (q₂ + 1) * b = q₂ * b + b := by ring
      have := h2.2.1; have := h1.1; omega
    constructor
    · rintro (h | ⟨e, hlt⟩); exact Or.inl h; exfalso; omega
    · rintro (h | ⟨e, hlt⟩); exact Or.inl h; exfalso; omega

/-- Macro sparse-table correctness over `blockMinPos`: on block range `[qa, qb]` (`qa ≤ qb`),
`qM := sparseTableQueryCmp (blockMinCmp D N b) qa qb` minimizes `padPlusOne D N` over all
positions `[qa * b, qb * b + b - 1]`. -/
private theorem macroSparse_spec {D : Nat → Nat} {N : Nat} (hpm : IsPlusMinusOne D N)
    {b : Nat} (hb : 1 ≤ b) {qa qb : Nat} (hq : qa ≤ qb) :
    let qM := sparseTableQueryCmp (blockMinCmp D N b) qa qb
    qa ≤ qM ∧ qM ≤ qb ∧
    IsRMQIndex (padPlusOne D N) (qa * b) (qb * b + b - 1) (blockMinPos D N b qM) := by
  set P := padPlusOne D N
  set qM := sparseTableQueryCmp (blockMinCmp D N b) qa qb
  have hidx_pos : ∀ k q : Nat,
      let r := sparseTableIdxCmp (blockMinCmp D N b) k q
      q ≤ r ∧ r ≤ q + 2 ^ k - 1 := by
    intro k; induction k with
    | zero => intro q; simp [sparseTableIdxCmp]
    | succ k' ih =>
        intro q; unfold sparseTableIdxCmp
        have h1 := ih q; have h2 := ih (q + 2 ^ k')
        have hlen : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ']; ring
        have hp1 : 0 < 2 ^ k' := Nat.pow_pos (by decide)
        dsimp only; split <;> omega
  have hk := Nat.log2_self_le (by omega : qb - qa + 1 ≠ 0)
  have hhi := Nat.lt_log2_self (n := qb - qa + 1)
  have hpow2 : 2 ^ (Nat.log2 (qb - qa + 1) + 1) = 2 * 2 ^ Nat.log2 (qb - qa + 1) := by
    rw [Nat.pow_succ']
  have hqM_bounds : qa ≤ qM ∧ qM ≤ qb := by
    unfold qM sparseTableQueryCmp
    have hp0 : 0 < 2 ^ Nat.log2 (qb - qa + 1) := Nat.pow_pos (by decide)
    have h1 := hidx_pos (Nat.log2 (qb - qa + 1)) qa
    have h2 := hidx_pos (Nat.log2 (qb - qa + 1)) (qb + 1 - 2 ^ Nat.log2 (qb - qa + 1))
    dsimp only; split <;> omega
  -- Prove by comparing blockMinPos at each index directly
  have hidx_rmq : ∀ k q : Nat,
      let r := sparseTableIdxCmp (blockMinCmp D N b) k q
      q ≤ r ∧ r ≤ q + 2 ^ k - 1 ∧
      ∀ j : Nat, q ≤ j → j ≤ q + 2 ^ k - 1 → rmqLe P (blockMinPos D N b r) (blockMinPos D N b j) := by
    intro k; induction k with
    | zero =>
        intro q; simp only [sparseTableIdxCmp, Nat.pow_zero, Nat.add_sub_cancel]
        exact ⟨le_rfl, le_rfl, fun j hj1 hj2 => Or.inl (by congr 1; omega)⟩
    | succ k' ih =>
        intro q; unfold sparseTableIdxCmp
        set a := sparseTableIdxCmp (blockMinCmp D N b) k' q
        set b' := sparseTableIdxCmp (blockMinCmp D N b) k' (q + 2 ^ k')
        have ha := ih q; have hb' := ih (q + 2 ^ k')
        have hlen : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ']; ring
        have hp1 : 0 < 2 ^ k' := Nat.pow_pos (by decide)
        have hne_ab : a ≠ b' := by have := ha.2.1; have := hb'.1; omega
        have hpos_ne : blockMinPos D N b a ≠ blockMinPos D N b b' := by
          have h1 := blockMinPos_spec hpm b a hb
          have h2 := blockMinPos_spec hpm b b' hb
          rcases Nat.lt_trichotomy a b' with hlt | heq | hgt
          · have hmul : (a + 1) * b ≤ b' * b := Nat.mul_le_mul_right b hlt
            have hqb : (a + 1) * b = a * b + b := by ring
            have := h1.2.1; have := h2.1; omega
          · exact absurd heq hne_ab
          · have hmul : (b' + 1) * b ≤ a * b := Nat.mul_le_mul_right b hgt
            have hqb : (b' + 1) * b = b' * b + b := by ring
            have := h1.1; have := h2.2.1; omega
        change q ≤ (if blockMinCmp D N b a b' = true then a else b') ∧
          (if blockMinCmp D N b a b' = true then a else b') ≤ q + 2 ^ (k' + 1) - 1 ∧
          ∀ j : Nat, q ≤ j → j ≤ q + 2 ^ (k' + 1) - 1 →
            rmqLe P (blockMinPos D N b (if blockMinCmp D N b a b' = true then a else b'))
              (blockMinPos D N b j)
        by_cases hcmp : blockMinCmp D N b a b' = true
        · simp only [eq_true hcmp, ↓reduceIte]
          have hab : rmqLt P (blockMinPos D N b a) (blockMinPos D N b b') :=
            (rmqLtB_eq_true P _ _).mp hcmp
          refine ⟨ha.1, by have := ha.2.1; omega, fun j hj1 hj2 => ?_⟩
          by_cases hmid : j ≤ q + 2 ^ k' - 1
          · exact ha.2.2 j hj1 hmid
          · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hab (hb'.2.2 j (by omega) (by omega)))
        · simp only [eq_false hcmp, ↓reduceIte]
          have hnot : ¬ rmqLt P (blockMinPos D N b a) (blockMinPos D N b b') :=
            fun h => hcmp ((rmqLtB_eq_true P _ _).mpr h)
          have hba : rmqLt P (blockMinPos D N b b') (blockMinPos D N b a) := by
            rcases rmqLt_total P hpos_ne with h | h
            · exact absurd h hnot
            · exact h
          refine ⟨by have := hb'.1; omega, by have := hb'.2.1; omega, fun j hj1 hj2 => ?_⟩
          by_cases hmid : j ≤ q + 2 ^ k' - 1
          · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hba (ha.2.2 j hj1 hmid))
          · exact hb'.2.2 j (by omega) (by omega)
  have hqM_blocks : ∀ j : Nat, qa ≤ j → j ≤ qb →
      rmqLe P (blockMinPos D N b qM) (blockMinPos D N b j) := by
    intro j hj1 hj2
    set k0 := Nat.log2 (qb - qa + 1)
    have ha := hidx_rmq k0 qa
    have hb' := hidx_rmq k0 (qb + 1 - 2 ^ k0)
    set a := sparseTableIdxCmp (blockMinCmp D N b) k0 qa
    set b' := sparseTableIdxCmp (blockMinCmp D N b) k0 (qb + 1 - 2 ^ k0)
    have hcov : qb + 1 - 2 ^ k0 ≤ qa + 2 ^ k0 := by omega
    unfold qM sparseTableQueryCmp
    change rmqLe P (blockMinPos D N b (if blockMinCmp D N b a b' = true then a else b'))
      (blockMinPos D N b j)
    by_cases hcmp : blockMinCmp D N b a b' = true
    · simp only [eq_true hcmp, ↓reduceIte]
      have hab : rmqLt P (blockMinPos D N b a) (blockMinPos D N b b') :=
        (rmqLtB_eq_true P _ _).mp hcmp
      by_cases hmid : j ≤ qa + 2 ^ k0 - 1
      · exact ha.2.2 j hj1 hmid
      · exact Or.inr (rmqLt_of_rmqLt_of_rmqLe hab (hb'.2.2 j (by omega) (by omega)))
    · simp only [eq_false hcmp, ↓reduceIte]
      have hnot : ¬ rmqLt P (blockMinPos D N b a) (blockMinPos D N b b') :=
        fun h => hcmp ((rmqLtB_eq_true P _ _).mpr h)
      have hba_le : rmqLe P (blockMinPos D N b b') (blockMinPos D N b a) := by
        by_cases heq : blockMinPos D N b a = blockMinPos D N b b'
        · exact Or.inl (by rw [heq])
        · rcases rmqLt_total P heq with h | h
          · exact absurd h hnot
          · exact Or.inr h
      by_cases hmid : qb + 1 - 2 ^ k0 ≤ j
      · exact hb'.2.2 j hmid (by omega)
      · exact rmqLe_trans hba_le (ha.2.2 j hj1 (by omega))
  refine ⟨hqM_bounds.1, hqM_bounds.2, ?_⟩
  have hM_spec := blockMinPos_spec hpm b qM hb
  have hmul_lo : qa * b ≤ qM * b := Nat.mul_le_mul_right b hqM_bounds.1
  have hmul_hi : (qM + 1) * b ≤ (qb + 1) * b := Nat.mul_le_mul_right b (by omega)
  have hqM_lo : qa * b ≤ blockMinPos D N b qM := le_trans hmul_lo hM_spec.1
  have hqM_hi : blockMinPos D N b qM ≤ qb * b + b - 1 := by
    have : qM * b + b = (qM + 1) * b := by ring
    have : qb * b + b = (qb + 1) * b := by ring
    have := hM_spec.2.1; omega
  refine ⟨hqM_lo, hqM_hi, fun j hj1 hj2 => ?_⟩
  set qj := j / b
  have hjb : qj * b + j % b = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j b
  have hjmod : j % b < b := Nat.mod_lt j (by omega)
  have hqj_lo : qa ≤ qj := by
    by_contra hlt
    have : qj + 1 ≤ qa := by omega
    have hmul : (qj + 1) * b ≤ qa * b := Nat.mul_le_mul_right b this
    have : qj * b + b = (qj + 1) * b := by ring
    omega
  have hqj_hi : qj ≤ qb := by
    by_contra hlt
    have : qb + 1 ≤ qj := by omega
    have hmul : (qb + 1) * b ≤ qj * b := Nat.mul_le_mul_right b this
    have : qb * b + b = (qb + 1) * b := by ring
    omega
  have hj_block := (blockMinPos_spec hpm b qj hb).2.2 j (by omega) (by omega)
  exact rmqLe_trans (hqM_blocks qj hqj_lo hqj_hi) hj_block

/-- **Bender–Farach-Colton '00 Exact `O(1)` Query Correctness (`bfcQuery_rmq_correct`):**
On any `±1`-array `D` of length `N` and any interval `[l, r]` (`l ≤ r < N`), `bfcQuery D N l r`
equals the exact canonical minimum index `rangeMinIdx D l r`. -/
theorem bfcQuery_rmq_correct {D : Nat → Nat} {N : Nat} (hpm : IsPlusMinusOne D N)
    {l r : Nat} (hlr : l ≤ r) (hrN : r < N) :
    IsRMQIndex D l r (bfcQuery D N l r) ∧ bfcQuery D N l r = rangeMinIdx D l r := by
  set b := bfcBlockSize N
  have hb : 1 ≤ b := Nat.le_max_left 1 _
  have hpad := padPlusOne_spec hpm
  have hpad_pm := hpad.2
  have hb_rmq : ∀ q a c : Nat, a ≤ c → c < b →
      IsRMQIndex (padPlusOne D N) (q * b + a) (q * b + c)
        (q * b + microRMQ (blockSignMask D N b q) a c) := by
    intro q a c hac hcb
    have hslice_pm : ∀ j : Nat, j + 1 < b →
        blockSlice D N b q (j + 1) = blockSlice D N b q j + 1 ∨
        blockSlice D N b q j = blockSlice D N b q (j + 1) + 1 :=
      fun j _ => by simpa [blockSlice, Nat.add_assoc] using hpad_pm (q * b + j)
    have hm := microRMQ_eq_rangeMinIdx (blockSlice D N b q) b hslice_pm hac hcb
    change microRMQ (blockSignMask D N b q) a c =
      rangeMinIdx (blockSlice D N b q) a c at hm
    have hrmq := rangeMinIdx_spec (blockSlice D N b q) hac
    rw [← hm] at hrmq
    have hlo := hrmq.1
    have hhi := hrmq.2.1
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    have hcmp := hrmq.2.2 (j - q * b) (by omega) (by omega)
    have hadd : q * b + (j - q * b) = j := by omega
    rcases hcmp with heq | hlt
    · exact Or.inl (by rw [heq, hadd])
    · right
      rcases hlt with h1 | ⟨h1, h2⟩
      · exact Or.inl (by simpa [blockSlice, hadd] using h1)
      · exact Or.inr ⟨by simpa [blockSlice, hadd] using h1, by omega⟩
  have hP_to_D : ∀ {idx : Nat}, l ≤ idx → idx ≤ r →
      IsRMQIndex (padPlusOne D N) l r idx → IsRMQIndex D l r idx := by
    intro idx h1 h2 hidx
    refine ⟨h1, h2, fun j hj1 hj2 => ?_⟩
    have hjN : j < N := by omega
    have hiN : idx < N := by omega
    rcases hidx.2.2 j hj1 hj2 with heq | hlt
    · exact Or.inl heq
    · right
      rcases hlt with h | ⟨e, hlt'⟩
      · exact Or.inl (by rwa [← hpad.1 idx hiN, ← hpad.1 j hjN])
      · exact Or.inr ⟨by rw [← hpad.1 idx hiN, ← hpad.1 j hjN]; exact e, hlt'⟩
  set P := padPlusOne D N
  have hrmq_P : IsRMQIndex P l r (bfcQuery D N l r) := by
    unfold bfcQuery
    set ql := l / b; set rl := l % b; set qr := r / b; set rr := r % b
    change IsRMQIndex P l r
      (if ql = qr then
        ql * b + microRMQ (blockSignMask D N b ql) rl rr
      else
        let cL := ql * b + microRMQ (blockSignMask D N b ql) rl (b - 1)
        let cR := qr * b + microRMQ (blockSignMask D N b qr) 0 rr
        let cLR := if rmqLtB P cL cR then cL else cR
        if ql + 1 ≤ qr - 1 then
          let qM := sparseTableQueryCmp (blockMinCmp D N b) (ql + 1) (qr - 1)
          let cM := blockMinPos D N b qM
          if rmqLtB P cLR cM then cLR else cM
        else
          cLR)
    have hl_eq : ql * b + rl = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod l b
    have hr_eq : qr * b + rr = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r b
    have hrl_lt : rl < b := Nat.mod_lt l hb
    have hrr_lt : rr < b := Nat.mod_lt r hb
    by_cases hqq : ql = qr
    · simp only [eq_true hqq, ↓reduceIte]
      have hle_rl : rl ≤ rr := by rw [← hqq] at hr_eq; omega
      have hres := hb_rmq qr rl rr hle_rl hrr_lt
      have hl_eq' : qr * b + rl = l := by rw [← hqq]; exact hl_eq
      rw [hqq]
      rwa [hl_eq', hr_eq] at hres
    · have hql_lt_qr : ql < qr := by
        by_contra hge
        have hgt : qr < ql := by omega
        have hmul : (qr + 1) * b ≤ ql * b := Nat.mul_le_mul_right b hgt
        have : qr * b + b = (qr + 1) * b := by ring
        omega
      simp only [eq_false hqq, ↓reduceIte]
      have hL := hb_rmq ql rl (b - 1) (by omega) (by omega)
      have hR := hb_rmq qr 0 rr (Nat.zero_le rr) hrr_lt
      rw [hl_eq] at hL; rw [Nat.add_zero, hr_eq] at hR
      set cL := ql * b + microRMQ (blockSignMask D N b ql) rl (b - 1)
      set cR := qr * b + microRMQ (blockSignMask D N b qr) 0 rr
      set cLR := if rmqLtB P cL cR then cL else cR
      have hLR_min : ∀ a b' : Nat,
          (if rmqLtB P a b' then a else b') = a ∧ rmqLe P a b' ∨
          (if rmqLtB P a b' then a else b') = b' ∧ rmqLe P b' a := by
        intro a b'
        by_cases hc : rmqLtB P a b' = true
        · have ht : (if rmqLtB P a b' then a else b') = a := by
            simp only [eq_true hc, ↓reduceIte]
          exact Or.inl ⟨ht, Or.inr ((rmqLtB_eq_true P a b').mp hc)⟩
        · have hf : (if rmqLtB P a b' then a else b') = b' := by
            simp only [eq_false hc, ↓reduceIte]
          have hnot : ¬ rmqLt P a b' := fun h => hc ((rmqLtB_eq_true P a b').mpr h)
          by_cases hab' : a = b'
          · exact Or.inr ⟨hf, Or.inl hab'.symm⟩
          · rcases rmqLt_total P hab' with h | h
            · exact absurd h hnot
            · exact Or.inr ⟨hf, Or.inr h⟩
      have hL_range : ∀ j : Nat, l ≤ j → j ≤ ql * b + b - 1 → rmqLe P cL j :=
        fun j hj1 hj2 => hL.2.2 j hj1 (by omega)
      have hcL_hi : cL ≤ qr * b - 1 := by
        have hmul : (ql + 1) * b ≤ qr * b := Nat.mul_le_mul_right b hql_lt_qr
        have : ql * b + b = (ql + 1) * b := by ring
        have := hL.2.1; omega
      have hcR_lo : qr * b ≤ cR := hR.1
      have hcLR_bounds : l ≤ cLR ∧ cLR ≤ r ∧
          (∀ j : Nat, l ≤ j → j ≤ ql * b + b - 1 → rmqLe P cLR j) ∧
          (∀ j : Nat, qr * b ≤ j → j ≤ r → rmqLe P cLR j) := by
        rcases hLR_min cL cR with ⟨heq, hle⟩ | ⟨heq, hle⟩
        · dsimp only [cLR]; rw [heq]
          refine ⟨hL.1, by have := hR.2.1; omega, hL_range,
            fun j hj1 hj2 => rmqLe_trans hle (hR.2.2 j hj1 hj2)⟩
        · dsimp only [cLR]; rw [heq]
          refine ⟨by have := hL.1; have := hR.1; omega, hR.2.1,
            fun j hj1 hj2 => rmqLe_trans hle (hL_range j hj1 hj2), hR.2.2⟩
      by_cases hmid : ql + 1 ≤ qr - 1
      · simp only [eq_true hmid, ↓reduceIte]
        have hM := macroSparse_spec hpm hb hmid
        set qM := sparseTableQueryCmp (blockMinCmp D N b) (ql + 1) (qr - 1)
        set cM := blockMinPos D N b qM
        have hM_lo : (ql + 1) * b ≤ cM := hM.2.2.1
        have hM_hi : cM ≤ (qr - 1) * b + b - 1 := hM.2.2.2.1
        have hqmul : (qr - 1) * b + b = qr * b := by
          have hqr1 : 1 ≤ qr := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le ql) hql_lt_qr)
          have : (qr - 1 + 1) * b = qr * b := by rw [Nat.sub_add_cancel hqr1]
          linarith
        have hcM_bounds : l ≤ cM ∧ cM ≤ r := by
          have h1 : ql * b + b = (ql + 1) * b := by ring
          have hcM_hi1 : cM ≤ qr * b := by
            rw [← hqmul]; exact le_trans hM_hi (Nat.sub_le _ 1)
          have hcM_lo : l ≤ cM := by linarith [hl_eq, hrl_lt, h1, hM_lo]
          have hcM_hi : cM ≤ r := by linarith [hr_eq, hcM_hi1]
          exact ⟨hcM_lo, hcM_hi⟩
        rcases hLR_min cLR cM with ⟨heq, hle⟩ | ⟨heq, hle⟩
        · rw [heq]
          refine ⟨hcLR_bounds.1, hcLR_bounds.2.1, fun j hj1 hj2 => ?_⟩
          by_cases h1 : j ≤ ql * b + b - 1
          · exact hcLR_bounds.2.2.1 j hj1 h1
          · by_cases h2 : qr * b ≤ j
            · exact hcLR_bounds.2.2.2 j h2 hj2
            · have h3 : (ql + 1) * b ≤ j := by
                have : (ql + 1) * b = ql * b + b := by ring
                omega
              have h4 : j ≤ (qr - 1) * b + b - 1 := by omega
              exact rmqLe_trans hle (hM.2.2.2.2 j h3 h4)
        · rw [heq]
          refine ⟨hcM_bounds.1, hcM_bounds.2, fun j hj1 hj2 => ?_⟩
          by_cases h1 : j ≤ ql * b + b - 1
          · exact rmqLe_trans hle (hcLR_bounds.2.2.1 j hj1 h1)
          · by_cases h2 : qr * b ≤ j
            · exact rmqLe_trans hle (hcLR_bounds.2.2.2 j h2 hj2)
            · have h3 : (ql + 1) * b ≤ j := by
                have : (ql + 1) * b = ql * b + b := by ring
                omega
              have h4 : j ≤ (qr - 1) * b + b - 1 := by omega
              exact hM.2.2.2.2 j h3 h4
      · simp only [eq_false hmid, ↓reduceIte]
        have hqr_eq : qr = ql + 1 := by omega
        have hcov : qr * b = ql * b + b := by rw [hqr_eq]; ring
        refine ⟨hcLR_bounds.1, hcLR_bounds.2.1, fun j hj1 hj2 => ?_⟩
        by_cases h1 : j ≤ ql * b + b - 1
        · exact hcLR_bounds.2.2.1 j hj1 h1
        · exact hcLR_bounds.2.2.2 j (by omega) hj2
  have hD := hP_to_D hrmq_P.1 hrmq_P.2.1 hrmq_P
  exact ⟨hD, rangeMinIdx_eq_of_isRMQIndex hlr hD⟩

/-- Complete **Gabow–Bentley–Tarjan '84 + Bender–Farach-Colton '00** `<O(n), O(1)>` arbitrary-array
RMQ pipeline: stack-build the canonical Cartesian tree `T` in `O(n)` work, run `(2n - 1)` Euler-tour
`±1`-RMQ via `bfcQuery`, and recover the exact leftmost RMQ index of `A[i..j]`. -/
theorem bfc_cartesian_rmq_lca_correct (A : Nat → Nat) {n : Nat} (hn : 0 < n)
    (i j : Nat) (hij : i ≤ j) (hj : j < n) :
    let ct := buildCartesianStack A n
    let T := ct.toTree
    let E := depthTour 0 T
    let D := eulerDepthArray T
    let fu := (tour T).idxOf i
    let fv := (tour T).idxOf j
    let a := min fu fv
    let b := max fu fv
    E.length + 1 = 2 * n ∧
    a ≤ b ∧ b < E.length ∧
    let idx := bfcQuery D E.length a b
    idx < E.length ∧
    E[idx]?.map Prod.fst = some (rangeMinIdx A i j) ∧
    IsRMQIndex A i j (rangeMinIdx A i j) := by
  intro ct T E D fu fv a b
  have hrmq_T := rmq_eq_cartesianTree_lca A hn
  have hvt : Valid T := hrmq_T.1
  have hTsz : size T = n := hrmq_T.2.1
  have hct_ne : ct ≠ .leaf := fun h => by
    have hspec := buildCartesianStack_spec A n
    dsimp only [ct] at h
    rw [h] at hspec
    have hlen := congrArg List.length hspec.1
    simp [CTree.inorder] at hlen
    omega
  have hi_v : i ∈ vertices T := by
    rw [CTree.toTree_vertices_of_ne_leaf hct_ne, CTree.mem_preorder_iff_mem_inorder,
      (buildCartesianStack_spec A n).1, List.mem_range]
    omega
  have hj_v : j ∈ vertices T := by
    rw [CTree.toTree_vertices_of_ne_leaf hct_ne, CTree.mem_preorder_iff_mem_inorder,
      (buildCartesianStack_spec A n).1, List.mem_range]
    omega
  have he := euler_tour_plus_minus_one_reduction T hvt i j hi_v hj_v
  have hlen : E.length + 1 = 2 * n := by simpa [hTsz] using he.1
  have hpm : IsPlusMinusOne D E.length := he.2.1
  have hab : a ≤ b := he.2.2.1
  have hb_lt : b < E.length := he.2.2.2.1
  have hlca_e := he.2.2.2.2
  have hbfc := bfcQuery_rmq_correct hpm hab hb_lt
  set idx := bfcQuery D E.length a b
  have hidx_lt : idx < E.length := lt_of_le_of_lt hbfc.1.2.1 hb_lt
  have hidx_eq : idx = rangeMinIdx D a b := hbfc.2
  have hcart := hrmq_T.2.2 i j hij hj
  have h_lca_eq :
      (E[rangeMinIdx D a b]'(lt_of_le_of_lt (rangeMinIdx_spec D hab).2.1 hb_lt)).1 =
      rangeMinIdx A i j :=
    lca_unique hlca_e hcart.1
  refine ⟨hlen, hab, hb_lt, hidx_lt, ?_, rangeMinIdx_spec A hij⟩
  have hget : E[idx]? = some (E[idx]'hidx_lt) := List.getElem?_eq_getElem hidx_lt
  rw [hget, Option.map_some]
  congr 1
  simp only [hidx_eq]
  exact h_lca_eq

/-- Number of off-diagonal Four-Russians table entries for block size `b`:
`2 ^ (b - 1) * (b * (b - 1) / 2)` (`2 ^ (b - 1)` normalized `±1` patterns × `(b choose 2)` pairs). -/
def fourRussiansEntries (b : Nat) : Nat :=
  2 ^ (b - 1) * (b * (b - 1) / 2)

/-- Macro Sparse Table word count for length `N` and `Bender–Farach-Colton '00` block size
`b = bfcBlockSize N`. -/
def bfcMacroTableWords (N : Nat) : Nat :=
  let b := bfcBlockSize N
  let m := (N + b - 1) / b
  m * (Nat.log2 m + 1)

private theorem b_mul_sub_le_two_pow_succ (b : Nat) :
    b * (b - 1) ≤ 2 ^ (b + 1) := by
  induction b with
  | zero => decide
  | succ k ih =>
      rcases lt_or_ge k 3 with hk | hk
      · rcases k with _ | _ | _ | _ <;> first | decide | omega
      · have hk_sub : k * (k - 1) = k * k - k := by
          cases k with
          | zero => omega
          | succ m =>
              have hmul_m : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
              simp only [Nat.add_sub_cancel]; omega
        have hsq : 3 * k ≤ k * k := by nlinarith
        have hk_sum : (k + 1) * k = k * k + k := by ring
        have hpos : (k + 1) * k ≤ 2 * (k * (k - 1)) := by
          rw [hk_sub, hk_sum]; omega
        calc (k + 1) * ((k + 1) - 1) = (k + 1) * k := by simp
          _ ≤ 2 * (k * (k - 1)) := hpos
          _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ ((k + 1) + 1) := (@Nat.pow_succ' 2 (k + 1)).symm

/-- **Linear `O(N)` Total Space/Preprocessing Bound & `o(N)` Micro-Table Bound (`bfc_linear_preprocessing_bound`):**
For every `N ≥ 1`, `fourRussiansEntries (bfcBlockSize N) ≤ N`, `bfcMacroTableWords N ≤ 4 * N`,
their sum is `≤ 5 * N`, and for `N ≥ 4` the Four-Russians table satisfies
`(fourRussiansEntries (bfcBlockSize N) : ℝ) ≤ Real.sqrt N * ((Real.logb 2 N) ^ 2 / 8)`. -/
theorem bfc_linear_preprocessing_bound {N : Nat} (hN : 1 ≤ N) :
    fourRussiansEntries (bfcBlockSize N) ≤ N ∧
    bfcMacroTableWords N ≤ 4 * N ∧
    bfcMacroTableWords N + fourRussiansEntries (bfcBlockSize N) ≤ 5 * N ∧
    (4 ≤ N →
      (fourRussiansEntries (bfcBlockSize N) : ℝ) ≤
        Real.sqrt N * ((Real.logb 2 N) ^ 2 / 8)) := by
  set b := bfcBlockSize N
  have hb : 1 ≤ b := Nat.le_max_left 1 _
  have hN_ne : N ≠ 0 := by omega
  have hlog_low : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le hN_ne
  have hlog_hi : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hmicro : fourRussiansEntries b ≤ N := by
    unfold fourRussiansEntries
    by_cases h16 : N < 16
    · have hk3 : Nat.log2 N ≤ 3 := by
        by_contra hgt
        have hpow : 2 ^ 4 ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hb1 : b = 1 := by
        simp only [b, bfcBlockSize, Nat.max_def]; split <;> omega
      rw [hb1]; simp
    · have hk4 : 4 ≤ Nat.log2 N := by
        by_contra hlt
        have hpow : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hbe : b = Nat.log2 N / 2 := by
        simp only [b, bfcBlockSize, Nat.max_def]; split <;> omega
      have h2b : 2 * b ≤ Nat.log2 N := by rw [hbe]; omega
      have hdiv2 : b * (b - 1) / 2 ≤ 2 ^ b := by
        have hle := b_mul_sub_le_two_pow_succ b
        have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ']
        omega
      calc 2 ^ (b - 1) * (b * (b - 1) / 2)
          ≤ 2 ^ (b - 1) * 2 ^ b := Nat.mul_le_mul_left _ hdiv2
        _ = 2 ^ (2 * b - 1) := by
            rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ N := hlog_low
  have hmacro : bfcMacroTableWords N ≤ 4 * N := by
    unfold bfcMacroTableWords
    change ((N + b - 1) / b) * (Nat.log2 ((N + b - 1) / b) + 1) ≤ 4 * N
    set m := (N + b - 1) / b
    have hbm_le : b * m ≤ N + b - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (N + b - 1) b
    have hm_le_N : m ≤ N := by
      have : m ≤ N + b - 1 := Nat.div_le_self _ _
      by_cases hb1 : b = 1
      · dsimp only [m]; rw [hb1]; simp
      · have hbm2 : 2 * m ≤ b * m := Nat.mul_le_mul_right m (by omega)
        have h16 : 16 ≤ N := by
          by_contra hlt
          have hk3 : Nat.log2 N ≤ 3 := by
            by_contra hgt
            have : 2 ^ 4 ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          simp only [b, bfcBlockSize, Nat.max_def] at hb1; split at hb1 <;> omega
        have hk4' : 4 ≤ Nat.log2 N := by
          by_contra hlt
          have : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        have hk2 : b ≤ Nat.log2 N := by
          simp only [b, bfcBlockSize, Nat.max_def]; split <;> omega
        have hk_le_N : Nat.log2 N ≤ N := by
          have hlin : ∀ t : Nat, t ≤ 2 ^ t := fun t => by
            induction t with
            | zero => decide
            | succ t' ih =>
                have h2p : 2 ^ (t' + 1) = 2 * 2 ^ t' := by rw [Nat.pow_succ']
                have hp1 : 1 ≤ 2 ^ t' := Nat.pow_pos (by decide)
                omega
          exact le_trans (hlin _) hlog_low
        have hb_le_N' : b ≤ N := le_trans hk2 hk_le_N
        omega
    have hlogm_le : Nat.log2 m ≤ Nat.log2 N := by
      have hm_ne : m ≠ 0 := by
        dsimp only [m]; exact Nat.ne_of_gt (Nat.div_pos (by omega) (by omega))
      by_contra hgt
      have h1 := Nat.log2_self_le hm_ne
      have h2 : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    by_cases h16 : N < 16
    · have hk3 : Nat.log2 N ≤ 3 := by
        by_contra hgt
        have : 2 ^ 4 ≤ 2 ^ Nat.log2 N := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have : m * (Nat.log2 m + 1) ≤ N * 4 := Nat.mul_le_mul hm_le_N (by omega)
      omega
    · have hk4 : 4 ≤ Nat.log2 N := by
        by_contra hlt
        have : 2 ^ (Nat.log2 N + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hbe : b = Nat.log2 N / 2 := by
        simp only [b, bfcBlockSize, Nat.max_def]; split <;> omega
      have hlog_3b : Nat.log2 N + 1 ≤ 3 * b := by rw [hbe]; omega
      have hb_le_N : 3 * b ≤ N := by
        have hlin2 : ∀ t : Nat, 4 ≤ t → 3 * (t / 2) ≤ 2 ^ t := fun t ht => by
          induction t with
          | zero => omega
          | succ t' ih =>
              rcases lt_or_ge t' 4 with hlt | hge
              · have ht3 : t' = 3 := by omega
                subst ht3; decide
              · have : 2 ^ (t' + 1) = 2 * 2 ^ t' := by rw [Nat.pow_succ']
                have ih' := ih hge; omega
        exact le_trans (by rw [hbe]; exact hlin2 _ hk4) hlog_low
      have hbm3 : 3 * (b * m) ≤ 3 * (N + b - 1) := Nat.mul_le_mul_left 3 hbm_le
      calc m * (Nat.log2 m + 1) ≤ m * (Nat.log2 N + 1) := Nat.mul_le_mul_left m (by omega)
        _ ≤ m * (3 * b) := Nat.mul_le_mul_left m hlog_3b
        _ = 3 * (b * m) := by ring
        _ ≤ 4 * N := by omega
  refine ⟨hmicro, hmacro, by omega, fun h4 => ?_⟩
  have hsqrt := (two_pow_bfcBlockSize_le_sqrt hN).2 h4
  have hb_real : (b : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 N := by
    have heq := (bfcBlockSize_eq_floor_half_log2 hN).2 h4
    have : ((b : ℕ) : ℝ) = ((Nat.floor ((1 / 2 : ℝ) * Real.logb 2 N) : ℕ) : ℝ) := by exact_mod_cast heq
    rw [this]
    have hlog_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 N := by
      have : (0 : ℝ) ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    exact Nat.floor_le hlog_nonneg
  have h2div : ((b * (b - 1) / 2 : ℕ) : ℝ) ≤ (b : ℝ) * (b : ℝ) / 2 := by
    have hle1 : 2 * (b * (b - 1) / 2) ≤ b * (b - 1) := Nat.mul_div_le _ 2
    have hle2 : b * (b - 1) ≤ b * b := Nat.mul_le_mul_left b (Nat.sub_le b 1)
    have hle3 : ((2 * (b * (b - 1) / 2) : ℕ) : ℝ) ≤ ((b * b : ℕ) : ℝ) := by exact_mod_cast le_trans hle1 hle2
    push_cast at hle3
    linarith
  have hmul : (fourRussiansEntries b : ℝ) = ((2 ^ (b - 1) : ℕ) : ℝ) * ((b * (b - 1) / 2 : ℕ) : ℝ) := by
    unfold fourRussiansEntries; push_cast; rfl
  rw [hmul]
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hsq_le : (b : ℝ) * (b : ℝ) ≤ ((1 / 2 : ℝ) * Real.logb 2 N) ^ 2 := by
    have h1 : (b : ℝ) * (b : ℝ) = (b : ℝ) ^ 2 := by ring
    rw [h1]
    exact sq_le_sq' (by linarith) hb_real
  have hdiv_sq : (b : ℝ) * (b : ℝ) / 2 ≤ ((1 / 2 : ℝ) * Real.logb 2 N) ^ 2 / 2 :=
    div_le_div_of_nonneg_right hsq_le (by norm_num)
  have hpow_sqrt : ((2 ^ (b - 1) : ℕ) : ℝ) ≤ Real.sqrt N := (two_pow_bfcBlockSize_le_sqrt hN).1
  have hpow_nonneg : (0 : ℝ) ≤ ((2 ^ (b - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((2 ^ (b - 1) : ℕ) : ℝ) * ((b * (b - 1) / 2 : ℕ) : ℝ)
      ≤ ((2 ^ (b - 1) : ℕ) : ℝ) * ((b : ℝ) * (b : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h2div hpow_nonneg
    _ ≤ Real.sqrt N * (((1 / 2 : ℝ) * Real.logb 2 N) ^ 2 / 2) :=
        mul_le_mul hpow_sqrt hdiv_sq (div_nonneg (mul_nonneg hb_nonneg hb_nonneg) (by norm_num))
          (Real.sqrt_nonneg N)
    _ = Real.sqrt N * ((Real.logb 2 N) ^ 2 / 8) := by ring

/-- **Block-Size Contrast & Superlinear Blowup Witness (`bfc_half_log_vs_full_log_blowup_witness`):**
Proves BOTH the general `Θ(N log² N)` blowup `4 * fourRussiansEntries k = 2 ^ k * k * (k - 1)` for
`b' = log₂ N = k` and the exact `N = 2 ^ 17 = 131072` witness: valid `b = 8` uses `3584`
table entries (`7 / 256 ≈ 0.0273 N`, strictly `< 274 / 10000 · N`), whereas invalid
`b' = ⌈log₂ N⌉ = 17` blows up to `8912896 = 68.0 N` entries (`> 2480×` larger). -/
theorem bfc_half_log_vs_full_log_blowup_witness :
    -- (1) General `b' = k = log₂ N` (`k ≥ 2`) `Θ(N log² N)` blowup formula:
    (∀ k : Nat, 2 ≤ k →
      4 * fourRussiansEntries k = (2 ^ k) * (k * (k - 1))) ∧
    -- (2) Concrete `N = 2 ^ 17 = 131072` optimal `b = 8` (`≈ 0.0273 N`) vs invalid `b' = 17` (`68.0 N`):
    (let N := 2 ^ 17
     N = 131072 ∧
     bfcBlockSize N = 8 ∧
     fourRussiansEntries (bfcBlockSize N) = 3584 ∧
     ((fourRussiansEntries (bfcBlockSize N) : ℝ) / (N : ℝ) = 7 / 256) ∧
     (273 / 10000 : ℝ) < (fourRussiansEntries (bfcBlockSize N) : ℝ) / (N : ℝ) ∧
     (fourRussiansEntries (bfcBlockSize N) : ℝ) / (N : ℝ) < (274 / 10000 : ℝ) ∧
     fourRussiansEntries (Nat.log2 N) = 8912896 ∧
     fourRussiansEntries (Nat.log2 N) = 68 * N ∧
     (fourRussiansEntries (Nat.log2 N) : ℝ) / (N : ℝ) = 68) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · unfold fourRussiansEntries
    have hk_even : 2 ∣ k * (k - 1) := by
      cases Nat.mod_two_eq_zero_or_one k with
      | inl h => exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) (k - 1)
      | inr h => exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) k
    obtain ⟨m, hm⟩ := hk_even
    rw [hm, Nat.mul_div_cancel_left _ (by decide)]
    have hp : 2 ^ k = 4 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k = k - 2 + 2 from by omega, Nat.pow_add]
      norm_num [Nat.mul_comm]
    have hp1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = k - 2 + 1 from by omega, Nat.pow_succ']
    calc 4 * (2 ^ (k - 1) * m) = 4 * ((2 * 2 ^ (k - 2)) * m) := by rw [hp1]
      _ = (4 * 2 ^ (k - 2)) * (2 * m) := by ring
      _ = 2 ^ k * (2 * m) := by rw [← hp]
  · intro N
    have hN : N = 131072 := by norm_num
    have hlog : Nat.log2 N = 17 := by rw [hN]; decide
    have hb : bfcBlockSize N = 8 := by unfold bfcBlockSize; rw [hlog]; decide
    have hvalid : fourRussiansEntries 8 = 3584 := by norm_num [fourRussiansEntries]
    have hbad : fourRussiansEntries 17 = 8912896 := by norm_num [fourRussiansEntries]
    refine ⟨hN, hb, by rw [hb]; exact hvalid, ?_, ?_, ?_, by rw [hlog]; exact hbad,
      by rw [hlog, hN, hbad], ?_⟩
    · rw [hb, hvalid, hN]; norm_num
    · rw [hb, hvalid, hN]; norm_num
    · rw [hb, hvalid, hN]; norm_num
    · rw [hlog, hbad, hN]; norm_num

end PNP.BenderFarachColton00PlusMinusRMQCore
