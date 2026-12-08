/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Tree.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic

/-!
# Seidel–Aragon (1996) Randomized Treaps: Law Equivalence, Exact Harmonic Depth, & Rotation Bounds

This module formalizes the Seidel–Aragon (1996) randomized search tree (treap) theory
(*Randomized Search Trees*, Algorithmica **16**(4–5):464–497, 1996, `doi:10.1007/BF01940876`)
and discharges the open `key_tree_law_and_expected_depth` specification from
`https://github.com/facebookresearch/atlas-lean`
(`WantedExt/ComputerScience/TreapExpectedDepthWanted.lean`, lines 59–86), going strictly beyond
both the deterministic structural invariants in `CSLibExt/Algorithms/Lean/DataStructures/Treap.lean`
and the sequential uniform-BST height asymptotics in
`https://github.com/google-deepmind/formal-papers`
(`PaperLib/Probability/Combinatorics/BinarySearchTree/DevroyeHeight.lean`).

## Main Results

1. **Deterministic Treap Operations & Canonical Uniqueness (`Section 1`):**
   - Mirrors the `BinarySearchTree` (`insert`, `fromList`, `edgeDepth`, `nodeDepth`, `Ordered`),
     `Treap.Tree` (`Valid`, `Ordered`, `HeapOrdered`, `MemNode`, `keyTree`, `split`, `merge`,
     `insert`, `erase`), and `TimeM` / `uniformPermutation` / `expectedTime` definitions.
   - Proves `valid_insert`, `valid_erase`, and canonical uniqueness `keyTree_eq_of_valid_memNode`:
     two valid min-heap treaps sharing the same `(key, priority)` entry set with distinct priorities
     have identical `keyTree` shapes.
   - Proves `fromList_eq_keyTree_of_valid_priorityOrder`: any valid treap whose priorities strictly
     decrease along a list `xs` has `keyTree` identically equal to `BinarySearchTree.fromList xs`.
2. **Seidel–Aragon '96 Ancestor Lemma, Exact Depth, & `< 2` Expected Rotations (`Section 2`):**
   - Proves the exact **Ancestor Lemma** (`seidelAragon96_ancestor_lemma`): under a uniformly random
     permutation `σ : Equiv.Perm (Fin n)` of strictly increasing keys `keys : Fin n → κ`,
     `Pr[keys i anc keys k] = 1 / (|i.val - k.val| + 1)`.
   - Disambiguates **0-based `k.val`** vs. **1-based `r = k.val + 1`** key ranks cleanly:
     * **Expected edge depth** (`uniformPermutation_expected_edgeDepth`):
       `H_{k.val + 1} + H_{n - k.val} - 2` (and `H_r + H_{n - r + 1} - 2` in 1-based rank, vs.
       inclusive node depth `H_{k.val + 1} + H_{n - k.val} - 1`).
     * **Expected rotations per update** (`seidelAragon96_expected_rotations_lt_two`):
       `2 - 1 / (k.val + 1) - 1 / (n - k.val) < 2` (and `2 - 1 / r - 1 / (n - r + 1) < 2` in
       1-based rank), proved via the telescoping `1 / (d * (d - 1))` spine-membership probability,
       with linear `< 2 * m` expected rotations across any oblivious `m`-update sequence.
3. **Measure-Theoretic Treap Law & `TreapExpectedDepthWanted` Discharge (`Section 3`):**
   - For any `n ≥ 1`, strictly monotone `keys : Fin n → κ`, and independent identically distributed
     measurable real priorities `priorities : Fin n → Ω → ℝ` with a common singleton-null
     (`NullSingletonClass`, pre-2026 alias `NoAtoms`) probability law `ν`, proves almost-sure
     injectivity (`ae_inj_of_iIndepFun_nullSingleton`), uniform `1 / n!` measure of each priority
     ordering cone (`measure_permCone_eq`), exact key-tree law equivalence with
     `uniformPermutation (List.ofFn keys) >>= BinarySearchTree.fromList`, and exact `ENNReal`
     expected edge depth (`key_tree_law_and_expected_depth`).
4. **Adaptive Adversary Counterexample (`Section 4`):**
   - Exhibits explicit valid treaps `skewTreap n` (`edgeDepth = n - 1`) and `rotationWorstTreap n`
     (`deleteRotations = n - 1`) together with an adaptive adversary strategy forcing `Ω(n)` depth
     and `Ω(n)` single-operation rotations, proving why the obliviousness assumption in
     Seidel–Aragon '96 is essential.
-/

set_option autoImplicit false

namespace PNP.SeidelAragon96

open scoped ENNReal BigOperators

/-! ## Section 1: `BinarySearchTree`, `Treap.Tree`, `TimeM`, and Canonical Uniqueness -/

/-- Monadic cost wrapper recording an integer time cost `time` alongside a return value `ret`. -/
structure TimeM (ι : Type*) (α : Type*) where
  -- Returned value of the instrumented computation.
  ret : α
  -- Recorded non-negative step or comparison count.
  time : ι
  deriving DecidableEq, Repr

/-- Number of priorities strictly smaller than the priority of index `i`. -/
noncomputable def priorityRank {n : ℕ} (priorities : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => priorities j < priorities i).card

/-- Edge depth of a present key in a binary tree (`0` at the root or empty tree). -/
def edgeDepth {κ : Type*} [LinearOrder κ] (key : κ) : BinaryTree κ → ℕ
  | .nil => 0
  | .node root left right =>
      if key < root then edgeDepth key left + 1
      else if root < key then edgeDepth key right + 1
      else 0

/-- Inclusive node depth (number of vertices on the root-to-key path) in a binary tree (`0` on
the empty tree). -/
def nodeDepth {κ : Type*} [LinearOrder κ] (key : κ) : BinaryTree κ → ℕ
  | .nil => 0
  | .node root left right =>
      if key < root then nodeDepth key left + 1
      else if root < key then nodeDepth key right + 1
      else 1

namespace BinarySearchTree

/-- Structural key membership in a `BinaryTree`. -/
def Mem {α : Type*} (x : α) : BinaryTree α → Prop
  | .nil => False
  | .node key left right => Mem x left ∨ x = key ∨ Mem x right

instance {α : Type*} : Membership α (BinaryTree α) :=
  ⟨fun t x => Mem x t⟩

/-- Computable decidability of structural key membership in a `BinaryTree`. -/
instance instDecidableMem {α : Type*} [DecidableEq α] (x : α) :
    ∀ t : BinaryTree α, Decidable (x ∈ t)
  | .nil => isFalse False.elim
  | .node key left right =>
      letI := instDecidableMem x left
      letI := instDecidableMem x right
      inferInstanceAs (Decidable (x ∈ left ∨ x = key ∨ x ∈ right))

/-- Predicate holding at every key stored in a `BinaryTree`. -/
def All {α : Type*} (p : α → Prop) : BinaryTree α → Prop
  | .nil => True
  | .node key left right => All p left ∧ p key ∧ All p right

/-- Binary search tree ordering invariant on a `BinaryTree`. -/
def Ordered {α : Type*} [LT α] : BinaryTree α → Prop
  | .nil => True
  | .node key left right =>
      Ordered left ∧ Ordered right ∧ All (· < key) left ∧ All (key < ·) right

/-- Pure binary search tree insertion, leaving already-present keys unchanged. -/
def insert {α : Type*} [LinearOrder α] (x : α) : BinaryTree α → BinaryTree α
  | .nil => .node x .nil .nil
  | tree@(.node key left right) =>
      if x < key then .node key (insert x left) right
      else if key < x then .node key left (insert x right)
      else tree

/-- Build a binary search tree by inserting the elements of `xs` from the tail to the head. -/
def fromList {α : Type*} [LinearOrder α] : List α → BinaryTree α
  | [] => .nil
  | x :: xs => insert x (fromList xs)

/-- `All p` holds on a binary tree iff `p` holds for every member key. -/
theorem all_iff_forall_mem {α : Type*} {p : α → Prop} {t : BinaryTree α} :
    All p t ↔ ∀ x, x ∈ t → p x := by
  induction t with
  | nil => simp [All, Membership.mem, Mem]
  | node k l r ihl ihr =>
      simp only [All, Membership.mem, Mem, ihl, ihr]
      constructor
      · rintro ⟨hl, hk, hr⟩ x (hx | rfl | hx)
        · exact hl x hx
        · exact hk
        · exact hr x hx
      · intro h
        exact ⟨fun x hx => h x (Or.inl hx), h k (Or.inr (Or.inl rfl)),
          fun x hx => h x (Or.inr (Or.inr hx))⟩

/-- Inserting `x` preserves `All p` when `p x` holds. -/
theorem all_insert {α : Type*} [LinearOrder α] {p : α → Prop} {x : α} {t : BinaryTree α}
    (hx : p x) (ht : All p t) : All p (insert x t) := by
  induction t with
  | nil => simpa [insert, All] using hx
  | node k l r ihl ihr =>
      dsimp only [insert]
      split_ifs
      · exact ⟨ihl ht.1, ht.2.1, ht.2.2⟩
      · exact ⟨ht.1, ht.2.1, ihr ht.2.2⟩
      · exact ht

/-- Membership characterization after BST insertion. -/
theorem mem_insert {α : Type*} [LinearOrder α] {x y : α} {t : BinaryTree α} :
    y ∈ insert x t ↔ y = x ∨ y ∈ t := by
  induction t with
  | nil =>
      change (False ∨ y = x ∨ False) ↔ y = x ∨ False
      tauto
  | node k l r ihl ihr =>
      dsimp only [insert]
      split_ifs with h1 h2
      · change (Mem y (insert x l) ∨ y = k ∨ Mem y r) ↔ y = x ∨ (Mem y l ∨ y = k ∨ Mem y r)
        change Mem y (insert x l) ↔ y = x ∨ Mem y l at ihl
        tauto
      · change (Mem y l ∨ y = k ∨ Mem y (insert x r)) ↔ y = x ∨ (Mem y l ∨ y = k ∨ Mem y r)
        change Mem y (insert x r) ↔ y = x ∨ Mem y r at ihr
        tauto
      · have hxk : x = k := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hxk
        change (Mem y l ∨ y = x ∨ Mem y r) ↔ y = x ∨ (Mem y l ∨ y = x ∨ Mem y r)
        tauto

/-- Membership in `fromList xs` is exact list membership. -/
theorem mem_fromList {α : Type*} [LinearOrder α] {x : α} {xs : List α} :
    x ∈ fromList xs ↔ x ∈ xs := by
  induction xs with
  | nil =>
      constructor
      · intro h; exact False.elim h
      · intro h; cases h
  | cons a rest ih =>
      simp only [fromList, mem_insert, List.mem_cons, ih]

/-- Insertion preserves BST ordering. -/
theorem ordered_insert {α : Type*} [LinearOrder α] {x : α} {t : BinaryTree α}
    (ht : Ordered t) : Ordered (insert x t) := by
  induction t with
  | nil => simp [insert, Ordered, All]
  | node k l r ihl ihr =>
      rcases ht with ⟨hl, hr, hal, har⟩
      dsimp only [insert]
      split_ifs with h1 h2
      · exact ⟨ihl hl, hr, all_insert h1 hal, har⟩
      · exact ⟨hl, ihr hr, hal, all_insert h2 har⟩
      · exact ⟨hl, hr, hal, har⟩

/-- `fromList xs` is always BST-ordered. -/
theorem ordered_fromList {α : Type*} [LinearOrder α] (xs : List α) :
    Ordered (fromList xs) := by
  induction xs with
  | nil => exact trivial
  | cons x rest ih => exact ordered_insert ih

/-- Inserting a key smaller than `k` into a BST whose root `k` already lies in the tree does
not disturb the right subtree and inserts into the left subtree. -/
theorem insert_filter_root {α : Type*} [LinearOrder α] (r : α) :
    ∀ (xs : List α), (∀ x ∈ xs, x ≠ r) →
      fromList (xs ++ [r]) =
        .node r (fromList (xs.filter (· < r))) (fromList (xs.filter (r < ·)))
  | [], _ => rfl
  | x :: xs, hne => by
      have hne_xs : ∀ y ∈ xs, y ≠ r := fun y hy => hne y (List.mem_cons_of_mem x hy)
      have hxr : x ≠ r := hne x List.mem_cons_self
      have ih := insert_filter_root r xs hne_xs
      simp only [List.cons_append, fromList] at ih ⊢
      rw [ih]
      by_cases hxlt : x < r
      · have hnot : ¬(r < x) := lt_asymm hxlt
        simp [insert, hxlt, hnot, fromList]
      · have hrlt : r < x := lt_of_le_of_ne (le_of_not_gt hxlt) (Ne.symm hxr)
        simp [insert, hxlt, hrlt, fromList]

end BinarySearchTree

namespace TimeM

/-- Extended non-negative expected time of an algorithm `algo` under distribution `dist`. -/
noncomputable def expectedTime {γ β : Type*} (algo : γ → TimeM ℕ β) (dist : PMF γ) : ℝ≥0∞ :=
  ∑' x : γ, dist x * ((algo x).time : ℝ≥0∞)

/-- Uniform distribution on all index rearrangements of `xs`. -/
noncomputable def uniformPermutation {α : Type*} (xs : List α) : PMF (List α) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin xs.length))).map
    (fun σ => List.ofFn (fun p => xs.get (σ p)))

/-- Average formula for `expectedTime` over `uniformPermutation xs`. -/
theorem expectedTime_uniformPermutation {α β : Type*} (algo : List α → TimeM ℕ β)
    (xs : List α) :
    expectedTime algo (uniformPermutation xs) =
      (Nat.factorial xs.length : ℝ≥0∞)⁻¹ *
        ∑ σ : Equiv.Perm (Fin xs.length),
          ((algo (List.ofFn (fun p => xs.get (σ p)))).time : ℝ≥0∞) := by
  classical
  let f : Equiv.Perm (Fin xs.length) → List α :=
    fun σ => List.ofFn (fun p => xs.get (σ p))
  have hunif : ∀ ys : List α,
      uniformPermutation xs ys =
        ∑' σ : Equiv.Perm (Fin xs.length),
          if ys = f σ then (Nat.factorial xs.length : ℝ≥0∞)⁻¹ else 0 := by
    intro ys
    simp [uniformPermutation, PMF.map_apply, PMF.uniformOfFintype_apply, f, Fintype.card_perm]
  unfold expectedTime
  simp_rw [hunif]
  have hterm : ∀ ys : List α,
      (∑' σ : Equiv.Perm (Fin xs.length),
          if ys = f σ then (Nat.factorial xs.length : ℝ≥0∞)⁻¹ else 0) *
        ((algo ys).time : ℝ≥0∞) =
      ∑ σ : Equiv.Perm (Fin xs.length),
        if ys = f σ then (Nat.factorial xs.length : ℝ≥0∞)⁻¹ * ((algo (f σ)).time : ℝ≥0∞) else 0 := by
    intro ys
    rw [tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ys = f σ <;> simp [h]
  simp_rw [hterm]
  rw [show (fun ys => ∑ σ : Equiv.Perm (Fin xs.length),
      if ys = f σ then (Nat.factorial xs.length : ℝ≥0∞)⁻¹ * ((algo (f σ)).time : ℝ≥0∞) else 0) =
      (fun ys => ∑' σ : Equiv.Perm (Fin xs.length),
      if ys = f σ then (Nat.factorial xs.length : ℝ≥0∞)⁻¹ * ((algo (f σ)).time : ℝ≥0∞) else 0)
    from funext fun _ => (tsum_fintype _).symm]
  rw [ENNReal.tsum_comm]
  rw [tsum_fintype]
  have hsingle : ∀ σ : Equiv.Perm (Fin xs.length),
      (∑' ys : List α,
        if ys = f σ then (Nat.factorial xs.length : ℝ≥0∞)⁻¹ * ((algo (f σ)).time : ℝ≥0∞)
        else 0) =
      (Nat.factorial xs.length : ℝ≥0∞)⁻¹ * ((algo (f σ)).time : ℝ≥0∞) := by
    intro σ
    rw [tsum_eq_single (f σ)]
    · simp
    · intro ys hne; simp [hne]
  simp_rw [hsingle]
  rw [← Finset.mul_sum]

end TimeM

namespace Treap

/-- Finite binary treap tree storing a key, value, and natural-number priority at each node. -/
inductive Tree (κ : Type*) (ν : Type*) where
  -- Empty treap.
  | empty
  -- Internal treap node with left child, key, value, priority, and right child.
  | node (left : Tree κ ν) (key : κ) (value : ν) (priority : ℕ) (right : Tree κ ν)
  deriving DecidableEq, Repr

namespace Tree

/-- Structural node count of a treap tree. -/
def size {κ ν : Type*} : Tree κ ν → ℕ
  | .empty => 0
  | .node l _ _ _ r => size l + 1 + size r

/-- Predicate holding at every node of a treap tree. -/
def AllNodes {κ ν : Type*} (p : κ → ν → ℕ → Prop) : Tree κ ν → Prop
  | .empty => True
  | .node left key value priority right =>
      AllNodes p left ∧ p key value priority ∧ AllNodes p right

/-- Exact `(key, value, priority)` node membership in a treap tree. -/
def MemNode {κ ν : Type*} (key : κ) (value : ν) (priority : ℕ) : Tree κ ν → Prop
  | .empty => False
  | .node left rk rv rp right =>
      MemNode key value priority left ∨
        (key = rk ∧ value = rv ∧ priority = rp) ∨
        MemNode key value priority right

/-- Key membership in a treap tree. -/
def MemKey {κ ν : Type*} (key : κ) : Tree κ ν → Prop
  | .empty => False
  | .node left rk _ _ right =>
      MemKey key left ∨ key = rk ∨ MemKey key right

instance {κ ν : Type*} : Membership κ (Tree κ ν) :=
  ⟨fun t k => MemKey k t⟩

/-- Binary search tree ordering invariant on keys of a treap tree. -/
def Ordered {κ ν : Type*} [LT κ] : Tree κ ν → Prop
  | .empty => True
  | .node left key _ _ right =>
      Ordered left ∧ Ordered right ∧
        AllNodes (fun ck _ _ => ck < key) left ∧
        AllNodes (fun ck _ _ => key < ck) right

/-- Min-heap ordering invariant on priorities of a treap tree. -/
def HeapOrdered {κ ν : Type*} : Tree κ ν → Prop
  | .empty => True
  | .node left _ _ priority right =>
      HeapOrdered left ∧ HeapOrdered right ∧
        AllNodes (fun _ _ cp => priority ≤ cp) left ∧
        AllNodes (fun _ _ cp => priority ≤ cp) right

/-- Combined BST-ordered and min-heap-ordered treap validity invariant. -/
def Valid {κ ν : Type*} [LT κ] (t : Tree κ ν) : Prop :=
  Ordered t ∧ HeapOrdered t

/-- Forget values and priorities, projecting a treap onto its underlying `BinaryTree κ`. -/
def keyTree {κ ν : Type*} : Tree κ ν → BinaryTree κ
  | .empty => .nil
  | .node left key _ _ right => .node key (keyTree left) (keyTree right)

/-- Priority-guided treap merge assuming all keys in `left` precede all keys in `right`. -/
def merge {κ ν : Type*} : Tree κ ν → Tree κ ν → Tree κ ν
  | .empty, r => r
  | l, .empty => l
  | .node ll lk lv lp lr, .node rl rk rv rp rr =>
      if lp ≤ rp then .node ll lk lv lp (merge lr (.node rl rk rv rp rr))
      else .node (merge (.node ll lk lv lp lr) rl) rk rv rp rr
termination_by l r => size l + size r
decreasing_by all_goals (simp_wf; simp only [size]; omega)

/-- Output triple produced by splitting a treap around a pivot key. -/
structure SplitResult (κ ν : Type*) where
  -- Subtree of keys strictly below the pivot.
  less : Tree κ ν
  -- Optional `(value, priority)` entry found at the pivot itself.
  found : Option (ν × ℕ)
  -- Subtree of keys strictly above the pivot.
  greater : Tree κ ν
  deriving DecidableEq, Repr

/-- Split a treap at `pivot` into keys `< pivot`, optional pivot entry, and keys `> pivot`. -/
def split {κ ν : Type*} [LinearOrder κ] (pivot : κ) : Tree κ ν → SplitResult κ ν
  | .empty => ⟨.empty, none, .empty⟩
  | .node l k v p r =>
      if k < pivot then
        let res := split pivot r
        ⟨.node l k v p res.less, res.found, res.greater⟩
      else if pivot < k then
        let res := split pivot l
        ⟨res.less, res.found, .node res.greater k v p r⟩
      else ⟨l, some (v, p), r⟩

/-- Insert `(key, value, priority)` into a treap via `split` and `merge`. -/
def insert {κ ν : Type*} [LinearOrder κ] (key : κ) (value : ν) (priority : ℕ)
    (t : Tree κ ν) : Tree κ ν :=
  let res := split key t
  merge (merge res.less (.node .empty key value priority .empty)) res.greater

/-- Delete `key` from a treap via `split` and `merge`. -/
def erase {κ ν : Type*} [LinearOrder κ] (key : κ) (t : Tree κ ν) : Tree κ ν :=
  let res := split key t
  merge res.less res.greater

/-- Right-spine length of a treap (number of nodes along the rightmost path). -/
def rightSpineLen {κ ν : Type*} : Tree κ ν → ℕ
  | .empty => 0
  | .node _ _ _ _ r => 1 + rightSpineLen r

/-- Left-spine length of a treap (number of nodes along the leftmost path). -/
def leftSpineLen {κ ν : Type*} : Tree κ ν → ℕ
  | .empty => 0
  | .node l _ _ _ _ => 1 + leftSpineLen l

/-- Number of single-rotation steps performed by `merge l r` when joining two treaps. -/
def mergeCost {κ ν : Type*} : Tree κ ν → Tree κ ν → ℕ
  | .empty, _ => 0
  | _, .empty => 0
  | .node ll lk lv lp lr, .node rl rk rv rp rr =>
      if lp ≤ rp then 1 + mergeCost lr (.node rl rk rv rp rr)
      else 1 + mergeCost (.node ll lk lv lp lr) rl
termination_by l r => size l + size r
decreasing_by all_goals (simp_wf; simp only [size]; omega)

/-- Equivalence between `AllNodes p t` and universal quantification over `MemNode`. -/
theorem allNodes_iff_forall_memNode {κ ν : Type*} {p : κ → ν → ℕ → Prop} {t : Tree κ ν} :
    AllNodes p t ↔ ∀ k v prio, MemNode k v prio t → p k v prio := by
  induction t with
  | empty => simp [AllNodes, MemNode]
  | node l rk rv rp r ihl ihr =>
      simp only [AllNodes, MemNode, ihl, ihr]
      constructor
      · rintro ⟨hl, hrk, hr⟩ k v p (h | ⟨rfl, rfl, rfl⟩ | h)
        · exact hl k v p h
        · exact hrk
        · exact hr k v p h
      · intro h
        exact ⟨fun k v p hm => h k v p (Or.inl hm),
          h rk rv rp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
          fun k v p hm => h k v p (Or.inr (Or.inr hm))⟩

/-- Any `MemNode` belongs to `MemKey`. -/
theorem memKey_of_memNode {κ ν : Type*} {k : κ} {v : ν} {p : ℕ} {t : Tree κ ν}
    (h : MemNode k v p t) : k ∈ t := by
  induction t with
  | empty => exact h.elim
  | node l rk _ _ r ihl ihr =>
      rcases h with h | ⟨rfl, _, _⟩ | h
      · exact Or.inl (ihl h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ihr h))

/-- Key `AllNodes` characterization via `MemKey`. -/
theorem allNodes_key_iff {κ ν : Type*} {p : κ → Prop} {t : Tree κ ν} :
    AllNodes (fun k _ _ => p k) t ↔ ∀ k, k ∈ t → p k := by
  induction t with
  | empty => simp [AllNodes, Membership.mem, MemKey]
  | node l rk _ _ r ihl ihr =>
      simp only [AllNodes, Membership.mem, MemKey, ihl, ihr]
      constructor
      · rintro ⟨hl, hk, hr⟩ k (h | rfl | h)
        · exact hl k h
        · exact hk
        · exact hr k h
      · intro h
        exact ⟨fun k hm => h k (Or.inl hm), h rk (Or.inr (Or.inl rfl)),
          fun k hm => h k (Or.inr (Or.inr hm))⟩

/-- `AllNodes` commutes with `merge`. -/
theorem allNodes_merge {κ ν : Type*} {p : κ → ν → ℕ → Prop} {l r : Tree κ ν}
    (hl : AllNodes p l) (hr : AllNodes p r) : AllNodes p (merge l r) := by
  fun_induction merge l r with
  | case1 => exact hr
  | case2 => exact hl
  | case3 ll lk lv lp lr rl rk rv rp rr hle ih =>
      exact ⟨hl.1, hl.2.1, ih hl.2.2 hr⟩
  | case4 ll lk lv lp lr rl rk rv rp rr hgt ih =>
      exact ⟨ih hl hr.1, hr.2.1, hr.2.2⟩

/-- `MemNode` in `merge l r` is the union of `MemNode` in `l` and `r`. -/
theorem memNode_merge {κ ν : Type*} {k : κ} {v : ν} {p : ℕ} {l r : Tree κ ν} :
    MemNode k v p (merge l r) ↔ MemNode k v p l ∨ MemNode k v p r := by
  fun_induction merge l r with
  | case1 => simp [MemNode]
  | case2 => simp [MemNode]
  | case3 ll lk lv lp lr rl rk rv rp rr hle ih =>
      simp only [MemNode, ih]
      tauto
  | case4 ll lk lv lp lr rl rk rv rp rr hgt ih =>
      simp only [MemNode, ih]
      tauto

/-- Key membership in `merge l r` is the union of key membership in `l` and `r`. -/
theorem memKey_merge {κ ν : Type*} {k : κ} {l r : Tree κ ν} :
    k ∈ merge l r ↔ k ∈ l ∨ k ∈ r := by
  fun_induction merge l r with
  | case1 => simp [Membership.mem, MemKey]
  | case2 => simp [Membership.mem, MemKey]
  | case3 ll lk lv lp lr rl rk rv rp rr hle ih =>
      change (MemKey k ll ∨ k = lk ∨ MemKey k (merge lr (.node rl rk rv rp rr))) ↔
        (MemKey k ll ∨ k = lk ∨ MemKey k lr) ∨ MemKey k (.node rl rk rv rp rr)
      change MemKey k (merge lr (.node rl rk rv rp rr)) ↔
        MemKey k lr ∨ MemKey k (.node rl rk rv rp rr) at ih
      tauto
  | case4 ll lk lv lp lr rl rk rv rp rr hgt ih =>
      change (MemKey k (merge (.node ll lk lv lp lr) rl) ∨ k = rk ∨ MemKey k rr) ↔
        MemKey k (.node ll lk lv lp lr) ∨ (MemKey k rl ∨ k = rk ∨ MemKey k rr)
      change MemKey k (merge (.node ll lk lv lp lr) rl) ↔
        MemKey k (.node ll lk lv lp lr) ∨ MemKey k rl at ih
      tauto

/-- `merge` preserves `HeapOrdered`. -/
theorem heapOrdered_merge {κ ν : Type*} {l r : Tree κ ν}
    (hl : HeapOrdered l) (hr : HeapOrdered r) : HeapOrdered (merge l r) := by
  fun_induction merge l r with
  | case1 => exact hr
  | case2 => exact hl
  | case3 ll lk lv lp lr rl rk rv rp rr hle ih =>
      refine ⟨hl.1, ih hl.2.1 hr, hl.2.2.1, allNodes_merge hl.2.2.2 ?_⟩
      rw [allNodes_iff_forall_memNode]
      intro k v p hm
      rcases hm with hm | ⟨_, _, rfl⟩ | hm
      · exact le_trans hle ((allNodes_iff_forall_memNode.mp hr.2.2.1) k v p hm)
      · exact hle
      · exact le_trans hle ((allNodes_iff_forall_memNode.mp hr.2.2.2) k v p hm)
  | case4 ll lk lv lp lr rl rk rv rp rr hgt ih =>
      have hle : rp ≤ lp := le_of_not_ge hgt
      refine ⟨ih hl hr.1, hr.2.1, allNodes_merge ?_ hr.2.2.1, hr.2.2.2⟩
      rw [allNodes_iff_forall_memNode]
      intro k v p hm
      rcases hm with hm | ⟨_, _, rfl⟩ | hm
      · exact le_trans hle ((allNodes_iff_forall_memNode.mp hl.2.2.1) k v p hm)
      · exact hle
      · exact le_trans hle ((allNodes_iff_forall_memNode.mp hl.2.2.2) k v p hm)

/-- `merge` preserves `Ordered` when every key in `l` is strictly smaller than every key in `r`. -/
theorem ordered_merge {κ ν : Type*} [LinearOrder κ] {l r : Tree κ ν}
    (hl : Ordered l) (hr : Ordered r) (hlt : ∀ kl ∈ l, ∀ kr ∈ r, kl < kr) :
    Ordered (merge l r) := by
  fun_induction merge l r with
  | case1 => exact hr
  | case2 => exact hl
  | case3 ll lk lv lp lr rl rk rv rp rr hle ih =>
      have hlr_lt : ∀ kl ∈ lr, ∀ kr ∈ Tree.node rl rk rv rp rr, kl < kr :=
        fun kl hkl kr hkr => hlt kl (Or.inr (Or.inr hkl)) kr hkr
      refine ⟨hl.1, ih hl.2.1 hr hlr_lt, hl.2.2.1, ?_⟩
      rw [allNodes_key_iff]
      intro k hk
      rw [memKey_merge] at hk
      rcases hk with hklr | hkr
      · exact (allNodes_key_iff.mp hl.2.2.2) k hklr
      · exact hlt lk (Or.inr (Or.inl rfl)) k hkr
  | case4 ll lk lv lp lr rl rk rv rp rr hgt ih =>
      have hlrl_lt : ∀ kl ∈ Tree.node ll lk lv lp lr, ∀ kr ∈ rl, kl < kr :=
        fun kl hkl kr hkr => hlt kl hkl kr (Or.inl hkr)
      refine ⟨ih hl hr.1 hlrl_lt, hr.2.1, ?_, hr.2.2.2⟩
      rw [allNodes_key_iff]
      intro k hk
      rw [memKey_merge] at hk
      rcases hk with hkl | hkrl
      · exact hlt k hkl rk (Or.inr (Or.inl rfl))
      · exact (allNodes_key_iff.mp hr.2.2.1) k hkrl

/-- Every key in `split pivot t` belongs to `t` and satisfies the corresponding order relation on an
ordered treap. -/
theorem memKey_split {κ ν : Type*} [LinearOrder κ] (pivot : κ) {t : Tree κ ν}
    (ht : Ordered t) (x : κ) :
    (x ∈ (split pivot t).less ↔ x ∈ t ∧ x < pivot) ∧
      (x ∈ (split pivot t).greater ↔ x ∈ t ∧ pivot < x) := by
  induction t with
  | empty =>
      simp only [split, Membership.mem, MemKey]
      tauto
  | node l k v p r ihl ihr =>
      rcases ht with ⟨hl, hr, hal, har⟩
      have hhl := (ihl hl).1
      have hhr := (ihl hl).2
      have hrl := (ihr hr).1
      have hrr := (ihr hr).2
      have hal' : ∀ y, y ∈ l → y < k := allNodes_key_iff.mp hal
      have har' : ∀ y, y ∈ r → k < y := allNodes_key_iff.mp har
      dsimp only [split]
      split_ifs with h1 h2
      · constructor
        · change (MemKey x l ∨ x = k ∨ MemKey x (split pivot r).less) ↔
            (MemKey x l ∨ x = k ∨ MemKey x r) ∧ x < pivot
          change x ∈ (split pivot r).less ↔ x ∈ r ∧ x < pivot at hrl
          constructor
          · rintro (hx | rfl | hx)
            · exact ⟨Or.inl hx, lt_trans (hal' x hx) h1⟩
            · exact ⟨Or.inr (Or.inl rfl), h1⟩
            · have hx' := hrl.mp hx
              exact ⟨Or.inr (Or.inr hx'.1), hx'.2⟩
          · rintro ⟨hx | rfl | hx, hxp⟩
            · exact Or.inl hx
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (hrl.mpr ⟨hx, hxp⟩))
        · change x ∈ (split pivot r).greater ↔ x ∈ Tree.node l k v p r ∧ pivot < x
          rw [hrr]
          constructor
          · rintro ⟨hxr, hpx⟩
            exact ⟨Or.inr (Or.inr hxr), hpx⟩
          · rintro ⟨hxl | rfl | hxr, hpx⟩
            · exact absurd (lt_trans (lt_trans h1 hpx) (hal' x hxl)) (lt_irrefl _)
            · exact absurd (lt_trans h1 hpx) (lt_irrefl _)
            · exact ⟨hxr, hpx⟩
      · have h2' : pivot < k := h2
        constructor
        · change x ∈ (split pivot l).less ↔ x ∈ Tree.node l k v p r ∧ x < pivot
          rw [hhl]
          constructor
          · rintro ⟨hxl, hxp⟩
            exact ⟨Or.inl hxl, hxp⟩
          · rintro ⟨hxl | rfl | hxr, hxp⟩
            · exact ⟨hxl, hxp⟩
            · exact absurd (lt_trans h2' hxp) (lt_irrefl _)
            · exact absurd (lt_trans (lt_trans hxp h2') (har' x hxr)) (lt_irrefl _)
        · change (MemKey x (split pivot l).greater ∨ x = k ∨ MemKey x r) ↔
            (MemKey x l ∨ x = k ∨ MemKey x r) ∧ pivot < x
          change x ∈ (split pivot l).greater ↔ x ∈ l ∧ pivot < x at hhr
          constructor
          · rintro (hx | rfl | hx)
            · have hx' := hhr.mp hx
              exact ⟨Or.inl hx'.1, hx'.2⟩
            · exact ⟨Or.inr (Or.inl rfl), h2'⟩
            · exact ⟨Or.inr (Or.inr hx), lt_trans h2' (har' x hx)⟩
          · rintro ⟨hx | rfl | hx, hpx⟩
            · exact Or.inl (hhr.mpr ⟨hx, hpx⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hx)
      · have hkp : k = pivot := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hkp
        constructor
        · constructor
          · intro hx
            exact ⟨Or.inl hx, hal' x hx⟩
          · rintro ⟨hxl | rfl | hxr, hxp⟩
            · exact hxl
            · exact absurd hxp (lt_irrefl _)
            · exact absurd (lt_trans (har' x hxr) hxp) (lt_irrefl _)
        · constructor
          · intro hx
            exact ⟨Or.inr (Or.inr hx), har' x hx⟩
          · rintro ⟨hxl | rfl | hxr, hpx⟩
            · exact absurd (lt_trans hpx (hal' x hxl)) (lt_irrefl _)
            · exact absurd hpx (lt_irrefl _)
            · exact hxr

/-- Splitting an ordered treap preserves `Ordered` and partitions keys strictly below/above `pivot`. -/
theorem split_ordered {κ ν : Type*} [LinearOrder κ] (pivot : κ) {t : Tree κ ν}
    (ht : Ordered t) :
    Ordered (split pivot t).less ∧ Ordered (split pivot t).greater ∧
      AllNodes (fun k _ _ => k < pivot) (split pivot t).less ∧
      AllNodes (fun k _ _ => pivot < k) (split pivot t).greater := by
  induction t with
  | empty => simp [split, Ordered, AllNodes]
  | node l k v p r ihl ihr =>
      rcases ht with ⟨hl, hr, hal, har⟩
      have hmem_r := fun x => (memKey_split pivot hr x).1
      have hmem_l := fun x => (memKey_split pivot hl x).2
      dsimp only [split]
      split_ifs with h1 h2
      · rcases ihr hr with ⟨hrl, hrg, hall, halg⟩
        refine ⟨⟨hl, hrl, hal, ?_⟩, hrg, ⟨?_, h1, hall⟩, halg⟩
        · rw [allNodes_key_iff] at har ⊢
          intro x hx
          exact har x ((hmem_r x).mp hx).1
        · rw [allNodes_key_iff] at hal ⊢
          intro x hx
          exact lt_trans (hal x hx) h1
      · rcases ihl hl with ⟨hll, hlg, hall, halg⟩
        refine ⟨hll, ⟨hlg, hr, ?_, har⟩, hall, ⟨halg, h2, ?_⟩⟩
        · rw [allNodes_key_iff] at hal ⊢
          intro x hx
          exact hal x ((hmem_l x).mp hx).1
        · rw [allNodes_key_iff] at har ⊢
          intro x hx
          exact lt_trans h2 (har x hx)
      · have hkp : k = pivot := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hkp
        exact ⟨hl, hr, hal, har⟩

/-- `AllNodes` on a split subtree holds if it holds on the original tree. -/
theorem split_allNodes {κ ν : Type*} [LinearOrder κ] (pivot : κ)
    {p : κ → ν → ℕ → Prop} {t : Tree κ ν} (ht : AllNodes p t) :
    AllNodes p (split pivot t).less ∧ AllNodes p (split pivot t).greater := by
  induction t with
  | empty => simp [split, AllNodes]
  | node l k v pr r ihl ihr =>
      rcases ht with ⟨hl, hk, hr⟩
      dsimp only [split]
      split_ifs
      · exact ⟨⟨hl, hk, (ihr hr).1⟩, (ihr hr).2⟩
      · exact ⟨(ihl hl).1, ⟨(ihl hl).2, hk, hr⟩⟩
      · exact ⟨hl, hr⟩

/-- Splitting a heap-ordered treap preserves `HeapOrdered` in both halves. -/
theorem split_heapOrdered {κ ν : Type*} [LinearOrder κ] (pivot : κ) {t : Tree κ ν}
    (ht : HeapOrdered t) :
    HeapOrdered (split pivot t).less ∧ HeapOrdered (split pivot t).greater := by
  induction t with
  | empty => simp [split, HeapOrdered]
  | node l k v pr r ihl ihr =>
      rcases ht with ⟨hl, hr, hal, har⟩
      dsimp only [split]
      split_ifs
      · refine ⟨⟨hl, (ihr hr).1, hal, (split_allNodes pivot har).1⟩, (ihr hr).2⟩
      · refine ⟨(ihl hl).1, ⟨(ihl hl).2, hr, (split_allNodes pivot hal).2, har⟩⟩
      · exact ⟨hl, hr⟩

/-- `insert` preserves treap `Valid` (`Ordered ∧ HeapOrdered`). -/
theorem valid_insert {κ ν : Type*} [LinearOrder κ] (k : κ) (v : ν) (p : ℕ) {t : Tree κ ν}
    (ht : Valid t) : Valid (insert k v p t) := by
  rcases ht with ⟨ho, hh⟩
  obtain ⟨hol, hor, hall, halr⟩ := split_ordered k ho
  obtain ⟨hhl, hhr⟩ := split_heapOrdered k hh
  have hsingleO : Ordered (.node .empty k v p .empty : Tree κ ν) :=
    ⟨trivial, trivial, trivial, trivial⟩
  have hsingleH : HeapOrdered (.node .empty k v p .empty : Tree κ ν) :=
    ⟨trivial, trivial, trivial, trivial⟩
  have hlt1 : ∀ x ∈ (split k t).less, ∀ y ∈ (.node .empty k v p .empty : Tree κ ν), x < y := by
    intro x hx y hy
    rcases hy with h | rfl | h
    · exact False.elim h
    · exact (allNodes_key_iff.mp hall) x hx
    · exact False.elim h
  have ho1 : Ordered (merge (split k t).less (.node .empty k v p .empty)) :=
    ordered_merge hol hsingleO hlt1
  have hlt2 : ∀ x ∈ merge (split k t).less (.node .empty k v p .empty),
      ∀ y ∈ (split k t).greater, x < y := by
    intro x hx y hy
    rw [memKey_merge] at hx
    have hygt : k < y := (allNodes_key_iff.mp halr) y hy
    rcases hx with hxl | hxs
    · exact lt_trans ((allNodes_key_iff.mp hall) x hxl) hygt
    · rcases hxs with h | rfl | h
      · exact False.elim h
      · exact hygt
      · exact False.elim h
  exact ⟨ordered_merge ho1 hor hlt2, heapOrdered_merge (heapOrdered_merge hhl hsingleH) hhr⟩

/-- `erase` preserves treap `Valid`. -/
theorem valid_erase {κ ν : Type*} [LinearOrder κ] (k : κ) {t : Tree κ ν}
    (ht : Valid t) : Valid (erase k t) := by
  rcases ht with ⟨ho, hh⟩
  obtain ⟨hol, hor, hall, halr⟩ := split_ordered k ho
  obtain ⟨hhl, hhr⟩ := split_heapOrdered k hh
  have hlt : ∀ x ∈ (split k t).less, ∀ y ∈ (split k t).greater, x < y := by
    intro x hx y hy
    exact lt_trans ((allNodes_key_iff.mp hall) x hx) ((allNodes_key_iff.mp halr) y hy)
  exact ⟨ordered_merge hol hor hlt, heapOrdered_merge hhl hhr⟩

/-- In a `HeapOrdered` treap, the root priority is `≤` the priority of every entry in the tree. -/
theorem rootPriority_le_of_memNode {κ ν : Type*} {l r : Tree κ ν} {rk : κ} {rv : ν} {rp : ℕ}
    (hh : HeapOrdered (.node l rk rv rp r)) {k : κ} {v : ν} {p : ℕ}
    (hm : MemNode k v p (.node l rk rv rp r)) : rp ≤ p := by
  rcases hh with ⟨_, _, hal, har⟩
  rcases hm with hml | ⟨_, _, rfl⟩ | hmr
  · exact (allNodes_iff_forall_memNode.mp hal) k v p hml
  · exact le_rfl
  · exact (allNodes_iff_forall_memNode.mp har) k v p hmr

/-- Two `Valid` treaps storing the same `(key, (), priority)` entry set with distinct priorities
must have the exact same `keyTree`. -/
theorem keyTree_eq_of_valid_memNode {κ : Type*} [LinearOrder κ] :
    ∀ (m : ℕ) (t₁ t₂ : Tree κ Unit), t₁.size ≤ m → Valid t₁ → Valid t₂ →
      (∀ k p, MemNode k () p t₁ ↔ MemNode k () p t₂) →
      (∀ k₁ p₁ k₂ p₂, MemNode k₁ () p₁ t₁ → MemNode k₂ () p₂ t₁ → p₁ = p₂ → k₁ = k₂) →
      keyTree t₁ = keyTree t₂
  | _, .empty, .empty, _, _, _, _, _ => rfl
  | _, .empty, .node l₂ rk₂ rv₂ rp₂ r₂, _, _, _, hmem, _ => by
      have hm := (hmem rk₂ rp₂).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      exact False.elim hm
  | _, .node l₁ rk₁ rv₁ rp₁ r₁, .empty, _, _, _, hmem, _ => by
      have hm := (hmem rk₁ rp₁).mp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      exact False.elim hm
  | 0, .node _ _ _ _ _, _, hsz, _, _, _, _ => by simp [size] at hsz
  | m + 1, .node l₁ rk₁ () rp₁ r₁, .node l₂ rk₂ () rp₂ r₂, hsz, hv₁, hv₂, hmem, hinj => by
      have h1in2 := (hmem rk₁ rp₁).mp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have h2in1 := (hmem rk₂ rp₂).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hp2_le_p1 : rp₂ ≤ rp₁ := rootPriority_le_of_memNode hv₂.2 h1in2
      have hp1_le_p2 : rp₁ ≤ rp₂ := rootPriority_le_of_memNode hv₁.2 h2in1
      have hp_eq : rp₁ = rp₂ := le_antisymm hp1_le_p2 hp2_le_p1
      have hk_eq : rk₁ = rk₂ := hinj rk₁ rp₁ rk₂ rp₂
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h2in1 hp_eq
      subst hp_eq
      subst hk_eq
      have ho₁ := hv₁.1
      have ho₂ := hv₂.1
      have hh₁ := hv₁.2
      have hh₂ := hv₂.2
      have hal₁ : ∀ k, k ∈ l₁ → k < rk₁ := allNodes_key_iff.mp ho₁.2.2.1
      have har₁ : ∀ k, k ∈ r₁ → rk₁ < k := allNodes_key_iff.mp ho₁.2.2.2
      have hal₂ : ∀ k, k ∈ l₂ → k < rk₁ := allNodes_key_iff.mp ho₂.2.2.1
      have har₂ : ∀ k, k ∈ r₂ → rk₁ < k := allNodes_key_iff.mp ho₂.2.2.2
      have hmemL : ∀ k p, MemNode k () p l₁ ↔ MemNode k () p l₂ := by
        intro k p
        constructor
        · intro hk
          have hklt : k < rk₁ := hal₁ k (memKey_of_memNode hk)
          have h2 := (hmem k p).mp (Or.inl hk)
          rcases h2 with h2l | ⟨rfl, _, _⟩ | h2r
          · exact h2l
          · exact absurd hklt (lt_irrefl _)
          · exact absurd (lt_trans hklt (har₂ k (memKey_of_memNode h2r))) (lt_irrefl _)
        · intro hk
          have hklt : k < rk₁ := hal₂ k (memKey_of_memNode hk)
          have h1 := (hmem k p).mpr (Or.inl hk)
          rcases h1 with h1l | ⟨rfl, _, _⟩ | h1r
          · exact h1l
          · exact absurd hklt (lt_irrefl _)
          · exact absurd (lt_trans hklt (har₁ k (memKey_of_memNode h1r))) (lt_irrefl _)
      have hmemR : ∀ k p, MemNode k () p r₁ ↔ MemNode k () p r₂ := by
        intro k p
        constructor
        · intro hk
          have hkgt : rk₁ < k := har₁ k (memKey_of_memNode hk)
          have h2 := (hmem k p).mp (Or.inr (Or.inr hk))
          rcases h2 with h2l | ⟨rfl, _, _⟩ | h2r
          · exact absurd (lt_trans (hal₂ k (memKey_of_memNode h2l)) hkgt) (lt_irrefl _)
          · exact absurd hkgt (lt_irrefl _)
          · exact h2r
        · intro hk
          have hkgt : rk₁ < k := har₂ k (memKey_of_memNode hk)
          have h1 := (hmem k p).mpr (Or.inr (Or.inr hk))
          rcases h1 with h1l | ⟨rfl, _, _⟩ | h1r
          · exact absurd (lt_trans (hal₁ k (memKey_of_memNode h1l)) hkgt) (lt_irrefl _)
          · exact absurd hkgt (lt_irrefl _)
          · exact h1r
      have hinjL : ∀ k₁ p₁ k₂ p₂, MemNode k₁ () p₁ l₁ → MemNode k₂ () p₂ l₁ →
          p₁ = p₂ → k₁ = k₂ := fun k₁ p₁ k₂ p₂ h1 h2 =>
        hinj k₁ p₁ k₂ p₂ (Or.inl h1) (Or.inl h2)
      have hinjR : ∀ k₁ p₁ k₂ p₂, MemNode k₁ () p₁ r₁ → MemNode k₂ () p₂ r₁ →
          p₁ = p₂ → k₁ = k₂ := fun k₁ p₁ k₂ p₂ h1 h2 =>
        hinj k₁ p₁ k₂ p₂ (Or.inr (Or.inr h1)) (Or.inr (Or.inr h2))
      have hszL : l₁.size ≤ m := by simp [size] at hsz; omega
      have hszR : r₁.size ≤ m := by simp [size] at hsz; omega
      have ihL := keyTree_eq_of_valid_memNode m l₁ l₂ hszL ⟨ho₁.1, hh₁.1⟩ ⟨ho₂.1, hh₂.1⟩ hmemL hinjL
      have ihR := keyTree_eq_of_valid_memNode m r₁ r₂ hszR ⟨ho₁.2.1, hh₁.2.1⟩ ⟨ho₂.2.1, hh₂.2.1⟩ hmemR hinjR
      simp only [keyTree, ihL, ihR]

/-- Any `Valid` treap whose priorities strictly decrease along a duplicate-free list `xs` has
`keyTree` identically equal to `BinarySearchTree.fromList xs`. -/
theorem fromList_eq_keyTree_of_valid_priorityOrder {κ : Type*} [LinearOrder κ]
    (prio : κ → ℕ) :
    ∀ (m : ℕ) (xs : List κ) (t : Tree κ Unit), xs.length ≤ m → xs.Nodup →
      (∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → prio xs[j] < prio xs[i]) →
      Valid t → (∀ k p, MemNode k () p t ↔ k ∈ xs ∧ p = prio k) →
      BinarySearchTree.fromList xs = keyTree t
  | _, [], .empty, _, _, _, _, _ => rfl
  | _, [], .node _ rk () rp _, _, _, _, _, hmem => by
      have hm := (hmem rk rp).mp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      exact False.elim (List.not_mem_nil hm.1)
  | _, x :: _, .empty, _, _, _, _, hmem => by
      have hm := (hmem x (prio x)).mpr ⟨List.mem_cons_self, rfl⟩
      exact False.elim hm
  | 0, _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | m + 1, x :: xs, .node l rk () rp r, hlen, hnodup, hdec, hv, hmem => by
      have hne_nil : (x :: xs) ≠ [] := List.cons_ne_nil x xs
      have hlast_mem : (x :: xs).getLast hne_nil ∈ x :: xs := List.getLast_mem hne_nil
      let rkey := (x :: xs).getLast hne_nil
      have hrkey_in_t : MemNode rkey () (prio rkey) (.node l rk () rp r) :=
        (hmem rkey (prio rkey)).mpr ⟨hlast_mem, rfl⟩
      have h_rp_le : rp ≤ prio rkey := rootPriority_le_of_memNode hv.2 hrkey_in_t
      have hrk_mem : rk ∈ x :: xs ∧ rp = prio rk :=
        (hmem rk rp).mp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have h_rk_eq_rkey : rk = rkey := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrk_mem.1
        have hlen_pos : 0 < (x :: xs).length := by simp
        have hr_idx : (x :: xs).getLast hne_nil = (x :: xs)[(x :: xs).length - 1] :=
          List.getLast_eq_getElem hne_nil
        by_cases hlast : i = (x :: xs).length - 1
        · subst hlast; exact hr_idx.symm
        · have hilt : i < (x :: xs).length - 1 := by omega
          have hlt := hdec i ((x :: xs).length - 1) hi (by omega) hilt
          rw [← hr_idx] at hlt
          dsimp only [rkey] at h_rp_le
          rw [hrk_mem.2] at h_rp_le
          omega
      have hdrop : ∃ ys : List κ, x :: xs = ys ++ [rkey] :=
        ⟨(x :: xs).dropLast, (List.dropLast_append_getLast hne_nil).symm⟩
      rcases hdrop with ⟨ys, hys⟩
      have hnodup' : (ys ++ [rkey]).Nodup := hys ▸ hnodup
      have hne_ys : ∀ y ∈ ys, y ≠ rkey := by
        intro y hy heq
        exact (List.nodup_append.mp hnodup').2.2 y hy rkey List.mem_cons_self heq
      have hfrom := BinarySearchTree.insert_filter_root rkey ys hne_ys
      rw [← hys] at hfrom
      rw [hfrom, h_rk_eq_rkey]
      have ho := hv.1
      have hh := hv.2
      have hal : ∀ k, k ∈ l → k < rkey := by
        rw [← h_rk_eq_rkey]
        exact allNodes_key_iff.mp ho.2.2.1
      have har : ∀ k, k ∈ r → rkey < k := by
        rw [← h_rk_eq_rkey]
        exact allNodes_key_iff.mp ho.2.2.2
      have hmemL : ∀ k p, MemNode k () p l ↔ k ∈ ys.filter (· < rkey) ∧ p = prio k := by
        intro k p
        rw [List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hk
          have hklt : k < rkey := hal k (memKey_of_memNode hk)
          have h1 := (hmem k p).mp (Or.inl hk)
          rw [hys, List.mem_append, List.mem_singleton] at h1
          rcases h1 with ⟨hkys | rfl, rfl⟩
          · exact ⟨⟨hkys, hklt⟩, rfl⟩
          · exact absurd hklt (lt_irrefl _)
        · rintro ⟨⟨hkys, hklt⟩, rfl⟩
          have hk_xs : k ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hkys
          have h1 := (hmem k (prio k)).mpr ⟨hk_xs, rfl⟩
          rw [← h_rk_eq_rkey] at hklt
          rcases h1 with h1l | ⟨rfl, _, _⟩ | h1r
          · exact h1l
          · exact absurd hklt (lt_irrefl _)
          · exact absurd (lt_trans hklt (allNodes_key_iff.mp ho.2.2.2 k (memKey_of_memNode h1r)))
              (lt_irrefl _)
      have hmemR : ∀ k p, MemNode k () p r ↔ k ∈ ys.filter (rkey < ·) ∧ p = prio k := by
        intro k p
        rw [List.mem_filter, decide_eq_true_eq]
        constructor
        · intro hk
          have hkgt : rkey < k := har k (memKey_of_memNode hk)
          have h1 := (hmem k p).mp (Or.inr (Or.inr hk))
          rw [hys, List.mem_append, List.mem_singleton] at h1
          rcases h1 with ⟨hkys | rfl, rfl⟩
          · exact ⟨⟨hkys, hkgt⟩, rfl⟩
          · exact absurd hkgt (lt_irrefl _)
        · rintro ⟨⟨hkys, hkgt⟩, rfl⟩
          have hk_xs : k ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hkys
          have h1 := (hmem k (prio k)).mpr ⟨hk_xs, rfl⟩
          rw [← h_rk_eq_rkey] at hkgt
          rcases h1 with h1l | ⟨rfl, _, _⟩ | h1r
          · exact absurd (lt_trans (allNodes_key_iff.mp ho.2.2.1 k (memKey_of_memNode h1l)) hkgt)
              (lt_irrefl _)
          · exact absurd hkgt (lt_irrefl _)
          · exact h1r
      have hys_len : ys.length ≤ m := by
        have hlen_eq : (x :: xs).length = ys.length + 1 := by simp [hys]
        omega
      have hys_dec : ∀ i j (hi : i < ys.length) (hj : j < ys.length), i < j →
          prio ys[j] < prio ys[i] := by
        intro i j hi hj hij
        have hlen_eq : (x :: xs).length = ys.length + 1 := by simp [hys]
        have hxi : i < (x :: xs).length := by omega
        have hxj : j < (x :: xs).length := by omega
        have hi_app : i < (ys ++ [rkey]).length := by simp; omega
        have hj_app : j < (ys ++ [rkey]).length := by simp; omega
        have hi_eq : ys[i] = (x :: xs)[i] := by
          have h1 : (ys ++ [rkey])[i] = ys[i] := List.getElem_append_left hi
          simp only [← hys] at h1
          exact h1.symm
        have hj_eq : ys[j] = (x :: xs)[j] := by
          have h1 : (ys ++ [rkey])[j] = ys[j] := List.getElem_append_left hj
          simp only [← hys] at h1
          exact h1.symm
        rw [hi_eq, hj_eq]
        exact hdec i j hxi hxj hij
      have hfilter_dec : ∀ (p : κ → Bool) (i j) (hi : i < (ys.filter p).length)
          (hj : j < (ys.filter p).length), i < j →
          prio (ys.filter p)[j] < prio (ys.filter p)[i] := by
        intro p i j hi hj hij
        have hsub : List.Pairwise (fun a b => prio b < prio a) ys := by
          rw [List.pairwise_iff_getElem]
          exact fun i j hi hj hij => hys_dec i j hi hj hij
        have hfilt : List.Pairwise (fun a b => prio b < prio a) (ys.filter p) :=
          hsub.sublist (List.filter_sublist)
        rw [List.pairwise_iff_getElem] at hfilt
        exact hfilt i j hi hj hij
      have hys_nodup : ys.Nodup := (List.nodup_append.mp hnodup').1
      have ihL := fromList_eq_keyTree_of_valid_priorityOrder prio m (ys.filter (· < rkey)) l
        (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _)
        (hfilter_dec _) ⟨ho.1, hh.1⟩ hmemL
      have ihR := fromList_eq_keyTree_of_valid_priorityOrder prio m (ys.filter (rkey < ·)) r
        (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _)
        (hfilter_dec _) ⟨ho.2.1, hh.2.1⟩ hmemR
      simp only [keyTree, ihL, ihR]

end Tree
end Treap

/-! ## Section 2: Seidel–Aragon '96 Ancestor Lemma, Harmonic Depth, & `< 2` Expected Rotations -/

/-- Strict ancestor relation in an ordered binary tree: `IsStrictAncestor t anc target` holds
when `anc` sits strictly above `target` along the search path in `t`. -/
def IsStrictAncestor {κ : Type*} [LinearOrder κ] : BinaryTree κ → κ → κ → Prop
  | .nil, _, _ => False
  | .node r l ri, anc, target =>
      (r = anc ∧ (target ∈ l ∨ target ∈ ri)) ∨
        (anc < r ∧ target < r ∧ IsStrictAncestor l anc target) ∨
        (r < anc ∧ r < target ∧ IsStrictAncestor ri anc target)

/-- Computable decidability of `IsStrictAncestor` on `BinaryTree`. -/
instance instDecidableIsStrictAncestor {κ : Type*} [LinearOrder κ] (anc target : κ) :
    ∀ t : BinaryTree κ, Decidable (IsStrictAncestor t anc target)
  | .nil => isFalse False.elim
  | .node r l ri =>
      letI := instDecidableIsStrictAncestor anc target l
      letI := instDecidableIsStrictAncestor anc target ri
      inferInstanceAs (Decidable
        ((r = anc ∧ (target ∈ l ∨ target ∈ ri)) ∨
          (anc < r ∧ target < r ∧ IsStrictAncestor l anc target) ∨
          (r < anc ∧ r < target ∧ IsStrictAncestor ri anc target)))

/-- Right-spine length of a `BinaryTree` (number of nodes along the rightmost path). -/
def rightSpineLenBT {κ : Type*} : BinaryTree κ → ℕ
  | .nil => 0
  | .node _ _ r => 1 + rightSpineLenBT r

/-- Left-spine length of a `BinaryTree` (number of nodes along the leftmost path). -/
def leftSpineLenBT {κ : Type*} : BinaryTree κ → ℕ
  | .nil => 0
  | .node _ l _ => 1 + leftSpineLenBT l

/-- Spine-rotation cost of inserting/deleting a present `key` in a `BinaryTree`: the sum of
the right-spine length of `key`'s left subtree and the left-spine length of `key`'s right
subtree. -/
def rotationCost {κ : Type*} [LinearOrder κ] (key : κ) : BinaryTree κ → ℕ
  | .nil => 0
  | .node root l r =>
      if key < root then rotationCost key l
      else if root < key then rotationCost key r
      else rightSpineLenBT l + leftSpineLenBT r

/-- Both `anc` and `target` belong to `t` whenever `IsStrictAncestor t anc target` holds. -/
theorem mem_of_isStrictAncestor {κ : Type*} [LinearOrder κ] {t : BinaryTree κ} {anc target : κ}
    (h : IsStrictAncestor t anc target) : anc ∈ t ∧ target ∈ t := by
  induction t with
  | nil => exact False.elim h
  | node r l ri ihl ihr =>
      rcases h with ⟨rfl, htl | htr⟩ | ⟨_, _, hl⟩ | ⟨_, _, hr⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl htl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr htr)⟩
      · exact ⟨Or.inl (ihl hl).1, Or.inl (ihl hl).2⟩
      · exact ⟨Or.inr (Or.inr (ihr hr).1), Or.inr (Or.inr (ihr hr).2)⟩

/-- Strict ancestors of `target` are always distinct from `target` in an ordered BST. -/
theorem ne_of_isStrictAncestor {κ : Type*} [LinearOrder κ] {t : BinaryTree κ}
    (ht : BinarySearchTree.Ordered t) {anc target : κ}
    (h : IsStrictAncestor t anc target) : anc ≠ target := by
  induction t with
  | nil => exact False.elim h
  | node r l ri ihl ihr =>
      rcases ht with ⟨hl, hr, hal, har⟩
      rcases h with ⟨rfl, htl | htr⟩ | ⟨_, _, hl'⟩ | ⟨_, _, hr'⟩
      · exact ne_of_gt ((BinarySearchTree.all_iff_forall_mem.mp hal) target htl)
      · exact ne_of_lt ((BinarySearchTree.all_iff_forall_mem.mp har) target htr)
      · exact ihl hl hl'
      · exact ihr hr hr'

/-- In any ordered BST whose keys come from an injective key map `keys : Fin n → κ`, the
edge depth of a present key equals the number of its strict ancestors. -/
theorem edgeDepth_eq_card_strictAncestors {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (hkeys : StrictMono keys) :
    ∀ {t : BinaryTree κ}, BinarySearchTree.Ordered t →
      (∀ x, x ∈ t → ∃ i : Fin n, keys i = x) →
      ∀ {k : Fin n}, keys k ∈ t →
        edgeDepth (keys k) t =
          (Finset.univ.filter fun i : Fin n => IsStrictAncestor t (keys i) (keys k)).card
  | .nil, _, _, _, hk => False.elim hk
  | .node r l ri, ht, hsub, k, hk => by
      rcases ht with ⟨hl, hr, hal, har⟩
      have hal' : ∀ y, y ∈ l → y < r := BinarySearchTree.all_iff_forall_mem.mp hal
      have har' : ∀ y, y ∈ ri → r < y := BinarySearchTree.all_iff_forall_mem.mp har
      have hsubL : ∀ x, x ∈ l → ∃ i : Fin n, keys i = x := fun x hx => hsub x (Or.inl hx)
      have hsubR : ∀ x, x ∈ ri → ∃ i : Fin n, keys i = x := fun x hx => hsub x (Or.inr (Or.inr hx))
      obtain ⟨ir, hir⟩ := hsub r (Or.inr (Or.inl rfl))
      dsimp only [edgeDepth]
      by_cases hlt : keys k < r
      · have hkL : keys k ∈ l := by
          rcases hk with h | h | h
          · exact h
          · exact absurd (h ▸ hlt) (lt_irrefl _)
          · exact absurd (lt_trans hlt (har' _ h)) (lt_irrefl _)
        have hnot_r : ¬(r < keys k) := lt_asymm hlt
        simp only [hlt, ↓reduceIte]
        rw [edgeDepth_eq_card_strictAncestors keys hkeys hl hsubL hkL]
        have hset : (Finset.univ.filter fun i : Fin n =>
            IsStrictAncestor (.node r l ri) (keys i) (keys k)) =
            insert ir (Finset.univ.filter fun i : Fin n => IsStrictAncestor l (keys i) (keys k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro (⟨hrk, _⟩ | ⟨_, _, hancL⟩ | ⟨_, hrk, _⟩)
            · left; exact hkeys.injective (hrk.symm.trans hir.symm)
            · right; exact hancL
            · exact absurd (lt_trans hlt hrk) (lt_irrefl _)
          · rintro (rfl | hancL)
            · left; exact ⟨hir.symm, Or.inl hkL⟩
            · right; left
              exact ⟨hal' _ (mem_of_isStrictAncestor hancL).1, hlt, hancL⟩
        have hir_not : ir ∉ Finset.univ.filter fun i : Fin n => IsStrictAncestor l (keys i) (keys k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hanc
          have hm := (mem_of_isStrictAncestor hanc).1
          rw [hir] at hm
          exact lt_irrefl r (hal' r hm)
        rw [hset, Finset.card_insert_of_notMem hir_not, Nat.add_comm]
      · by_cases hgt : r < keys k
        · have hkR : keys k ∈ ri := by
            rcases hk with h | h | h
            · exact absurd (lt_trans (hal' _ h) hgt) (lt_irrefl _)
            · exact absurd (h.symm ▸ hgt) (lt_irrefl _)
            · exact h
          simp only [hlt, hgt, ↓reduceIte]
          rw [edgeDepth_eq_card_strictAncestors keys hkeys hr hsubR hkR]
          have hset : (Finset.univ.filter fun i : Fin n =>
              IsStrictAncestor (.node r l ri) (keys i) (keys k)) =
              insert ir (Finset.univ.filter fun i : Fin n => IsStrictAncestor ri (keys i) (keys k)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro (⟨hrk, _⟩ | ⟨_, hkr, _⟩ | ⟨_, _, hancR⟩)
              · left; exact hkeys.injective (hrk.symm.trans hir.symm)
              · exact absurd (lt_trans hkr hgt) (lt_irrefl _)
              · right; exact hancR
            · rintro (rfl | hancR)
              · left; exact ⟨hir.symm, Or.inr hkR⟩
              · right; right
                exact ⟨har' _ (mem_of_isStrictAncestor hancR).1, hgt, hancR⟩
          have hir_not : ir ∉ Finset.univ.filter fun i : Fin n => IsStrictAncestor ri (keys i) (keys k) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hanc
            have hm := (mem_of_isStrictAncestor hanc).1
            rw [hir] at hm
            exact lt_irrefl r (har' r hm)
          rw [hset, Finset.card_insert_of_notMem hir_not, Nat.add_comm]
        · have heq : keys k = r := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
          simp only [hlt, hgt, ↓reduceIte]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hanc
          exact ne_of_isStrictAncestor (t := .node r l ri) ⟨hl, hr, hal, har⟩ hanc (by
            rcases hanc with ⟨hrk, htl | htr⟩ | ⟨_, hkr, _⟩ | ⟨_, hrk, _⟩
            · exfalso
              rw [heq] at htl
              exact lt_irrefl r (hal' _ htl)
            · exfalso
              rw [heq] at htr
              exact lt_irrefl r (har' _ htr)
            · exact absurd (heq ▸ hkr) (lt_irrefl _)
            · exact absurd (heq ▸ hrk) (lt_irrefl _))

/-- Zero-based index of the first occurrence of `x` in `xs` (returning `xs.length` if absent). -/
def posIn {κ : Type*} [DecidableEq κ] (x : κ) : List κ → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else posIn x ys + 1

/-- `posIn x xs < xs.length` whenever `x ∈ xs`. -/
theorem posIn_lt_length {κ : Type*} [DecidableEq κ] {x : κ} :
    ∀ {xs : List κ}, x ∈ xs → posIn x xs < xs.length
  | [], hx => False.elim (List.not_mem_nil hx)
  | y :: ys, hx => by
      dsimp only [posIn, List.length_cons]
      split_ifs with heq
      · omega
      · rcases List.mem_cons.mp hx with rfl | hys
        · exact absurd rfl heq
        · have := posIn_lt_length hys; omega

/-- If `x` belongs to `ys`, its position in `ys ++ zs` equals its position in `ys`. -/
theorem posIn_append_left {κ : Type*} [DecidableEq κ] {x : κ} :
    ∀ {ys zs : List κ}, x ∈ ys → posIn x (ys ++ zs) = posIn x ys
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, zs, hx => by
      dsimp only [List.cons_append, posIn]
      split_ifs with heq
      · rfl
      · rcases List.mem_cons.mp hx with rfl | hys
        · exact absurd rfl heq
        · exact congrArg Nat.succ (posIn_append_left hys)

/-- If `x ∉ ys`, `posIn x (ys ++ [x]) = ys.length`. -/
theorem posIn_append_right_singleton {κ : Type*} [DecidableEq κ] {x : κ} :
    ∀ {ys : List κ}, x ∉ ys → posIn x (ys ++ [x]) = ys.length
  | [], _ => by simp [posIn]
  | y :: ys, hx => by
      have hne : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
      have hnot : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
      simp only [List.cons_append, posIn, hne, ↓reduceIte, List.length_cons]
      exact congrArg Nat.succ (posIn_append_right_singleton hnot)

/-- Filtering a list preserves strict relative `posIn` order between surviving elements. -/
theorem posIn_filter_lt_iff {κ : Type*} [DecidableEq κ] (p : κ → Bool) {x y : κ} :
    ∀ {ys : List κ}, x ∈ ys.filter p → y ∈ ys.filter p →
      (posIn x (ys.filter p) < posIn y (ys.filter p) ↔ posIn x ys < posIn y ys)
  | [], hx, _ => False.elim (List.not_mem_nil hx)
  | z :: zs, hx, hy => by
      rw [List.mem_filter] at hx hy
      dsimp only [posIn]
      by_cases hpz : p z = true
      · rw [List.filter_cons_of_pos hpz]
        dsimp only [posIn]
        by_cases hxz : x = z <;> by_cases hyz : y = z
        · subst hxz; subst hyz; simp
        · subst hxz; simp [hyz]
        · subst hyz; simp [hxz]
        · have hx' : x ∈ zs.filter p :=
            List.mem_filter.mpr ⟨(List.mem_cons.mp hx.1).resolve_left hxz, hx.2⟩
          have hy' : y ∈ zs.filter p :=
            List.mem_filter.mpr ⟨(List.mem_cons.mp hy.1).resolve_left hyz, hy.2⟩
          simp only [hxz, hyz, ↓reduceIte, Nat.add_lt_add_iff_right]
          exact posIn_filter_lt_iff p hx' hy'
      · rw [List.filter_cons_of_neg hpz]
        have hxz : x ≠ z := fun h => by subst h; exact hpz hx.2
        have hyz : y ≠ z := fun h => by subst h; exact hpz hy.2
        have hx' : x ∈ zs.filter p :=
          List.mem_filter.mpr ⟨(List.mem_cons.mp hx.1).resolve_left hxz, hx.2⟩
        have hy' : y ∈ zs.filter p :=
          List.mem_filter.mpr ⟨(List.mem_cons.mp hy.1).resolve_left hyz, hy.2⟩
        simp only [hxz, hyz, ↓reduceIte, Nat.add_lt_add_iff_right]
        exact posIn_filter_lt_iff p hx' hy'

/-- In a `Nodup` list `xs`, `posIn xs[k] xs = k`. -/
theorem posIn_getElem_of_nodup {κ : Type*} [DecidableEq κ] :
    ∀ (xs : List κ), xs.Nodup → ∀ (k : ℕ) (hk : k < xs.length), posIn xs[k] xs = k
  | [], _, _, hk => absurd hk (by simp)
  | y :: ys, hnodup, 0, _ => by simp [posIn]
  | y :: ys, hnodup, k + 1, hk => by
      have hne : ys[k]'(by simp at hk; omega) ≠ y := by
        intro h
        have hmem : ys[k]'(by simp at hk; omega) ∈ ys := List.getElem_mem _
        rw [h] at hmem
        exact (List.nodup_cons.mp hnodup).1 hmem
      simp only [List.getElem_cons_succ, posIn, hne, ↓reduceIte]
      exact congrArg Nat.succ (posIn_getElem_of_nodup ys (List.nodup_cons.mp hnodup).2 k (by simp at hk; omega))

/-- For a strictly monotone `keys : Fin n → κ` and permutation `σ : Equiv.Perm (Fin n)`,
`posIn (keys i) (List.ofFn (fun p => keys (σ p))) = (σ.symm i).val`. -/
theorem posIn_ofFn_perm {κ : Type*} [LinearOrder κ] {n : ℕ} (keys : Fin n → κ)
    (hkeys : StrictMono keys) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    posIn (keys i) (List.ofFn (fun p => keys (σ p))) = (σ.symm i).val := by
  let xs := List.ofFn (fun p => keys (σ p))
  have hnodup : xs.Nodup := by
    rw [List.nodup_ofFn]
    exact hkeys.injective.comp σ.injective
  have hk : (σ.symm i).val < xs.length := by simp [xs]
  have heq : xs[(σ.symm i).val] = keys i := by
    simp [xs]
  rw [← heq]
  exact posIn_getElem_of_nodup xs hnodup (σ.symm i).val hk

/-- Characterization of `IsStrictAncestor` in `BinarySearchTree.fromList xs`: `anc` is a strict
ancestor of `target` iff `anc` has the largest `posIn` index among all elements of `xs` in the
closed key interval `[min anc target, max anc target]`. -/
theorem isStrictAncestor_fromList_iff_posIn {κ : Type*} [LinearOrder κ] :
    ∀ (m : ℕ) (xs : List κ), xs.length ≤ m → xs.Nodup →
      ∀ {anc target : κ}, anc ∈ xs → target ∈ xs → anc ≠ target →
        (IsStrictAncestor (BinarySearchTree.fromList xs) anc target ↔
          ∀ z ∈ xs, min anc target ≤ z → z ≤ max anc target → z ≠ anc →
            posIn z xs < posIn anc xs)
  | _, [], _, _, _, _, hanc, _, _ => False.elim (List.not_mem_nil hanc)
  | 0, _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | m + 1, x :: xs, hlen, hnodup, anc, target, hanc, htarget, hne => by
      have hne_nil : x :: xs ≠ [] := List.cons_ne_nil x xs
      let r := (x :: xs).getLast hne_nil
      have hdrop : ∃ ys : List κ, x :: xs = ys ++ [r] :=
        ⟨(x :: xs).dropLast, (List.dropLast_append_getLast hne_nil).symm⟩
      rcases hdrop with ⟨ys, hys⟩
      have hnodup' : (ys ++ [r]).Nodup := hys ▸ hnodup
      have hys_nodup : ys.Nodup := (List.nodup_append.mp hnodup').1
      have hr_not_ys : r ∉ ys := fun h =>
        (List.nodup_append.mp hnodup').2.2 r h r List.mem_cons_self rfl
      have hne_ys : ∀ y ∈ ys, y ≠ r := fun y hy heq =>
        hr_not_ys (heq ▸ hy)
      have hfrom := BinarySearchTree.insert_filter_root r ys hne_ys
      rw [← hys] at hfrom
      have hys_len : ys.length ≤ m := by
        have : (x :: xs).length = ys.length + 1 := by simp [hys]
        omega
      have hpos_r : posIn r (x :: xs) = ys.length := by
        rw [hys]; exact posIn_append_right_singleton hr_not_ys
      by_cases hanc_r : anc = r
      · subst hanc_r
        have htarget_ys : target ∈ ys := by
          rw [hys, List.mem_append, List.mem_singleton] at htarget
          rcases htarget with h | rfl
          · exact h
          · exact absurd rfl hne
        have hmem_lr : target ∈ BinarySearchTree.fromList (ys.filter (· < r)) ∨
            target ∈ BinarySearchTree.fromList (ys.filter (r < ·)) := by
          rw [BinarySearchTree.mem_fromList, BinarySearchTree.mem_fromList,
            List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
          rcases lt_trichotomy target r with hlt | rfl | hgt
          · exact Or.inl ⟨htarget_ys, hlt⟩
          · exact absurd rfl hne
          · exact Or.inr ⟨htarget_ys, hgt⟩
        rw [hfrom]
        constructor
        · intro _ z hz _ _ hzne
          rw [hys, List.mem_append, List.mem_singleton] at hz
          rcases hz with hzys | rfl
          · rw [hpos_r, hys, posIn_append_left hzys]
            exact posIn_lt_length hzys
          · exact absurd rfl hzne
        · intro _
          left; exact ⟨rfl, hmem_lr⟩
      · have hanc_ys : anc ∈ ys := by
          rw [hys, List.mem_append, List.mem_singleton] at hanc
          rcases hanc with h | rfl
          · exact h
          · exact absurd rfl hanc_r
        have hpos_anc : posIn anc (x :: xs) = posIn anc ys := by
          rw [hys]; exact posIn_append_left hanc_ys
        by_cases htarget_r : target = r
        · subst htarget_r
          rw [hfrom]
          constructor
          · intro hanc_tree
            exfalso
            rcases hanc_tree with ⟨rfl, _⟩ | ⟨_, hrr, _⟩ | ⟨_, hrr, _⟩
            · exact hanc_r rfl
            · exact lt_irrefl r hrr
            · exact lt_irrefl r hrr
          · intro hall
            exfalso
            have hr_mem : r ∈ x :: xs := htarget
            have hlt := hall r hr_mem (min_le_right _ _) (le_max_right _ _) (Ne.symm hanc_r)
            rw [hpos_r, hpos_anc] at hlt
            have := posIn_lt_length hanc_ys
            omega
        · have htarget_ys : target ∈ ys := by
            rw [hys, List.mem_append, List.mem_singleton] at htarget
            rcases htarget with h | rfl
            · exact h
            · exact absurd rfl htarget_r
          rw [hfrom]
          by_cases hlt_anc : anc < r <;> by_cases hlt_tgt : target < r
          · have hanc_f : anc ∈ ys.filter (· < r) :=
              List.mem_filter.mpr ⟨hanc_ys, decide_eq_true hlt_anc⟩
            have htgt_f : target ∈ ys.filter (· < r) :=
              List.mem_filter.mpr ⟨htarget_ys, decide_eq_true hlt_tgt⟩
            have ih := isStrictAncestor_fromList_iff_posIn m (ys.filter (· < r))
              (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _)
              hanc_f htgt_f hne
            have hleft : IsStrictAncestor (.node r (BinarySearchTree.fromList (ys.filter (· < r)))
                (BinarySearchTree.fromList (ys.filter (r < ·)))) anc target ↔
                IsStrictAncestor (BinarySearchTree.fromList (ys.filter (· < r))) anc target := by
              constructor
              · rintro (⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨hr, _, _⟩)
                · exact absurd rfl hanc_r
                · exact h
                · exact absurd (lt_trans hlt_anc hr) (lt_irrefl _)
              · intro h; right; left; exact ⟨hlt_anc, hlt_tgt, h⟩
            rw [hleft, ih]
            constructor
            · intro hall z hz hz_min hz_max hzne
              rw [hys, List.mem_append, List.mem_singleton] at hz
              rcases hz with hzys | rfl
              · have hzr : z < r := lt_of_le_of_lt hz_max (max_lt hlt_anc hlt_tgt)
                have hzf : z ∈ ys.filter (· < r) :=
                  List.mem_filter.mpr ⟨hzys, decide_eq_true hzr⟩
                rw [hys, posIn_append_left hzys, posIn_append_left hanc_ys]
                exact (posIn_filter_lt_iff (· < r) hzf hanc_f).mp (hall z hzf hz_min hz_max hzne)
              · exact absurd (lt_of_le_of_lt hz_max (max_lt hlt_anc hlt_tgt)) (lt_irrefl _)
            · intro hall z hzf hz_min hz_max hzne
              have hzys : z ∈ ys := (List.mem_filter.mp hzf).1
              have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hzys
              have h1 := hall z hz_xs hz_min hz_max hzne
              rw [hys, posIn_append_left hzys, posIn_append_left hanc_ys] at h1
              exact (posIn_filter_lt_iff (· < r) hzf hanc_f).mpr h1
          · have hr_lt_tgt : r < target := lt_of_le_of_ne (le_of_not_gt hlt_tgt) (Ne.symm htarget_r)
            constructor
            · rintro (⟨rfl, _⟩ | ⟨_, htr, _⟩ | ⟨hra, _, _⟩)
              · exact absurd rfl hanc_r
              · exact absurd (lt_trans hr_lt_tgt htr) (lt_irrefl _)
              · exact absurd (lt_trans hlt_anc hra) (lt_irrefl _)
            · intro hall
              exfalso
              have hr_xs : r ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inr List.mem_cons_self
              have hr_min : min anc target ≤ r := le_trans (min_le_left _ _) hlt_anc.le
              have hr_max : r ≤ max anc target := le_trans hr_lt_tgt.le (le_max_right _ _)
              have hlt := hall r hr_xs hr_min hr_max (Ne.symm hanc_r)
              rw [hpos_r, hpos_anc] at hlt
              have := posIn_lt_length hanc_ys
              omega
          · have hr_lt_anc : r < anc := lt_of_le_of_ne (le_of_not_gt hlt_anc) (Ne.symm hanc_r)
            constructor
            · rintro (⟨rfl, _⟩ | ⟨har, _, _⟩ | ⟨_, hrt, _⟩)
              · exact absurd rfl hanc_r
              · exact absurd (lt_trans hr_lt_anc har) (lt_irrefl _)
              · exact absurd (lt_trans hlt_tgt hrt) (lt_irrefl _)
            · intro hall
              exfalso
              have hr_xs : r ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inr List.mem_cons_self
              have hr_min : min anc target ≤ r := le_trans (min_le_right _ _) hlt_tgt.le
              have hr_max : r ≤ max anc target := le_trans hr_lt_anc.le (le_max_left _ _)
              have hlt := hall r hr_xs hr_min hr_max (Ne.symm hanc_r)
              rw [hpos_r, hpos_anc] at hlt
              have := posIn_lt_length hanc_ys
              omega
          · have hr_lt_anc : r < anc := lt_of_le_of_ne (le_of_not_gt hlt_anc) (Ne.symm hanc_r)
            have hr_lt_tgt : r < target := lt_of_le_of_ne (le_of_not_gt hlt_tgt) (Ne.symm htarget_r)
            have hanc_f : anc ∈ ys.filter (r < ·) :=
              List.mem_filter.mpr ⟨hanc_ys, decide_eq_true hr_lt_anc⟩
            have htgt_f : target ∈ ys.filter (r < ·) :=
              List.mem_filter.mpr ⟨htarget_ys, decide_eq_true hr_lt_tgt⟩
            have ih := isStrictAncestor_fromList_iff_posIn m (ys.filter (r < ·))
              (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _)
              hanc_f htgt_f hne
            have hright : IsStrictAncestor (.node r (BinarySearchTree.fromList (ys.filter (· < r)))
                (BinarySearchTree.fromList (ys.filter (r < ·)))) anc target ↔
                IsStrictAncestor (BinarySearchTree.fromList (ys.filter (r < ·))) anc target := by
              constructor
              · rintro (⟨rfl, _⟩ | ⟨har, _, _⟩ | ⟨_, _, h⟩)
                · exact absurd rfl hanc_r
                · exact absurd (lt_trans hr_lt_anc har) (lt_irrefl _)
                · exact h
              · intro h; right; right; exact ⟨hr_lt_anc, hr_lt_tgt, h⟩
            rw [hright, ih]
            constructor
            · intro hall z hz hz_min hz_max hzne
              rw [hys, List.mem_append, List.mem_singleton] at hz
              rcases hz with hzys | rfl
              · have hrz : r < z := lt_of_lt_of_le (lt_min hr_lt_anc hr_lt_tgt) hz_min
                have hzf : z ∈ ys.filter (r < ·) :=
                  List.mem_filter.mpr ⟨hzys, decide_eq_true hrz⟩
                rw [hys, posIn_append_left hzys, posIn_append_left hanc_ys]
                exact (posIn_filter_lt_iff (r < ·) hzf hanc_f).mp (hall z hzf hz_min hz_max hzne)
              · exact absurd (lt_of_lt_of_le (lt_min hr_lt_anc hr_lt_tgt) hz_min) (lt_irrefl _)
            · intro hall z hzf hz_min hz_max hzne
              have hzys : z ∈ ys := (List.mem_filter.mp hzf).1
              have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hzys
              have h1 := hall z hz_xs hz_min hz_max hzne
              rw [hys, posIn_append_left hzys, posIn_append_left hanc_ys] at h1
              exact (posIn_filter_lt_iff (r < ·) hzf hanc_f).mpr h1

/-- Combinatorial orbit-counting lemma for the `argmax` over a nonempty subset `S : Finset (Fin n)`:
exactly `n! / S.card` permutations `σ : Equiv.Perm (Fin n)` place `i ∈ S` strictly after every other
element of `S` in `List.ofFn σ`. -/
theorem card_perm_argmax_eq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ m ∈ S, m ≠ i → σ.symm m < σ.symm i).card * S.card = Nat.factorial n := by
  classical
  let W : Fin n → Finset (Equiv.Perm (Fin n)) := fun j =>
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ m ∈ S, m ≠ j → σ.symm m < σ.symm j
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) W := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσa hσb
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hσa hσb
    have h1 := hσa b hb hab.symm
    have h2 := hσb a ha hab
    exact lt_irrefl _ (lt_trans h1 h2)
  have huniv : S.biUnion W = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hne : (S.image σ.symm).Nonempty := ⟨σ.symm i, Finset.mem_image_of_mem _ hi⟩
    let M := (S.image σ.symm).max' hne
    have hM_mem : M ∈ S.image σ.symm := Finset.max'_mem (S.image σ.symm) hne
    have hM_max : ∀ x ∈ S.image σ.symm, x ≤ M := fun x hx => Finset.le_max' (S.image σ.symm) x hx
    obtain ⟨j, hjS, hjM⟩ := Finset.mem_image.mp hM_mem
    refine ⟨j, hjS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm hne_m => ?_⟩⟩
    have hle : σ.symm m ≤ σ.symm j := by
      rw [hjM]
      exact hM_max (σ.symm m) (Finset.mem_image_of_mem _ hm)
    exact lt_of_le_of_ne hle fun h => hne_m (σ.symm.injective h)
  have hequi : ∀ j ∈ S, (W j).card = (W i).card := by
    intro j hj
    have hms : ∀ (φ σ : Equiv.Perm (Fin n)) (x : Fin n), (φ * σ).symm x = σ.symm (φ.symm x) :=
      fun _ _ _ => rfl
    have hsw : ∀ (u v : Fin n) (x : Fin n), (Equiv.swap u v).symm x = Equiv.swap u v x :=
      fun _ _ _ => rfl
    refine Finset.card_bij (fun σ _ => Equiv.swap i j * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro m hm hmi
      rw [hms, hms, hsw, hsw, Equiv.swap_apply_left]
      by_cases hmj : m = j
      · subst hmj; rw [Equiv.swap_apply_right]; exact hσ i hi hmi.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]; exact hσ m hm hmj
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      refine ⟨Equiv.swap i j * τ, ?_, ?_⟩
      · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        intro m hm hmj
        rw [hms, hms, hsw, hsw, Equiv.swap_apply_right]
        by_cases hmi : m = i
        · subst hmi; rw [Equiv.swap_apply_left]; exact hτ j hj hmj.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]; exact hτ m hm hmi
      · simp [← mul_assoc]
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = ∑ j ∈ S, (W j).card := by
    rw [← huniv, Finset.card_biUnion hdisj]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [Finset.sum_congr rfl hequi, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

/-- Combinatorial orbit-counting lemma for the ordered top-2 pair `(a, b)` in a subset
`S : Finset (Fin n)`: exactly `n! / (S.card * (S.card - 1))` permutations place `a` last among `S`
and `b` second-to-last among `S`. -/
theorem card_perm_top2_eq {n : ℕ} (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      (∀ m ∈ S, m ≠ a → σ.symm m < σ.symm a) ∧
      (∀ m ∈ S, m ≠ a → m ≠ b → σ.symm m < σ.symm b)).card * (S.card * (S.card - 1)) =
      Nat.factorial n := by
  classical
  let W2 : Fin n × Fin n → Finset (Equiv.Perm (Fin n)) := fun p =>
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      (∀ m ∈ S, m ≠ p.1 → σ.symm m < σ.symm p.1) ∧
      (∀ m ∈ S, m ≠ p.1 → m ≠ p.2 → σ.symm m < σ.symm p.2)
  have hdisj : Set.PairwiseDisjoint (S.offDiag : Set (Fin n × Fin n)) W2 := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσp hσq
    simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at hσp hσq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
      have hlt1 := hσp.2 q.2 hq.2.1 (h1 ▸ hq.2.2.symm) h2.symm
      have hlt2 := hσq.2 p.2 hp.2.1 (h1.symm ▸ hp.2.2.symm) h2
      exact lt_irrefl _ (lt_trans hlt1 hlt2)
    · have hlt1 := hσp.1 q.1 hq.1 (Ne.symm h1)
      have hlt2 := hσq.1 p.1 hp.1 h1
      exact lt_irrefl _ (lt_trans hlt1 hlt2)
  have huniv : S.offDiag.biUnion W2 = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hne1 : (S.image σ.symm).Nonempty := ⟨σ.symm a, Finset.mem_image_of_mem _ ha⟩
    have hmax1_mem := Finset.max'_mem (S.image σ.symm) hne1
    obtain ⟨a', ha'S, ha'eq⟩ := Finset.mem_image.mp hmax1_mem
    let S' := S.erase a'
    have hneS' : S'.Nonempty := by
      by_cases hba' : b = a'
      · exact ⟨a, Finset.mem_erase.mpr ⟨fun h => hab (h.trans hba'.symm), ha⟩⟩
      · exact ⟨b, Finset.mem_erase.mpr ⟨hba', hb⟩⟩
    have hne2 : (S'.image σ.symm).Nonempty := hneS'.image _
    have hmax2_mem := Finset.max'_mem (S'.image σ.symm) hne2
    obtain ⟨b', hb'S', hb'eq⟩ := Finset.mem_image.mp hmax2_mem
    have hb'S : b' ∈ S := (Finset.mem_erase.mp hb'S').2
    have ha'b' : a' ≠ b' := (Finset.mem_erase.mp hb'S').1.symm
    refine ⟨(a', b'), Finset.mem_offDiag.mpr ⟨ha'S, hb'S, ha'b'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro m hm hma'
      have hle : σ.symm m ≤ σ.symm a' := by
        rw [ha'eq]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm)
      exact lt_of_le_of_ne hle fun h => hma' (σ.symm.injective h)
    · intro m hm hma' hmb'
      have hm' : m ∈ S' := Finset.mem_erase.mpr ⟨hma', hm⟩
      have hle : σ.symm m ≤ σ.symm b' := by
        rw [hb'eq]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hm')
      exact lt_of_le_of_ne hle fun h => hmb' (σ.symm.injective h)
  have hequi : ∀ p ∈ S.offDiag, (W2 p).card = (W2 (a, b)).card := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rcases p with ⟨a', b'⟩
    have ha' : a' ∈ S := hp.1
    have hb' : b' ∈ S := hp.2.1
    have ha'b' : a' ≠ b' := hp.2.2
    let e₁ : Equiv.Perm (Fin n) := Equiv.swap a a'
    let e₂ : Equiv.Perm (Fin n) := Equiv.swap (e₁ b) b'
    let φ : Equiv.Perm (Fin n) := e₂ * e₁
    have hφa : φ a = a' := by
      change e₂ (e₁ a) = a'
      have he1a : e₁ a = a' := Equiv.swap_apply_left a a'
      have he1b_ne : e₁ b ≠ a' := by rw [← he1a]; exact e₁.injective.ne hab.symm
      rw [he1a]; exact Equiv.swap_apply_of_ne_of_ne he1b_ne.symm ha'b'
    have hφb : φ b = b' := Equiv.swap_apply_left (e₁ b) b'
    have hφS : ∀ m, m ∈ S ↔ φ m ∈ S := by
      intro m
      have he1S : ∀ x, x ∈ S ↔ e₁ x ∈ S := fun x => by
        dsimp only [e₁]
        by_cases hxa : x = a
        · subst hxa; rw [Equiv.swap_apply_left]; exact ⟨fun _ => ha', fun _ => ha⟩
        · by_cases hxa' : x = a'
          · subst hxa'; rw [Equiv.swap_apply_right]; exact ⟨fun _ => ha, fun _ => ha'⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxa']
      have he1bS : e₁ b ∈ S := (he1S b).mp hb
      have he2S : ∀ x, x ∈ S ↔ e₂ x ∈ S := fun x => by
        dsimp only [e₂]
        by_cases hx1 : x = e₁ b
        · subst hx1; rw [Equiv.swap_apply_left]; exact ⟨fun _ => hb', fun _ => he1bS⟩
        · by_cases hx2 : x = b'
          · subst hx2; rw [Equiv.swap_apply_right]; exact ⟨fun _ => he1bS, fun _ => hb'⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      exact (he1S m).trans (he2S (e₁ m))
    have hconj_l : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n), (φ⁻¹ * σ).symm x = σ.symm (φ x) :=
      fun _ _ => rfl
    have hconj_r : ∀ (τ : Equiv.Perm (Fin n)) (x : Fin n), (φ * τ).symm x = τ.symm (φ.symm x) :=
      fun _ _ => rfl
    refine Finset.card_bij (fun σ _ => φ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      constructor
      · intro m hm hma
        rw [hconj_l, hconj_l, hφa]
        exact hσ.1 (φ m) ((hφS m).mp hm) (fun h => hma (φ.injective (h.trans hφa.symm)))
      · intro m hm hma hmb
        rw [hconj_l, hconj_l, hφb]
        exact hσ.2 (φ m) ((hφS m).mp hm) (fun h => hma (φ.injective (h.trans hφa.symm)))
          (fun h => hmb (φ.injective (h.trans hφb.symm)))
    · intro σ₁ _ σ₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      refine ⟨φ * τ, ?_, by simp [← mul_assoc]⟩
      simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      have hφ_sym_a' : φ.symm a' = a := by rw [← hφa]; exact φ.symm_apply_apply a
      have hφ_sym_b' : φ.symm b' = b := by rw [← hφb]; exact φ.symm_apply_apply b
      have hm' : ∀ m ∈ S, φ.symm m ∈ S := fun m hm =>
        (hφS (φ.symm m)).mpr (by simpa using hm)
      have hnea : ∀ m, m ≠ a' → φ.symm m ≠ a := fun m hma' h =>
        hma' (by rw [← hφa, ← h, φ.apply_symm_apply])
      have hneb : ∀ m, m ≠ b' → φ.symm m ≠ b := fun m hmb' h =>
        hmb' (by rw [← hφb, ← h, φ.apply_symm_apply])
      exact ⟨fun m hm hma' => by rw [hconj_r, hconj_r, hφ_sym_a']; exact hτ.1 _ (hm' m hm) (hnea m hma'),
        fun m hm hma' hmb' => by
          rw [hconj_r, hconj_r, hφ_sym_b']; exact hτ.2 _ (hm' m hm) (hnea m hma') (hneb m hmb')⟩
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = ∑ p ∈ S.offDiag, (W2 p).card := by
    rw [← huniv, Finset.card_biUnion hdisj]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [Finset.sum_congr rfl hequi, Finset.sum_const, smul_eq_mul, Finset.offDiag_card, mul_comm] at hsum
  have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
    simpa [mul_one] using (Nat.mul_sub_left_distrib S.card S.card 1).symm
  rw [hmul] at hsum
  exact hsum.symm

/-- **Seidel–Aragon '96 Ancestor Lemma (`seidelAragon96_ancestor_lemma`):**
Over uniformly random permutations `σ : Equiv.Perm (Fin n)` of strictly increasing keys
`keys : Fin n → κ`, the probability that `keys i` is a strict ancestor of `keys k` (for `i ≠ k`)
is `1 / (|i.val - k.val| + 1)`. -/
theorem seidelAragon96_ancestor_lemma {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (hkeys : StrictMono keys) {i k : Fin n} (hik : i ≠ k) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        IsStrictAncestor (BinarySearchTree.fromList (List.ofFn (fun p => keys (σ p))))
          (keys i) (keys k)).card : ℚ) / (Nat.factorial n : ℚ) =
      (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) : ℚ) + 1) := by
  let S : Finset (Fin n) := Finset.Icc (min i k) (max i k)
  have hiS : i ∈ S := Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
  have hcard : S.card = Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) + 1 := by
    have hIcc : S = Finset.Icc (min i k) (max i k) := rfl
    have hfin : (Finset.Icc (min i k) (max i k)).card = (max i k).val + 1 - (min i k).val :=
      Fin.card_Icc (min i k) (max i k)
    rw [hIcc, hfin]
    have hmin_le : (min i k).val ≤ (max i k).val := Fin.le_def.mp min_le_max
    rcases le_total i k with hle | hle
    · have hmin : (min i k).val = i.val := by simp [min_eq_left hle]
      have hmax : (max i k).val = k.val := by simp [max_eq_right hle]
      rw [hmin, hmax]
      omega
    · have hmin : (min i k).val = k.val := by simp [min_eq_right hle]
      have hmax : (max i k).val = i.val := by simp [max_eq_left hle]
      rw [hmin, hmax]
      omega
  have hfilter : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      IsStrictAncestor (BinarySearchTree.fromList (List.ofFn (fun p => keys (σ p))))
        (keys i) (keys k)) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ∀ m ∈ S, m ≠ i → σ.symm m < σ.symm i) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let xs := List.ofFn (fun p => keys (σ p))
    have hnodup : xs.Nodup := (List.nodup_ofFn).mpr (hkeys.injective.comp σ.injective)
    have hi_xs : keys i ∈ xs := by
      simp only [xs, List.mem_ofFn]
      exact ⟨σ.symm i, by simp⟩
    have hk_xs : keys k ∈ xs := by
      simp only [xs, List.mem_ofFn]
      exact ⟨σ.symm k, by simp⟩
    have hne_key : keys i ≠ keys k := hkeys.injective.ne hik
    rw [isStrictAncestor_fromList_iff_posIn xs.length xs le_rfl hnodup hi_xs hk_xs hne_key]
    constructor
    · intro hall m hmS hmi
      have hm_xs : keys m ∈ xs := by
        simp only [xs, List.mem_ofFn]
        exact ⟨σ.symm m, by simp⟩
      have hm_int := Finset.mem_Icc.mp hmS
      have hmin_k : min (keys i) (keys k) ≤ keys m := by
        rcases le_total i k with hle | hle
        · rw [min_eq_left (hkeys.monotone hle)]
          exact hkeys.monotone (by rw [min_eq_left hle] at hm_int; exact hm_int.1)
        · rw [min_eq_right (hkeys.monotone hle)]
          exact hkeys.monotone (by rw [min_eq_right hle] at hm_int; exact hm_int.1)
      have hmax_k : keys m ≤ max (keys i) (keys k) := by
        rcases le_total i k with hle | hle
        · rw [max_eq_right (hkeys.monotone hle)]
          exact hkeys.monotone (by rw [max_eq_right hle] at hm_int; exact hm_int.2)
        · rw [max_eq_left (hkeys.monotone hle)]
          exact hkeys.monotone (by rw [max_eq_left hle] at hm_int; exact hm_int.2)
      have hpos := hall (keys m) hm_xs hmin_k hmax_k (hkeys.injective.ne hmi)
      rwa [posIn_ofFn_perm keys hkeys σ m, posIn_ofFn_perm keys hkeys σ i] at hpos
    · intro hall z hz hzmin hzmax hzne
      simp only [xs, List.mem_ofFn] at hz
      obtain ⟨p, rfl⟩ := hz
      let m := σ p
      have hmS : m ∈ S := by
        rw [Finset.mem_Icc]
        have h1 : min i k ≤ m := by
          rcases le_total i k with hle | hle
          · rw [min_eq_left hle]; rw [min_eq_left (hkeys.monotone hle)] at hzmin; exact hkeys.le_iff_le.mp hzmin
          · rw [min_eq_right hle]; rw [min_eq_right (hkeys.monotone hle)] at hzmin; exact hkeys.le_iff_le.mp hzmin
        have h2 : m ≤ max i k := by
          rcases le_total i k with hle | hle
          · rw [max_eq_right hle]; rw [max_eq_right (hkeys.monotone hle)] at hzmax; exact hkeys.le_iff_le.mp hzmax
          · rw [max_eq_left hle]; rw [max_eq_left (hkeys.monotone hle)] at hzmax; exact hkeys.le_iff_le.mp hzmax
        exact ⟨h1, h2⟩
      have hmi : m ≠ i := fun h => hzne (congrArg keys h)
      have hpos := hall m hmS hmi
      rwa [posIn_ofFn_perm keys hkeys σ m, posIn_ofFn_perm keys hkeys σ i]
  rw [hfilter]
  have hcnt := card_perm_argmax_eq S i hiS
  have hfact_pos : (0 : ℚ) < (Nat.factorial n : ℚ) := by
    exact_mod_cast Nat.factorial_pos n
  have hsc_pos : (0 : ℚ) < (S.card : ℚ) := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
    exact_mod_cast this
  have hcnt_q : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ m ∈ S, m ≠ i → σ.symm m < σ.symm i).card : ℚ) * (S.card : ℚ) = (Nat.factorial n : ℚ) := by
    exact_mod_cast hcnt
  have hcard_q : (S.card : ℚ) = (Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) : ℚ) + 1 := by
    exact_mod_cast hcard
  rw [← hcard_q]
  field_simp [hfact_pos.ne', hsc_pos.ne']
  linarith

/-- Sum of left-distance reciprocals `∑_{j=0}^{k-1} 1 / (k - j + 1) = harmonic (k + 1) - 1`. -/
theorem sum_range_sub_inv :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 : ℚ) / (((k - j : ℕ) : ℚ) + 1)) = harmonic (k + 1) - 1
  | 0 => by simp [harmonic_succ, harmonic_zero]
  | k + 1 => by
      rw [Finset.sum_range_succ']
      have ih := sum_range_sub_inv k
      have hshift : (∑ x ∈ Finset.range k, (1 : ℚ) / (((k + 1 - (x + 1) : ℕ) : ℚ) + 1)) =
          ∑ j ∈ Finset.range k, (1 : ℚ) / (((k - j : ℕ) : ℚ) + 1) :=
        Finset.sum_congr rfl fun j _ => by simp [Nat.succ_sub_succ_eq_sub]
      rw [hshift, ih, Nat.sub_zero, show harmonic (k + 1 + 1) = harmonic (k + 1) + (↑(k + 1 + 1) : ℚ)⁻¹
        from harmonic_succ (k + 1)]
      push_cast; ring

/-- Sum of right-distance reciprocals `∑_{d=0}^{m-1} 1 / (d + 2) = harmonic (m + 1) - 1`. -/
theorem sum_range_add_inv :
    ∀ m : ℕ, (∑ d ∈ Finset.range m, (1 : ℚ) / ((d : ℚ) + 2)) = harmonic (m + 1) - 1
  | 0 => by simp [harmonic_succ, harmonic_zero]
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_add_inv m,
        show harmonic (m + 1 + 1) = harmonic (m + 1) + (↑(m + 1 + 1) : ℚ)⁻¹ from harmonic_succ (m + 1)]
      push_cast; ring

/-- Telescoping rotation sum `∑_{d=0}^{m-1} 1 / ((d + 2)(d + 1)) = 1 - 1 / (m + 1)`. -/
theorem sum_telescoping_rot :
    ∀ m : ℕ, (∑ d ∈ Finset.range m, (1 : ℚ) / (((d : ℚ) + 2) * ((d : ℚ) + 1))) =
      1 - 1 / ((m : ℚ) + 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_telescoping_rot m]
      have hterm : (1 : ℚ) / (((m : ℚ) + 2) * ((m : ℚ) + 1)) =
          1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 2) := by
        have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have h2 : (m : ℚ) + 2 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      rw [show ((m + 1 : ℕ) : ℚ) + 1 = (m : ℚ) + 2 by push_cast; ring]
      linarith

/-- Exact Seidel–Aragon harmonic identity summing `1 / (|i.val - k.val| + 1)` over all `i ≠ k`
in `Fin n`: `H_{k.val + 1} + H_{n - k.val} - 2`. -/
theorem sum_ancestor_prob_eq_harmonic {n : ℕ} (k : Fin n) :
    (∑ i ∈ Finset.univ.erase k,
      (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) : ℚ) + 1)) =
      harmonic (k.val + 1) + harmonic (n - k.val) - 2 := by
  have hsplit : Finset.univ.erase k =
      (Finset.univ.filter (· < k)) ∪ (Finset.univ.filter (k < ·)) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_union,
      Finset.mem_filter]
    exact ne_iff_lt_or_gt (a := i) (b := k)
  have hdisj : Disjoint (Finset.univ.filter (· < k)) (Finset.univ.filter (k < ·)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_irrefl _ (lt_trans h1 h2)
  rw [hsplit, Finset.sum_union hdisj]
  have hL : (∑ i ∈ Finset.univ.filter (· < k),
      (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) : ℚ) + 1)) =
      harmonic (k.val + 1) - 1 := by
    rw [← sum_range_sub_inv k.val]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
    · intro _ _ _ _ h; exact Fin.ext h
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨j, lt_trans hj k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : i.val < k.val := hi
      rw [show Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) = k.val - i.val by omega]
  have hR : (∑ i ∈ Finset.univ.filter (k < ·),
      (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) : ℚ) + 1)) =
      harmonic (n - k.val) - 1 := by
    have hnk : (n - 1 - k.val) + 1 = n - k.val := by have := k.isLt; omega
    rw [← hnk, ← sum_range_add_inv (n - 1 - k.val)]
    refine Finset.sum_bij (fun i _ => i.val - k.val - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]; have := i.isLt; have : k.val < i.val := hi; omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have : k.val < i₁.val := hi₁; have : k.val < i₂.val := hi₂; exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_range] at hd
      have hk := k.isLt
      refine ⟨⟨k.val + 1 + d, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change k.val < k.val + 1 + d; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : k.val < i.val := hi
      rw [show Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) = i.val - k.val by omega]
      rw [show ((i.val - k.val : ℕ) : ℚ) + 1 = ((i.val - k.val - 1 : ℕ) : ℚ) + 2 by
        have : i.val - k.val = (i.val - k.val - 1) + 1 := by omega
        rw [this]; push_cast; ring]
  rw [hL, hR]; ring

/-- Helper equating a rational finite expectation `(∑ x, f x) / n! = q` (with `0 ≤ q`) to an
`ENNReal` sum `((n! : ℝ≥0∞)⁻¹ * ∑ x, (f x : ℝ≥0∞)) = ENNReal.ofReal (q : ℝ)`. -/
theorem ennreal_avg_eq_ofReal_rat {α : Type*} (s : Finset α) (f : α → ℕ)
    (den : ℕ) (hden : 0 < den) (q : ℚ) (hq : 0 ≤ q)
    (havg : (∑ x ∈ s, (f x : ℚ)) / (den : ℚ) = q) :
    (den : ℝ≥0∞)⁻¹ * (∑ x ∈ s, ((f x : ℕ) : ℝ≥0∞)) = ENNReal.ofReal (q : ℝ) := by
  have hsum_q : (∑ x ∈ s, (f x : ℚ)) = q * (den : ℚ) :=
    (div_eq_iff (by exact_mod_cast hden.ne')).mp havg
  have hsum_r : (∑ x ∈ s, ((f x : ℕ) : ℝ)) = (q : ℝ) * (den : ℝ) := by
    simpa using congrArg (fun x : ℚ => (x : ℝ)) hsum_q
  have hsum_enn : (∑ x ∈ s, ((f x : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((q : ℝ) * (den : ℝ)) := by
    rw [← hsum_r, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    simp
  rw [hsum_enn, ENNReal.ofReal_mul (by exact_mod_cast hq)]
  have hden_enn : ENNReal.ofReal (den : ℝ) = (den : ℝ≥0∞) := by simp
  rw [hden_enn, mul_comm (ENNReal.ofReal (q : ℝ)) (den : ℝ≥0∞), ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hden.ne') (by simp), one_mul]

/-- Helper equating a reindexed `List.ofFn` over `Equiv.Perm (Fin (List.ofFn keys).length)`
with `List.ofFn fun p => keys (τ p)` under `Equiv.permCongr (finCongr List.length_ofFn)`. -/
theorem list_ofFn_get_permCongr {κ : Type*} {n : ℕ} (keys : Fin n → κ)
    (σ : Equiv.Perm (Fin (List.ofFn keys).length)) :
    (List.ofFn fun p => (List.ofFn keys).get (σ p)) =
      List.ofFn fun p => keys ((Equiv.permCongr (finCongr List.length_ofFn) σ) p) := by
  refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn, List.get_eq_getElem, List.getElem_ofFn]
  refine congrArg keys (Fin.ext ?_)
  simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  exact congrArg (fun p => (σ p).val) (Fin.ext rfl)

/-- **Expected Edge Depth under `uniformPermutation` (`uniformPermutation_expected_edgeDepth`):**
for `n ≥ 1` and strictly increasing `keys : Fin n → κ`, the expected edge depth of `keys k`
in `BinarySearchTree.fromList` under `uniformPermutation (List.ofFn keys)` equals
`H_{k.val + 1} + H_{n - k.val} - 2` (equivalently `H_r + H_{n - r + 1} - 2` in 1-based rank
`r = k.val + 1`). -/
theorem uniformPermutation_expected_edgeDepth {κ : Type*} [LinearOrder κ]
    {n : ℕ} (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys) (k : Fin n) :
    TimeM.expectedTime
        (fun xs => ({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) =
      ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) := by
  let _ := hn
  rw [TimeM.expectedTime_uniformPermutation]
  let lenEq : (List.ofFn keys).length = n := List.length_ofFn
  let e : Equiv.Perm (Fin (List.ofFn keys).length) ≃ Equiv.Perm (Fin n) :=
    Equiv.permCongr (finCongr lenEq)
  have hsum_reindex : (∑ σ : Equiv.Perm (Fin (List.ofFn keys).length),
      ((edgeDepth (keys k) (BinarySearchTree.fromList
        (List.ofFn fun p => (List.ofFn keys).get (σ p))) : ℕ) : ℝ≥0∞)) =
      ∑ τ : Equiv.Perm (Fin n),
        ((edgeDepth (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℕ) : ℝ≥0∞) := by
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [list_ofFn_get_permCongr keys σ]
  rw [hsum_reindex, lenEq]
  have havg_q : (∑ τ : Equiv.Perm (Fin n),
      ((edgeDepth (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℕ) : ℚ)) /
      (Nat.factorial n : ℚ) = harmonic (k.val + 1) + harmonic (n - k.val) - 2 := by
    have hcard_eq : ∀ τ : Equiv.Perm (Fin n),
        edgeDepth (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) =
          (Finset.univ.filter fun i : Fin n =>
            IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
              (keys i) (keys k)).card := by
      intro τ
      let T := BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))
      have hord := BinarySearchTree.ordered_fromList (List.ofFn fun p => keys (τ p))
      have hsub : ∀ x, x ∈ T → ∃ i : Fin n, keys i = x := by
        intro x hx
        rw [BinarySearchTree.mem_fromList, List.mem_ofFn] at hx
        obtain ⟨p, rfl⟩ := hx; exact ⟨τ p, rfl⟩
      have hk_in : keys k ∈ T := by
        rw [BinarySearchTree.mem_fromList, List.mem_ofFn]; exact ⟨τ.symm k, by simp⟩
      exact edgeDepth_eq_card_strictAncestors keys hkeys hord hsub hk_in
    simp_rw [hcard_eq]
    have hsplit_sum : ∀ τ : Equiv.Perm (Fin n),
        ((Finset.univ.filter fun i : Fin n =>
          IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys k)).card : ℚ) =
        ∑ i ∈ Finset.univ.erase k,
          if IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys k) then (1 : ℚ) else 0 := by
      intro τ
      rw [← Finset.sum_filter]
      have hfilter_sub : (Finset.univ.filter fun i : Fin n =>
          IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys k)) =
          ((Finset.univ.erase k).filter fun i : Fin n =>
            IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
              (keys i) (keys k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
        exact ⟨fun h => ⟨fun heq => ne_of_isStrictAncestor
          (BinarySearchTree.ordered_fromList _) h (congrArg keys heq), h⟩, fun h => h.2⟩
      rw [hfilter_sub]; simp
    simp_rw [hsplit_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ i ∈ Finset.univ.erase k,
        (∑ τ : Equiv.Perm (Fin n),
          if IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys k) then (1 : ℚ) else 0) / (Nat.factorial n : ℚ) =
        (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (k.val : ℤ)) : ℚ) + 1) := by
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hsum_c : (∑ τ : Equiv.Perm (Fin n),
          if IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys k) then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
            IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
              (keys i) (keys k)).card : ℚ) := by simp
      rw [hsum_c]
      exact seidelAragon96_ancestor_lemma keys hkeys hik
    rw [Finset.sum_congr rfl hterm]
    exact sum_ancestor_prob_eq_harmonic k
  have harmonic_ge_one : ∀ m : ℕ, 1 ≤ m → (1 : ℚ) ≤ harmonic m := by
    intro m hm
    induction m with
    | zero => simp at hm
    | succ d ih =>
        cases d with
        | zero => simp [harmonic_succ, harmonic_zero]
        | succ j =>
            have hih := ih (by omega)
            rw [harmonic_succ]
            have : (0 : ℚ) ≤ (↑(j + 1 + 1))⁻¹ := by positivity
            linarith
  have h1 : (1 : ℚ) ≤ harmonic (k.val + 1) := harmonic_ge_one (k.val + 1) (by omega)
  have h2 : (1 : ℚ) ≤ harmonic (n - k.val) := harmonic_ge_one (n - k.val) (by have := k.isLt; omega)
  have hq_nn : 0 ≤ harmonic (k.val + 1) + harmonic (n - k.val) - 2 := by linarith
  exact ennreal_avg_eq_ofReal_rat Finset.univ _ (Nat.factorial n) (Nat.factorial_pos n) _ hq_nn havg_q

/-- Exact comparison between `nodeDepth` (vertices on path) and `edgeDepth` (edges on path)
for any present key in an ordered BST: `nodeDepth key t = edgeDepth key t + 1`. -/
theorem nodeDepth_eq_edgeDepth_add_one {κ : Type*} [LinearOrder κ] {key : κ} :
    ∀ {t : BinaryTree κ}, BinarySearchTree.Ordered t → key ∈ t →
      nodeDepth key t = edgeDepth key t + 1
  | .nil, _, hk => False.elim hk
  | .node r l ri, ht, hk => by
      rcases ht with ⟨hl, hr, hal, har⟩
      dsimp only [nodeDepth, edgeDepth]
      by_cases h1 : key < r
      · have hkl : key ∈ l := by
          rcases hk with h | rfl | h
          · exact h
          · exact absurd h1 (lt_irrefl _)
          · exact absurd (lt_trans h1 ((BinarySearchTree.all_iff_forall_mem.mp har) key h))
              (lt_irrefl _)
        simp only [h1, ↓reduceIte]
        rw [nodeDepth_eq_edgeDepth_add_one hl hkl]
      · by_cases h2 : r < key
        · have hkr : key ∈ ri := by
            rcases hk with h | rfl | h
            · exact absurd (lt_trans ((BinarySearchTree.all_iff_forall_mem.mp hal) key h) h2)
                (lt_irrefl _)
            · exact absurd h2 (lt_irrefl _)
            · exact h
          simp only [h1, h2, ↓reduceIte]
          rw [nodeDepth_eq_edgeDepth_add_one hr hkr]
        · simp [h1, h2]

/-- **Right-Spine Length Characterization on `BinarySearchTree.fromList`:**
for any duplicate-free list `xs` of keys drawn from `keys : Fin n → κ`, `rightSpineLenBT (fromList xs)`
equals the number of keys `keys i ∈ xs` that appear after every larger key `z > keys i` in `xs`. -/
theorem rightSpineLenBT_fromList_eq_card {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (hkeys : StrictMono keys) :
    ∀ (m : ℕ) (xs : List κ), xs.length ≤ m → xs.Nodup →
      (∀ z ∈ xs, ∃ i : Fin n, keys i = z) →
      rightSpineLenBT (BinarySearchTree.fromList xs) =
        (Finset.univ.filter fun i : Fin n =>
          keys i ∈ xs ∧ ∀ z ∈ xs, keys i < z → posIn z xs < posIn (keys i) xs).card
  | _, [], _, _, _ => by simp [BinarySearchTree.fromList, rightSpineLenBT]
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | m + 1, x :: xs, hlen, hnodup, hsub => by
      classical
      have hne_nil : x :: xs ≠ [] := List.cons_ne_nil x xs
      let r := (x :: xs).getLast hne_nil
      have hr_mem : r ∈ x :: xs := List.getLast_mem hne_nil
      obtain ⟨ir, hir⟩ := hsub r hr_mem
      have hdrop : ∃ ys : List κ, x :: xs = ys ++ [r] :=
        ⟨(x :: xs).dropLast, (List.dropLast_append_getLast hne_nil).symm⟩
      rcases hdrop with ⟨ys, hys⟩
      have hnodup' : (ys ++ [r]).Nodup := hys ▸ hnodup
      have hys_nodup : ys.Nodup := (List.nodup_append.mp hnodup').1
      have hr_not_ys : r ∉ ys := fun h =>
        (List.nodup_append.mp hnodup').2.2 r h r List.mem_cons_self rfl
      have hne_ys : ∀ y ∈ ys, y ≠ r := fun y hy heq => hr_not_ys (heq ▸ hy)
      have hfrom := BinarySearchTree.insert_filter_root r ys hne_ys
      rw [← hys] at hfrom
      have hys_len : ys.length ≤ m := by
        have : (x :: xs).length = ys.length + 1 := by simp [hys]
        omega
      have hsub_f : ∀ z ∈ ys.filter (r < ·), ∃ i : Fin n, keys i = z := fun z hz =>
        hsub z (by rw [hys, List.mem_append]; exact Or.inl (List.mem_filter.mp hz).1)
      have ih := rightSpineLenBT_fromList_eq_card keys hkeys m (ys.filter (r < ·))
        (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _) hsub_f
      rw [hfrom, rightSpineLenBT, ih]
      have hpos_r : posIn r (x :: xs) = ys.length := by
        rw [hys]; exact posIn_append_right_singleton hr_not_ys
      have hset : (Finset.univ.filter fun i : Fin n =>
          keys i ∈ x :: xs ∧ ∀ z ∈ x :: xs, keys i < z → posIn z (x :: xs) < posIn (keys i) (x :: xs)) =
          insert ir (Finset.univ.filter fun i : Fin n =>
            keys i ∈ ys.filter (r < ·) ∧
              ∀ z ∈ ys.filter (r < ·), keys i < z →
                posIn z (ys.filter (r < ·)) < posIn (keys i) (ys.filter (r < ·))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨hi_xs, hall⟩
          by_cases hir_eq : i = ir
          · left; exact hir_eq
          · right
            have hi_ne : keys i ≠ r := fun h => hir_eq (hkeys.injective (h.trans hir.symm))
            have hi_ys : keys i ∈ ys := by
              rw [hys, List.mem_append, List.mem_singleton] at hi_xs
              exact hi_xs.resolve_right hi_ne
            have hi_gt : r < keys i := by
              by_contra hle
              have hlt : keys i < r := lt_of_le_of_ne (le_of_not_gt hle) hi_ne
              have hpos := hall r hr_mem hlt
              rw [hpos_r, hys, posIn_append_left hi_ys] at hpos
              have := posIn_lt_length hi_ys
              omega
            refine ⟨⟨hi_ys, hi_gt⟩, fun z ⟨hz_ys, hz_gt⟩ hiz => ?_⟩
            have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
            have h1 := hall z hz_xs hiz
            rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at h1
            have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_gt⟩
            have hif : keys i ∈ ys.filter (r < ·) :=
              List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_gt⟩
            exact (posIn_filter_lt_iff (r < ·) hzf hif).mpr h1
        · rintro (rfl | ⟨⟨hi_ys, hi_gt⟩, hall⟩)
          · refine ⟨hir.symm ▸ hr_mem, fun z hz hrz => ?_⟩
            rw [hys, List.mem_append, List.mem_singleton] at hz
            rcases hz with hzys | rfl
            · rw [hir, hpos_r, hys, posIn_append_left hzys]
              exact posIn_lt_length hzys
            · exact absurd (hir ▸ hrz) (lt_irrefl _)
          · refine ⟨by rw [hys, List.mem_append]; exact Or.inl hi_ys, fun z hz hiz => ?_⟩
            rw [hys, List.mem_append, List.mem_singleton] at hz
            rcases hz with hzys | rfl
            · have hz_gt : r < z := lt_trans hi_gt hiz
              have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hzys, decide_eq_true hz_gt⟩
              have hif : keys i ∈ ys.filter (r < ·) :=
                List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_gt⟩
              have h1 := (posIn_filter_lt_iff (r < ·) hzf hif).mp (hall z ⟨hzys, hz_gt⟩ hiz)
              rwa [hys, posIn_append_left hzys, posIn_append_left hi_ys]
            · exact absurd (lt_trans hi_gt hiz) (lt_irrefl _)
      have hir_not : ir ∉ Finset.univ.filter fun i : Fin n =>
          keys i ∈ ys.filter (r < ·) ∧
            ∀ z ∈ ys.filter (r < ·), keys i < z →
              posIn z (ys.filter (r < ·)) < posIn (keys i) (ys.filter (r < ·)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter, decide_eq_true_eq]
        intro h
        rw [hir] at h
        exact lt_irrefl r h.1.2
      rw [hset, Finset.card_insert_of_notMem hir_not, Nat.add_comm]

/-- **Left-Spine Length Characterization on `BinarySearchTree.fromList`:**
for any duplicate-free list `xs` of keys drawn from `keys : Fin n → κ`, `leftSpineLenBT (fromList xs)`
equals the number of keys `keys i ∈ xs` that appear after every smaller key `z < keys i` in `xs`. -/
theorem leftSpineLenBT_fromList_eq_card {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (hkeys : StrictMono keys) :
    ∀ (m : ℕ) (xs : List κ), xs.length ≤ m → xs.Nodup →
      (∀ z ∈ xs, ∃ i : Fin n, keys i = z) →
      leftSpineLenBT (BinarySearchTree.fromList xs) =
        (Finset.univ.filter fun i : Fin n =>
          keys i ∈ xs ∧ ∀ z ∈ xs, z < keys i → posIn z xs < posIn (keys i) xs).card
  | _, [], _, _, _ => by simp [BinarySearchTree.fromList, leftSpineLenBT]
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | m + 1, x :: xs, hlen, hnodup, hsub => by
      classical
      have hne_nil : x :: xs ≠ [] := List.cons_ne_nil x xs
      let r := (x :: xs).getLast hne_nil
      have hr_mem : r ∈ x :: xs := List.getLast_mem hne_nil
      obtain ⟨ir, hir⟩ := hsub r hr_mem
      have hdrop : ∃ ys : List κ, x :: xs = ys ++ [r] :=
        ⟨(x :: xs).dropLast, (List.dropLast_append_getLast hne_nil).symm⟩
      rcases hdrop with ⟨ys, hys⟩
      have hnodup' : (ys ++ [r]).Nodup := hys ▸ hnodup
      have hys_nodup : ys.Nodup := (List.nodup_append.mp hnodup').1
      have hr_not_ys : r ∉ ys := fun h =>
        (List.nodup_append.mp hnodup').2.2 r h r List.mem_cons_self rfl
      have hne_ys : ∀ y ∈ ys, y ≠ r := fun y hy heq => hr_not_ys (heq ▸ hy)
      have hfrom := BinarySearchTree.insert_filter_root r ys hne_ys
      rw [← hys] at hfrom
      have hys_len : ys.length ≤ m := by
        have : (x :: xs).length = ys.length + 1 := by simp [hys]
        omega
      have hsub_f : ∀ z ∈ ys.filter (· < r), ∃ i : Fin n, keys i = z := fun z hz =>
        hsub z (by rw [hys, List.mem_append]; exact Or.inl (List.mem_filter.mp hz).1)
      have ih := leftSpineLenBT_fromList_eq_card keys hkeys m (ys.filter (· < r))
        (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _) hsub_f
      rw [hfrom, leftSpineLenBT, ih]
      have hpos_r : posIn r (x :: xs) = ys.length := by
        rw [hys]; exact posIn_append_right_singleton hr_not_ys
      have hset : (Finset.univ.filter fun i : Fin n =>
          keys i ∈ x :: xs ∧ ∀ z ∈ x :: xs, z < keys i → posIn z (x :: xs) < posIn (keys i) (x :: xs)) =
          insert ir (Finset.univ.filter fun i : Fin n =>
            keys i ∈ ys.filter (· < r) ∧
              ∀ z ∈ ys.filter (· < r), z < keys i →
                posIn z (ys.filter (· < r)) < posIn (keys i) (ys.filter (· < r))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨hi_xs, hall⟩
          by_cases hir_eq : i = ir
          · left; exact hir_eq
          · right
            have hi_ne : keys i ≠ r := fun h => hir_eq (hkeys.injective (h.trans hir.symm))
            have hi_ys : keys i ∈ ys := by
              rw [hys, List.mem_append, List.mem_singleton] at hi_xs
              exact hi_xs.resolve_right hi_ne
            have hi_lt : keys i < r := by
              by_contra hle
              have hgt : r < keys i := lt_of_le_of_ne (le_of_not_gt hle) hi_ne.symm
              have hpos := hall r hr_mem hgt
              rw [hpos_r, hys, posIn_append_left hi_ys] at hpos
              have := posIn_lt_length hi_ys
              omega
            refine ⟨⟨hi_ys, hi_lt⟩, fun z ⟨hz_ys, hz_lt⟩ hzi => ?_⟩
            have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
            have h1 := hall z hz_xs hzi
            rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at h1
            have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_lt⟩
            have hif : keys i ∈ ys.filter (· < r) :=
              List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_lt⟩
            exact (posIn_filter_lt_iff (· < r) hzf hif).mpr h1
        · rintro (rfl | ⟨⟨hi_ys, hi_lt⟩, hall⟩)
          · refine ⟨hir.symm ▸ hr_mem, fun z hz hzr => ?_⟩
            rw [hys, List.mem_append, List.mem_singleton] at hz
            rcases hz with hzys | rfl
            · rw [hir, hpos_r, hys, posIn_append_left hzys]
              exact posIn_lt_length hzys
            · exact absurd (hir ▸ hzr) (lt_irrefl _)
          · refine ⟨by rw [hys, List.mem_append]; exact Or.inl hi_ys, fun z hz hzi => ?_⟩
            rw [hys, List.mem_append, List.mem_singleton] at hz
            rcases hz with hzys | rfl
            · have hz_lt : z < r := lt_trans hzi hi_lt
              have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hzys, decide_eq_true hz_lt⟩
              have hif : keys i ∈ ys.filter (· < r) :=
                List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_lt⟩
              have h1 := (posIn_filter_lt_iff (· < r) hzf hif).mp (hall z ⟨hzys, hz_lt⟩ hzi)
              rwa [hys, posIn_append_left hzys, posIn_append_left hi_ys]
            · exact absurd (lt_trans hzi hi_lt) (lt_irrefl _)
      have hir_not : ir ∉ Finset.univ.filter fun i : Fin n =>
          keys i ∈ ys.filter (· < r) ∧
            ∀ z ∈ ys.filter (· < r), z < keys i →
              posIn z (ys.filter (· < r)) < posIn (keys i) (ys.filter (· < r)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter, decide_eq_true_eq]
        intro h
        rw [hir] at h
        exact lt_irrefl r h.1.2
      rw [hset, Finset.card_insert_of_notMem hir_not, Nat.add_comm]

/-- Spine-rotation formula on `BinarySearchTree.fromList xs`: counts keys `i < k` on the right
spine of `k`'s left subtree plus keys `k < i` on the left spine of `k`'s right subtree. -/
theorem rotationCost_fromList_eq_card {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (hkeys : StrictMono keys) :
    ∀ (m : ℕ) (xs : List κ), xs.length ≤ m → xs.Nodup →
      (∀ z ∈ xs, ∃ i : Fin n, keys i = z) → ∀ {k : Fin n}, keys k ∈ xs →
      rotationCost (keys k) (BinarySearchTree.fromList xs) =
        (Finset.univ.filter fun i : Fin n => i < k ∧ keys i ∈ xs ∧
          (∀ z ∈ xs, keys i ≤ z → z ≤ keys k → z ≠ keys k → posIn z xs < posIn (keys k) xs) ∧
          (∀ z ∈ xs, keys i < z → z < keys k → posIn z xs < posIn (keys i) xs)).card +
        (Finset.univ.filter fun i : Fin n => k < i ∧ keys i ∈ xs ∧
          (∀ z ∈ xs, keys k ≤ z → z ≤ keys i → z ≠ keys k → posIn z xs < posIn (keys k) xs) ∧
          (∀ z ∈ xs, keys k < z → z < keys i → posIn z xs < posIn (keys i) xs)).card
  | _, [], _, _, _, _, hk => False.elim (List.not_mem_nil hk)
  | 0, _ :: _, hlen, _, _, _, _ => by simp at hlen
  | m + 1, x :: xs, hlen, hnodup, hsub, k, hk => by
      classical
      have hne_nil : x :: xs ≠ [] := List.cons_ne_nil x xs
      let r := (x :: xs).getLast hne_nil
      have hr_mem : r ∈ x :: xs := List.getLast_mem hne_nil
      have hdrop : ∃ ys : List κ, x :: xs = ys ++ [r] :=
        ⟨(x :: xs).dropLast, (List.dropLast_append_getLast hne_nil).symm⟩
      rcases hdrop with ⟨ys, hys⟩
      have hnodup' : (ys ++ [r]).Nodup := hys ▸ hnodup
      have hys_nodup : ys.Nodup := (List.nodup_append.mp hnodup').1
      have hr_not_ys : r ∉ ys := fun h =>
        (List.nodup_append.mp hnodup').2.2 r h r List.mem_cons_self rfl
      have hne_ys : ∀ y ∈ ys, y ≠ r := fun y hy heq => hr_not_ys (heq ▸ hy)
      have hfrom := BinarySearchTree.insert_filter_root r ys hne_ys
      rw [← hys] at hfrom
      have hys_len : ys.length ≤ m := by
        have : (x :: xs).length = ys.length + 1 := by simp [hys]
        omega
      have hpos_r : posIn r (x :: xs) = ys.length := by
        rw [hys]; exact posIn_append_right_singleton hr_not_ys
      rw [hfrom]
      dsimp only [rotationCost]
      by_cases hkr : keys k = r
      · have hne1 : ¬(keys k < r) := by rw [hkr]; exact lt_irrefl r
        have hne2 : ¬(r < keys k) := by rw [hkr]; exact lt_irrefl r
        simp only [hne1, hne2, ↓reduceIte]
        have hsub_l : ∀ z ∈ ys.filter (· < keys k), ∃ i : Fin n, keys i = z := fun z hz =>
          hsub z (by rw [hys, List.mem_append]; exact Or.inl (List.mem_filter.mp hz).1)
        have hsub_r : ∀ z ∈ ys.filter (keys k < ·), ∃ i : Fin n, keys i = z := fun z hz =>
          hsub z (by rw [hys, List.mem_append]; exact Or.inl (List.mem_filter.mp hz).1)
        rw [← hkr,
          rightSpineLenBT_fromList_eq_card keys hkeys m _
            (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _) hsub_l,
          leftSpineLenBT_fromList_eq_card keys hkeys m _
            (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _) hsub_r]
        congr 1
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hi_ys, hik_lt⟩, hall⟩
            have hik : i < k := hkeys.lt_iff_lt.mp hik_lt
            refine ⟨hik, by rw [hys, List.mem_append]; exact Or.inl hi_ys,
              fun z hz _ _ hzk => ?_, fun z hz hiz hzk => ?_⟩
            · rw [hys, List.mem_append, List.mem_singleton] at hz
              rcases hz with hzys | rfl
              · rw [← hkr] at hpos_r; rw [hpos_r, hys, posIn_append_left hzys]; exact posIn_lt_length hzys
              · exact absurd hkr.symm hzk
            · rw [hys, List.mem_append, List.mem_singleton] at hz
              rcases hz with hzys | rfl
              · have h1 := hall z ⟨hzys, hzk⟩ hiz
                have hzf : z ∈ ys.filter (· < keys k) := List.mem_filter.mpr ⟨hzys, decide_eq_true hzk⟩
                have hif : keys i ∈ ys.filter (· < keys k) :=
                  List.mem_filter.mpr ⟨hi_ys, decide_eq_true hik_lt⟩
                rw [hys, posIn_append_left hzys, posIn_append_left hi_ys]
                exact (posIn_filter_lt_iff (· < keys k) hzf hif).mp h1
              · rw [← hkr] at hzk; exact absurd hzk (lt_irrefl _)
          · rintro ⟨hik, hi_xs, _, hall⟩
            have hik_lt : keys i < keys k := hkeys hik
            have hi_ys : keys i ∈ ys := by
              rw [hys, List.mem_append, List.mem_singleton] at hi_xs
              exact hi_xs.resolve_right (by rw [← hkr]; exact ne_of_lt hik_lt)
            refine ⟨⟨hi_ys, hik_lt⟩, fun z ⟨hz_ys, hz_lt⟩ hiz => ?_⟩
            have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
            have h1 := hall z hz_xs hiz hz_lt
            have hzf : z ∈ ys.filter (· < keys k) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_lt⟩
            have hif : keys i ∈ ys.filter (· < keys k) :=
              List.mem_filter.mpr ⟨hi_ys, decide_eq_true hik_lt⟩
            rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at h1
            exact (posIn_filter_lt_iff (· < keys k) hzf hif).mpr h1
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
            decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hi_ys, hki_lt⟩, hall⟩
            have hki : k < i := hkeys.lt_iff_lt.mp hki_lt
            refine ⟨hki, by rw [hys, List.mem_append]; exact Or.inl hi_ys,
              fun z hz _ _ hzk => ?_, fun z hz hkz hzi => ?_⟩
            · rw [hys, List.mem_append, List.mem_singleton] at hz
              rcases hz with hzys | rfl
              · rw [← hkr] at hpos_r; rw [hpos_r, hys, posIn_append_left hzys]; exact posIn_lt_length hzys
              · exact absurd hkr.symm hzk
            · rw [hys, List.mem_append, List.mem_singleton] at hz
              rcases hz with hzys | rfl
              · have h1 := hall z ⟨hzys, hkz⟩ hzi
                have hzf : z ∈ ys.filter (keys k < ·) := List.mem_filter.mpr ⟨hzys, decide_eq_true hkz⟩
                have hif : keys i ∈ ys.filter (keys k < ·) :=
                  List.mem_filter.mpr ⟨hi_ys, decide_eq_true hki_lt⟩
                rw [hys, posIn_append_left hzys, posIn_append_left hi_ys]
                exact (posIn_filter_lt_iff (keys k < ·) hzf hif).mp h1
              · rw [← hkr] at hkz; exact absurd hkz (lt_irrefl _)
          · rintro ⟨hki, hi_xs, _, hall⟩
            have hki_lt : keys k < keys i := hkeys hki
            have hi_ys : keys i ∈ ys := by
              rw [hys, List.mem_append, List.mem_singleton] at hi_xs
              exact hi_xs.resolve_right (by rw [← hkr]; exact ne_of_gt hki_lt)
            refine ⟨⟨hi_ys, hki_lt⟩, fun z ⟨hz_ys, hz_gt⟩ hzi => ?_⟩
            have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
            have h1 := hall z hz_xs hz_gt hzi
            have hzf : z ∈ ys.filter (keys k < ·) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_gt⟩
            have hif : keys i ∈ ys.filter (keys k < ·) :=
              List.mem_filter.mpr ⟨hi_ys, decide_eq_true hki_lt⟩
            rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at h1
            exact (posIn_filter_lt_iff (keys k < ·) hzf hif).mpr h1
      · have hk_ys : keys k ∈ ys := by
          rw [hys, List.mem_append, List.mem_singleton] at hk
          exact hk.resolve_right hkr
        have hpos_k : posIn (keys k) (x :: xs) = posIn (keys k) ys := by
          rw [hys]; exact posIn_append_left hk_ys
        by_cases hlt_kr : keys k < r
        · simp only [hlt_kr, ↓reduceIte]
          have hsub_l : ∀ z ∈ ys.filter (· < r), ∃ i : Fin n, keys i = z := fun z hz =>
            hsub z (by rw [hys, List.mem_append]; exact Or.inl (List.mem_filter.mp hz).1)
          have hkf : keys k ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hk_ys, decide_eq_true hlt_kr⟩
          rw [rotationCost_fromList_eq_card keys hkeys m _
            (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _) hsub_l hkf]
          congr 1
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨hik, ⟨hi_ys, hi_lt⟩, h1, h2⟩
              refine ⟨hik, by rw [hys, List.mem_append]; exact Or.inl hi_ys,
                fun z hz hiz hzk hznk => ?_, fun z hz hiz hzk => ?_⟩
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hzr : z < r := lt_of_le_of_lt hzk hlt_kr
                  have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hzys, decide_eq_true hzr⟩
                  rw [hpos_k, hys, posIn_append_left hzys]
                  exact (posIn_filter_lt_iff (· < r) hzf hkf).mp (h1 z ⟨hzys, hzr⟩ hiz hzk hznk)
                · exact absurd (lt_of_le_of_lt hzk hlt_kr) (lt_irrefl _)
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hzr : z < r := lt_trans hzk hlt_kr
                  have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hzys, decide_eq_true hzr⟩
                  have hif : keys i ∈ ys.filter (· < r) :=
                    List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_lt⟩
                  rw [hys, posIn_append_left hzys, posIn_append_left hi_ys]
                  exact (posIn_filter_lt_iff (· < r) hzf hif).mp (h2 z ⟨hzys, hzr⟩ hiz hzk)
                · exact absurd (lt_trans hzk hlt_kr) (lt_irrefl _)
            · rintro ⟨hik, hi_xs, h1, h2⟩
              have hi_lt : keys i < r := lt_trans (hkeys hik) hlt_kr
              have hi_ys : keys i ∈ ys := by
                rw [hys, List.mem_append, List.mem_singleton] at hi_xs
                exact hi_xs.resolve_right (ne_of_lt hi_lt)
              refine ⟨hik, ⟨hi_ys, hi_lt⟩, fun z ⟨hz_ys, hz_lt⟩ hiz hzk hznk => ?_,
                fun z ⟨hz_ys, hz_lt⟩ hiz hzk => ?_⟩
              · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                have hp := h1 z hz_xs hiz hzk hznk
                rw [hpos_k, hys, posIn_append_left hz_ys] at hp
                have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_lt⟩
                exact (posIn_filter_lt_iff (· < r) hzf hkf).mpr hp
              · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                have hp := h2 z hz_xs hiz hzk
                rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at hp
                have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_lt⟩
                have hif : keys i ∈ ys.filter (· < r) :=
                  List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_lt⟩
                exact (posIn_filter_lt_iff (· < r) hzf hif).mpr hp
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨hki, ⟨hi_ys, hi_lt⟩, h1, h2⟩
              refine ⟨hki, by rw [hys, List.mem_append]; exact Or.inl hi_ys,
                fun z hz hkz hzi hznk => ?_, fun z hz hkz hzi => ?_⟩
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hzr : z < r := lt_of_le_of_lt hzi hi_lt
                  have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hzys, decide_eq_true hzr⟩
                  rw [hpos_k, hys, posIn_append_left hzys]
                  exact (posIn_filter_lt_iff (· < r) hzf hkf).mp (h1 z ⟨hzys, hzr⟩ hkz hzi hznk)
                · exact absurd (lt_of_le_of_lt hzi hi_lt) (lt_irrefl _)
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hzr : z < r := lt_trans hzi hi_lt
                  have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hzys, decide_eq_true hzr⟩
                  have hif : keys i ∈ ys.filter (· < r) :=
                    List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_lt⟩
                  rw [hys, posIn_append_left hzys, posIn_append_left hi_ys]
                  exact (posIn_filter_lt_iff (· < r) hzf hif).mp (h2 z ⟨hzys, hzr⟩ hkz hzi)
                · exact absurd (lt_trans hzi hi_lt) (lt_irrefl _)
            · rintro ⟨hki, hi_xs, h1, h2⟩
              by_cases hi_lt : keys i < r
              · have hi_ys : keys i ∈ ys := by
                  rw [hys, List.mem_append, List.mem_singleton] at hi_xs
                  exact hi_xs.resolve_right (ne_of_lt hi_lt)
                refine ⟨hki, ⟨hi_ys, hi_lt⟩, fun z ⟨hz_ys, hz_lt⟩ hkz hzi hznk => ?_,
                  fun z ⟨hz_ys, hz_lt⟩ hkz hzi => ?_⟩
                · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                  have hp := h1 z hz_xs hkz hzi hznk
                  rw [hpos_k, hys, posIn_append_left hz_ys] at hp
                  have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_lt⟩
                  exact (posIn_filter_lt_iff (· < r) hzf hkf).mpr hp
                · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                  have hp := h2 z hz_xs hkz hzi
                  rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at hp
                  have hzf : z ∈ ys.filter (· < r) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_lt⟩
                  have hif : keys i ∈ ys.filter (· < r) :=
                    List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_lt⟩
                  exact (posIn_filter_lt_iff (· < r) hzf hif).mpr hp
              · exfalso
                have hr_le_i : r ≤ keys i := le_of_not_gt hi_lt
                have hp := h1 r hr_mem hlt_kr.le hr_le_i (Ne.symm hkr)
                rw [hpos_r, hpos_k] at hp
                have := posIn_lt_length hk_ys
                omega
        · have hgt_rk : r < keys k := lt_of_le_of_ne (le_of_not_gt hlt_kr) (Ne.symm hkr)
          simp only [hlt_kr, hgt_rk, ↓reduceIte]
          have hsub_r : ∀ z ∈ ys.filter (r < ·), ∃ i : Fin n, keys i = z := fun z hz =>
            hsub z (by rw [hys, List.mem_append]; exact Or.inl (List.mem_filter.mp hz).1)
          have hkf : keys k ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hk_ys, decide_eq_true hgt_rk⟩
          rw [rotationCost_fromList_eq_card keys hkeys m _
            (le_trans (List.length_filter_le _ ys) hys_len) (hys_nodup.filter _) hsub_r hkf]
          congr 1
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨hik, ⟨hi_ys, hi_gt⟩, h1, h2⟩
              refine ⟨hik, by rw [hys, List.mem_append]; exact Or.inl hi_ys,
                fun z hz hiz hzk hznk => ?_, fun z hz hiz hzk => ?_⟩
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hrz : r < z := lt_of_lt_of_le hi_gt hiz
                  have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hzys, decide_eq_true hrz⟩
                  rw [hpos_k, hys, posIn_append_left hzys]
                  exact (posIn_filter_lt_iff (r < ·) hzf hkf).mp (h1 z ⟨hzys, hrz⟩ hiz hzk hznk)
                · exact absurd (lt_of_lt_of_le hi_gt hiz) (lt_irrefl _)
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hrz : r < z := lt_trans hi_gt hiz
                  have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hzys, decide_eq_true hrz⟩
                  have hif : keys i ∈ ys.filter (r < ·) :=
                    List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_gt⟩
                  rw [hys, posIn_append_left hzys, posIn_append_left hi_ys]
                  exact (posIn_filter_lt_iff (r < ·) hzf hif).mp (h2 z ⟨hzys, hrz⟩ hiz hzk)
                · exact absurd (lt_trans hi_gt hiz) (lt_irrefl _)
            · rintro ⟨hik, hi_xs, h1, h2⟩
              by_cases hi_gt : r < keys i
              · have hi_ys : keys i ∈ ys := by
                  rw [hys, List.mem_append, List.mem_singleton] at hi_xs
                  exact hi_xs.resolve_right (ne_of_gt hi_gt)
                refine ⟨hik, ⟨hi_ys, hi_gt⟩, fun z ⟨hz_ys, hz_gt⟩ hiz hzk hznk => ?_,
                  fun z ⟨hz_ys, hz_gt⟩ hiz hzk => ?_⟩
                · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                  have hp := h1 z hz_xs hiz hzk hznk
                  rw [hpos_k, hys, posIn_append_left hz_ys] at hp
                  have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_gt⟩
                  exact (posIn_filter_lt_iff (r < ·) hzf hkf).mpr hp
                · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                  have hp := h2 z hz_xs hiz hzk
                  rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at hp
                  have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_gt⟩
                  have hif : keys i ∈ ys.filter (r < ·) :=
                    List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_gt⟩
                  exact (posIn_filter_lt_iff (r < ·) hzf hif).mpr hp
              · exfalso
                have hi_le_r : keys i ≤ r := le_of_not_gt hi_gt
                have hp := h1 r hr_mem hi_le_r hgt_rk.le (Ne.symm hkr)
                rw [hpos_r, hpos_k] at hp
                have := posIn_lt_length hk_ys
                omega
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨hki, ⟨hi_ys, hi_gt⟩, h1, h2⟩
              refine ⟨hki, by rw [hys, List.mem_append]; exact Or.inl hi_ys,
                fun z hz hkz hzi hznk => ?_, fun z hz hkz hzi => ?_⟩
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hrz : r < z := lt_of_lt_of_le hgt_rk hkz
                  have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hzys, decide_eq_true hrz⟩
                  rw [hpos_k, hys, posIn_append_left hzys]
                  exact (posIn_filter_lt_iff (r < ·) hzf hkf).mp (h1 z ⟨hzys, hrz⟩ hkz hzi hznk)
                · exact absurd (lt_of_lt_of_le hgt_rk hkz) (lt_irrefl _)
              · rw [hys, List.mem_append, List.mem_singleton] at hz
                rcases hz with hzys | rfl
                · have hrz : r < z := lt_trans hgt_rk hkz
                  have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hzys, decide_eq_true hrz⟩
                  have hif : keys i ∈ ys.filter (r < ·) :=
                    List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_gt⟩
                  rw [hys, posIn_append_left hzys, posIn_append_left hi_ys]
                  exact (posIn_filter_lt_iff (r < ·) hzf hif).mp (h2 z ⟨hzys, hrz⟩ hkz hzi)
                · exact absurd (lt_trans hgt_rk hkz) (lt_irrefl _)
            · rintro ⟨hki, hi_xs, h1, h2⟩
              have hi_gt : r < keys i := lt_trans hgt_rk (hkeys hki)
              have hi_ys : keys i ∈ ys := by
                rw [hys, List.mem_append, List.mem_singleton] at hi_xs
                exact hi_xs.resolve_right (ne_of_gt hi_gt)
              refine ⟨hki, ⟨hi_ys, hi_gt⟩, fun z ⟨hz_ys, hz_gt⟩ hkz hzi hznk => ?_,
                fun z ⟨hz_ys, hz_gt⟩ hkz hzi => ?_⟩
              · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                have hp := h1 z hz_xs hkz hzi hznk
                rw [hpos_k, hys, posIn_append_left hz_ys] at hp
                have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_gt⟩
                exact (posIn_filter_lt_iff (r < ·) hzf hkf).mpr hp
              · have hz_xs : z ∈ x :: xs := by rw [hys, List.mem_append]; exact Or.inl hz_ys
                have hp := h2 z hz_xs hkz hzi
                rw [hys, posIn_append_left hz_ys, posIn_append_left hi_ys] at hp
                have hzf : z ∈ ys.filter (r < ·) := List.mem_filter.mpr ⟨hz_ys, decide_eq_true hz_gt⟩
                have hif : keys i ∈ ys.filter (r < ·) :=
                  List.mem_filter.mpr ⟨hi_ys, decide_eq_true hi_gt⟩
                exact (posIn_filter_lt_iff (r < ·) hzf hif).mpr hp

/-- **Seidel–Aragon '96 Exact Expected Rotations Theorem (`seidelAragon96_expected_rotations_lt_two`):**
under oblivious updates (uniform permutation of `n ≥ 1` keys), the expected number of rotations
on inserting or deleting the key of 0-based rank `k.val` (1-based rank `r = k.val + 1`) equals
`2 - 1 / (k.val + 1) - 1 / (n - k.val) < 2`. -/
theorem seidelAragon96_expected_rotations_lt_two {κ : Type*} [LinearOrder κ]
    {n : ℕ} (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys) (k : Fin n) :
    TimeM.expectedTime
        (fun xs => ({ ret := (), time := rotationCost (keys k) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) =
      ENNReal.ofReal ((2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) : ℚ) : ℝ) ∧
    (2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) : ℚ) < 2 := by
  have hk_lt : k.val < n := k.isLt
  let _ := hn
  have hlt2 : (2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) : ℚ) < 2 := by
    have hpos1 : (0 : ℚ) < 1 / ((k.val : ℚ) + 1) := by positivity
    have hpos2 : (0 : ℚ) < 1 / ((n - k.val : ℕ) : ℚ) := by
      have : 0 < n - k.val := by omega
      positivity
    linarith
  refine ⟨?_, hlt2⟩
  rw [TimeM.expectedTime_uniformPermutation]
  let lenEq : (List.ofFn keys).length = n := List.length_ofFn
  let e : Equiv.Perm (Fin (List.ofFn keys).length) ≃ Equiv.Perm (Fin n) :=
    Equiv.permCongr (finCongr lenEq)
  have hsum_reindex : (∑ σ : Equiv.Perm (Fin (List.ofFn keys).length),
      ((rotationCost (keys k) (BinarySearchTree.fromList
        (List.ofFn fun p => (List.ofFn keys).get (σ p))) : ℕ) : ℝ≥0∞)) =
      ∑ τ : Equiv.Perm (Fin n),
        ((rotationCost (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℕ) : ℝ≥0∞) := by
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [list_ofFn_get_permCongr keys σ]
  rw [hsum_reindex, lenEq]
  have havg_q : (∑ τ : Equiv.Perm (Fin n),
      ((rotationCost (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℕ) : ℚ)) /
      (Nat.factorial n : ℚ) = 2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) := by
    have hcard_eq : ∀ τ : Equiv.Perm (Fin n),
        rotationCost (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) =
          (Finset.univ.filter fun i : Fin n => i < k ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card +
          (Finset.univ.filter fun i : Fin n => k < i ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card := by
      intro τ
      let xs := List.ofFn fun p => keys (τ p)
      have hnodup : xs.Nodup := (List.nodup_ofFn).mpr (hkeys.injective.comp τ.injective)
      have hsub : ∀ z ∈ xs, ∃ i : Fin n, keys i = z := fun z hz => by
        rw [List.mem_ofFn] at hz; obtain ⟨p, rfl⟩ := hz; exact ⟨τ p, rfl⟩
      have hkin : keys k ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm k, by simp⟩
      rw [rotationCost_fromList_eq_card keys hkeys xs.length xs le_rfl hnodup hsub hkin]
      congr 1
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiin : keys i ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm i, by simp⟩
        constructor
        · rintro ⟨hik, _, h1, h2⟩
          refine ⟨hik, fun m him hmk hne => ?_, fun m him hmk hne hmi => ?_⟩
          · have hm_in : keys m ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm m, by simp⟩
            have hp := h1 (keys m) hm_in (hkeys.monotone him) (hkeys.monotone hmk) (hkeys.injective.ne hne)
            rwa [posIn_ofFn_perm keys hkeys τ m, posIn_ofFn_perm keys hkeys τ k] at hp
          · have hm_in : keys m ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm m, by simp⟩
            have hp := h2 (keys m) hm_in (hkeys (lt_of_le_of_ne him hmi.symm))
              (hkeys (lt_of_le_of_ne hmk hne))
            rwa [posIn_ofFn_perm keys hkeys τ m, posIn_ofFn_perm keys hkeys τ i] at hp
        · rintro ⟨hik, h1, h2⟩
          refine ⟨hik, hiin, fun z hz hiz hzk hznk => ?_, fun z hz hiz hzk => ?_⟩
          · rw [List.mem_ofFn] at hz; obtain ⟨p, rfl⟩ := hz
            have hp := h1 (τ p) (hkeys.le_iff_le.mp hiz) (hkeys.le_iff_le.mp hzk) (fun h => hznk (congrArg keys h))
            rwa [posIn_ofFn_perm keys hkeys τ (τ p), posIn_ofFn_perm keys hkeys τ k]
          · rw [List.mem_ofFn] at hz; obtain ⟨p, rfl⟩ := hz
            have hlt1 : i < τ p := hkeys.lt_iff_lt.mp hiz
            have hlt2 : τ p < k := hkeys.lt_iff_lt.mp hzk
            have hp := h2 (τ p) hlt1.le hlt2.le (ne_of_lt hlt2) (ne_of_gt hlt1)
            rwa [posIn_ofFn_perm keys hkeys τ (τ p), posIn_ofFn_perm keys hkeys τ i]
      · congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiin : keys i ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm i, by simp⟩
        constructor
        · rintro ⟨hki, _, h1, h2⟩
          refine ⟨hki, fun m hkm hmi hne => ?_, fun m hkm hmi hne hmni => ?_⟩
          · have hm_in : keys m ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm m, by simp⟩
            have hp := h1 (keys m) hm_in (hkeys.monotone hkm) (hkeys.monotone hmi) (hkeys.injective.ne hne)
            rwa [posIn_ofFn_perm keys hkeys τ m, posIn_ofFn_perm keys hkeys τ k] at hp
          · have hm_in : keys m ∈ xs := by rw [List.mem_ofFn]; exact ⟨τ.symm m, by simp⟩
            have hp := h2 (keys m) hm_in (hkeys (lt_of_le_of_ne hkm hne.symm))
              (hkeys (lt_of_le_of_ne hmi hmni))
            rwa [posIn_ofFn_perm keys hkeys τ m, posIn_ofFn_perm keys hkeys τ i] at hp
        · rintro ⟨hki, h1, h2⟩
          refine ⟨hki, hiin, fun z hz hkz hzi hznk => ?_, fun z hz hkz hzi => ?_⟩
          · rw [List.mem_ofFn] at hz; obtain ⟨p, rfl⟩ := hz
            have hp := h1 (τ p) (hkeys.le_iff_le.mp hkz) (hkeys.le_iff_le.mp hzi) (fun h => hznk (congrArg keys h))
            rwa [posIn_ofFn_perm keys hkeys τ (τ p), posIn_ofFn_perm keys hkeys τ k]
          · rw [List.mem_ofFn] at hz; obtain ⟨p, rfl⟩ := hz
            have hlt1 : k < τ p := hkeys.lt_iff_lt.mp hkz
            have hlt2 : τ p < i := hkeys.lt_iff_lt.mp hzi
            have hp := h2 (τ p) hlt1.le hlt2.le (ne_of_gt hlt1) (ne_of_lt hlt2)
            rwa [posIn_ofFn_perm keys hkeys τ (τ p), posIn_ofFn_perm keys hkeys τ i]
    simp_rw [hcard_eq]
    push_cast
    rw [Finset.sum_add_distrib, add_div]
    have hL_sum : (∑ τ : Equiv.Perm (Fin n),
        ((Finset.univ.filter fun i : Fin n => i < k ∧
          (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
          (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ)) /
        (Nat.factorial n : ℚ) = 1 - 1 / ((k.val : ℚ) + 1) := by
      have hconv : ∀ τ : Equiv.Perm (Fin n),
          ((Finset.univ.filter fun i : Fin n => i < k ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) =
          ∑ i ∈ Finset.univ.filter (· < k),
            if (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
               (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)
            then (1 : ℚ) else 0 := by
        intro τ
        have hfeq : (Finset.univ.filter fun i : Fin n => i < k ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)) =
            (Finset.univ.filter (· < k)).filter fun i : Fin n =>
              (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfeq]; simp
      simp_rw [hconv]
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ i ∈ Finset.univ.filter (· < k),
          (∑ τ : Equiv.Perm (Fin n),
            if (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
               (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)
            then (1 : ℚ) else 0) / (Nat.factorial n : ℚ) =
          (1 : ℚ) / ((((k.val - i.val : ℕ) : ℚ) + 1) * ((k.val - i.val : ℕ) : ℚ)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let S := Finset.Icc i k
        have hkS : k ∈ S := Finset.mem_Icc.mpr ⟨hi.le, le_rfl⟩
        have hiS : i ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩
        have hcnt := card_perm_top2_eq S k i hkS hiS (ne_of_gt hi)
        have hcardS : S.card = k.val - i.val + 1 := by
          change (Finset.Icc i k).card = k.val - i.val + 1
          rw [Fin.card_Icc]; have : i.val ≤ k.val := hi.le; omega
        have hfeq : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)) =
            (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)) := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_Icc, and_imp]
        have hsum_c : (∑ τ : Equiv.Perm (Fin n),
            if (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → τ.symm m < τ.symm k) ∧
               (∀ m : Fin n, i ≤ m → m ≤ k → m ≠ k → m ≠ i → τ.symm m < τ.symm i)
            then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) := by
          rw [← hfeq]; simp
        rw [hsum_c]
        have hfact_pos : (0 : ℚ) < (Nat.factorial n : ℚ) := by exact_mod_cast Nat.factorial_pos n
        have hpos_d : (0 : ℚ) < ((k.val - i.val : ℕ) : ℚ) := by
          have : 0 < k.val - i.val := by have : i.val < k.val := hi; omega
          exact_mod_cast this
        have hpos_d1 : (0 : ℚ) < ((k.val - i.val : ℕ) : ℚ) + 1 := by positivity
        have hcnt_q : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
            (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) *
            ((((k.val - i.val : ℕ) : ℚ) + 1) * ((k.val - i.val : ℕ) : ℚ)) = (Nat.factorial n : ℚ) := by
          have h1 : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) *
              ((S.card : ℚ) * ((S.card - 1 : ℕ) : ℚ)) = (Nat.factorial n : ℚ) := by exact_mod_cast hcnt
          have hs1 : (S.card : ℚ) = ((k.val - i.val : ℕ) : ℚ) + 1 := by exact_mod_cast hcardS
          have hs2 : ((S.card - 1 : ℕ) : ℚ) = ((k.val - i.val : ℕ) : ℚ) := by
            exact_mod_cast (show S.card - 1 = k.val - i.val by omega)
          rwa [hs1, hs2] at h1
        rw [div_eq_div_iff hfact_pos.ne' (mul_pos hpos_d1 hpos_d).ne', one_mul, hcnt_q]
      rw [Finset.sum_congr rfl hterm, ← sum_telescoping_rot k.val]
      refine Finset.sum_bij (fun i _ => k.val - i.val - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; have : i.val < k.val := hi; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have : i₁.val < k.val := hi₁; have : i₂.val < k.val := hi₂; exact Fin.ext (by omega)
      · intro d hd; rw [Finset.mem_range] at hd
        refine ⟨⟨k.val - 1 - d, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change k.val - 1 - d < k.val; omega
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt : i.val < k.val := hi
        rw [show k.val - i.val = (k.val - i.val - 1) + 1 by omega]; push_cast; ring_nf
    have hR_sum : (∑ τ : Equiv.Perm (Fin n),
        ((Finset.univ.filter fun i : Fin n => k < i ∧
          (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
          (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ)) /
        (Nat.factorial n : ℚ) = 1 - 1 / ((n - k.val : ℕ) : ℚ) := by
      have hconv : ∀ τ : Equiv.Perm (Fin n),
          ((Finset.univ.filter fun i : Fin n => k < i ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) =
          ∑ i ∈ Finset.univ.filter (k < ·),
            if (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
               (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)
            then (1 : ℚ) else 0 := by
        intro τ
        have hfeq : (Finset.univ.filter fun i : Fin n => k < i ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)) =
            (Finset.univ.filter (k < ·)).filter fun i : Fin n =>
              (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfeq]; simp
      simp_rw [hconv]
      rw [Finset.sum_comm, Finset.sum_div]
      have hterm : ∀ i ∈ Finset.univ.filter (k < ·),
          (∑ τ : Equiv.Perm (Fin n),
            if (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
               (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)
            then (1 : ℚ) else 0) / (Nat.factorial n : ℚ) =
          (1 : ℚ) / ((((i.val - k.val : ℕ) : ℚ) + 1) * ((i.val - k.val : ℕ) : ℚ)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let S := Finset.Icc k i
        have hkS : k ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩
        have hiS : i ∈ S := Finset.mem_Icc.mpr ⟨hi.le, le_rfl⟩
        have hcnt := card_perm_top2_eq S k i hkS hiS (ne_of_lt hi)
        have hcardS : S.card = i.val - k.val + 1 := by
          change (Finset.Icc k i).card = i.val - k.val + 1
          rw [Fin.card_Icc]; have : k.val ≤ i.val := hi.le; omega
        have hfeq : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)) =
            (Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)) := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_Icc, and_imp]
        have hsum_c : (∑ τ : Equiv.Perm (Fin n),
            if (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → τ.symm m < τ.symm k) ∧
               (∀ m : Fin n, k ≤ m → m ≤ i → m ≠ k → m ≠ i → τ.symm m < τ.symm i)
            then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) := by
          rw [← hfeq]; simp
        rw [hsum_c]
        have hfact_pos : (0 : ℚ) < (Nat.factorial n : ℚ) := by exact_mod_cast Nat.factorial_pos n
        have hpos_d : (0 : ℚ) < ((i.val - k.val : ℕ) : ℚ) := by
          have : 0 < i.val - k.val := by have : k.val < i.val := hi; omega
          exact_mod_cast this
        have hpos_d1 : (0 : ℚ) < ((i.val - k.val : ℕ) : ℚ) + 1 := by positivity
        have hcnt_q : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
            (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
            (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) *
            ((((i.val - k.val : ℕ) : ℚ) + 1) * ((i.val - k.val : ℕ) : ℚ)) = (Nat.factorial n : ℚ) := by
          have h1 : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
              (∀ m ∈ S, m ≠ k → τ.symm m < τ.symm k) ∧
              (∀ m ∈ S, m ≠ k → m ≠ i → τ.symm m < τ.symm i)).card : ℚ) *
              ((S.card : ℚ) * ((S.card - 1 : ℕ) : ℚ)) = (Nat.factorial n : ℚ) := by exact_mod_cast hcnt
          have hs1 : (S.card : ℚ) = ((i.val - k.val : ℕ) : ℚ) + 1 := by exact_mod_cast hcardS
          have hs2 : ((S.card - 1 : ℕ) : ℚ) = ((i.val - k.val : ℕ) : ℚ) := by
            exact_mod_cast (show S.card - 1 = i.val - k.val by omega)
          rwa [hs1, hs2] at h1
        rw [div_eq_div_iff hfact_pos.ne' (mul_pos hpos_d1 hpos_d).ne', one_mul, hcnt_q]
      have hnk : ((n - k.val : ℕ) : ℚ) = ((n - 1 - k.val : ℕ) : ℚ) + 1 := by
        exact_mod_cast (show n - k.val = (n - 1 - k.val) + 1 by omega)
      rw [Finset.sum_congr rfl hterm, hnk, ← sum_telescoping_rot (n - 1 - k.val)]
      refine Finset.sum_bij (fun i _ => i.val - k.val - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; have := i.isLt; have : k.val < i.val := hi; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have : k.val < i₁.val := hi₁; have : k.val < i₂.val := hi₂; exact Fin.ext (by omega)
      · intro d hd; rw [Finset.mem_range] at hd
        refine ⟨⟨k.val + 1 + d, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change k.val < k.val + 1 + d; omega
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt : k.val < i.val := hi
        rw [show i.val - k.val = (i.val - k.val - 1) + 1 by omega]; push_cast; ring_nf
    rw [hL_sum, hR_sum]; ring
  have hq_nn : 0 ≤ (2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) : ℚ) := by
    have h1 : 1 / ((k.val : ℚ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 1 / ((n - k.val : ℕ) : ℚ) ≤ 1 := by
      have : (1 : ℚ) ≤ ((n - k.val : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n - k.val by omega)
      rw [div_le_one (by positivity)]; exact this
    linarith
  exact ennreal_avg_eq_ofReal_rat Finset.univ _ (Nat.factorial n) (Nat.factorial_pos n) _ hq_nn havg_q

/-- Explicit 1-based rank (`1 ≤ r ≤ n`) equivalence for expected edge depth and expected
rotations, disambiguating 0-based `Fin n` index `k.val` (`r = k.val + 1`) from 1-based rank `r`. -/
theorem zero_based_vs_one_based_treap_formulas {n : ℕ} (k : Fin n) :
    let r : ℕ := k.val + 1
    (1 ≤ r ∧ r ≤ n) ∧
    (harmonic (k.val + 1) + harmonic (n - k.val) - 2 =
      harmonic r + harmonic (n - r + 1) - 2) ∧
    ((2 - 1 / ((k.val : ℚ) + 1) - 1 / ((n - k.val : ℕ) : ℚ) : ℚ) =
      2 - 1 / (r : ℚ) - 1 / ((n - r + 1 : ℕ) : ℚ)) := by
  intro r
  have hk := k.isLt
  have hsub : n - r + 1 = n - k.val := by dsimp [r]; omega
  refine ⟨⟨by dsimp [r]; omega, by dsimp [r]; omega⟩, ?_, ?_⟩
  · rw [hsub]
  · dsimp [r]; rw [hsub]; push_cast; rfl

/-- **Oblivious Sequence Rotation Linearity Bound (`oblivious_updates_expected_rotations_lt`):**
across any `m ≥ 1` oblivious treap insertions/deletions at ranks `(nᵢ, kᵢ)` (`nᵢ ≥ 1`), the
sum of expected rotations is strictly less than `2 * m`. -/
theorem oblivious_updates_expected_rotations_lt {m : ℕ} (hm : 1 ≤ m)
    (ranks : Fin m → Σ n : ℕ, Fin n) (_hpos : ∀ j : Fin m, 1 ≤ (ranks j).1) :
    (∑ j : Fin m,
      (2 - 1 / (((ranks j).2.val : ℚ) + 1) - 1 / (((ranks j).1 - (ranks j).2.val : ℕ) : ℚ))) <
      2 * (m : ℚ) := by
  have hterm : ∀ j : Fin m,
      (2 - 1 / (((ranks j).2.val : ℚ) + 1) - 1 / (((ranks j).1 - (ranks j).2.val : ℕ) : ℚ)) < 2 := by
    intro j
    have hj := (ranks j).2.isLt
    have h1 : (0 : ℚ) < 1 / (((ranks j).2.val : ℚ) + 1) := by positivity
    have h2 : (0 : ℚ) < 1 / (((ranks j).1 - (ranks j).2.val : ℕ) : ℚ) := by
      have : 0 < (ranks j).1 - (ranks j).2.val := by omega
      positivity
    linarith
  have hlt := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j _ => hterm j
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hlt

/-! ## Section 3: Measure-Theoretic Treap Law & `TreapExpectedDepthWanted` Discharge -/

/-- Reverse permutation on `Fin n` (`k ↦ n - 1 - k`). -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun k := ⟨n - 1 - k.val, by have := k.isLt; omega⟩
  invFun k := ⟨n - 1 - k.val, by have := k.isLt; omega⟩
  left_inv k := Fin.ext (by dsimp; have := k.isLt; omega)
  right_inv k := Fin.ext (by dsimp; have := k.isLt; omega)

/-- For an injective priority map `p : Fin n → ℝ`, `priorityRank p` maps strictly smaller
priorities to strictly smaller ranks in `{0, ..., n - 1}`. -/
theorem priorityRank_lt_n {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    priorityRank p i < n := by
  classical
  unfold priorityRank
  have hsub : (Finset.univ.filter fun j : Fin n => p j < p i) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase]
    exact ⟨fun heq => by subst heq; exact lt_irrefl _ hj.2, Finset.mem_univ j⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  have := i.isLt
  omega

/-- For injective `p : Fin n → ℝ`, `p i < p j ↔ priorityRank p i < priorityRank p j`. -/
theorem priorityRank_lt_iff {n : ℕ} {p : Fin n → ℝ} (hp : Function.Injective p) (i j : Fin n) :
    p i < p j ↔ priorityRank p i < priorityRank p j := by
  classical
  constructor
  · intro hij
    unfold priorityRank
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, ?_⟩
      simp [Finset.mem_filter]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hij
  · intro hcard
    by_contra hle
    rcases lt_or_eq_of_le (le_of_not_gt hle) with hji | heq
    · have h1 := (priorityRank_lt_iff hp j i).mp hji
      omega
    · have := hp heq
      subst this
      exact lt_irrefl _ hcard

/-- Equivalence `Fin n ≃ Fin n` induced by `priorityRank` for an injective `p : Fin n → ℝ`. -/
noncomputable def rankPerm {n : ℕ} (p : Fin n → ℝ) (hp : Function.Injective p) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨priorityRank p i, priorityRank_lt_n p i⟩)
    ((Finite.injective_iff_bijective).mp fun i j heq => by
      have hval : priorityRank p i = priorityRank p j := congrArg Fin.val heq
      by_contra hne
      rcases lt_trichotomy (p i) (p j) with hlt | heqp | hgt
      · have := (priorityRank_lt_iff hp i j).mp hlt; omega
      · exact hne (hp heqp)
      · have := (priorityRank_lt_iff hp j i).mp hgt; omega)

/-- Almost-sure distinctness (injectivity) of independent identically distributed real random
variables under a singleton-null (`NullSingletonClass`) common probability law `ν`. -/
theorem ae_inj_of_iIndepFun_nullSingleton {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NullSingletonClass ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i => priorities i ω) := by
  have hpair_null : ∀ i j : Fin n, i ≠ j → μ {ω | priorities i ω = priorities j ω} = 0 := by
    intro i j hij
    have hind : ProbabilityTheory.IndepFun (priorities i) (priorities j) μ :=
      hIndependent.indepFun hij
    have hmap := hind.map_prod_eq_prod_map_map (hMeasurable i).aemeasurable
      (hMeasurable j).aemeasurable
    rw [hLaw i, hLaw j] at hmap
    let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hdiag_m : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
    have hpre : (fun ω => (priorities i ω, priorities j ω)) ⁻¹' diag =
        {ω | priorities i ω = priorities j ω} := rfl
    rw [← hpre, ← MeasureTheory.Measure.map_apply ((hMeasurable i).prodMk (hMeasurable j)) hdiag_m,
      hmap, MeasureTheory.Measure.prod_apply hdiag_m]
    have hinner : ∀ x : ℝ, ν (Prod.mk x ⁻¹' diag) = 0 := fun x => by
      have hset : Prod.mk x ⁻¹' diag = {x} := by
        ext y; simp [diag, eq_comm]
      rw [hset]
      exact MeasureTheory.measure_singleton x
    simp_rw [hinner]
    simp
  have hunion_null : μ (⋃ p : Fin n × Fin n,
      if p.1 ≠ p.2 then {ω | priorities p.1 ω = priorities p.2 ω} else ∅) = 0 :=
    MeasureTheory.measure_iUnion_null fun p => by
      by_cases hp : p.1 ≠ p.2
      · simp [hp, hpair_null p.1 p.2 hp]
      · simp [hp]
  rw [MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun ω hnot => ?_) hunion_null
  change ¬Function.Injective (fun i => priorities i ω) at hnot
  have hex : ∃ i j : Fin n, i ≠ j ∧ priorities i ω = priorities j ω := by
    by_contra hall
    push Not at hall
    exact hnot fun i j heq => by_contra fun hne => hall i j hne heq
  rcases hex with ⟨i, j, hij, heq⟩
  refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
  simp [hij, heq]

/-- Priority-order cone `permCone priorities σ`: the measurable event that `priorities (σ ·) ω`
is strictly decreasing along `Fin n` (so `σ` lists keys in the insertion order of `fromList`). -/
def permCone {Ω : Type*} {n : ℕ} (priorities : Fin n → Ω → ℝ) (σ : Equiv.Perm (Fin n)) :
    Set Ω :=
  {ω | ∀ a b : Fin n, a < b → priorities (σ b) ω < priorities (σ a) ω}

/-- Every `permCone` is measurable when each priority coordinate is measurable. -/
theorem measurableSet_permCone {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (priorities : Fin n → Ω → ℝ) (hMeasurable : ∀ i, Measurable (priorities i))
    (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (permCone priorities σ) := by
  have heq : permCone priorities σ =
      ⋂ p ∈ (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2),
        {ω | priorities (σ p.2) ω < priorities (σ p.1) ω} := by
    ext ω
    simp only [permCone, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    exact ⟨fun h p hp => h p.1 p.2 hp, fun h a b hab => h (a, b) hab⟩
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun p _ => ?_
  exact measurableSet_lt (hMeasurable (σ p.2)) (hMeasurable (σ p.1))

/-- Distinct permutations give disjoint priority-order cones. -/
theorem pairwiseDisjoint_permCone {Ω : Type*} {n : ℕ} (priorities : Fin n → Ω → ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin n))) (permCone priorities) := by
  intro σ₁ _ σ₂ _ hne
  change Disjoint (permCone priorities σ₁) (permCone priorities σ₂)
  rw [Set.disjoint_left]
  intro ω h1 h2
  let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n => σ₁ m ≠ σ₂ m
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (Equiv.ext fun m => by_contra fun hm => by
      have hmem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty m hmem)
  let m0 := S.min' hSne
  have hm0_ne : σ₁ m0 ≠ σ₂ m0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hmin : ∀ j : Fin n, j < m0 → σ₁ j = σ₂ j := fun j hj => by
    by_contra hjne
    exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩))
      (not_le_of_gt hj)
  let j₁ := σ₁.symm (σ₂ m0)
  have hj₁_ne : j₁ ≠ m0 := fun h => hm0_ne (by simpa [j₁] using (congrArg σ₁ h).symm)
  have hj₁_not_lt : ¬(j₁ < m0) := fun hlt => hj₁_ne (σ₂.injective (by
    calc σ₂ j₁ = σ₁ j₁ := (hmin j₁ hlt).symm
      _ = σ₂ m0 := by simp [j₁]))
  have hm0_lt_j₁ : m0 < j₁ := lt_of_le_of_ne (le_of_not_gt hj₁_not_lt) hj₁_ne.symm
  let j₂ := σ₂.symm (σ₁ m0)
  have hj₂_ne : j₂ ≠ m0 := fun h => hm0_ne (by simpa [j₂] using congrArg σ₂ h)
  have hj₂_not_lt : ¬(j₂ < m0) := fun hlt => hj₂_ne (σ₁.injective (by
    calc σ₁ j₂ = σ₂ j₂ := hmin j₂ hlt
      _ = σ₁ m0 := by simp [j₂]))
  have hm0_lt_j₂ : m0 < j₂ := lt_of_le_of_ne (le_of_not_gt hj₂_not_lt) hj₂_ne.symm
  have hp1 : priorities (σ₂ m0) ω < priorities (σ₁ m0) ω := by
    simpa [j₁] using h1 m0 j₁ hm0_lt_j₁
  have hp2 : priorities (σ₁ m0) ω < priorities (σ₂ m0) ω := by
    simpa [j₂] using h2 m0 j₂ hm0_lt_j₂
  exact lt_irrefl _ (lt_trans hp1 hp2)

/-- Every outcome `ω` on which `priorities · ω` is injective belongs to a priority-order cone
`permCone priorities σ`. -/
theorem inj_subset_iUnion_permCone {Ω : Type*} {n : ℕ} (priorities : Fin n → Ω → ℝ) :
    {ω | Function.Injective fun i => priorities i ω} ⊆
      ⋃ σ : Equiv.Perm (Fin n), permCone priorities σ := by
  intro ω hinj
  change Function.Injective fun i => priorities i ω at hinj
  let p : Fin n → ℝ := fun i => priorities i ω
  let q : Equiv.Perm (Fin n) := rankPerm p hinj
  let σ : Equiv.Perm (Fin n) := (revPerm n).trans q.symm
  refine Set.mem_iUnion.mpr ⟨σ, fun a b hab => ?_⟩
  have hrev : (revPerm n b).val < (revPerm n a).val := by
    dsimp [revPerm]; have := b.isLt; have : a.val < b.val := hab; omega
  have hqb : priorityRank p (σ b) = (revPerm n b).val :=
    congrArg Fin.val (q.apply_symm_apply (revPerm n b))
  have hqa : priorityRank p (σ a) = (revPerm n a).val :=
    congrArg Fin.val (q.apply_symm_apply (revPerm n a))
  exact (priorityRank_lt_iff hinj (σ b) (σ a)).mpr (by rw [hqb, hqa]; exact hrev)

/-- Helper equating measures of two sets that agree on a full-measure set `G` (`μ Gᶜ = 0`), without
requiring measurability of either set. -/
theorem measure_eq_of_inter_compl_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {A B G : Set Ω} (hG : μ Gᶜ = 0) (heq : A ∩ G = B ∩ G) :
    μ A = μ B := by
  classical
  have hmono : ∀ X Y : Set Ω, X ∩ G = Y ∩ G → μ X ≤ μ Y := by
    intro X Y hxy
    have hsub : X ⊆ (Y ∩ G) ∪ Gᶜ := fun x hx =>
      if hxG : x ∈ G then Or.inl (hxy ▸ ⟨hx, hxG⟩) else Or.inr hxG
    calc μ X ≤ μ ((Y ∩ G) ∪ Gᶜ) := MeasureTheory.measure_mono hsub
      _ ≤ μ (Y ∩ G) + μ Gᶜ := MeasureTheory.measure_union_le _ _
      _ = μ (Y ∩ G) := by rw [hG, add_zero]
      _ ≤ μ Y := MeasureTheory.measure_mono Set.inter_subset_left
  exact le_antisymm (hmono A B heq) (hmono B A heq.symm)

/-- Every permutation cone `permCone priorities σ` has exact probability `1 / n!` when priorities
are i.i.d. with a singleton-null (`NullSingletonClass`) probability law `ν`. -/
theorem measure_permCone_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NullSingletonClass ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (σ : Equiv.Perm (Fin n)) :
    μ (permCone priorities σ) = ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
  let decCone : Set (Fin n → ℝ) := {f | ∀ a b : Fin n, a < b → f b < f a}
  have hdec_meas : MeasurableSet decCone := by
    have heq : decCone =
        ⋂ p ∈ (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2),
          {f : Fin n → ℝ | f p.2 < f p.1} := by
      ext f
      simp only [decCone, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact ⟨fun h p hp => h p.1 p.2 hp, fun h a b hab => h (a, b) hab⟩
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun p _ => ?_
    exact measurableSet_lt (measurable_pi_apply p.2) (measurable_pi_apply p.1)
  have hcone_const : ∀ τ : Equiv.Perm (Fin n),
      μ (permCone priorities τ) = MeasureTheory.Measure.pi (fun _ : Fin n => ν) decCone := by
    intro τ
    have hind_τ : ProbabilityTheory.iIndepFun (fun i ω => priorities (τ i) ω) μ :=
      hIndependent.precomp τ.injective
    have hmap_τ := hind_τ.map_fun_eq_pi_map (fun i => (hMeasurable (τ i)).aemeasurable)
    have hpre : (fun ω i => priorities (τ i) ω) ⁻¹' decCone = permCone priorities τ := rfl
    have hmeas_fun : Measurable (fun ω (i : Fin n) => priorities (τ i) ω) :=
      measurable_pi_iff.mpr fun i => hMeasurable (τ i)
    rw [← hpre, ← MeasureTheory.Measure.map_apply hmeas_fun hdec_meas, hmap_τ]
    have hpi : (fun i : Fin n => MeasureTheory.Measure.map (priorities (τ i)) μ) =
        fun _ : Fin n => ν := funext fun i => hLaw (τ i)
    rw [hpi]
  have hae_inj := ae_inj_of_iIndepFun_nullSingleton μ ν priorities hMeasurable hLaw hIndependent
  have hcompl_null : μ (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ)ᶜ = 0 := by
    refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.ae_iff.mp hae_inj)
    intro ω hnot hmem
    exact hnot (inj_subset_iUnion_permCone priorities hmem)
  have hmeas_union : MeasurableSet (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ) :=
    MeasurableSet.iUnion fun τ => measurableSet_permCone priorities hMeasurable τ
  have hcov_one : μ (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ) = 1 := by
    have h1 : (1 : ℝ≥0∞) = μ (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ) +
        μ (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ)ᶜ := by
      rw [MeasureTheory.measure_add_measure_compl hmeas_union, MeasureTheory.measure_univ]
    rw [hcompl_null, add_zero] at h1
    exact h1.symm
  have hbi : (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ) =
      ⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), permCone priorities τ := by
    ext ω; simp
  have hsum : μ (⋃ τ : Equiv.Perm (Fin n), permCone priorities τ) =
      ∑ τ : Equiv.Perm (Fin n), μ (permCone priorities τ) := by
    rw [hbi, MeasureTheory.measure_biUnion_finset]
    · intro τ₁ _ τ₂ _ hne
      exact pairwiseDisjoint_permCone priorities (Set.mem_univ τ₁) (Set.mem_univ τ₂) hne
    · intro τ _; exact measurableSet_permCone priorities hMeasurable τ
  rw [hcov_one] at hsum
  simp_rw [hcone_const] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hcone_const σ]
  have hfac_ne : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hfac_top : (Nat.factorial n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc MeasureTheory.Measure.pi (fun _ : Fin n => ν) decCone
      = ((Nat.factorial n : ℝ≥0∞))⁻¹ *
          ((Nat.factorial n : ℝ≥0∞) * MeasureTheory.Measure.pi (fun _ : Fin n => ν) decCone) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne hfac_top, one_mul]
    _ = ((Nat.factorial n : ℝ≥0∞))⁻¹ := by rw [← hsum, mul_one]

/-- **Main Result — Treap Law and Exact Expected Edge Depth (`key_tree_law_and_expected_depth`):**
discharges `https://github.com/facebookresearch/atlas-lean`
(`WantedExt/ComputerScience/TreapExpectedDepthWanted.lean`, lines 59–86). Uses
`MeasureTheory.NullSingletonClass ν` (the current non-deprecated Mathlib name for
`MeasureTheory.NoAtoms ν`, which is its `@[deprecated]` alias). -/
theorem key_tree_law_and_expected_depth
    {κ Ω : Type*} [LinearOrder κ] [MeasurableSpace Ω]
    (n : ℕ) (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NullSingletonClass ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (trees : Ω → Treap.Tree κ Unit)
    (hValid : ∀ᵐ ω ∂μ, Treap.Tree.Valid (trees ω))
    (hEntries : ∀ᵐ ω ∂μ, ∀ (key : κ) (priority : ℕ),
      Treap.Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin n, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i) :
    (∀ tree : BinaryTree κ,
      μ {ω | Treap.Tree.keyTree (trees ω) = tree} =
        ((TimeM.uniformPermutation (List.ofFn keys)).map
          BinarySearchTree.fromList) tree) ∧
    (∀ k : Fin n,
      (∫⁻ ω, (edgeDepth (keys k) (Treap.Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) ∧
      TimeM.expectedTime
        (fun xs => ({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ)) := by
  classical
  have hae_inj := ae_inj_of_iIndepFun_nullSingleton μ ν priorities hMeasurable hLaw hIndependent
  let G : Set Ω :=
    {ω | Treap.Tree.Valid (trees ω) ∧
      (∀ (key : κ) (priority : ℕ),
        Treap.Tree.MemNode key () priority (trees ω) ↔
          ∃ i : Fin n, key = keys i ∧
            priority = priorityRank (fun j => priorities j ω) i) ∧
      Function.Injective (fun i => priorities i ω)}
  have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G := (hValid.and (hEntries.and hae_inj)).mono fun ω ⟨hv, he, hi⟩ =>
    ⟨hv, he, hi⟩
  have hG_compl_null : μ Gᶜ = 0 := MeasureTheory.ae_iff.mp hG_ae
  have hkeyTree_on_cone : ∀ ω ∈ G, ∀ σ : Equiv.Perm (Fin n), ω ∈ permCone priorities σ →
      Treap.Tree.keyTree (trees ω) = BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) := by
    intro ω ⟨hvω, heω, hinjω⟩ σ hσ
    let prio : κ → ℕ := fun x =>
      if hx : ∃ i : Fin n, keys i = x then priorityRank (fun j => priorities j ω) hx.choose else 0
    have hprio_eq : ∀ i : Fin n, prio (keys i) = priorityRank (fun j => priorities j ω) i := by
      intro i
      have hex : ∃ j : Fin n, keys j = keys i := ⟨i, rfl⟩
      simp only [prio, hex, ↓reduceDIte]
      congr 1
      exact hkeys.injective hex.choose_spec
    let xs : List κ := List.ofFn fun p => keys (σ p)
    have hlen : xs.length ≤ n := by simp [xs]
    have hnodup : xs.Nodup := (List.nodup_ofFn).mpr (hkeys.injective.comp σ.injective)
    have hdec : ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), i < j →
        prio xs[j] < prio xs[i] := by
      intro i j hi hj hij
      have hi_n : i < n := by simp [xs] at hi; exact hi
      have hj_n : j < n := by simp [xs] at hj; exact hj
      have hxi : xs[i] = keys (σ ⟨i, hi_n⟩) := by simp [xs]
      have hxj : xs[j] = keys (σ ⟨j, hj_n⟩) := by simp [xs]
      rw [hxi, hxj, hprio_eq, hprio_eq]
      exact (priorityRank_lt_iff hinjω (σ ⟨j, hj_n⟩) (σ ⟨i, hi_n⟩)).mp (hσ ⟨i, hi_n⟩ ⟨j, hj_n⟩ hij)
    have hmem : ∀ key p, Treap.Tree.MemNode key () p (trees ω) ↔ key ∈ xs ∧ p = prio key := by
      intro key p
      rw [heω key p]
      constructor
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨List.mem_ofFn.mpr ⟨σ.symm i, by simp⟩, (hprio_eq i).symm⟩
      · rintro ⟨hmem_xs, rfl⟩
        rw [List.mem_ofFn] at hmem_xs
        obtain ⟨q, rfl⟩ := hmem_xs
        exact ⟨σ q, rfl, hprio_eq (σ q)⟩
    exact (Treap.Tree.fromList_eq_keyTree_of_valid_priorityOrder prio n xs (trees ω)
      hlen hnodup hdec hvω hmem).symm
  have hunique_cone : ∀ ω ∈ G, ∃! σ : Equiv.Perm (Fin n), ω ∈ permCone priorities σ := by
    intro ω hω
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp (inj_subset_iUnion_permCone priorities hω.2.2)
    exact ⟨σ, hσ, fun τ hτ => by_contra fun hne =>
      (Set.disjoint_left.mp (pairwiseDisjoint_permCone priorities
        (Set.mem_univ τ) (Set.mem_univ σ) hne) hτ hσ)⟩
  constructor
  · intro tree
    let F : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ =>
      BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) = tree
    let U : Set Ω := ⋃ σ ∈ F, permCone priorities σ
    have hAG : {ω | Treap.Tree.keyTree (trees ω) = tree} ∩ G = U ∩ G := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, U, Set.mem_iUnion]
      constructor
      · rintro ⟨ht, hω⟩
        obtain ⟨σ, hσ, _⟩ := hunique_cone ω hω
        exact ⟨⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ,
          (hkeyTree_on_cone ω hω σ hσ).symm.trans ht⟩, hσ⟩, hω⟩
      · rintro ⟨⟨σ, hmemF, hσ⟩, hω⟩
        exact ⟨(hkeyTree_on_cone ω hω σ hσ).trans (Finset.mem_filter.mp hmemF).2, hω⟩
    have hμA : μ {ω | Treap.Tree.keyTree (trees ω) = tree} = μ U :=
      measure_eq_of_inter_compl_null μ hG_compl_null hAG
    rw [hμA, MeasureTheory.measure_biUnion_finset]
    · have hsum_lhs : ∑ σ ∈ F, μ (permCone priorities σ) =
          (F.card : ℝ≥0∞) * ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
        simp_rw [measure_permCone_eq μ ν priorities hMeasurable hLaw hIndependent]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_lhs, TimeM.uniformPermutation, PMF.map_comp, PMF.map_apply]
      let e : Equiv.Perm (Fin (List.ofFn keys).length) ≃ Equiv.Perm (Fin n) :=
        Equiv.permCongr (finCongr List.length_ofFn)
      rw [tsum_fintype, ← Equiv.sum_comp e.symm]
      simp only [Function.comp_apply]
      have hcard : Fintype.card (Equiv.Perm (Fin (List.ofFn keys).length)) = Nat.factorial n := by
        rw [Fintype.card_perm, Fintype.card_fin, List.length_ofFn]
      have hsum_eq : (∑ σ : Equiv.Perm (Fin n),
          if tree = BinarySearchTree.fromList (List.ofFn fun p => (List.ofFn keys).get (e.symm σ p))
          then (PMF.uniformOfFintype (Equiv.Perm (Fin (List.ofFn keys).length))) (e.symm σ) else 0) =
          (F.card : ℝ≥0∞) * ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
        calc (∑ σ : Equiv.Perm (Fin n),
              if tree = BinarySearchTree.fromList (List.ofFn fun p => (List.ofFn keys).get (e.symm σ p))
              then (PMF.uniformOfFintype (Equiv.Perm (Fin (List.ofFn keys).length))) (e.symm σ) else 0)
            = ∑ σ : Equiv.Perm (Fin n),
                if σ ∈ F then ((Nat.factorial n : ℝ≥0∞))⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hlist : (List.ofFn fun p => (List.ofFn keys).get (e.symm σ p)) =
                  List.ofFn fun p => keys (σ p) := by
                simp [e]
              rw [PMF.uniformOfFintype_apply, hlist, hcard]
              by_cases hmem : σ ∈ F
              · have hst : tree = BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) :=
                  (Finset.mem_filter.mp hmem).2.symm
                simp [hmem, hst]
              · have hne : tree ≠ BinarySearchTree.fromList (List.ofFn fun p => keys (σ p)) := by
                  intro h; apply hmem; exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h.symm⟩
                simp [hmem, hne]
          _ = (F.card : ℝ≥0∞) * ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      convert hsum_eq.symm
    · intro σ₁ _ σ₂ _ hne
      exact pairwiseDisjoint_permCone priorities (Set.mem_univ σ₁) (Set.mem_univ σ₂) hne
    · intro σ _; exact measurableSet_permCone priorities hMeasurable σ
  · intro k
    refine ⟨?_, uniformPermutation_expected_edgeDepth hn keys hkeys k⟩
    let cost : Equiv.Perm (Fin n) → ℝ≥0∞ := fun σ =>
      ((edgeDepth (keys k) (BinarySearchTree.fromList (List.ofFn fun p => keys (σ p))) : ℕ) : ℝ≥0∞)
    have hae_eq : (fun ω => (edgeDepth (keys k) (Treap.Tree.keyTree (trees ω)) : ℝ≥0∞)) =ᵐ[μ]
        (fun ω => ∑ σ : Equiv.Perm (Fin n),
          (permCone priorities σ).indicator (fun _ => cost σ) ω) := by
      refine hG_ae.mono fun ω hω => ?_
      obtain ⟨σ₀, hσ₀, huniq⟩ := hunique_cone ω hω
      dsimp only
      rw [hkeyTree_on_cone ω hω σ₀ hσ₀]
      symm
      rw [Finset.sum_eq_single σ₀]
      · simp [Set.indicator_of_mem hσ₀, cost]
      · intro τ _ hne
        have hnot : ω ∉ permCone priorities τ := fun hτ => hne (huniq τ hτ)
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ σ₀) h
    rw [MeasureTheory.lintegral_congr_ae hae_eq, MeasureTheory.lintegral_finsetSum]
    · have hterm : ∀ σ : Equiv.Perm (Fin n),
          (∫⁻ ω, (permCone priorities σ).indicator (fun _ => cost σ) ω ∂μ) =
            cost σ * ((Nat.factorial n : ℝ≥0∞))⁻¹ := by
        intro σ
        rw [MeasureTheory.lintegral_indicator (measurableSet_permCone priorities hMeasurable σ),
          MeasureTheory.setLIntegral_const,
          measure_permCone_eq μ ν priorities hMeasurable hLaw hIndependent σ]
      simp_rw [hterm, ← Finset.sum_mul, mul_comm _ ((Nat.factorial n : ℝ≥0∞))⁻¹]
      have hunif := uniformPermutation_expected_edgeDepth hn keys hkeys k
      rw [TimeM.expectedTime_uniformPermutation] at hunif
      let e : Equiv.Perm (Fin (List.ofFn keys).length) ≃ Equiv.Perm (Fin n) :=
        Equiv.permCongr (finCongr List.length_ofFn)
      have hre : (∑ σ : Equiv.Perm (Fin (List.ofFn keys).length),
          ((({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList
            (List.ofFn fun p => (List.ofFn keys).get (σ p))) } : TimeM ℕ Unit).time : ℕ) : ℝ≥0∞)) =
          ∑ τ : Equiv.Perm (Fin n), cost τ := by
        refine Fintype.sum_equiv e _ _ fun σ => ?_
        dsimp only [cost]
        rw [list_ofFn_get_permCongr keys σ]
      rw [hre, List.length_ofFn] at hunif
      exact hunif
    · intro σ _
      exact (measurable_const.indicator (measurableSet_permCone priorities hMeasurable σ))

/-! ## Section 4: Adaptive Adversary Counterexamples (`Ω(n)` Depth & `Ω(n)` Rotations) -/

/-- Explicit right-skewed valid treap `skewTreapAux start len` with keys and priorities
`start, start + 1, ..., start + len - 1`, matching a degenerate BST path of edge depth `len - 1`. -/
def skewTreapAux (start : ℕ) : ℕ → Treap.Tree ℕ Unit
  | 0 => .empty
  | m + 1 => .node .empty start () start (skewTreapAux (start + 1) m)

/-- Valid right-skewed treap on `{0, ..., n - 1}` with identical keys and priorities. -/
def skewTreap (n : ℕ) : Treap.Tree ℕ Unit :=
  skewTreapAux 0 n

/-- Lower bound on every key stored in `skewTreapAux start m`. -/
theorem skewTreapAux_allKeys (start : ℕ) : ∀ m k : ℕ,
    k ∈ skewTreapAux start m → start ≤ k := by
  intro m
  induction m generalizing start with
  | zero => intro k hk; exact False.elim hk
  | succ m ih =>
      intro k hk
      rcases hk with h | rfl | hr
      · exact False.elim h
      · exact le_rfl
      · exact le_trans (Nat.le_succ start) (ih (start + 1) k hr)

/-- Lower bound on every priority stored in `skewTreapAux start m`. -/
theorem skewTreapAux_allPrio (start : ℕ) : ∀ m p : ℕ,
    (∃ k u, Treap.Tree.MemNode k u p (skewTreapAux start m)) → start ≤ p := by
  intro m
  induction m generalizing start with
  | zero => rintro p ⟨k, u, h⟩; exact False.elim h
  | succ m ih =>
      rintro p ⟨k, u, h⟩
      rcases h with hl | ⟨_, _, rfl⟩ | hr
      · exact False.elim hl
      · exact le_rfl
      · exact le_trans (Nat.le_succ start) (ih (start + 1) p ⟨k, u, hr⟩)

/-- Every `skewTreapAux start m` satisfies `Treap.Tree.Valid`. -/
theorem skewTreapAux_valid (start : ℕ) : ∀ m : ℕ, Treap.Tree.Valid (skewTreapAux start m)
  | 0 => ⟨trivial, trivial⟩
  | m + 1 => by
      have ih := skewTreapAux_valid (start + 1) m
      refine ⟨⟨trivial, ih.1, trivial, ?_⟩, ⟨trivial, ih.2, trivial, ?_⟩⟩
      · exact Treap.Tree.allNodes_key_iff.mpr fun k hk =>
          Nat.lt_of_lt_of_le (Nat.lt_succ_self start) (skewTreapAux_allKeys (start + 1) m k hk)
      · exact Treap.Tree.allNodes_iff_forall_memNode.mpr fun k u p hmem =>
          le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self start)
            (skewTreapAux_allPrio (start + 1) m p ⟨k, u, hmem⟩))

/-- `skewTreap n` is valid (`Ordered` and `HeapOrdered`). -/
theorem skewTreap_valid (n : ℕ) : Treap.Tree.Valid (skewTreap n) :=
  skewTreapAux_valid 0 n

/-- In `skewTreapAux start (m + 1)`, the maximum key `start + m` has edge depth `m`. -/
theorem skewTreapAux_edgeDepth_last (start : ℕ) : ∀ m : ℕ,
    edgeDepth (start + m) (Treap.Tree.keyTree (skewTreapAux start (m + 1))) = m
  | 0 => by simp [skewTreapAux, Treap.Tree.keyTree, edgeDepth]
  | m + 1 => by
      change edgeDepth (start + (m + 1)) (Treap.Tree.keyTree
        (.node .empty start () start (skewTreapAux (start + 1) (m + 1)))) = m + 1
      dsimp only [Treap.Tree.keyTree, edgeDepth]
      have h1 : ¬(start + (m + 1) < start) := by omega
      have h2 : start < start + (m + 1) := by omega
      simp only [h1, ↓reduceIte, h2]
      have heq : start + (m + 1) = (start + 1) + m := by omega
      rw [heq, skewTreapAux_edgeDepth_last (start + 1) m]

/-- `skewTreap n` realizes edge depth `n - 1` (`Ω(n)`) at key `n - 1` whenever `1 ≤ n`. -/
theorem skewTreap_edgeDepth_linear {n : ℕ} (hn : 1 ≤ n) :
    edgeDepth (n - 1) (Treap.Tree.keyTree (skewTreap n)) = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [skewTreap] using skewTreapAux_edgeDepth_last 0 m

/-- **Single-Operation Rotation Worst Case (`rotationWorstTreap n`):**
root key `n` with minimum priority `0`, whose left subtree is `skewTreapAux 1 (n - 1)`
(keys and priorities `1, ..., n - 1`). All `n - 1` left-subtree keys sit on its right spine. -/
def rotationWorstTreap (n : ℕ) : Treap.Tree ℕ Unit :=
  match n with
  | 0 => .empty
  | m + 1 => .node (skewTreapAux 1 m) (m + 1) () 0 .empty

/-- `rotationWorstTreap n` is a valid min-heap treap for every `n`. -/
theorem rotationWorstTreap_valid : ∀ n : ℕ, Treap.Tree.Valid (rotationWorstTreap n)
  | 0 => ⟨trivial, trivial⟩
  | m + 1 => by
      have hl := skewTreapAux_valid 1 m
      refine ⟨⟨hl.1, trivial, ?_, trivial⟩, ⟨hl.2, trivial, ?_, trivial⟩⟩
      · exact Treap.Tree.allNodes_key_iff.mpr fun k hk => by
          have : ∀ s len k, k ∈ skewTreapAux s len → k < s + len := by
            intro s len
            induction len generalizing s with
            | zero => intro k hk; exact False.elim hk
            | succ len ih =>
                intro k hk
                rcases hk with h | rfl | hr
                · exact False.elim h
                · omega
                · have := ih (s + 1) k hr; omega
          have := this 1 m k hk; omega
      · exact Treap.Tree.allNodes_iff_forall_memNode.mpr fun k u p hmem =>
          le_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (skewTreapAux_allPrio 1 m p ⟨k, u, hmem⟩))

/-- Right-spine length of `skewTreapAux start m`'s key tree equals `m`. -/
theorem rightSpineLenBT_skewTreapAux (start : ℕ) : ∀ m : ℕ,
    rightSpineLenBT (Treap.Tree.keyTree (skewTreapAux start m)) = m
  | 0 => rfl
  | m + 1 => by
      dsimp [skewTreapAux, Treap.Tree.keyTree, rightSpineLenBT]
      rw [rightSpineLenBT_skewTreapAux (start + 1) m, Nat.add_comm]

/-- Deleting the root `n` of `rotationWorstTreap n` incurs `n - 1` rotations (`Ω(n)`). -/
theorem rotationWorstTreap_root_rotationCost {n : ℕ} (hn : 1 ≤ n) :
    rotationCost n (Treap.Tree.keyTree (rotationWorstTreap n)) = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp [rotationWorstTreap, Treap.Tree.keyTree, rotationCost, leftSpineLenBT]
  simp only [lt_irrefl, ↓reduceIte, rightSpineLenBT_skewTreapAux 1 m]

/-- **Adaptive Adversary Separation (`adaptive_adversary_defeats_seidelAragon96`):**
for every `n ≥ 4`, while Seidel–Aragon '96 guarantees expected rotations `< 2` under oblivious
updates (`2 - 1/(k+1) - 1/(n-k) < 2`), an adaptive adversary that observes realized priorities and
assigns keys monotonically (`skewTreap n`, `rotationWorstTreap n`) simultaneously constructs a
valid treap achieving linear `n - 1` edge depth AND a valid treap whose single root deletion
executes `n - 1 ≥ 3 > 2` rotations. -/
theorem adaptive_adversary_defeats_seidelAragon96 {n : ℕ} (hn : 4 ≤ n) :
    Treap.Tree.Valid (skewTreap n) ∧ Treap.Tree.Valid (rotationWorstTreap n) ∧
    edgeDepth (n - 1) (Treap.Tree.keyTree (skewTreap n)) = n - 1 ∧
    rotationCost n (Treap.Tree.keyTree (rotationWorstTreap n)) = n - 1 ∧
    (2 : ℚ) < ((rotationCost n (Treap.Tree.keyTree (rotationWorstTreap n)) : ℕ) : ℚ) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨skewTreap_valid n, rotationWorstTreap_valid n,
    skewTreap_edgeDepth_linear hn1, rotationWorstTreap_root_rotationCost hn1, ?_⟩
  rw [rotationWorstTreap_root_rotationCost hn1]
  exact_mod_cast (show (2 : ℕ) < n - 1 by omega)

end PNP.SeidelAragon96
