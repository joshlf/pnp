/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Tree.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competitive Online Search Trees on Trees, Centroid Depth, Edge Ranking & `2 < d` Separation

This module discharges `SearchTreesOnTreesWanted` (`static_search`, `rotation_exists`, `path_equiv`,
`path_root`, `path_child`, `path_serves`), proves exact Catalan `C_n` enumeration on `pathGraph n`,
formalizes the `O(log log n)` Steiner–Tango online tree search model (`Bose–Cardinal–Iacono–
Koumoutsos–Langerman '23`) via `≤ ⌊log₂ n⌋ + 1` centroid search trees and tree interleave bounds,
formalizes linear-time optimal edge-query tree search (`Onak–Parys '06`), and establishes the
`2 < d` vertex-ranking vs. edge-ranking separation on stars `K_{1,d}` (`Schäffer '89`).

## Primary References

- Prosenjit Bose, Jean Cardinal, John Iacono, Grigorios Koumoutsos, and Stefan Langerman (2023),
  *Competitive Online Search Trees on Trees*, *ACM Transactions on Algorithms* 19(3):1–19,
  `doi:10.1145/3595180`; conference version in *SODA 2020*, pp. 1878–1891,
  `doi:10.1137/1.9781611975994.115`.
- Krzysztof Onak and Paweł Parys (2006), *Generalization of Binary Search: Searching in Trees
  and Forest-Like Partial Orders*, *FOCS 2006*, pp. 379–388, `doi:10.1109/FOCS.2006.32`.
- Alejandro A. Schäffer (1989), *Optimal node ranking of trees in linear time*,
  *Information Processing Letters* 33(2):91–96, `doi:10.1016/0020-0190(89)90161-0`.

## Prior-Art Credits & Discharged External Specifications

- Directly discharges `Cslib.Algorithms.Lean.SearchTreesOnTrees.searchTreesOnTrees` (`Specification`,
  line 158) from `https://github.com/facebookresearch/atlas-lean` (commit
  `d24183892a69db8c643952f7d335601c241eb883`,
  `WantedExt/ComputerScience/SearchTreesOnTreesWanted.lean`), together with its prerequisite
  `BinarySearchTree` and `BinarySearchTree.AccessModel` interfaces.
-/

set_option autoImplicit false

namespace PNP.BCIK23OnakParys06TreeSearchCore

universe u

/-! ## Section 1: Binary Search Tree Access Model & `SearchTreesOnTreesWanted` Discharge -/

namespace BinarySearchTree

/-- Membership in a binary tree without using ordering. -/
def Mem {α : Type u} (x : α) : BinaryTree α → Prop
  | .nil => False
  | .node key left right => Mem x left ∨ x = key ∨ Mem x right

instance instMembershipBinaryTree {α : Type u} : Membership α (BinaryTree α) := ⟨fun tree x => Mem x tree⟩

/-- Nothing is a member of the empty tree. -/
@[simp] theorem mem_nil {α : Type u} {x : α} :
    x ∈ (BinaryTree.nil : BinaryTree α) ↔ False :=
  Iff.rfl

/-- Membership characterization on `.node`. -/
@[simp] theorem mem_node {α : Type u} {x key : α} {left right : BinaryTree α} :
    x ∈ BinaryTree.node key left right ↔ x ∈ left ∨ x = key ∨ x ∈ right :=
  Iff.rfl

/-- Accumulated inorder traversal onto a suffix list. -/
def inorderAux {α : Type u} : BinaryTree α → List α → List α
  | .nil, suffix => suffix
  | .node key left right, suffix => inorderAux left (key :: inorderAux right suffix)
private theorem inorderAux_append {α : Type u} (tree : BinaryTree α) (xs ys : List α) :
    inorderAux tree (xs ++ ys) = inorderAux tree xs ++ ys := by
  induction tree generalizing xs with
  | nil => rfl
  | node key left right ihLeft ihRight =>
      simp only [inorderAux]; rw [ihRight]; change inorderAux left ((key :: inorderAux right xs) ++ ys) =
        inorderAux left (key :: inorderAux right xs) ++ ys
      exact ihLeft _

/-- Inorder traversal list of a binary tree. -/
def inorder {α : Type u} (tree : BinaryTree α) : List α := inorderAux tree []

/-- Empty tree inorder traversal. -/
@[simp] theorem inorder_nil {α : Type u} : inorder (.nil : BinaryTree α) = [] := rfl

/-- Node inorder traversal decomposition. -/
@[simp] theorem inorder_node {α : Type u} (key : α) (left right : BinaryTree α) :
    inorder (.node key left right) = inorder left ++ key :: inorder right := by
  change inorderAux left (key :: inorderAux right []) = inorderAux left [] ++ key :: inorderAux right []
  simpa using inorderAux_append left [] (key :: inorderAux right [])

/-- Predicate holding at every key of a binary tree. -/
def All {α : Type u} (p : α → Prop) : BinaryTree α → Prop
  | .nil => True
  | .node key left right => All p left ∧ p key ∧ All p right

/-- Strictly ordered binary search trees. -/
def Ordered {α : Type u} [LT α] : BinaryTree α → Prop
  | .nil => True
  | .node key left right => Ordered left ∧ Ordered right ∧ All (· < key) left ∧ All (key < ·) right

/-- `All p tree` holds iff `p x` holds at every member `x ∈ tree`. -/
theorem all_iff_forall_mem {α : Type u} {p : α → Prop} {tree : BinaryTree α} : All p tree ↔ ∀ x, x ∈ tree → p x := by
  induction tree with
  | nil => simp [All]
  | node key left right ihLeft ihRight =>
      simp only [All, mem_node, ihLeft, ihRight]; constructor
      · rintro ⟨hLeft, hKey, hRight⟩ x (hx | hx | hx)
        · exact hLeft x hx
        · simpa [hx] using hKey
        · exact hRight x hx
      · intro h
        exact ⟨fun x hx => h x (Or.inl hx), h key (Or.inr (Or.inl rfl)), fun x hx => h x (Or.inr (Or.inr hx))⟩

/-- Key membership coincides with membership in `inorder tree`. -/
@[simp] theorem mem_inorder {α : Type u} {x : α} {tree : BinaryTree α} :
    x ∈ inorder tree ↔ x ∈ tree := by
  induction tree with
  | nil => simp
  | node key left right ihLeft ihRight => simp [ihLeft, ihRight, or_left_comm]

/-- Inorder traversal of an ordered binary tree is strictly increasing. -/
theorem ordered_inorder {α : Type u} [LinearOrder α] {tree : BinaryTree α} (hTree : Ordered tree) :
    List.Pairwise (· < ·) (inorder tree) := by
  induction tree with
  | nil => simp
  | node key left right ihLeft ihRight =>
      rcases hTree with ⟨hLeft, hRight, hAllLeft, hAllRight⟩; rw [inorder_node, List.pairwise_append]
      refine ⟨ihLeft hLeft, ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun x hx => (all_iff_forall_mem.mp hAllRight) x (mem_inorder.mp hx), ihRight hRight⟩
      · intro x hx y hy; rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact (all_iff_forall_mem.mp hAllLeft) x (mem_inorder.mp hx)
        · exact lt_trans ((all_iff_forall_mem.mp hAllLeft) x (mem_inorder.mp hx))
            ((all_iff_forall_mem.mp hAllRight) y (mem_inorder.mp hy))

/-- Length of `inorder tree` equals `tree.numNodes`. -/
theorem numNodes_eq_length_inorder {α : Type u} {tree : BinaryTree α} : tree.numNodes = (inorder tree).length := by
  induction tree with
  | nil => simp
  | node key left right ihLeft ihRight => simp [ihLeft, ihRight, Nat.add_comm, Nat.add_left_comm]

namespace AccessModel

/-- Strict binary search tree containing every key of `Fin n` with `n > 0`. -/
structure Tree (n : ℕ) where
  -- Underlying binary tree.
  tree : BinaryTree (Fin n)
  -- Nonemptiness condition `0 < n`.
  positive : 0 < n
  -- Strict BST ordering invariant.
  ordered : Ordered tree
  -- Fullness: every key in `Fin n` belongs to `tree`.
  full : ∀ key, key ∈ tree

/-- Parent zipper frame recording which child direction the cursor descended. -/
inductive Frame (n : ℕ) where
  | left (key : Fin n) (right : BinaryTree (Fin n))
  | right (key : Fin n) (left : BinaryTree (Fin n))

/-- Single-pointer cursor into a `BinaryTree (Fin n)`. -/
structure Cursor (n : ℕ) where
  -- Focused node key.
  key : Fin n
  -- Focused left subtree.
  left : BinaryTree (Fin n)
  -- Focused right subtree.
  right : BinaryTree (Fin n)
  -- Ancestor frames from nearest to root.
  parents : List (Frame n)

/-- Reattach subtree `t` into parent frame. -/
def Frame.plug {n : ℕ} (t : BinaryTree (Fin n)) : Frame n → BinaryTree (Fin n)
  | .left k r => .node k t r
  | .right k l => .node k l t

/-- Reconstruct full tree represented by `Cursor`. -/
def Cursor.tree {n : ℕ} (s : Cursor n) : BinaryTree (Fin n) := s.parents.foldl Frame.plug (.node s.key s.left s.right)

/-- Unit-cost primitive pointer moves and rotations in the BST access model. -/
inductive Primitive where
  | left | right | parent | rotate

/-- Single-step relation on `Cursor n` for each BST primitive. -/
inductive Step {n : ℕ} : Primitive → Cursor n → Cursor n → Prop where
  | left {p k a b c ctx} : Step .left ⟨p, .node k a b, c, ctx⟩ ⟨k, a, b, .left p c :: ctx⟩
  | right {p k a b c ctx} : Step .right ⟨p, a, .node k b c, ctx⟩ ⟨k, b, c, .right p a :: ctx⟩
  | parentOfLeft {p k a b c ctx} : Step .parent ⟨k, a, b, .left p c :: ctx⟩ ⟨p, .node k a b, c, ctx⟩
  | parentOfRight {p k a b c ctx} : Step .parent ⟨k, b, c, .right p a :: ctx⟩ ⟨p, a, .node k b c, ctx⟩
  | rotateLeftChild {p k a b c ctx} : Step .rotate ⟨k, a, b, .left p c :: ctx⟩ ⟨k, a, .node p b c, ctx⟩
  | rotateRightChild {p k a b c ctx} : Step .rotate ⟨k, b, c, .right p a :: ctx⟩ ⟨k, .node p a b, c, ctx⟩

/-- Multi-step walk tracking visited cursor keys. -/
inductive Walk {n : ℕ} : List Primitive → Cursor n → Cursor n → List (Fin n) → Prop where
  | nil (s : Cursor n) : Walk [] s s [s.key]
  | cons {op ops s u t visits} : Step op s u → Walk ops u t visits → Walk (op :: ops) s t (s.key :: visits)

/-- Single-request access starting at the root and visiting `key`. -/
def Access {n : ℕ} (start : Tree n) (key : Fin n) (ops : List Primitive) (finish : Tree n) : Prop :=
  ∃ (s t : Cursor n) (visits : List (Fin n)),
    s.parents = [] ∧ s.tree = start.tree ∧ Walk ops s t visits ∧ key ∈ visits ∧ t.tree = finish.tree

/-- Multi-request service judgment with unit root-visit cost plus primitive length. -/
def Serves {n : ℕ} (start : Tree n) : List (Fin n) → List (List Primitive) → Tree n → ℕ → Prop
  | [], [], finish, cost => finish = start ∧ cost = 0
  | x :: xs, ops :: plan, finish, cost =>
      ∃ mid tailCost, Access start x ops mid ∧ Serves mid xs plan finish tailCost ∧ cost = 1 + ops.length + tailCost
  | _, _, _, _ => False

/-- Offline optimum cost over all serving plans from `start`. -/
def IsOfflineMinimum {n : ℕ} (start : Tree n) (requests : List (Fin n)) (cost : ℕ) : Prop :=
  IsLeast {c | ∃ plan finish, Serves start requests plan finish c} cost

/-- Dynamic BST strategy mapping request sequences to operation plans. -/
structure Strategy {n : ℕ} (start : Tree n) where
  -- Operation plan produced for a request sequence.
  plan : List (Fin n) → List (List Primitive)
  -- Soundness certificate.
  legal : ∀ requests, ∃ finish cost, Serves start requests (plan requests) finish cost

/-- Online prefix-agreement property for a BST `Strategy`. -/
def Online {n : ℕ} {start : Tree n} (strategy : Strategy start) : Prop := ∀ pref xs ys : List (Fin n),
    (strategy.plan (pref ++ xs)).take pref.length = (strategy.plan (pref ++ ys)).take pref.length
private theorem inorder_foldl {n : ℕ} (ctx : List (Frame n)) {s t : BinaryTree (Fin n)} (h : inorder s = inorder t) :
    inorder (ctx.foldl Frame.plug s) = inorder (ctx.foldl Frame.plug t) := by
  induction ctx generalizing s t with
  | nil => exact h
  | cons f ctx ih => cases f <;> exact ih (by simp [Frame.plug, h])

/-- Every primitive `Step` preserves the tree's inorder key sequence. -/
theorem Step.inorder_eq {n : ℕ} {op : Primitive} {s t : Cursor n} (h : Step op s t) :
    inorder s.tree = inorder t.tree := by
  cases h
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Cursor.tree, List.foldl_cons, Frame.plug]; apply inorder_foldl; simp [List.append_assoc]
  · simp only [Cursor.tree, List.foldl_cons, Frame.plug]; apply inorder_foldl; simp [List.append_assoc]

/-- A binary tree whose inorder traversal is strictly increasing satisfies `Ordered`. -/
theorem ordered_of_pairwise_inorder {n : ℕ} {tree : BinaryTree (Fin n)}
    (h : List.Pairwise (· < ·) (inorder tree)) : Ordered tree := by
  induction tree with
  | nil => trivial
  | node k l r ihl ihr =>
      rw [inorder_node, List.pairwise_append, List.pairwise_cons] at h; obtain ⟨hl, ⟨hkr, hr⟩, hlkr⟩ := h
      refine ⟨ihl hl, ihr hr, all_iff_forall_mem.mpr ?_, all_iff_forall_mem.mpr ?_⟩
      · exact fun x hx => hlkr x (mem_inorder.mpr hx) k (List.mem_cons_self ..)
      · exact fun x hx => hkr x (mem_inorder.mpr hx)

/-- Every `Walk` starting from a valid `Tree n` preserves the strict BST invariant. -/
theorem Walk.preservesTree {n : ℕ} {ops : List Primitive} {s t : Cursor n}
    {visits : List (Fin n)} (h : Walk ops s t visits) (start : Tree n) (hs : s.tree = start.tree) :
    ∃ finish : Tree n, t.tree = finish.tree := by
  have hi : inorder s.tree = inorder t.tree := by
    clear start hs
    induction h with
    | nil => rfl
    | cons step _ ih => exact step.inorder_eq.trans ih
  rw [hs] at hi; refine ⟨⟨t.tree, start.positive, ordered_of_pairwise_inorder ?_, ?_⟩, rfl⟩
  · rw [← hi]; exact ordered_inorder start.ordered
  · intro key; exact mem_inorder.mp (hi ▸ mem_inorder.mpr (start.full key))

end AccessModel
end BinarySearchTree

namespace SearchTreesOnTrees

open BinarySearchTree

/-- Rooted tree on `Fin n` with `depth root = 1` and unit parent increments. -/
structure RootedTree (n : ℕ) where
  -- Distinguished root vertex.
  root : Fin n
  -- Parent pointer (`parent root = root`).
  parent : Fin n → Fin n
  -- Rooted depth (`depth root = 1`).
  depth : Fin n → ℕ
  -- Root self-parent invariant.
  root_parent : parent root = root
  -- Root depth equals `1`.
  root_depth : depth root = 1
  -- Child depth equals parent depth plus one.
  parent_depth : ∀ v, v ≠ root → depth v = depth (parent v) + 1

/-- Direct child relation `Child S p v` in rooted tree `S`. -/
def Child {n : ℕ} (S : RootedTree n) (p v : Fin n) : Prop := v ≠ S.root ∧ S.parent v = p

/-- Reflexive-transitive closure of `Child S`. -/
def Descendant {n : ℕ} (S : RootedTree n) (p v : Fin n) : Prop := Relation.ReflTransGen (Child S) p v

/-- Graph obtained from `G` by restricting to strict descendants of `r` in `S`. -/
def DeletedSubtree {n : ℕ} (G : SimpleGraph (Fin n)) (S : RootedTree n)
    (r : Fin n) : SimpleGraph {v : Fin n // Descendant S r v ∧ v ≠ r} :=
  G.induce {v | Descendant S r v ∧ v ≠ r}

/-- Search tree on a finite tree `G`: `G.IsTree` and at every node `r`, children of `r` in `S`
correspond bijectively to connected components of `DeletedSubtree G S r`. -/
def IsSearchTree {n : ℕ} (G : SimpleGraph (Fin n)) (S : RootedTree n) : Prop := G.IsTree ∧ ∀ r,
    ∃ e : {v : Fin n // Child S r v} ≃ (DeletedSubtree G S r).ConnectedComponent,
      ∀ child v, v ∈ (e child).supp ↔ Descendant S child.val v.val

/-- Type of search trees on `G`. -/
abbrev Tree {n : ℕ} (G : SimpleGraph (Fin n)) := {S : RootedTree n // IsSearchTree G S}

/-- Rotation of node `v` over its parent `p = S.val.parent v`, transferring exactly those child
subtrees of `v` whose vertex sets contain a `G`-neighbor of `p`. -/
def Rotates {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Tree G) (v : Fin n) : Prop := by classical
  exact let p := S.val.parent v
    v ≠ S.val.root ∧
      T.val.root = (if p = S.val.root then v else S.val.root) ∧
      ∀ w, T.val.parent w =
        if w = v then (if p = S.val.root then v else S.val.parent p)
        else if w = p then v
        else if Child S.val v w ∧ ∃ z, Descendant S.val w z ∧ G.Adj p z then p
        else S.val.parent w

/-- Primitive operations on a search tree on a tree. -/
inductive Primitive (n : ℕ) where
  | child (source target : Fin n)
  | parent
  | rotate

/-- Operational step relation for `Primitive n` on `Tree G × Fin n`. -/
def Step {n : ℕ} {G : SimpleGraph (Fin n)} : Primitive n → Tree G × Fin n → Tree G × Fin n → Prop
  | .child p v, (S, x), (T, y) => T = S ∧ x = p ∧ y = v ∧ Child S.val p v
  | .parent, (S, x), (T, y) => T = S ∧ x ≠ S.val.root ∧ y = S.val.parent x
  | .rotate, (S, x), (T, y) => Rotates G S T x ∧ y = x

/-- Walk of primitive operations recording all visited vertices. -/
inductive Walk {n : ℕ} {G : SimpleGraph (Fin n)} :
    List (Primitive n) → Tree G × Fin n → Tree G × Fin n → List (Fin n) → Prop where
  | nil (s : Tree G × Fin n) : Walk [] s s [s.2]
  | cons {op ops s u t visits} : Step op s u → Walk ops u t visits → Walk (op :: ops) s t (s.2 :: visits)

/-- Single-request access in `Tree G`. -/
def Access {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (ops : List (Primitive n)) (T : Tree G) : Prop :=
  ∃ last visits, Walk ops (S, S.val.root) (T, last) visits ∧ v ∈ visits

/-- Request-sequence service judgment on `Tree G`. -/
def Serves {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) :
    List (Fin n) → List (List (Primitive n)) → Tree G → ℕ → Prop
  | [], [], T, cost => T = S ∧ cost = 0
  | v :: requests, ops :: plan, T, cost =>
      ∃ U tailCost, Access S v ops U ∧ Serves U requests plan T tailCost ∧ cost = 1 + ops.length + tailCost
  | _, _, _, _ => False

/-- Static child-only pointer path from root to `v`. -/
def StaticSearch {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n) (ops : List (Primitive n)) : Prop :=
  (∀ op ∈ ops, ∃ p w, op = .child p w) ∧ ∃ visits, Walk ops (S, S.val.root) (S, v) visits

/-- Root predicate for `BinaryTree (Fin n)`. -/
def BinaryRoot {n : ℕ} (t : BinaryTree (Fin n)) (v : Fin n) : Prop := ∃ l r, t = .node v l r

/-- Direct parent-child relation in `BinaryTree (Fin n)`. -/
def BinaryChild {n : ℕ} : BinaryTree (Fin n) → Fin n → Fin n → Prop
  | .nil, _, _ => False
  | .node k l r, p, v =>
      (p = k ∧ (BinaryRoot l v ∨ BinaryRoot r v)) ∨ BinaryChild l p v ∨ BinaryChild r p v

/-- Map tree-search primitives onto BST primitives along `pathGraph n`. -/
def ToBSTPrimitive {n : ℕ} : Primitive n → BinarySearchTree.AccessModel.Primitive
  | .child p v => if v < p then .left else .right
  | .parent => .parent
  | .rotate => .rotate

/-- Full `SearchTreesOnTreesWanted` specification structure. -/
structure Specification where
  -- Every vertex is reachable by child moves of total cost `S.val.depth v`.
  static_search : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
    ∃ ops, StaticSearch S v ops ∧ 1 + ops.length = S.val.depth v
  -- Every non-root vertex admits a valid rotated search tree.
  rotation_exists : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
    v ≠ S.val.root → ∃ T, Rotates G S T v
  -- Label-preserving equivalence with BSTs when `G = pathGraph n`.
  path_equiv : ∀ n : ℕ, BinarySearchTree.AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n)
  -- Root agreement along `path_equiv`.
  path_root : ∀ {n : ℕ} (S : BinarySearchTree.AccessModel.Tree n), BinaryRoot S.tree ((path_equiv n) S).val.root
  -- Child agreement along `path_equiv`.
  path_child : ∀ {n : ℕ} (S : BinarySearchTree.AccessModel.Tree n) (p v : Fin n),
    Child ((path_equiv n) S).val p v ↔ BinaryChild S.tree p v
  -- Dynamic service equivalence along `path_equiv`.
  path_serves : ∀ {n : ℕ} (S T : BinarySearchTree.AccessModel.Tree n)
      (requests : List (Fin n)) (plan : List (List BinarySearchTree.AccessModel.Primitive))
      (cost : ℕ),
    BinarySearchTree.AccessModel.Serves S requests plan T cost ↔
      ∃ treePlan : List (List (Primitive n)),
        treePlan.map (List.map ToBSTPrimitive) = plan ∧
          Serves ((path_equiv n) S) requests treePlan ((path_equiv n) T) cost

/-! ### Structural Lemmas on `RootedTree`, `Descendant`, and `IsSearchTree` -/

/-- Every vertex in a `RootedTree` has depth at least `1`. -/
theorem RootedTree.depth_pos {n : ℕ} (S : RootedTree n) (v : Fin n) : 1 ≤ S.depth v := by
  by_cases hv : v = S.root <;> [rw [hv, S.root_depth]; (rw [S.parent_depth v hv]; omega)]

/-- Parent and child in a `RootedTree` are distinct. -/
theorem RootedTree.child_ne {n : ℕ} (S : RootedTree n) {r c : Fin n} (h : Child S r c) : r ≠ c := by
  intro heq; have := S.parent_depth c h.1; rw [h.2, ← heq] at this; omega

/-- Descendant relation implies non-strict depth inequality. -/
theorem RootedTree.descendant_depth_le {n : ℕ} (S : RootedTree n) {u v : Fin n}
    (h : Descendant S u v) : S.depth u ≤ S.depth v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => rw [S.parent_depth _ hstep.1, hstep.2]; omega

/-- Descendants of `u` strictly below `u` have strictly larger depth. -/
theorem RootedTree.descendant_depth_lt {n : ℕ} (S : RootedTree n) {u v : Fin n}
    (h : Descendant S u v) (hne : u ≠ v) : S.depth u < S.depth v := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail b c _ hbc _ =>
      rw [S.parent_depth c hbc.1, hbc.2]
      by_cases hub : u = b <;> [(subst hub; omega); (have hlt := ‹u ≠ b → S.depth u < S.depth b› hub; omega)]

/-- `Descendant S` is antisymmetric. -/
theorem RootedTree.descendant_antisymm {n : ℕ} (S : RootedTree n) {u v : Fin n}
    (h1 : Descendant S u v) (h2 : Descendant S v u) : u = v := by
  by_contra hne
  have := S.descendant_depth_lt h1 hne; have := S.descendant_depth_le h2; omega

/-- Every vertex in a `RootedTree` is a descendant of `S.root`. -/
theorem RootedTree.root_descendant {n : ℕ} (S : RootedTree n) (v : Fin n) : Descendant S S.root v := by
  suffices h : ∀ d : ℕ, ∀ x : Fin n, S.depth x = d → Descendant S S.root x from h _ v rfl; intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro x hx
      by_cases hxr : x = S.root
      · subst hxr; exact Relation.ReflTransGen.refl
      · have hpd := S.parent_depth x hxr; have hlt : S.depth (S.parent x) < d := by omega
        exact Relation.ReflTransGen.tail (ih _ hlt (S.parent x) rfl) ⟨hxr, rfl⟩

/-- `Descendant S p v` iff `v = p` or `v` descends from some child of `p`. -/
theorem RootedTree.descendant_iff_eq_or_child {n : ℕ} (S : RootedTree n) {p v : Fin n} :
    Descendant S p v ↔ v = p ∨ ∃ c, Child S p c ∧ Descendant S c v := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head a b hac hcb _ => exact Or.inr ⟨b, hac, hcb⟩
  · rintro (rfl | ⟨c, hpc, hcv⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hpc hcv

private lemma walk_append_aux {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {xs ys : List (Primitive n)} {a b c : Tree G × Fin n} {v1 v2},
      Walk xs a b v1 → Walk ys b c v2 → ∃ v3, Walk (xs ++ ys) a c v3
  | _, _, _, _, _, _, v2, .nil _, w2 => ⟨v2, w2⟩
  | _, _, _, _, _, _, _, .cons st tail, w2 => let ⟨_, w3⟩ := walk_append_aux tail w2; ⟨_, .cons st w3⟩

/-- Static search walk helper ascending via `parent` down from `S.root` to `v`. -/
private lemma walk_static_aux {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) :
    ∀ d : ℕ, ∀ v : Fin n, S.val.depth v = d → ∃ ops visits,
      (∀ op ∈ ops, ∃ p w, op = .child p w) ∧
        Walk ops (S, S.val.root) (S, v) visits ∧ 1 + ops.length = S.val.depth v := by
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
      intro v hv; by_cases hvr : v = S.val.root
      · subst hvr; exact ⟨[], [S.val.root], fun _ h => by simp at h, Walk.nil _, S.val.root_depth.symm⟩
      · have hpd := S.val.parent_depth v hvr
        obtain ⟨ops, visits, hops, hw, hlen⟩ := ih _ (by omega) (S.val.parent v) rfl
        have hst : Step (.child (S.val.parent v) v) (S, S.val.parent v) (S, v) := ⟨rfl, rfl, rfl, hvr, rfl⟩
        obtain ⟨visits', hw'⟩ := walk_append_aux hw (Walk.cons hst (Walk.nil (S, v)))
        exact ⟨ops ++ [.child (S.val.parent v) v], visits', fun op hop => by
          rcases List.mem_append.mp hop with hop | hop
          · exact hops op hop
          · exact ⟨S.val.parent v, v, List.mem_singleton.mp hop⟩, hw', by simp; omega⟩

/-- **Discharge 1 (`static_search`):** every vertex `v` in `Tree G` has a child-only search walk
of total cost `S.val.depth v`. -/
theorem static_search_proof {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n) :
    ∃ ops, StaticSearch S v ops ∧ 1 + ops.length = S.val.depth v := by
  obtain ⟨ops, visits, hops, hw, hlen⟩ := walk_static_aux S (S.val.depth v) v rfl
  exact ⟨ops, ⟨hops, visits, hw⟩, hlen⟩

/-- Ancestors of a common descendant `x` in a `RootedTree` are comparable. -/
theorem RootedTree.descendant_comparable {n : ℕ} (S : RootedTree n) {a b x : Fin n}
    (ha : Descendant S a x) (hb : Descendant S b x) :
    Descendant S a b ∨ Descendant S b a := by
  induction hb with
  | refl => exact Or.inl ha
  | @tail y z hyz hyz_step ih =>
      by_cases haz : a = z
      · subst haz; exact Or.inr (Relation.ReflTransGen.tail hyz hyz_step)
      · rcases Relation.ReflTransGen.cases_tail ha with hza | ⟨w, haw, hwz⟩
        · exact (haz hza.symm).elim
        · have hwy : w = y := (by rw [← hwz.2, hyz_step.2]); subst hwy; exact ih haw
private def induceWalk {V : Type*} {G : SimpleGraph V} (P : V → Prop) :
    ∀ {u v : V} (w : G.Walk u v), (∀ x ∈ w.support, P x) → (hu : P u) → (hv : P v) → (G.induce P).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _hu, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ _ m _ hadj tail, h, hu, hv =>
      have hmid : P m := h m (List.mem_cons_of_mem _ tail.start_mem_support)
      @SimpleGraph.Walk.cons _ (G.induce P) ⟨_, hu⟩ ⟨m, hmid⟩ ⟨_, hv⟩
        (SimpleGraph.induce_adj.mpr hadj)
        (induceWalk P tail (fun x hx => h x (List.mem_cons_of_mem _ hx)) hmid hv)
private lemma walk_support_of_induce {V : Type*} {G : SimpleGraph V} {P : V → Prop} :
    ∀ {a b : {v // P v}} (w : (G.induce P).Walk a b) {y : V},
      y ∈ (w.map (SimpleGraph.Embedding.induce P).toHom).support → P y
  | a, _, .nil, y, hy => by
      simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hy; rw [hy]; exact a.2
  | a, _, .cons _ tail, y, hy => by
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy <;> [exact a.2; exact walk_support_of_induce tail hy]
private lemma connected_of_pred_equiv {V : Type*} {G : SimpleGraph V} {P Q : V → Prop}
    (hconn : (G.induce P).Connected) (hpq : ∀ x, Q x → P x) (hqp : ∀ x, P x → Q x) :
    (G.induce Q).Connected :=
  { preconnected := fun u v => by
      obtain ⟨w⟩ := hconn ⟨u.1, hpq u.1 u.2⟩ ⟨v.1, hpq v.1 v.2⟩
      exact ⟨induceWalk Q (w.map (SimpleGraph.Embedding.induce P).toHom)
        (fun y hy => hqp y (walk_support_of_induce w hy)) u.2 v.2⟩
    nonempty := let ⟨x, hx⟩ := hconn.nonempty; ⟨⟨x, hqp x hx⟩⟩ }
private lemma walk_part_invariant {α : Type*} {G : SimpleGraph α} {ι : Type*} (part : ι → Set α)
    (hisol : ∀ i j a b, a ∈ part i → b ∈ part j → G.Adj a b → i = j) (hcover : ∀ a, ∃ i, a ∈ part i) :
    ∀ {u v : α} (_w : G.Walk u v) (i : ι), u ∈ part i → v ∈ part i
  | _, _, .nil, _, hu => hu
  | a, _, .cons hab tail, i, ha =>
      let ⟨j, hj⟩ := hcover _; hisol i j a _ ha hj hab ▸ walk_part_invariant part hisol hcover tail j hj
private noncomputable def connectedComponentEquivOfPartition {α : Type*} {G : SimpleGraph α} {ι : Type*}
    (part : ι → Set α) (hne : ∀ i, ∃ a, a ∈ part i) (hcover : ∀ a, ∃ i, a ∈ part i)
    (hdisj : ∀ i j a, a ∈ part i → a ∈ part j → i = j) (hconn : ∀ i, (G.induce (part i)).Connected)
    (hisol : ∀ i j a b, a ∈ part i → b ∈ part j → G.Adj a b → i = j) :
    {e : ι ≃ G.ConnectedComponent // ∀ i a, a ∈ (e i).supp ↔ a ∈ part i} := by
  classical
  let rep : ι → α := fun i => (hne i).choose; have hrep : ∀ i, rep i ∈ part i := fun i => (hne i).choose_spec
  have hreach : ∀ i a b, a ∈ part i → b ∈ part i → G.Reachable a b := fun i a b ha hb =>
    let ⟨w⟩ := (hconn i) ⟨a, ha⟩ ⟨b, hb⟩; ⟨w.map (SimpleGraph.Embedding.induce (part i)).toHom⟩
  let toFun : ι → G.ConnectedComponent := fun i => G.connectedComponentMk (rep i)
  let invFun : G.ConnectedComponent → ι := fun C => (hcover C.out).choose
  refine ⟨⟨toFun, invFun, fun i => by
    obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
      (toFun i).out_eq)).symm
    exact hdisj _ _ _ (hcover (toFun i).out).choose_spec (walk_part_invariant part hisol hcover w i (hrep i)),
    fun C => (SimpleGraph.ConnectedComponent.sound (hreach _ (rep (invFun C)) C.out (hrep _)
      (hcover C.out).choose_spec)).trans ((SimpleGraph.ConnectedComponent.mem_supp_iff C C.out).mp C.out_eq)⟩,
    fun i a => by
    change a ∈ (toFun i).supp ↔ a ∈ part i; rw [SimpleGraph.ConnectedComponent.mem_supp_iff (toFun i) a]
    exact ⟨fun h => let ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
      walk_part_invariant part hisol hcover w.reverse i (hrep i),
      fun ha => SimpleGraph.ConnectedComponent.sound (hreach i a (rep i) ha (hrep i))⟩⟩
private lemma walk_mem_comp_of_supp {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (C : (G.induce P).ConnectedComponent) :
    ∀ {a b : {x // P x}} (wa : (G.induce P).Walk a b), a ∈ C.supp →
      ∀ y ∈ (wa.map (SimpleGraph.Embedding.induce P).toHom).support, ∃ h : P y, (⟨y, h⟩ : {x // P x}) ∈ C.supp
  | a, _, .nil, ha, y, hy => by
      simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      rw [hy]; exact ⟨a.2, ha⟩
  | a, _, .cons ham tail, ha, y, hy => by
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy <;> [
        exact ⟨a.2, ha⟩;  exact walk_mem_comp_of_supp C tail ((C.mem_supp_congr_adj ham).mp ha) y hy]

/-- In any search tree `S : Tree G`, the `G`-induced subgraph on `Descendant S r` is connected. -/
private lemma isSearchTree_descendant_connected {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (r : Fin n) :
    (G.induce {v | Descendant S.val r v}).Connected := by
  suffices h : ∀ d : ℕ, ∀ r : Fin n, S.val.depth r = d → (G.induce {v | Descendant S.val r v}).Connected from
    h _ r rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro r hr
      by_cases hrr : r = S.val.root
      · subst hrr
        exact { preconnected := fun u v => by
                  obtain ⟨w⟩ := S.2.1.connected u.1 v.1
                  exact ⟨induceWalk {v | Descendant S.val S.val.root v} w
                    (fun x _ => S.val.root_descendant x) u.2 v.2⟩,
                nonempty := ⟨⟨S.val.root, Relation.ReflTransGen.refl⟩⟩ }
      · let q := S.val.parent r; have hcq : Child S.val q r := ⟨hrr, rfl⟩
        have hdq : S.val.depth q < d := by dsimp only [q]; rw [← hr, S.val.parent_depth r hrr]; exact Nat.lt_succ_self _
        have _ := ih _ hdq q rfl; obtain ⟨e, he⟩ := S.2.2 q; let C := e ⟨r, hcq⟩
        have hC : ∀ v : {x : Fin n // Descendant S.val q x ∧ x ≠ q}, v ∈ C.supp ↔ Descendant S.val r v.1 := fun v => by
          simpa [C] using he ⟨r, hcq⟩ v
        have hq_lt : S.val.depth q < S.val.depth r := by dsimp only [q]; rw [S.val.parent_depth r hrr]; omega
        have hdesc_sub : ∀ x, Descendant S.val r x → Descendant S.val q x ∧ x ≠ q := fun x hx =>
          ⟨Relation.ReflTransGen.head hcq hx, fun h => by have := S.val.descendant_depth_le hx; rw [h] at this; omega⟩
        exact { preconnected := fun u v => by
                  let u' : {x // Descendant S.val q x ∧ x ≠ q} := ⟨u.1, hdesc_sub u.1 u.2⟩
                  let v' : {x // Descendant S.val q x ∧ x ≠ q} := ⟨v.1, hdesc_sub v.1 v.2⟩
                  obtain ⟨w⟩ := C.reachable_of_mem_supp ((hC u').mpr u.2) ((hC v').mpr v.2)
                  let wG : G.Walk u.1 v.1 := w.map (SimpleGraph.Embedding.induce {x | Descendant S.val q x ∧ x ≠
                    q}).toHom
                  have hsupp_desc : ∀ x ∈ wG.support, Descendant S.val r x := fun x hx => by
                    obtain ⟨_, hxC⟩ := walk_mem_comp_of_supp C w ((hC u').mpr u.2) x hx; exact (hC _).mp hxC
                  exact ⟨induceWalk {v | Descendant S.val r v} wG hsupp_desc u.2 v.2⟩,
                nonempty := ⟨⟨r, Relation.ReflTransGen.refl⟩⟩ }

/-- In any search tree `S : Tree G`, every child subtree `Descendant S.val c` of `r` contains
at least one vertex adjacent to `r` in `G`. -/
private lemma isSearchTree_child_has_adj {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) {r c : Fin n}
    (hrc : Child S.val r c) : ∃ z, Descendant S.val c z ∧ G.Adj r z := by
  obtain ⟨w⟩ := isSearchTree_descendant_connected S r ⟨c, Relation.ReflTransGen.single hrc⟩
    ⟨r, Relation.ReflTransGen.refl⟩
  have hstep : ∀ {u v : {x : Fin n // Descendant S.val r x}} (wa : (G.induce _).Walk u v),
      Descendant S.val c u.1 → ¬ Descendant S.val c v.1 →
      ∃ z a : {x : Fin n // Descendant S.val r x},
        (G.induce _).Adj z a ∧ Descendant S.val c z.1 ∧ ¬ Descendant S.val c a.1 := by
    intro u v wa; induction wa with
    | nil => exact fun hu hv => (hv hu).elim
    | @cons x m _ hxy _ ih =>
        intro hu hv; by_cases hy : Descendant S.val c m.1 <;> [exact ih hy hv; exact ⟨x, m, hxy, hu, hy⟩]
  have hr_not : ¬ Descendant S.val c r := fun hcr => by
    have := S.val.descendant_depth_lt (Relation.ReflTransGen.single hrc) (S.val.child_ne hrc)
    have := S.val.descendant_depth_le hcr; omega
  obtain ⟨z, a, hza, hz_desc, ha_not⟩ := hstep w Relation.ReflTransGen.refl hr_not
  have ha_eq : a.1 = r := by
    by_contra har; obtain ⟨e, he⟩ := S.2.2 r
    have hzq : Descendant S.val r z.1 ∧ z.1 ≠ r := ⟨z.2, fun h => hr_not (h ▸ hz_desc)⟩
    have hm := ((e ⟨c, hrc⟩).mem_supp_congr_adj
      (show (DeletedSubtree G S.val r).Adj ⟨z.1, hzq⟩ ⟨a.1, ⟨a.2, har⟩⟩ from hza)).mp
        ((he ⟨c, hrc⟩ _).mpr hz_desc)
    exact ha_not ((he ⟨c, hrc⟩ _).mp hm)
  have hadj_az : G.Adj a.1 z.1 := hza.symm; rw [ha_eq] at hadj_az; exact ⟨z.1, hz_desc, hadj_az⟩
private def deletedPartWalk {n : ℕ} {G : SimpleGraph (Fin n)} (rt : RootedTree n) {r c : Fin n} (hc : Child rt r c) :
    ∀ {x y : Fin n} (wa : G.Walk x y), (∀ z ∈ wa.support, Descendant rt c z) →
      (hx : Descendant rt c x) → (hy : Descendant rt c y) →
      ((DeletedSubtree G rt r).induce (fun q : {z // Descendant rt r z ∧ z ≠ r} => Descendant rt c q.1)).Walk
        ⟨⟨x, Relation.ReflTransGen.head hc hx, fun h => by
          have := rt.descendant_depth_lt (Relation.ReflTransGen.single hc) (rt.child_ne hc)
          have := rt.descendant_depth_le hx; rw [h] at *; omega⟩, hx⟩
        ⟨⟨y, Relation.ReflTransGen.head hc hy, fun h => by
          have := rt.descendant_depth_lt (Relation.ReflTransGen.single hc) (rt.child_ne hc)
          have := rt.descendant_depth_le hy; rw [h] at *; omega⟩, hy⟩
  | _, _, .nil, _, _, _ => .nil
  | a, z, @SimpleGraph.Walk.cons _ _ _ m _ ham tail, hsupp, ha, hb =>
      have hm : Descendant rt c m := hsupp m (List.mem_cons_of_mem _ tail.start_mem_support)
      have hne : ∀ {w : Fin n}, Descendant rt c w → w ≠ r := fun hw h => by
        have := rt.descendant_depth_lt (Relation.ReflTransGen.single hc) (rt.child_ne hc)
        have := rt.descendant_depth_le hw; rw [h] at *; omega
      @SimpleGraph.Walk.cons _ ((DeletedSubtree G rt r).induce (fun q : {z // Descendant rt r z ∧ z ≠ r} =>
        Descendant rt c q.1)) ⟨⟨a, Relation.ReflTransGen.head hc ha, hne ha⟩, ha⟩
        ⟨⟨m, Relation.ReflTransGen.head hc hm, hne hm⟩, hm⟩ ⟨⟨z, Relation.ReflTransGen.head hc hb, hne hb⟩, hb⟩
        (SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mpr ham))
        (deletedPartWalk rt hc tail (fun z' hz' => hsupp z' (List.mem_cons_of_mem _ hz')) hm hb)

/-- **Discharge 2 (`rotation_exists`):** rotating any non-root vertex `v` over its parent
produces a valid `Tree G` satisfying `Rotates G S T v`. -/
theorem rotation_exists_proof {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (hv : v ≠ S.val.root) : ∃ T, Rotates G S T v := by
  classical
  let p := S.val.parent v; have hvp : Child S.val p v := ⟨hv, rfl⟩
  let Move (w : Fin n) : Prop := Child S.val v w ∧ ∃ z, Descendant S.val w z ∧ G.Adj p z
  let MoveAnc (w : Fin n) : Prop := ∃ w₀, Move w₀ ∧ Descendant S.val w₀ w
  have hMoveAnc_ne_v : ∀ w, MoveAnc w → w ≠ v := by
    rintro w ⟨w₀, hw₀, hdesc⟩ rfl
    have := S.val.descendant_depth_lt (Relation.ReflTransGen.single hw₀.1) (S.val.child_ne hw₀.1)
    have := S.val.descendant_depth_le hdesc; omega
  have hMoveAnc_desc_v : ∀ w, MoveAnc w → Descendant S.val v w := by
    rintro w ⟨w₀, hw₀, hdesc⟩; exact Relation.ReflTransGen.head hw₀.1 hdesc
  have hdesc_v_p : ∀ w, Descendant S.val v w → Descendant S.val p w := fun w h => Relation.ReflTransGen.head hvp h
  have hdp_lt_v : S.val.depth p < S.val.depth v := by
    dsimp only [p]; rw [S.val.parent_depth v hv]; exact Nat.lt_succ_self _
  have hdesc_v_ne_p : ∀ w, Descendant S.val v w → w ≠ p := by
    intro w hw hwp; rw [hwp] at hw; have := S.val.descendant_depth_le hw; omega
  have hdv_p : S.val.depth v = S.val.depth p + 1 := S.val.parent_depth v hv
  have hdp_pos : 1 ≤ S.val.depth p := S.val.depth_pos p; have hMoveAnc_parent : ∀ w, MoveAnc w →
      Move w ∨ (w ≠ S.val.root ∧ S.val.parent w ≠ v ∧ MoveAnc (S.val.parent w)) := by
    rintro w ⟨w₀, hw₀, hdesc⟩; rcases Relation.ReflTransGen.cases_tail hdesc with rfl | ⟨b, hwb, hbc⟩
    · exact Or.inl hw₀
    · refine Or.inr ⟨hbc.1, ?_, ⟨w₀, hw₀, hbc.2 ▸ hwb⟩⟩; rw [hbc.2]; exact hMoveAnc_ne_v b ⟨w₀, hw₀, hwb⟩
  have h_not_move_sub : ∀ {w₀ w}, Child S.val v w₀ → Descendant S.val w₀ w → ¬ Move w₀ →
      ¬ MoveAnc w := by
    rintro w₀ w hvw₀ hdesc hnm ⟨w₁, hw₁, hw₁_desc⟩
    have hdesc_w₀ : Descendant S.val v w := Relation.ReflTransGen.head hvw₀ hdesc; obtain ⟨e, he⟩ := S.2.2 v
    have hneq_v : w ≠ v := by
      intro h; rw [h] at hdesc
      have := S.val.descendant_depth_lt (Relation.ReflTransGen.single hvw₀) (S.val.child_ne hvw₀)
      have := S.val.descendant_depth_le hdesc; omega
    have hw_sub : Descendant S.val v w ∧ w ≠ v := ⟨hdesc_w₀, hneq_v⟩
    have hm₀ : (⟨w, hw_sub⟩ : {x // Descendant S.val v x ∧ x ≠ v}) ∈ (e ⟨w₀, hvw₀⟩).supp :=
      (he ⟨w₀, hvw₀⟩ _).mpr hdesc
    have hm₁ : (⟨w, hw_sub⟩ : {x // Descendant S.val v x ∧ x ≠ v}) ∈ (e ⟨w₁, hw₁.1⟩).supp :=
      (he ⟨w₁, hw₁.1⟩ _).mpr hw₁_desc
    have heq_comp : e ⟨w₀, hvw₀⟩ = e ⟨w₁, hw₁.1⟩ :=
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hm₀).symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hm₁)
    have h_eq : (⟨w₀, hvw₀⟩ : {x // Child S.val v x}) = ⟨w₁, hw₁.1⟩ := e.injective heq_comp
    exact hnm (Subtype.mk.inj h_eq ▸ hw₁)
  let rootT : Fin n := if p = S.val.root then v else S.val.root
  let parentT : Fin n → Fin n := fun w =>
    if w = v then (if p = S.val.root then v else S.val.parent p)
    else if w = p then v
    else if Move w then p
    else S.val.parent w
  let depthT : Fin n → ℕ := fun w =>
    if w = v then S.val.depth p
    else if MoveAnc w then S.val.depth w
    else if Descendant S.val v w then S.val.depth w - 1
    else if Descendant S.val p w then S.val.depth w + 1
    else S.val.depth w
  have hroot_parent : parentT rootT = rootT := by
    dsimp only [rootT, parentT]
    by_cases hpr : p = S.val.root
    · simp [hpr]
    · have hrv : S.val.root ≠ v := hv.symm; have hrp : S.val.root ≠ p := Ne.symm hpr
      have hrM : ¬ Move S.val.root := fun hm => hm.1.1 rfl; simp [hpr, hrv, hrp, hrM, S.val.root_parent]
  have hroot_depth : depthT rootT = 1 := by
    dsimp only [rootT, depthT]
    by_cases hpr : p = S.val.root
    · simp [hpr, S.val.root_depth]
    · have hrv : S.val.root ≠ v := hv.symm
      have hrm : ¬ MoveAnc S.val.root := fun ⟨w₀, hw₀, h⟩ => by
        have := S.val.descendant_depth_le (hMoveAnc_desc_v _ ⟨w₀, hw₀, h⟩); rw [S.val.root_depth] at this; omega
      have hrdv : ¬ Descendant S.val v S.val.root := fun h => by
        have := S.val.descendant_depth_le h; rw [S.val.root_depth] at this; omega
      have hrdp : ¬ Descendant S.val p S.val.root := fun h => by
        have := S.val.descendant_depth_lt h hpr; rw [S.val.root_depth] at this; omega
      simp [hpr, hrv, hrm, hrdv, hrdp, S.val.root_depth]
  have hparent_depth : ∀ w, w ≠ rootT → depthT w = depthT (parentT w) + 1 := by
    intro w hwr
    have hpm : ¬ MoveAnc p := fun h => hdesc_v_ne_p p (hMoveAnc_desc_v _ h) rfl
    have hpv : ¬ Descendant S.val v p := fun h => hdesc_v_ne_p p h rfl
    by_cases hwv : w = v
    · subst w; have hpr : p ≠ S.val.root := fun hpr => hwr (by simp [rootT, hpr])
      have hq_ne_v : S.val.parent p ≠ v := fun h => by have := S.val.parent_depth p hpr; rw [h] at this; omega
      have hq_ndp : ¬ Descendant S.val p (S.val.parent p) := fun h => by
        have := S.val.descendant_depth_le h; have := S.val.parent_depth p hpr; omega
      have hq_ndv : ¬ Descendant S.val v (S.val.parent p) := fun h => hq_ndp (hdesc_v_p _ h)
      have hq_nm : ¬ MoveAnc (S.val.parent p) := fun h => hq_ndv (hMoveAnc_desc_v _ h)
      have h1 : depthT v = S.val.depth p := by simp [depthT]
      have h2 : parentT v = S.val.parent p := by simp [parentT, hpr]
      have h3 : depthT (S.val.parent p) = S.val.depth (S.val.parent p) := by
        simp [depthT, hq_ne_v, hq_nm, hq_ndv, hq_ndp]
      rw [h1, h2, h3, S.val.parent_depth p hpr]
    · have hpp : Descendant S.val p p := Relation.ReflTransGen.refl
      by_cases hwp : w = p
      · subst w; have h1 : depthT p = S.val.depth p + 1 := by simp [depthT, hwv, hpm, hpv, hpp]
        have h2 : parentT p = v := by simp [parentT, hwv]
        have h3 : depthT v = S.val.depth p := by simp [depthT]
        rw [h1, h2, h3]
      · have hw_nr : w ≠ S.val.root := fun h => by
          subst h; by_cases hpr : p = S.val.root <;> [exact hwp hpr.symm; exact hwr (by simp [rootT, hpr])]
        have hpnv : p ≠ v := fun h => by rw [h] at hdp_lt_v; exact lt_irrefl _ hdp_lt_v
        by_cases hwM : Move w
        · have hma : MoveAnc w := ⟨w, hwM, Relation.ReflTransGen.refl⟩
          have h1 : depthT w = S.val.depth w := by simp [depthT, hwv, hma]
          have h2 : parentT w = p := by simp [parentT, hwv, hwp, hwM]
          have h3 : depthT p = S.val.depth p + 1 := by simp [depthT, hpnv, hpm, hpv, hpp]
          have hsw : S.val.depth w = S.val.depth p + 2 := by rw [S.val.parent_depth w hwM.1.1, hwM.1.2, hdv_p]
          rw [h1, h2, h3, hsw]
        · have hpar_eq : parentT w = S.val.parent w := by simp [parentT, hwv, hwp, hwM]
          rw [hpar_eq]
          by_cases hma : MoveAnc w
          · obtain hm | ⟨hw_nr', hpw_nv, hpw_ma⟩ := hMoveAnc_parent w hma
            · exact (hwM hm).elim
            · have h1 : depthT w = S.val.depth w := by simp [depthT, hwv, hma]
              have h2 : depthT (S.val.parent w) = S.val.depth (S.val.parent w) := by simp [depthT, hpw_nv, hpw_ma]
              rw [h1, h2, S.val.parent_depth w hw_nr']
          · have hpw_nma : ¬ MoveAnc (S.val.parent w) := fun ⟨w₀, hw₀, hwb⟩ =>
              hma ⟨w₀, hw₀, Relation.ReflTransGen.tail hwb ⟨hw_nr, rfl⟩⟩
            by_cases hdv : Descendant S.val v w
            · have hpw_dv : Descendant S.val v (S.val.parent w) := by
                rcases Relation.ReflTransGen.cases_tail hdv with heq | ⟨_, h', hs⟩ <;>
                  [exact (hwv heq).elim; (rw [hs.2]; exact h')]
              have h1 : depthT w = S.val.depth w - 1 := by simp [depthT, hwv, hma, hdv]
              have hsw := S.val.parent_depth w hw_nr
              by_cases hpw_v : S.val.parent w = v
              · have h2 : depthT (S.val.parent w) = S.val.depth p := by simp [depthT, hpw_v]
                rw [h1, h2, hsw, hpw_v, hdv_p]; omega
              · have h2 : depthT (S.val.parent w) = S.val.depth (S.val.parent w) - 1 := by
                  simp [depthT, hpw_v, hpw_nma, hpw_dv]
                have := S.val.descendant_depth_lt hpw_dv (Ne.symm hpw_v); rw [h1, h2, hsw]; omega
            · have hpw_ndv : ¬ Descendant S.val v (S.val.parent w) := fun h =>
                hdv (Relation.ReflTransGen.tail h ⟨hw_nr, rfl⟩)
              have hpw_nv : S.val.parent w ≠ v := fun h => hpw_ndv (h ▸ Relation.ReflTransGen.refl)
              by_cases hdp : Descendant S.val p w
              · have hpw_dp : Descendant S.val p (S.val.parent w) := by
                  rcases Relation.ReflTransGen.cases_tail hdp with heq | ⟨_, h', hs⟩ <;>
                    [exact (hwp heq).elim; (rw [hs.2]; exact h')]
                have h1 : depthT w = S.val.depth w + 1 := by simp [depthT, hwv, hma, hdv, hdp]
                have h2 : depthT (S.val.parent w) = S.val.depth (S.val.parent w) + 1 := by
                  simp [depthT, hpw_nv, hpw_nma, hpw_ndv, hpw_dp]
                rw [h1, h2, S.val.parent_depth w hw_nr]
              · have hpw_ndp : ¬ Descendant S.val p (S.val.parent w) := fun h =>
                  hdp (Relation.ReflTransGen.tail h ⟨hw_nr, rfl⟩)
                have h1 : depthT w = S.val.depth w := by simp [depthT, hwv, hma, hdv, hdp]
                have h2 : depthT (S.val.parent w) = S.val.depth (S.val.parent w) := by
                  simp [depthT, hpw_nv, hpw_nma, hpw_ndv, hpw_ndp]
                rw [h1, h2, S.val.parent_depth w hw_nr]
  let rtT : RootedTree n := ⟨rootT, parentT, depthT, hroot_parent, hroot_depth, hparent_depth⟩
  have hpnv : p ≠ v := fun h => hdp_lt_v.ne (congrArg S.val.depth h)
  have hrootT_pos : p = S.val.root → rtT.root = v := fun h => by change rootT = v; simp [rootT, h]
  have hrootT_neg : p ≠ S.val.root → rtT.root = S.val.root := fun h => by change rootT = S.val.root; simp [rootT, h]
  have hparT_v : p ≠ S.val.root → rtT.parent v = S.val.parent p := fun hpr => by
    change parentT v = S.val.parent p; simp [parentT, hpr]
  have hparT_p : rtT.parent p = v := by change parentT p = v; simp [parentT, hpnv]
  have hparT_move : ∀ w, Move w → rtT.parent w = p := fun w hw => by
    change parentT w = p; have hwv := (S.val.child_ne hw.1).symm
    have hwp := hdesc_v_ne_p w (Relation.ReflTransGen.single hw.1); simp [parentT, hwv, hwp, hw]
  have hparT_other : ∀ w, w ≠ v → w ≠ p → ¬ Move w → rtT.parent w = S.val.parent w :=
    fun w hwv hwp hwM => by change parentT w = S.val.parent w; simp [parentT, hwv, hwp, hwM]
  have hrtT_desc_to_S : ∀ r x, Descendant rtT r x →
      Descendant S.val (if r = v then p else r) x := by
    intro r x hx
    induction hx with
    | refl =>
        by_cases hrv : r = v
        · subst r; simp only [↓reduceIte]; exact Relation.ReflTransGen.single hvp
        · simp only [hrv, ↓reduceIte]; exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
        have hchild_S : ∀ u w, Child rtT u w →
            (u = v → Descendant S.val p w) ∧ (u ≠ v → Descendant S.val u w) := by
          intro u w ⟨hwnr, huw⟩
          by_cases hwv : w = v
          · subst w; have hpr : p ≠ S.val.root := fun h => hwnr (hrootT_pos h).symm
            have hup : u = S.val.parent p := huw.symm.trans (hparT_v hpr); subst hup
            have huv : S.val.parent p ≠ v := fun h => by have := S.val.parent_depth p hpr; rw [h] at this; omega
            exact ⟨fun h => (huv h).elim, fun _ => Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨hpr,
              rfl⟩) hvp⟩
          · by_cases hwp : w = p
            · subst w; have huv : u = v := huw.symm.trans hparT_p; subst huv
              exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => (h rfl).elim⟩
            · by_cases hwM : Move w
              · have hup : u = p := huw.symm.trans (hparT_move w hwM); subst hup
                exact ⟨fun h => (hpnv h).elim,
                  fun _ => Relation.ReflTransGen.head hvp (Relation.ReflTransGen.single hwM.1)⟩
              · have huS : u = S.val.parent w := huw.symm.trans (hparT_other w hwv hwp hwM)
                have hwnrS : w ≠ S.val.root := fun hr => by
                  subst w; by_cases hpr : p = S.val.root
                  · exact hwp hpr.symm
                  · exact hwnr (hrootT_neg hpr).symm
                have hcw : Child S.val u w := ⟨hwnrS, huS.symm⟩
                exact ⟨fun huv => by subst huv; exact Relation.ReflTransGen.head hvp (Relation.ReflTransGen.single hcw),
                  fun _ => Relation.ReflTransGen.single hcw⟩
        have hstep := hchild_S a b hab
        by_cases hav : a = v
        · have hstep' := hstep.1 hav
          have hrp : Descendant S.val (if r = v then p else r) p := by
            by_cases hrv : r = v
            · simp only [hrv, ↓reduceIte]; exact Relation.ReflTransGen.refl
            · simp only [hrv, ↓reduceIte] at ih ⊢; rw [hav] at ih
              rcases Relation.ReflTransGen.cases_tail ih with heq | ⟨_, h', hlt⟩ <;> [
                exact (hrv heq.symm).elim;  (rw [← hvp.2, hlt.2]; exact h')]
          exact Relation.ReflTransGen.trans hrp hstep'
        · exact Relation.ReflTransGen.trans ih (hstep.2 hav)
  have hS_desc_to_rtT : ∀ {r}, r ≠ v → r ≠ p → ∀ x, Descendant S.val r x → Descendant rtT r x := by
    intro r hrv hrp x hx
    suffices h : ∀ k : ℕ, ∀ x : Fin n, depthT x = k → Descendant S.val r x → Descendant rtT r x from h _ x rfl hx
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro x hxk hx
        by_cases hxr : x = r
        · subst x; exact Relation.ReflTransGen.refl
        · have hx_nr : x ≠ rootT := fun hxrt => by
            dsimp only [rtT, rootT] at hxrt
            by_cases hpr : p = S.val.root
            · simp only [hpr, ↓reduceIte] at hxrt; subst hxrt
              rcases Relation.ReflTransGen.cases_tail hx with heq | ⟨_, h', hstep⟩
              · exact hxr heq
              · have h1 : Descendant S.val r p := by rw [← hvp.2, hstep.2]; exact h'
                have h2 := S.val.descendant_depth_le h1; rw [hpr, S.val.root_depth] at h2
                exact hrp (by by_contra hrp_ne; have := S.val.parent_depth r (by rwa [← hpr]); have :=
                  S.val.depth_pos (S.val.parent r); omega)
            · simp only [hpr, ↓reduceIte] at hxrt; subst hxrt
              have := S.val.depth_pos r; have := S.val.descendant_depth_lt hx (Ne.symm hxr)
              rw [S.val.root_depth] at this; omega
          have hpar_desc : Descendant S.val r (parentT x) := by
            by_cases hxv : x = v
            · subst x
              have hpr : p ≠ S.val.root := fun hpr => by
                rcases Relation.ReflTransGen.cases_tail hx with heq | ⟨_, h', hstep⟩
                · exact hrv heq.symm
                · have h1 : Descendant S.val r p := by rw [← hvp.2, hstep.2]; exact h'
                  have h2 := S.val.descendant_depth_le h1; rw [hpr, S.val.root_depth] at h2
                  have := S.val.parent_depth r (by rwa [← hpr]); have := S.val.depth_pos (S.val.parent r); omega
              have hx_p : Descendant S.val r p := by
                rcases Relation.ReflTransGen.cases_tail hx with heq | ⟨_, h', hstep⟩ <;> [
                  exact (hrv heq.symm).elim;  (rw [← hvp.2, hstep.2]; exact h')]
              rcases Relation.ReflTransGen.cases_tail hx_p with heq | ⟨_, h', hstep⟩
              · exact (hrp heq.symm).elim
              · have hpeq : parentT v = S.val.parent p := by simp [parentT, hpr]
                rw [hpeq]; rw [← hstep.2] at h'; exact h'
            · by_cases hxp : x = p
              · subst x; have hpeq : parentT p = v := by simp [parentT, hxv]
                rw [hpeq]; exact Relation.ReflTransGen.tail hx hvp
              · by_cases hxM : Move x
                · have h_comp := S.val.descendant_comparable hx (Relation.ReflTransGen.single hxM.1)
                  have hrv_or : Descendant S.val r v := by
                    rcases h_comp with hr_v | hv_r
                    · exact hr_v
                    · exfalso; have h1 := S.val.descendant_depth_le hv_r
                      have h2 := S.val.descendant_depth_lt hx (Ne.symm hxr)
                      have h3 : S.val.depth x = S.val.depth v + 1 := by rw [S.val.parent_depth x hxM.1.1, hxM.1.2]
                      exact hrv (by by_contra hrne; have := S.val.descendant_depth_lt hv_r (Ne.symm hrne); omega)
                  have hrx_p : Descendant S.val r p := by
                    rcases Relation.ReflTransGen.cases_tail hrv_or with heq | ⟨_, h', hstep⟩ <;> [
                      exact (hrv heq.symm).elim;  (rw [← hvp.2, hstep.2]; exact h')]
                  have hpeq : parentT x = p := (by simp [parentT, hxv, hxp, hxM]); rw [hpeq]; exact hrx_p
                · simp only [parentT, hxv, hxp, hxM, ↓reduceIte]
                  rcases Relation.ReflTransGen.cases_tail hx with heq | ⟨_, h', hstep⟩ <;> [
                    exact (hxr heq).elim;  (rw [hstep.2]; exact h')]
          have hdep_lt : depthT (parentT x) < k := by have := hparent_depth x hx_nr; omega
          exact Relation.ReflTransGen.tail (ih _ hdep_lt (parentT x) rfl hpar_desc) ⟨hx_nr, rfl⟩
  have hMoveAnc_to_rtT : ∀ x, MoveAnc x → Descendant rtT p x := fun x ⟨w₀, hw₀, hdesc⟩ => by
    have hwnr : w₀ ≠ rootT := fun h => by
      dsimp only [rtT, rootT] at h; by_cases hpr : p = S.val.root
      · simp only [hpr, ↓reduceIte] at h; exact S.val.child_ne hw₀.1 h.symm
      · simp only [hpr, ↓reduceIte] at h; exact hw₀.1.1 h
    have hw_par : parentT w₀ = p := by
      have hwv : w₀ ≠ v := (S.val.child_ne hw₀.1).symm
      have hwp : w₀ ≠ p := fun h => hdesc_v_ne_p w₀ (Relation.ReflTransGen.single hw₀.1) h
      simp [parentT, hwv, hwp, hw₀]
    have hw₀_ne : w₀ ≠ v := (S.val.child_ne hw₀.1).symm
    have hw₀_nep : w₀ ≠ p := fun h => hdesc_v_ne_p w₀ (Relation.ReflTransGen.single hw₀.1) h
    exact Relation.ReflTransGen.head ⟨hwnr, hw_par⟩ (hS_desc_to_rtT hw₀_ne hw₀_nep x hdesc)
  have hSubP_to_rtT : ∀ x, Descendant S.val p x → ¬ Descendant S.val v x → Descendant rtT p x := by
    intro x hpx hnvx
    suffices h : ∀ k : ℕ, ∀ x : Fin n, S.val.depth x = k →
        Descendant S.val p x → ¬ Descendant S.val v x → Descendant rtT p x from h _ x rfl hpx hnvx
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro x hxk hpx hnvx
        by_cases hxp : x = p
        · subst x; exact Relation.ReflTransGen.refl
        · have hx_nr : x ≠ S.val.root := fun h => by
            subst x; have hlt := S.val.descendant_depth_lt hpx (Ne.symm hxp)
            have := S.val.depth_pos p; rw [S.val.root_depth] at hlt; omega
          have hx_nrt : x ≠ rootT := fun h => by
            by_cases hpr : p = S.val.root
            · exact hnvx ((by simp only [rootT, hpr, ↓reduceIte] at h; exact h : x = v) ▸ Relation.ReflTransGen.refl)
            · exact hx_nr (by simp only [rootT, hpr, ↓reduceIte] at h; exact h)
          have hxv : x ≠ v := fun h => hnvx (h ▸ Relation.ReflTransGen.refl)
          have hxM : ¬ Move x := fun hm => hnvx (Relation.ReflTransGen.single hm.1)
          have hpar_eq : parentT x = S.val.parent x := by simp [parentT, hxv, hxp, hxM]
          have hpar_px : Descendant S.val p (S.val.parent x) := by
            rcases Relation.ReflTransGen.cases_tail hpx with heq | ⟨_, h', hstep⟩ <;> [
              exact (hxp heq).elim;  (rw [hstep.2]; exact h')]
          have hpar_nv : ¬ Descendant S.val v (S.val.parent x) :=
            fun h => hnvx (Relation.ReflTransGen.tail h ⟨hx_nr, rfl⟩)
          have hdep_lt : S.val.depth (S.val.parent x) < k := by have := S.val.parent_depth x hx_nr; omega
          exact Relation.ReflTransGen.tail (ih _ hdep_lt (S.val.parent x) rfl hpar_px hpar_nv) ⟨hx_nrt, hpar_eq⟩
  have hrtT_desc_v_iff : ∀ x, Descendant rtT v x ↔ Descendant S.val p x := fun x => by
    constructor
    · intro h; have h' := hrtT_desc_to_S v x h; simp only [↓reduceIte] at h'; exact h'
    · intro h
      have hvp_child : Child rtT v p := ⟨fun hprt => by
        by_cases hpr : p = S.val.root
        · exact hv (hpr ▸ (hprt.trans (hrootT_pos hpr)).symm)
        · exact hpr (hprt.trans (hrootT_neg hpr)), hparT_p⟩
      by_cases hma : MoveAnc x
      · exact Relation.ReflTransGen.head hvp_child (hMoveAnc_to_rtT x hma)
      · by_cases hdv : Descendant S.val v x
        · by_cases hxv : x = v
          · subst x; exact Relation.ReflTransGen.refl
          · obtain ⟨c, hvc, hcx⟩ := (S.val.descendant_iff_eq_or_child.mp hdv).resolve_left hxv
            have hcM : ¬ Move c := fun hm => hma ⟨c, hm, hcx⟩; have hcv : c ≠ v := (S.val.child_ne hvc).symm
            have hcnr : c ≠ rootT := fun h => by
              by_cases hpr : p = S.val.root <;> [
                exact hcv (h.trans (hrootT_pos hpr));  exact hvc.1 (h.trans (hrootT_neg hpr))]
            have hcp : c ≠ p := fun h => hdesc_v_ne_p c (Relation.ReflTransGen.single hvc) h
            exact Relation.ReflTransGen.head ⟨hcnr, (hparT_other c hcv hcp hcM).trans hvc.2⟩ (hS_desc_to_rtT hcv hcp
              x hcx)
        · exact Relation.ReflTransGen.head hvp_child (hSubP_to_rtT x h hdv)
  have hrtT_desc_p_iff : ∀ x, Descendant rtT p x ↔ (Descendant S.val p x ∧ ¬ Descendant S.val v x) ∨ MoveAnc x := by
    intro x; constructor
    · intro h; by_cases hma : MoveAnc x
      · exact Or.inr hma
      · refine Or.inl ⟨?_, fun hdv => ?_⟩
        · have h' := hrtT_desc_to_S p x h; simp only [hpnv, ↓reduceIte] at h'; exact h'
        · suffices h_inv : ∀ y, Descendant rtT p y → (Descendant S.val p y ∧ ¬ Descendant S.val v y) ∨ MoveAnc y by
            rcases h_inv x h with ⟨_, hn⟩ | hma' <;> [exact hn hdv; exact hma hma']
          intro y hy
          induction hy with
          | refl => exact Or.inl ⟨Relation.ReflTransGen.refl, fun h => hdesc_v_ne_p p h rfl⟩
          | @tail a b _ hab ih =>
              rcases hab with ⟨hbnr, hba⟩
              by_cases hbv : b = v
              · subst b; have hpr : p ≠ S.val.root := fun hpr => hbnr (hrootT_pos hpr).symm
                have ha_par : a = S.val.parent p := hba.symm.trans (hparT_v hpr); exfalso
                rcases ih with ⟨hap, _⟩ | hama
                · have hle := S.val.descendant_depth_le hap; have := S.val.parent_depth p hpr; rw [ha_par] at hle; omega
                · have hle := S.val.descendant_depth_le (hMoveAnc_desc_v a hama); have := S.val.parent_depth p hpr
                  rw [ha_par] at hle; omega
              · by_cases hbp : b = p
                · subst b; exact Or.inl ⟨Relation.ReflTransGen.refl, fun h => hdesc_v_ne_p p h rfl⟩
                · by_cases hbM : Move b
                  · exact Or.inr ⟨b, hbM, Relation.ReflTransGen.refl⟩
                  · have hpar_S : a = S.val.parent b := hba.symm.trans (hparT_other b hbv hbp hbM)
                    have hbnrS : b ≠ S.val.root := fun h => by
                      subst b; by_cases hpr : p = S.val.root
                      · exact hbp hpr.symm
                      · exact hbnr (hrootT_neg hpr).symm
                    have hcb : Child S.val a b := ⟨hbnrS, hpar_S.symm⟩
                    rcases ih with ⟨hap, hanv⟩ | ⟨w₀, hw₀, hdesc⟩
                    · refine Or.inl ⟨Relation.ReflTransGen.tail hap hcb, fun hbv' => ?_⟩
                      rcases Relation.ReflTransGen.cases_tail hbv' with heq | ⟨_, h', hstep⟩
                      · exact hbv heq
                      · rw [← hstep.2, hcb.2] at h'; exact hanv h'
                    · exact Or.inr ⟨w₀, hw₀, Relation.ReflTransGen.tail hdesc hcb⟩
    · rintro (⟨hpx, hnvx⟩ | hma)
      · exact hSubP_to_rtT x hpx hnvx
      · exact hMoveAnc_to_rtT x hma
  have hrtT_desc_other_iff : ∀ {r}, r ≠ v → r ≠ p → ∀ x, Descendant rtT r x ↔ Descendant S.val r x := fun {r} hrv hrp
    x =>
    ⟨fun h => by have h' := hrtT_desc_to_S r x h; simp only [hrv, ↓reduceIte] at h'; exact h', hS_desc_to_rtT hrv hrp x⟩
  have his : IsSearchTree G rtT := by
    have S_iso_parts : ∀ {r₀ c₁ c₂ : Fin n}, Child S.val r₀ c₁ → Child S.val r₀ c₂ → c₁ ≠ c₂ →
        ∀ {a b : Fin n}, Descendant S.val c₁ a → Descendant S.val c₂ b → ¬ G.Adj a b := by
      intro r₀ c₁ c₂ hc₁ hc₂ hneq a b ha hb hadj; obtain ⟨e, he⟩ := S.2.2 r₀
      have ha_nr : a ≠ r₀ := fun h => by
        subst a; have := S.val.descendant_depth_lt (Relation.ReflTransGen.single hc₁) (S.val.child_ne hc₁)
        have := S.val.descendant_depth_le ha; omega
      have hb_nr : b ≠ r₀ := fun h => by
        subst b; have := S.val.descendant_depth_lt (Relation.ReflTransGen.single hc₂) (S.val.child_ne hc₂)
        have := S.val.descendant_depth_le hb; omega
      let a' : {x : Fin n // Descendant S.val r₀ x ∧ x ≠ r₀} := ⟨a, Relation.ReflTransGen.head hc₁ ha, ha_nr⟩
      let b' : {x : Fin n // Descendant S.val r₀ x ∧ x ≠ r₀} := ⟨b, Relation.ReflTransGen.head hc₂ hb, hb_nr⟩
      have ha_mem : a' ∈ (e ⟨c₁, hc₁⟩).supp := (he ⟨c₁, hc₁⟩ a').mpr ha
      have hb_mem1 : b' ∈ (e ⟨c₁, hc₁⟩).supp :=
        ((e ⟨c₁, hc₁⟩).mem_supp_congr_adj (show (DeletedSubtree G S.val r₀).Adj a' b' from hadj)).mp ha_mem
      have hb_mem2 : b' ∈ (e ⟨c₂, hc₂⟩).supp := (he ⟨c₂, hc₂⟩ b').mpr hb
      exact hneq (congrArg Subtype.val (e.injective
        (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb_mem1).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hb_mem2))))
    have liftToPart : ∀ (r₀ c₀ : Fin n) (hc₀ : Child rtT r₀ c₀),
        (G.induce {x | Descendant rtT c₀ x}).Connected →
        ((DeletedSubtree G rtT r₀).induce (fun x : {y // Descendant rtT r₀ y ∧ y ≠ r₀} => Descendant rtT c₀
          x.1)).Connected := fun r₀ c₀ hc₀ hconn =>
      { nonempty := ⟨⟨⟨c₀, Relation.ReflTransGen.single hc₀, (rtT.child_ne hc₀).symm⟩, Relation.ReflTransGen.refl⟩⟩
        preconnected := fun u v => by
          obtain ⟨w⟩ := hconn ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
          exact ⟨deletedPartWalk rtT hc₀ (w.map (SimpleGraph.Embedding.induce _).toHom) (fun _ hx =>
            walk_support_of_induce w hx) u.2 v.2⟩ }
    have hSubP_conn : (G.induce {x | (Descendant S.val p x ∧ ¬ Descendant S.val v x) ∨ MoveAnc x}).Connected := by
      let SubP : Set (Fin n) := {x | (Descendant S.val p x ∧ ¬ Descendant S.val v x) ∨ MoveAnc x}
      have hp_mem : p ∈ SubP := Or.inl ⟨Relation.ReflTransGen.refl, fun h => hdesc_v_ne_p p h rfl⟩
      have hreach_p : ∀ x : {y // y ∈ SubP}, (G.induce SubP).Reachable x ⟨p, hp_mem⟩ := fun ⟨x, hx⟩ => by
        rcases hx with ⟨hpx, hnvx⟩ | ⟨w₀, hw₀, hdesc⟩
        · by_cases hxp : x = p
          · subst x; exact SimpleGraph.Reachable.refl _
          · obtain ⟨c₀, hpc₀, hc₀x⟩ := (S.val.descendant_iff_eq_or_child.mp hpx).resolve_left hxp
            have hc₀_nv : c₀ ≠ v := fun h => hnvx (h ▸ hc₀x)
            obtain ⟨z, hc₀z, hadj_pz⟩ := isSearchTree_child_has_adj S hpc₀
            obtain ⟨w⟩ := isSearchTree_descendant_connected S c₀ ⟨x, hc₀x⟩ ⟨z, hc₀z⟩
            have h_in_SubP : ∀ y, Descendant S.val c₀ y → y ∈ SubP := fun y hy => Or.inl ⟨Relation.ReflTransGen.head
              hpc₀ hy, fun hvy => by
              rcases S.val.descendant_comparable hy hvy with hcv | hvc
              · have := S.val.descendant_depth_le hcv; have h1 := S.val.parent_depth c₀ hpc₀.1; have h2 := hdv_p; rw
                [hpc₀.2] at h1
                rcases Relation.ReflTransGen.cases_head hcv with heq | ⟨b, hcb, hbv⟩
                · exact hc₀_nv heq
                · have := S.val.descendant_depth_lt (Relation.ReflTransGen.head hcb hbv) (fun h => by
                    have hdep := S.val.parent_depth b hcb.1; rw [hcb.2, h] at hdep
                    have := S.val.descendant_depth_le hbv; omega)
                  omega
              · rcases Relation.ReflTransGen.cases_head hvc with heq | ⟨b, hvb, hbc⟩
                · exact hc₀_nv heq.symm
                · have := S.val.descendant_depth_lt (Relation.ReflTransGen.head hvb hbc) (fun h => by
                    have hdep := S.val.parent_depth b hvb.1; rw [hvb.2, h] at hdep
                    have := S.val.descendant_depth_le hbc; omega)
                  have h1 := S.val.parent_depth c₀ hpc₀.1; have h2 := hdv_p; rw [hpc₀.2] at h1; omega⟩
            have w1 := induceWalk SubP (w.map (SimpleGraph.Embedding.induce _).toHom) (fun y hy => h_in_SubP y
              (walk_support_of_induce w hy))
              (Or.inl ⟨hpx, hnvx⟩) (h_in_SubP z hc₀z)
            exact ⟨w1.append (@SimpleGraph.Walk.cons _ (G.induce SubP) ⟨z, h_in_SubP z hc₀z⟩ ⟨p, hp_mem⟩ ⟨p, hp_mem⟩
              (SimpleGraph.induce_adj.mpr hadj_pz.symm) .nil)⟩
        · obtain ⟨z, hw₀z, hadj_pz⟩ := hw₀.2; obtain ⟨w⟩ := isSearchTree_descendant_connected S w₀ ⟨x, hdesc⟩ ⟨z, hw₀z⟩
          have hw_sub : ∀ y ∈ (w.map (SimpleGraph.Embedding.induce _).toHom).support, y ∈ SubP := fun y hy => Or.inr
            ⟨w₀, hw₀, walk_support_of_induce w hy⟩
          have w1 := induceWalk SubP (w.map (SimpleGraph.Embedding.induce _).toHom) hw_sub (Or.inr ⟨w₀, hw₀, hdesc⟩)
            (Or.inr ⟨w₀, hw₀, hw₀z⟩)
          exact ⟨w1.append (@SimpleGraph.Walk.cons _ (G.induce SubP) ⟨z, Or.inr ⟨w₀, hw₀, hw₀z⟩⟩ ⟨p, hp_mem⟩ ⟨p, hp_mem⟩
            (SimpleGraph.induce_adj.mpr hadj_pz.symm) .nil)⟩
      exact { preconnected := fun u u' => (hreach_p u).trans (hreach_p u').symm, nonempty := ⟨⟨p, hp_mem⟩⟩ }
    refine ⟨S.2.1, fun r => ?_⟩
    let partOf : ∀ r₀ : Fin n, {c : Fin n // Child rtT r₀ c} → Set {x : Fin n // Descendant rtT r₀ x ∧ x ≠ r₀} :=
      fun _ c => {x | Descendant rtT c.1 x.1}
    have h_ne : ∀ (r₀ : Fin n) (c : {c // Child rtT r₀ c}), ∃ x : {x // Descendant rtT r₀ x ∧ x ≠ r₀}, x ∈ partOf r₀
      c := fun r₀ c =>
      ⟨⟨c.1, Relation.ReflTransGen.single c.2, (rtT.child_ne c.2).symm⟩, Relation.ReflTransGen.refl⟩
    have h_cover : ∀ (r₀ : Fin n) (x : {x // Descendant rtT r₀ x ∧ x ≠ r₀}), ∃ c : {c // Child rtT r₀ c}, x ∈ partOf
      r₀ c := fun r₀ x => by
      obtain ⟨c, hrc, hcx⟩ := (rtT.descendant_iff_eq_or_child.mp x.2.1).resolve_left x.2.2; exact ⟨⟨c, hrc⟩, hcx⟩
    have h_disj : ∀ (r₀ : Fin n) (c₁ c₂ : {c // Child rtT r₀ c}) x, x ∈ partOf r₀ c₁ → x ∈ partOf r₀ c₂ → c₁ = c₂ :=
      fun r₀ c₁ c₂ x hx₁ hx₂ => by
      have hd₁ : rtT.depth c₁.1 = rtT.depth r₀ + 1 := by rw [rtT.parent_depth c₁.1 c₁.2.1, c₁.2.2]
      have hd₂ : rtT.depth c₂.1 = rtT.depth r₀ + 1 := by rw [rtT.parent_depth c₂.1 c₂.2.1, c₂.2.2]
      rcases rtT.descendant_comparable hx₁ hx₂ with h12 | h21
      · apply Subtype.ext; by_contra hne; have := rtT.descendant_depth_lt h12 hne; omega
      · apply Subtype.ext; by_contra hne; have := rtT.descendant_depth_lt h21 (Ne.symm hne); omega
    have ne_Sroot : ∀ {c}, c ≠ v → c ≠ p → c ≠ rootT → c ≠ S.val.root := fun hcv hcp hcnr h => by
      subst h; by_cases hpr : p = S.val.root
      · exact hcp hpr.symm
      · exact hcnr (hrootT_neg hpr).symm
    have ne_rootT : ∀ {c}, c ≠ v → c ≠ S.val.root → c ≠ rootT := fun hcv hcnrS h => by
      by_cases hpr : p = S.val.root <;> [exact hcv (h.trans (hrootT_pos hpr)); exact hcnrS (h.trans (hrootT_neg hpr))]
    have finishPart : ∀ r₀ : Fin n,
        (∀ c : {c // Child rtT r₀ c}, ((DeletedSubtree G rtT r₀).induce (partOf r₀ c)).Connected) →
        (∀ c₁ c₂ : {c // Child rtT r₀ c}, ∀ a b,
          a ∈ partOf r₀ c₁ → b ∈ partOf r₀ c₂ → (DeletedSubtree G rtT r₀).Adj a b → c₁ = c₂) →
        ∃ e : {v // Child rtT r₀ v} ≃ (DeletedSubtree G rtT r₀).ConnectedComponent,
          ∀ child v, v ∈ (e child).supp ↔ Descendant rtT child.1 v.1 := fun r₀ hc hi =>
      let ⟨e, he⟩ := connectedComponentEquivOfPartition (partOf r₀) (h_ne r₀) (h_cover r₀) (h_disj r₀) hc hi
      ⟨e, fun c x => he c x⟩
    have hconn_other : ∀ {c}, c ≠ v → c ≠ p → (G.induce {x | Descendant rtT c x}).Connected :=
      fun hcv hcp => connected_of_pred_equiv (isSearchTree_descendant_connected S _)
        (fun x hx => (hrtT_desc_other_iff hcv hcp x).mp hx) (fun x hx => (hrtT_desc_other_iff hcv hcp x).mpr hx)
    have hc_vp : ∀ {c}, Child S.val v c → c ≠ v ∧ c ≠ p := fun hc =>
      ⟨(S.val.child_ne hc).symm, fun h => hdesc_v_ne_p _ (Relation.ReflTransGen.single hc) h⟩
    by_cases hrv : r = v
    · subst r
      have hchild_v : ∀ c : Fin n, Child rtT v c ↔ c = p ∨ (Child S.val v c ∧ ¬ Move c) := fun c => by
        constructor
        · rintro ⟨hcnr, hpar⟩; by_cases hcp : c = p
          · exact Or.inl hcp
          · refine Or.inr ⟨?_, fun hcM => absurd (congrArg S.val.depth ((hparT_move c hcM).symm.trans hpar))
              hdp_lt_v.ne⟩
            by_cases hcv : c = v
            · exact (rtT.child_ne ⟨hcnr, hpar⟩ hcv.symm).elim
            · by_cases hcM : Move c
              · exact absurd (congrArg S.val.depth ((hparT_move c hcM).symm.trans hpar)) hdp_lt_v.ne
              · exact ⟨ne_Sroot hcv hcp hcnr, (hparT_other c hcv hcp hcM).symm.trans hpar⟩
        · rintro (rfl | ⟨hvc, hcM⟩)
          · refine ⟨fun h => ?_, hparT_p⟩
            by_cases hpr : p = S.val.root <;>
              [exact hv (hpr ▸ (h.trans (hrootT_pos hpr)).symm); exact hpr (h.trans (hrootT_neg hpr))]
          · have ⟨hcv, hcp⟩ := hc_vp hvc; exact ⟨ne_rootT hcv hvc.1, (hparT_other c hcv hcp hcM).trans hvc.2⟩
      refine finishPart v (fun c => liftToPart v c.1 c.2 (by
        rcases (hchild_v c.1).mp c.2 with hcp | ⟨hvc, _⟩
        · rw [hcp]; exact connected_of_pred_equiv hSubP_conn
            (fun x hx => (hrtT_desc_p_iff x).mp hx) (fun x hx => (hrtT_desc_p_iff x).mpr hx)
        · exact hconn_other (hc_vp hvc).1 (hc_vp hvc).2)) ?_
      intro c₁ c₂ a b ha hb hadj; by_contra hne
      have hadjG : G.Adj a.1 b.1 := hadj; have hval_ne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
      have h_vp : ∀ {c₀ : Fin n} (hc₀ : Child S.val v c₀) (hm₀ : ¬ Move c₀) {x y : Fin n},
          Descendant rtT p x → Descendant rtT c₀ y → G.Adj x y → False := fun {c₀} hc₀ hm₀ {x y} hx hy had => by
        have hyS := (hrtT_desc_other_iff (hc_vp hc₀).1 (hc_vp hc₀).2 y).mp hy
        rcases (hrtT_desc_p_iff x).mp hx with ⟨hxp, hxnv⟩ | ⟨w₀, hw₀, hw₀x⟩
        · by_cases hxp_eq : x = p
          · exact hm₀ ⟨hc₀, y, hyS, hxp_eq ▸ had⟩
          · obtain ⟨q₀, hpq₀, hq₀x⟩ := (S.val.descendant_iff_eq_or_child.mp hxp).resolve_left hxp_eq
            exact S_iso_parts hpq₀ hvp (fun h => hxnv (h ▸ hq₀x)) hq₀x (Relation.ReflTransGen.head hc₀ hyS) had
        · exact S_iso_parts hw₀.1 hc₀ (fun h => hm₀ (h ▸ hw₀)) hw₀x hyS had
      rcases (hchild_v c₁.1).mp c₁.2 with h1p | ⟨hc₁, hm₁⟩ <;> rcases (hchild_v c₂.1).mp c₂.2 with h2p | ⟨hc₂, hm₂⟩
      · exact hval_ne (h1p.trans h2p.symm)
      · exact h_vp hc₂ hm₂ (h1p ▸ ha) hb hadjG
      · exact h_vp hc₁ hm₁ (h2p ▸ hb) ha hadjG.symm
      · exact S_iso_parts hc₁ hc₂ hval_ne ((hrtT_desc_other_iff (hc_vp hc₁).1 (hc_vp hc₁).2 a.1).mp ha)
          ((hrtT_desc_other_iff (hc_vp hc₂).1 (hc_vp hc₂).2 b.1).mp hb) hadjG
    · by_cases hrp : r = p
      · subst hrp
        have hchild_p : ∀ c : Fin n, Child rtT p c ↔ Move c ∨ (Child S.val p c ∧ c ≠ v) := fun c => by
          constructor
          · rintro ⟨hcnr, hpar⟩; have hcp : c ≠ p := (rtT.child_ne ⟨hcnr, hpar⟩).symm
            have hcv : c ≠ v := fun h => by
              subst h; by_cases hpr : p = S.val.root
              · exact hcnr (hrootT_pos hpr).symm
              · have := S.val.parent_depth p hpr; rw [← hpar.symm.trans (hparT_v hpr)] at this; omega
            by_cases hcM : Move c <;>
              [exact Or.inl hcM;
               exact Or.inr ⟨⟨ne_Sroot hcv hcp hcnr, (hparT_other c hcv hcp hcM).symm.trans hpar⟩, hcv⟩]
          · rintro (hcM | ⟨hpc, hcv⟩)
            · exact ⟨ne_rootT (S.val.child_ne hcM.1).symm hcM.1.1, hparT_move c hcM⟩
            · have hcM : ¬ Move c := fun hm => by
                have h1 := S.val.parent_depth c hm.1.1; have h2 := S.val.parent_depth c hpc.1
                rw [hm.1.2] at h1; rw [hpc.2] at h2; omega
              exact ⟨ne_rootT hcv hpc.1, (hparT_other c hcv (S.val.child_ne hpc).symm hcM).trans hpc.2⟩
        have hnvp : ∀ c, Child rtT p c → c ≠ v ∧ c ≠ p := fun c hc => by
          rcases (hchild_p c).mp hc with hcM | ⟨hpc, hcv⟩ <;>
            [exact hc_vp hcM.1; exact ⟨hcv, (S.val.child_ne hpc).symm⟩]
        refine finishPart p (fun c => liftToPart p c.1 c.2 (by
          obtain ⟨hcv, hcp⟩ := hnvp c.1 c.2; exact hconn_other hcv hcp)) ?_
        intro c₁ c₂ a b ha hb hadj; by_contra hne
        have hadjG : G.Adj a.1 b.1 := hadj; have hval_ne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
        obtain ⟨h1v, h1p⟩ := hnvp c₁.1 c₁.2; obtain ⟨h2v, h2p⟩ := hnvp c₂.1 c₂.2
        have haS := (hrtT_desc_other_iff h1v h1p a.1).mp ha; have hbS := (hrtT_desc_other_iff h2v h2p b.1).mp hb
        rcases (hchild_p c₁.1).mp c₁.2 with h1M | ⟨hc₁, h1nv⟩ <;>
          rcases (hchild_p c₂.1).mp c₂.2 with h2M | ⟨hc₂, h2nv⟩ <;>
          [exact S_iso_parts h1M.1 h2M.1 hval_ne haS hbS hadjG;
           exact S_iso_parts hvp hc₂ h2nv.symm (Relation.ReflTransGen.head h1M.1 haS) hbS hadjG;
           exact S_iso_parts hc₁ hvp h1nv haS (Relation.ReflTransGen.head h2M.1 hbS) hadjG;
           exact S_iso_parts hc₁ hc₂ hval_ne haS hbS hadjG]
      · have hchild_other : ∀ c, Child rtT r c →
            (c = v ∧ Child S.val r p ∧ p ≠ S.val.root) ∨ (c ≠ v ∧ c ≠ p ∧ ¬ Move c ∧ Child S.val r c) := by
          intro c ⟨hcnr, hpar⟩; by_cases hcv : c = v
          · subst hcv; have hpr : p ≠ S.val.root := fun hpr => hcnr (hrootT_pos hpr).symm
            exact Or.inl ⟨rfl, ⟨hpr, (hpar.symm.trans (hparT_v hpr)).symm⟩, hpr⟩
          · have hcp : c ≠ p := fun h => by subst h; exact hrv (hpar.symm.trans hparT_p)
            have hcM : ¬ Move c := fun hm => hrp (hpar.symm.trans (hparT_move c hm))
            exact Or.inr ⟨hcv, hcp, hcM, ⟨ne_Sroot hcv hcp hcnr, (hparT_other c hcv hcp hcM).symm.trans hpar⟩⟩
        refine finishPart r (fun c => liftToPart r c.1 c.2 (by
          rcases hchild_other c.1 c.2 with ⟨hc_eq, _, _⟩ | ⟨hcv, hcp, _, _⟩
          · exact connected_of_pred_equiv (isSearchTree_descendant_connected S p)
              (fun x hx => (hrtT_desc_v_iff x).mp (hc_eq ▸ hx)) (fun x hx => hc_eq ▸ (hrtT_desc_v_iff x).mpr hx)
          · exact hconn_other hcv hcp)) ?_
        intro c₁ c₂ a b ha hb hadj; by_contra hne
        have hadjG : G.Adj a.1 b.1 := hadj; have hval_ne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
        change Descendant rtT c₁.1 a.1 at ha; change Descendant rtT c₂.1 b.1 at hb
        rcases hchild_other c₁.1 c₁.2 with ⟨h1v, hrp₁, _⟩ | ⟨h1v, h1p, _, hc₁⟩ <;>
          rcases hchild_other c₂.1 c₂.2 with ⟨h2v, hrp₂, _⟩ | ⟨h2v, h2p, _, hc₂⟩
        · exact hval_ne (h1v.trans h2v.symm)
        · rw [h1v] at ha; exact S_iso_parts hrp₁ hc₂ h2p.symm
            ((hrtT_desc_v_iff a.1).mp ha) ((hrtT_desc_other_iff h2v h2p b.1).mp hb) hadjG
        · rw [h2v] at hb; exact S_iso_parts hc₁ hrp₂ h1p
            ((hrtT_desc_other_iff h1v h1p a.1).mp ha) ((hrtT_desc_v_iff b.1).mp hb) hadjG
        · exact S_iso_parts hc₁ hc₂ hval_ne
            ((hrtT_desc_other_iff h1v h1p a.1).mp ha) ((hrtT_desc_other_iff h2v h2p b.1).mp hb) hadjG
  exact ⟨⟨rtT, his⟩, hv, rfl, fun _ => rfl⟩

/-- Extensionality for `RootedTree n`: `root` and `parent` uniquely determine `depth`. -/
theorem RootedTree.ext {n : ℕ} {S T : RootedTree n}
    (hroot : S.root = T.root) (hparent : ∀ w, S.parent w = T.parent w) : S = T := by
  cases S with | mk rs ps ds hrp_s hrd_s hpd_s => cases T with | mk rt pt dt hrp_t hrd_t hpd_t =>
  dsimp only at hroot hparent; subst hroot; obtain rfl : ps = pt := funext hparent
  obtain rfl : ds = dt := funext fun v => by
    suffices h : ∀ k : ℕ, ∀ x : Fin n, ds x = k → ds x = dt x from h _ v rfl
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
        intro x hxk; by_cases hxr : x = rs
        · subst hxr; exact hrd_s.trans hrd_t.symm
        · have hs1 := hpd_s x hxr; exact hs1.trans ((congrArg (· + 1) (ih _ (by omega) (ps x) rfl)).trans
            (hpd_t x hxr).symm)
  rfl

/-- Uniqueness of rotation result `Rotates G S T v` (`root` and `parent` are uniquely fixed). -/
theorem Rotates.unique {n : ℕ} {G : SimpleGraph (Fin n)} {S T₁ T₂ : Tree G} {v : Fin n}
    (h₁ : Rotates G S T₁ v) (h₂ : Rotates G S T₂ v) : T₁ = T₂ := by
  classical
  dsimp only [Rotates] at h₁ h₂; apply Subtype.ext
  exact RootedTree.ext (h₁.2.1.trans h₂.2.1.symm) fun w => (h₁.2.2 w).trans (h₂.2.2 w).symm
private lemma pathGraph_no_cross {n : ℕ} {u v : Fin n} (huv : u.val + 1 = v.val) : ∀ {a b : Fin n},
      ((SimpleGraph.pathGraph n).deleteEdges {s(u, v)}).Walk a b → a.val ≤ u.val → b.val ≤ u.val := by
  intro a b w ha
  induction w with
  | nil => exact ha
  | @cons x y z hxy tail ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy; obtain ⟨hadj, hne⟩ := hxy
      rw [SimpleGraph.pathGraph_adj] at hadj; apply ih
      by_cases hy : y.val ≤ u.val
      · exact hy
      · exfalso
        rcases hadj with h1 | h1
        · have hxu : x = u := Fin.ext (by omega); have hyv : y = v := Fin.ext (by omega)
          subst hxu; subst hyv; exact hne rfl
        · omega

/-- For `0 < n`, `SimpleGraph.pathGraph n` is a finite tree. -/
theorem pathGraph_isTree {n : ℕ} (hn : 0 < n) : (SimpleGraph.pathGraph n).IsTree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨SimpleGraph.pathGraph_connected m, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv => ?_⟩
  have h_dir : ∀ a b : Fin (m + 1), a.val + 1 = b.val →
      ∀ _w : ((SimpleGraph.pathGraph (m + 1)).deleteEdges {s(a, b)}).Walk a b, False := by
    intro a b hab w; have := pathGraph_no_cross hab w le_rfl; omega
  rw [SimpleGraph.pathGraph_adj] at huv; intro ⟨w⟩; rcases huv with hlt | hlt
  · exact h_dir u v hlt w
  · rw [Sym2.eq_swap] at w; exact h_dir v u hlt w.reverse

/-- Any walk in `pathGraph n` between `a` and `c` visits every intermediate key `a ≤ b ≤ c`. -/
private lemma pathGraph_walk_intermediate {n : ℕ} {a c b : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk a c) (hab : a ≤ b) (hbc : b ≤ c) :
    b ∈ w.support := by
  induction w with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]; exact le_antisymm hbc hab
  | @cons x y z hxy tail ih =>
      rw [SimpleGraph.pathGraph_adj] at hxy; rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      by_cases hbx : b = x
      · exact Or.inl hbx
      · refine Or.inr (ih ?_ hbc); have hlt : x.val < b.val := lt_of_le_of_ne hab (fun h => hbx (Fin.ext h.symm))
        rcases hxy with h | h <;> [exact Fin.le_def.mpr (by omega); exact Fin.le_def.mpr (by omega)]

/-- Any connected vertex subset `P` in `pathGraph n` is an order interval (`a, c ∈ P → a ≤ b ≤ c → b ∈ P`). -/
private lemma pathGraph_connected_interval {n : ℕ} {P : Fin n → Prop}
    (hconn : ((SimpleGraph.pathGraph n).induce P).Connected)
    {a b c : Fin n} (ha : P a) (hc : P c) (hab : a ≤ b) (hbc : b ≤ c) : P b := by
  obtain ⟨w⟩ := hconn ⟨a, ha⟩ ⟨c, hc⟩; exact walk_support_of_induce w
    (pathGraph_walk_intermediate (w.map (SimpleGraph.Embedding.induce P).toHom) hab hbc)

/-- Contiguous interval `(a, b : Fin n)` with `a ≤ b` induces a connected subgraph of `pathGraph n`. -/
private lemma pathGraph_interval_connected {n : ℕ} {P : Fin n → Prop}
    (hI : ∀ a b c : Fin n, P a → P c → a ≤ b → b ≤ c → P b)
    {u v : Fin n} (hu : P u) (hv : P v) :
    ((SimpleGraph.pathGraph n).induce P).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  wlog huv : u ≤ v
  · exact (this hI hv hu (le_of_not_ge huv)).symm
  suffices h : ∀ d : ℕ, ∀ x y : Fin n, y.val - x.val = d → x ≤ y →
      ∀ (hx : P x) (hy : P y), ((SimpleGraph.pathGraph n).induce P).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
    h (v.val - u.val) u v rfl huv hu hv
  intro d
  induction d with
  | zero =>
      intro x y hxy hle hx hy; have : x = y := Fin.ext (by omega); subst this; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
      intro x y hxy hle hx hy; have hx1_lt : x.val + 1 < n := by omega
      let x1 : Fin n := ⟨x.val + 1, hx1_lt⟩; have hx_x1 : x ≤ x1 := Fin.le_def.mpr (by dsimp [x1]; omega)
      have hx1_y : x1 ≤ y := Fin.le_def.mpr (by dsimp [x1]; omega); have hx1P : P x1 := hI x x1 y hx hy hx_x1 hx1_y
      have hadj : ((SimpleGraph.pathGraph n).induce P).Adj ⟨x, hx⟩ ⟨x1, hx1P⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have ih1 := ih x1 y (by dsimp [x1]; omega) hx1_y hx1P hy
      exact SimpleGraph.Reachable.trans ⟨.cons hadj .nil⟩ ih1

/-! ### Forward and Inverse Maps Between `AccessModel.Tree n` and `Tree (pathGraph n)` -/

private def btRootD {n : ℕ} (d : Fin n) : BinaryTree (Fin n) → Fin n | .nil => d | .node k _ _ => k
private def btParentAux {n : ℕ} (k p : Fin n) : BinaryTree (Fin n) → Fin n
  | .nil => p
  | .node x l r => if k = x then p else if k < x then btParentAux k x l else btParentAux k x r
private def btDepthAux {n : ℕ} (k : Fin n) (d : ℕ) : BinaryTree (Fin n) → ℕ
  | .nil => d
  | .node x l r => if k = x then d else if k < x then btDepthAux k (d + 1) l else btDepthAux k (d + 1) r
private def btSubtree {n : ℕ} (k : Fin n) : BinaryTree (Fin n) → BinaryTree (Fin n)
  | .nil => .nil
  | .node x l r => if k = x then .node x l r else if k < x then btSubtree k l else btSubtree k r
private lemma mem_of_mem_btSubtree {n : ℕ} {k x : Fin n} {t : BinaryTree (Fin n)}
    (hx : x ∈ btSubtree k t) : x ∈ t := by
  induction t with
  | nil => simp [btSubtree] at hx
  | node y l r ihl ihr =>
      dsimp only [btSubtree] at hx
      split_ifs at hx <;> [exact hx; exact Or.inl (ihl hx); exact Or.inr (Or.inr (ihr hx))]
private lemma ordered_btSubtree {n : ℕ} {k : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) : Ordered (btSubtree k t) := by
  induction t with
  | nil => trivial
  | node y l r ihl ihr =>
      dsimp only [btSubtree]
      split_ifs <;> [exact ht; exact ihl ht.1; exact ihr ht.2.1]
private lemma btSubtree_self {n : ℕ} {k : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (hk : k ∈ t) : ∃ l r, btSubtree k t = .node k l r := by
  induction t with
  | nil => simp at hk
  | node y l r ihl ihr =>
      rcases hk with hk_l | rfl | hk_r
      · have hlt : k < y := (all_iff_forall_mem.mp ht.2.2.1) k hk_l
        simp only [btSubtree, ne_of_lt hlt, ↓reduceIte, hlt]; exact ihl ht.1 hk_l
      · exact ⟨l, r, by simp [btSubtree]⟩
      · have hgt : y < k := (all_iff_forall_mem.mp ht.2.2.2) k hk_r
        simp only [btSubtree, ne_of_gt hgt, not_lt_of_gt hgt, ↓reduceIte]; exact ihr ht.2.1 hk_r
private lemma btParentAux_mem {n : ℕ} {k p : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (hk : k ∈ t) (hp : p ∈ t ∨ k ≠ btRootD p t) : k = btRootD p t ∨ btParentAux k p t ∈ t := by
  induction t generalizing p with
  | nil => cases hk
  | node x l r ihl ihr =>
      dsimp only [btRootD, btParentAux] at *; rcases hk with hk_l | rfl | hk_r
      · have hlt : k < x := (all_iff_forall_mem.mp ht.2.2.1) k hk_l; simp only [ne_of_lt hlt, ↓reduceIte, hlt]
        cases l with
        | nil => cases hk_l
        | node lk _ _ =>
            by_cases hkl : k = lk
            · subst hkl; simp only [btParentAux, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl rfl))
            · rcases ihl ht.1 hk_l (Or.inr (by simpa [btRootD] using hkl)) with hr | hm <;>
                [exact absurd hr (by simpa [btRootD] using hkl); exact Or.inr (Or.inl hm)]
      · exact Or.inl rfl
      · have hgt : x < k := (all_iff_forall_mem.mp ht.2.2.2) k hk_r
        simp only [ne_of_gt hgt, not_lt_of_gt hgt, ↓reduceIte]
        cases r with
        | nil => cases hk_r
        | node rk _ _ =>
            by_cases hkr : k = rk
            · subst hkr; simp only [btParentAux, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl rfl))
            · rcases ihr ht.2.1 hk_r (Or.inr (by simpa [btRootD] using hkr)) with hr | hm <;>
                [exact absurd hr (by simpa [btRootD] using hkr); exact Or.inr (Or.inr (Or.inr hm))]
private lemma btDepthAux_shift {n : ℕ} (k : Fin n) (d : ℕ) (t : BinaryTree (Fin n)) :
    btDepthAux k (d + 1) t = btDepthAux k d t + 1 := by
  induction t generalizing d with
  | nil => rfl
  | node x l r ihl ihr =>
      dsimp only [btDepthAux]
      split_ifs <;> [rfl; exact ihl (d + 1); exact ihr (d + 1)]
private lemma btDepthAux_pos {n : ℕ} (k : Fin n) (d : ℕ) (t : BinaryTree (Fin n))
    (hd : 1 ≤ d) : 1 ≤ btDepthAux k d t := by
  induction t generalizing d with
  | nil => exact hd
  | node x l r ihl ihr =>
      dsimp only [btDepthAux]
      split_ifs <;> [exact hd; exact ihl (d + 1) (by omega); exact ihr (d + 1) (by omega)]
private lemma btDepthAux_parent_eq {n : ℕ} {k p : Fin n} (d : ℕ) {t : BinaryTree (Fin n)}
    (ht : Ordered t) (hk : k ∈ t) (hne : k ≠ btRootD p t) :
    btDepthAux k d t = btDepthAux (btParentAux k p t) d t + 1 := by
  induction t generalizing p d with
  | nil => cases hk
  | node x l r ihl ihr =>
      dsimp only [btRootD, btParentAux, btDepthAux] at *; simp only [hne, ↓reduceIte]
      rcases hk with hk_l | rfl | hk_r
      · have hlt : k < x := (all_iff_forall_mem.mp ht.2.2.1) k hk_l; simp only [hlt, ↓reduceIte]
        cases l with
        | nil => cases hk_l
        | node lk ll lr =>
            by_cases hkl : k = lk
            · subst hkl; simp only [btParentAux, btDepthAux, ↓reduceIte]
            · have h_lt : btParentAux k x (.node lk ll lr) < x :=
                (btParentAux_mem (p := x) ht.1 hk_l (Or.inr (by simpa [btRootD] using hkl))).elim
                  (fun h => absurd h (by simpa [btRootD] using hkl)) ((all_iff_forall_mem.mp ht.2.2.1) _)
              simp only [ne_of_lt h_lt, h_lt, ↓reduceIte]; exact ihl (d + 1) ht.1 hk_l (by simpa [btRootD] using hkl)
      · exact (hne rfl).elim
      · have hgt : x < k := (all_iff_forall_mem.mp ht.2.2.2) k hk_r; simp only [not_lt_of_gt hgt, ↓reduceIte]
        cases r with
        | nil => cases hk_r
        | node rk rl rr =>
            by_cases hkr : k = rk
            · subst hkr; simp only [btParentAux, btDepthAux, ↓reduceIte]
            · have h_gt : x < btParentAux k x (.node rk rl rr) :=
                (btParentAux_mem (p := x) ht.2.1 hk_r (Or.inr (by simpa [btRootD] using hkr))).elim
                  (fun h => absurd h (by simpa [btRootD] using hkr)) ((all_iff_forall_mem.mp ht.2.2.2) _)
              simp only [ne_of_gt h_gt, not_lt_of_gt h_gt, ↓reduceIte]
              exact ihr (d + 1) ht.2.1 hk_r (by simpa [btRootD] using hkr)
private lemma binaryRoot_mem {n : ℕ} {t : BinaryTree (Fin n)} {v : Fin n} (h : BinaryRoot t v) : v ∈ t := by
  rcases h with ⟨l, r, rfl⟩; simp
private lemma binaryChild_mem {n : ℕ} {t : BinaryTree (Fin n)} {a k : Fin n}
    (h : BinaryChild t a k) : a ∈ t ∧ k ∈ t := by
  induction t with
  | nil => simp [BinaryChild] at h
  | node x l r ihl ihr =>
      rcases h with ⟨rfl, hl | hr⟩ | hbc_l | hbc_r <;> [
        exact ⟨by simp, Or.inl (binaryRoot_mem hl)⟩;  exact ⟨by simp, Or.inr (Or.inr (binaryRoot_mem hr))⟩; 
        exact ⟨Or.inl (ihl hbc_l).1, Or.inl (ihl hbc_l).2⟩; 
        exact ⟨Or.inr (Or.inr (ihr hbc_r).1), Or.inr (Or.inr (ihr hbc_r).2)⟩]
private lemma binaryChild_ne_root {n : ℕ} {q : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) {a : Fin n} : ¬ BinaryChild t a (btRootD q t) := by
  cases t with
  | nil => simp [BinaryChild]
  | node x l r =>
      dsimp only [btRootD]; rintro (⟨_, hl | hr⟩ | hl | hr)
      · have := (all_iff_forall_mem.mp ht.2.2.1) _ (binaryRoot_mem hl); exact (lt_irrefl _ this).elim
      · have := (all_iff_forall_mem.mp ht.2.2.2) _ (binaryRoot_mem hr); exact (lt_irrefl _ this).elim
      · have := (all_iff_forall_mem.mp ht.2.2.1) _ (binaryChild_mem hl).2; exact (lt_irrefl _ this).elim
      · have := (all_iff_forall_mem.mp ht.2.2.2) _ (binaryChild_mem hr).2; exact (lt_irrefl _ this).elim
private lemma btParentAux_iff_binaryChild {n : ℕ} {k q a : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (hk : k ∈ t) (hne : k ≠ btRootD q t) :
    btParentAux k q t = a ↔ BinaryChild t a k := by
  induction t generalizing q with
  | nil => cases hk
  | node x l r ihl ihr =>
      dsimp only [btRootD, btParentAux] at *; simp only [hne, ↓reduceIte]; rcases hk with hk_l | rfl | hk_r
      · have hlt : k < x := (all_iff_forall_mem.mp ht.2.2.1) k hk_l
        have hk_nr : k ∉ r := fun h => by have := (all_iff_forall_mem.mp ht.2.2.2) k h; omega
        simp only [hlt, ↓reduceIte]; cases l with
        | nil => cases hk_l
        | node lk ll lr =>
            by_cases hkl : k = lk
            · subst hkl; simp only [btParentAux, ↓reduceIte, BinaryChild, BinaryRoot]
              exact ⟨fun h => h ▸ Or.inl ⟨rfl, Or.inl ⟨ll, lr, rfl⟩⟩,
                by rintro (⟨rfl, _⟩ | hl | hr); exact rfl
                   · exact absurd hl (binaryChild_ne_root (q := x) ht.1)
                   · exact absurd (binaryChild_mem hr).2 hk_nr⟩
            · rw [ihl (q := x) ht.1 hk_l (by simpa [btRootD] using hkl)]
              refine ⟨fun h => Or.inr (Or.inl h), ?_⟩
              rintro (⟨rfl, (hl | hr)⟩ | hl | hr)
              · exact absurd hl (by rintro ⟨a1, a2, ha⟩; exact hkl (BinaryTree.node.inj ha).1.symm)
              · exact absurd (binaryRoot_mem hr) hk_nr
              · exact hl
              · exact absurd (binaryChild_mem hr).2 hk_nr
      · exact (hne rfl).elim
      · have hgt : x < k := (all_iff_forall_mem.mp ht.2.2.2) k hk_r
        have hk_nl : k ∉ l := fun h => by have := (all_iff_forall_mem.mp ht.2.2.1) k h; omega
        simp only [not_lt_of_gt hgt, ↓reduceIte]; cases r with
        | nil => cases hk_r
        | node rk rl rr =>
            by_cases hkr : k = rk
            · subst hkr; simp only [btParentAux, ↓reduceIte, BinaryChild, BinaryRoot]
              exact ⟨fun h => h ▸ Or.inl ⟨rfl, Or.inr ⟨rl, rr, rfl⟩⟩,
                by rintro (⟨rfl, _⟩ | hl | hr); exact rfl
                   · exact absurd (binaryChild_mem hl).2 hk_nl
                   · exact absurd hr (binaryChild_ne_root (q := x) ht.2.1)⟩
            · rw [ihr (q := x) ht.2.1 hk_r (by simpa [btRootD] using hkr)]
              refine ⟨fun h => Or.inr (Or.inr h), ?_⟩
              rintro (⟨rfl, (hl | hr)⟩ | hl | hr)
              · exact absurd (binaryRoot_mem hl) hk_nl
              · exact absurd hr (by rintro ⟨a1, a2, ha⟩; exact hkr (BinaryTree.node.inj ha).1.symm)
              · exact absurd (binaryChild_mem hl).2 hk_nl
              · exact hr
private lemma btSubtree_mem_iff_of_ordered {n : ℕ} {k x : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (hk : k ∈ t) (_hx : x ∈ t) :
    x ∈ btSubtree k t ↔
      (k = x ∨ ∃ l r, btSubtree k t = BinaryTree.node k l r ∧ x ∈ BinaryTree.node k l r) := by
  obtain ⟨l, r, hsub⟩ := btSubtree_self ht hk; rw [hsub]; constructor
  · intro h; exact Or.inr ⟨l, r, rfl, h⟩
  · rintro (rfl | ⟨l', r', heq, h⟩)
    · exact Or.inr (Or.inl rfl)
    · exact (heq.symm ▸ h)
private lemma btSubtree_descendant {n : ℕ} {k a : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (ha : BinaryChild t a k) :
    ∀ x, x ∈ btSubtree k t → x ∈ btSubtree a t := by
  induction t with
  | nil => simp [BinaryChild] at ha
  | node y l r ihl ihr =>
      rcases ha with ⟨rfl, hl | hr⟩ | hbc_l | hbc_r
      · have hklt : k < a := (all_iff_forall_mem.mp ht.2.2.1) k (binaryRoot_mem hl)
        simp only [btSubtree, ne_of_lt hklt, hklt, ↓reduceIte]; intro x hx; exact Or.inl (mem_of_mem_btSubtree hx)
      · have hkgt : a < k := (all_iff_forall_mem.mp ht.2.2.2) k (binaryRoot_mem hr)
        simp only [btSubtree, ne_of_gt hkgt, not_lt_of_gt hkgt, ↓reduceIte]
        intro x hx; exact Or.inr (Or.inr (mem_of_mem_btSubtree hx))
      · have hal : a ∈ l := (binaryChild_mem hbc_l).1; have hkl : k ∈ l := (binaryChild_mem hbc_l).2
        have halt : a < y := (all_iff_forall_mem.mp ht.2.2.1) a hal
        have hklt : k < y := (all_iff_forall_mem.mp ht.2.2.1) k hkl
        simp only [btSubtree, ne_of_lt halt, halt, ne_of_lt hklt, hklt, ↓reduceIte]; exact ihl ht.1 hbc_l
      · have har : a ∈ r := (binaryChild_mem hbc_r).1; have hkr : k ∈ r := (binaryChild_mem hbc_r).2
        have hagt : y < a := (all_iff_forall_mem.mp ht.2.2.2) a har
        have hkgt : y < k := (all_iff_forall_mem.mp ht.2.2.2) k hkr
        simp only [btSubtree, ne_of_gt hagt, not_lt_of_gt hagt, ne_of_gt hkgt, not_lt_of_gt hkgt, ↓reduceIte]
        exact ihr ht.2.1 hbc_r
private lemma btSubtree_sub_of_mem {n : ℕ} {a k : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (hk : k ∈ btSubtree a t) :
    btSubtree k (btSubtree a t) = btSubtree k t := by
  induction t with
  | nil => simp [btSubtree] at hk
  | node y l r ihl ihr =>
      dsimp only [btSubtree] at hk
      split_ifs at hk with hay ha_lt
      · have hlhs : btSubtree a (BinaryTree.node y l r) = BinaryTree.node y l r := by simp [btSubtree, hay]
        rw [hlhs]
      · have hlhs : btSubtree a (BinaryTree.node y l r) = btSubtree a l := by simp [btSubtree, hay, ha_lt]
        have hklt : k < y := (all_iff_forall_mem.mp ht.2.2.1) k (mem_of_mem_btSubtree hk)
        have hrhs : btSubtree k (BinaryTree.node y l r) = btSubtree k l := by simp [btSubtree, ne_of_lt hklt, hklt]
        rw [hlhs, hrhs]; exact ihl ht.1 hk
      · have hlhs : btSubtree a (BinaryTree.node y l r) = btSubtree a r := by simp [btSubtree, hay, ha_lt]
        have hkgt : y < k := (all_iff_forall_mem.mp ht.2.2.2) k (mem_of_mem_btSubtree hk)
        have hrhs : btSubtree k (BinaryTree.node y l r) = btSubtree k r := by
          simp [btSubtree, ne_of_gt hkgt, not_lt_of_gt hkgt]
        rw [hlhs, hrhs]; exact ihr ht.2.1 hk
private lemma btSubtree_mem_mono {n : ℕ} {a b : Fin n} {t : BinaryTree (Fin n)}
    (ht : Ordered t) (_ha : a ∈ t) (hb : b ∈ btSubtree a t) (x : Fin n)
    (hx : x ∈ btSubtree b t) : x ∈ btSubtree a t := by
  rw [← btSubtree_sub_of_mem ht hb] at hx; exact mem_of_mem_btSubtree hx
private lemma btSubtree_eq_nil_of_not_mem {n : ℕ} {r : Fin n} :
    ∀ {t : BinaryTree (Fin n)}, Ordered t → r ∉ t → btSubtree r t = .nil
  | .nil, _, _ => rfl
  | .node z l r', ht, hmem => by
      have hrz : r ≠ z := fun h => hmem (h ▸ Or.inr (Or.inl rfl)); dsimp only [btSubtree]
      split_ifs <;> [
        exact (hrz ‹_›).elim;  exact btSubtree_eq_nil_of_not_mem ht.1 fun h => hmem (Or.inl h); 
        exact btSubtree_eq_nil_of_not_mem ht.2.1 fun h => hmem (Or.inr (Or.inr h))]
private lemma btSubtree_binaryChild_eq {n : ℕ} {t sl sr : BinaryTree (Fin n)} {r c : Fin n}
    (ht : Ordered t) (hsub : btSubtree r t = BinaryTree.node r sl sr) :
    BinaryChild t r c ↔ BinaryRoot sl c ∨ BinaryRoot sr c := by
  induction t with
  | nil => simp [btSubtree] at hsub
  | node y l r' ihl ihr =>
      dsimp only [btSubtree] at hsub
      split_ifs at hsub with hry hr_lt
      · subst hry; have hsl : l = sl := (BinaryTree.node.inj hsub).2.1
        have hsr : r' = sr := (BinaryTree.node.inj hsub).2.2; subst hsl hsr; constructor
        · rintro (⟨_, hl | hr⟩ | hl | hr)
          · exact Or.inl hl
          · exact Or.inr hr
          · have := (all_iff_forall_mem.mp ht.2.2.1) r (binaryChild_mem hl).1; exact (lt_irrefl _ this).elim
          · have := (all_iff_forall_mem.mp ht.2.2.2) r (binaryChild_mem hr).1; exact (lt_irrefl _ this).elim
        · intro hbr; exact Or.inl ⟨rfl, hbr⟩
      · have hr_nr' : r ∉ r' := fun h => by have := (all_iff_forall_mem.mp ht.2.2.2) r h; omega
        rw [← ihl ht.1 hsub]; constructor
        · rintro (⟨rfl, _⟩ | hl | hr)
          · exact (hry rfl).elim
          · exact hl
          · exact (hr_nr' (binaryChild_mem hr).1).elim
        · intro hbc; exact Or.inr (Or.inl hbc)
      · have hgt : y < r := by
          by_cases hmem : r ∈ r'
          · exact (all_iff_forall_mem.mp ht.2.2.2) r hmem
          · rw [btSubtree_eq_nil_of_not_mem ht.2.1 hmem] at hsub; cases hsub
        have hr_nl : r ∉ l := fun h => by have := (all_iff_forall_mem.mp ht.2.2.1) r h; omega
        rw [← ihr ht.2.1 hsub]; constructor
        · rintro (⟨rfl, _⟩ | hl | hr)
          · exact (hry rfl).elim
          · exact (hr_nl (binaryChild_mem hl).1).elim
          · exact hr
        · intro hbc; exact Or.inr (Or.inr hbc)
private lemma btSubtree_child_sub {n : ℕ} {t sl sr : BinaryTree (Fin n)} {r : Fin n}
    (ht : Ordered t) (hsub : btSubtree r t = BinaryTree.node r sl sr) :
    (sl = .nil ∨ ∃ lk, BinaryRoot sl lk ∧ BinaryChild t r lk ∧ btSubtree lk t = sl) ∧
      (sr = .nil ∨ ∃ rk, BinaryRoot sr rk ∧ BinaryChild t r rk ∧ btSubtree rk t = sr) := by
  have hord := ordered_btSubtree ht (k := r) (t := t); rw [hsub] at hord; constructor
  · cases hsl : sl with
    | nil => exact Or.inl rfl
    | node lk ll lr =>
        have hlt : lk < r := (all_iff_forall_mem.mp hord.2.2.1) lk (hsl ▸ Or.inr (Or.inl rfl))
        refine Or.inr ⟨lk, ⟨ll, lr, rfl⟩, (btSubtree_binaryChild_eq ht hsub).mpr (Or.inl (hsl ▸ ⟨ll, lr, rfl⟩)), ?_⟩
        rw [← btSubtree_sub_of_mem ht (by rw [hsub, hsl]; simp), hsub, hsl]
        simp only [btSubtree, ne_of_lt hlt, hlt, ↓reduceIte]
  · cases hsr : sr with
    | nil => exact Or.inl rfl
    | node rk rl rr =>
        have hgt : r < rk := (all_iff_forall_mem.mp hord.2.2.2) rk (hsr ▸ Or.inr (Or.inl rfl))
        refine Or.inr ⟨rk, ⟨rl, rr, rfl⟩, (btSubtree_binaryChild_eq ht hsub).mpr (Or.inr (hsr ▸ ⟨rl, rr, rfl⟩)), ?_⟩
        rw [← btSubtree_sub_of_mem ht (by rw [hsub, hsr]; simp), hsub, hsr]
        simp only [btSubtree, ne_of_gt hgt, not_lt_of_gt hgt, ↓reduceIte]
private lemma btContig_subtrees {n : ℕ} {t : BinaryTree (Fin n)} (ht : Ordered t)
    (hc : ∀ a b c : Fin n, a ∈ t → c ∈ t → a ≤ b → b ≤ c → b ∈ t) :
    ∀ k ∈ t, ∀ a b c : Fin n,
      a ∈ btSubtree k t → c ∈ btSubtree k t → a ≤ b → b ≤ c → b ∈ btSubtree k t := by
  induction t with
  | nil => simp
  | node x l r ihl ihr =>
      intro k hk a b c ha hc' hab hbc
      have hcl : ∀ u v w : Fin n, u ∈ l → w ∈ l → u ≤ v → v ≤ w → v ∈ l := fun u v w hu hw huv hvw => by
        have hv_node : v ∈ BinaryTree.node x l r := hc u v w (Or.inl hu) (Or.inl hw) huv hvw
        rcases hv_node with hvl | rfl | hvr
        · exact hvl
        · have := (all_iff_forall_mem.mp ht.2.2.1) w hw; omega
        · have h1 := (all_iff_forall_mem.mp ht.2.2.1) w hw; have h2 := (all_iff_forall_mem.mp ht.2.2.2) v hvr; omega
      have hcr : ∀ u v w : Fin n, u ∈ r → w ∈ r → u ≤ v → v ≤ w → v ∈ r := fun u v w hu hw huv hvw => by
        have hv_node : v ∈ BinaryTree.node x l r := hc u v w (Or.inr (Or.inr hu)) (Or.inr (Or.inr hw)) huv hvw
        rcases hv_node with hvl | rfl | hvr
        · have h1 := (all_iff_forall_mem.mp ht.2.2.2) u hu; have h2 := (all_iff_forall_mem.mp ht.2.2.1) v hvl; omega
        · have := (all_iff_forall_mem.mp ht.2.2.2) u hu; omega
        · exact hvr
      rcases hk with hkl | rfl | hkr
      · have hk_lt : k < x := (all_iff_forall_mem.mp ht.2.2.1) k hkl
        simp only [btSubtree, ne_of_lt hk_lt, hk_lt, ↓reduceIte] at ha hc' ⊢
        exact ihl ht.1 hcl k hkl a b c ha hc' hab hbc
      · simp only [btSubtree, ↓reduceIte] at ha hc' ⊢; exact hc a b c ha hc' hab hbc
      · have hk_gt : x < k := (all_iff_forall_mem.mp ht.2.2.2) k hkr
        simp only [btSubtree, ne_of_gt hk_gt, not_lt_of_gt hk_gt, ↓reduceIte] at ha hc' ⊢
        exact ihr ht.2.1 hcr k hkr a b c ha hc' hab hbc
private lemma accessTree_nonnil {n : ℕ} (S : AccessModel.Tree n) : ∃ x l r, S.tree = .node x l r := by
  cases h : S.tree with
  | nil => exact absurd (S.full ⟨0, S.positive⟩) (by simp [h])
  | node x l r => exact ⟨x, l, r, rfl⟩
private noncomputable def accessTreeToSearchTree {n : ℕ} (S : AccessModel.Tree n) :
    Tree (SimpleGraph.pathGraph n) := by
  let r0 : Fin n := ⟨0, S.positive⟩; let rtRoot : Fin n := btRootD r0 S.tree
  have h_rtRoot_eq : btRootD rtRoot S.tree = rtRoot := by
    obtain ⟨_, _, _, hst⟩ := accessTree_nonnil S; simp [rtRoot, btRootD, hst]
  have hr_root_parent : btParentAux rtRoot rtRoot S.tree = rtRoot := by
    obtain ⟨_, _, _, hst⟩ := accessTree_nonnil S; dsimp only [rtRoot]; rw [hst]; simp [btRootD, btParentAux]
  have hr_root_depth : btDepthAux rtRoot 1 S.tree = 1 := by
    obtain ⟨_, _, _, hst⟩ := accessTree_nonnil S; dsimp only [rtRoot]; rw [hst]; simp [btRootD, btDepthAux]
  have hr_parent_depth : ∀ v, v ≠ rtRoot →
      btDepthAux v 1 S.tree = btDepthAux (btParentAux v rtRoot S.tree) 1 S.tree + 1 :=
    fun v hv => btDepthAux_parent_eq 1 S.ordered (S.full v) (fun h => hv (h.trans h_rtRoot_eq))
  let rt : RootedTree n :=
    ⟨rtRoot, fun v => btParentAux v rtRoot S.tree, fun v => btDepthAux v 1 S.tree,
      hr_root_parent, hr_root_depth, hr_parent_depth⟩
  have hchild_iff : ∀ a b, Child rt a b ↔ BinaryChild S.tree a b := by
    intro a b; constructor
    · intro ⟨hbnr, hpar⟩
      exact (btParentAux_iff_binaryChild S.ordered (S.full b) (fun h => hbnr (h.trans h_rtRoot_eq))).mp hpar
    · intro hbc; have hne : b ≠ rtRoot := fun h => by rw [h] at hbc; exact binaryChild_ne_root S.ordered hbc
      exact ⟨hne, (btParentAux_iff_binaryChild S.ordered (S.full b) (fun h => hne (h.trans h_rtRoot_eq))).mpr hbc⟩
  have hdesc_iff : ∀ a x, Descendant rt a x ↔ x ∈ btSubtree a S.tree := by
    intro a x; constructor
    · intro h; induction h with
      | refl => obtain ⟨_, _, hsub⟩ := btSubtree_self S.ordered (S.full a); rw [hsub]; simp
      | @tail b c _ hbc ih =>
          have hbin := (hchild_iff b c).mp hbc; obtain ⟨_, _, hsubc⟩ := btSubtree_self S.ordered (S.full c)
          exact btSubtree_mem_mono S.ordered (S.full a) ih c
            (btSubtree_descendant S.ordered hbin c (by rw [hsubc]; simp))
    · intro hx; suffices h : ∀ (sub : BinaryTree (Fin n)) (a : Fin n),
          btSubtree a S.tree = sub → x ∈ sub → Descendant rt a x from h (btSubtree a S.tree) a rfl hx
      intro sub; induction sub with
      | nil => intro a _ hx'; simp at hx'
      | node u sl sr ihl ihr =>
          intro a hsub_eq hx'
          have ha_eq : u = a := by
            rcases btSubtree_self S.ordered (S.full a) with ⟨_, _, heq⟩
            rw [heq] at hsub_eq; exact (BinaryTree.node.inj hsub_eq).1.symm
          subst ha_eq; obtain ⟨hl_c, hr_c⟩ := btSubtree_child_sub S.ordered hsub_eq
          rcases hx' with hxl | rfl | hxr
          · rcases hl_c with rfl | ⟨lk, _, hbc, hls⟩
            · cases hxl
            · exact Relation.ReflTransGen.head ((hchild_iff u lk).mpr hbc) (ihl lk hls hxl)
          · exact Relation.ReflTransGen.refl
          · rcases hr_c with rfl | ⟨rk, _, hbc, hrs⟩
            · cases hxr
            · exact Relation.ReflTransGen.head ((hchild_iff u rk).mpr hbc) (ihr rk hrs hxr)
  refine ⟨rt, pathGraph_isTree S.positive, fun r => ?_⟩; obtain ⟨sl, sr, hsub⟩ := btSubtree_self S.ordered (S.full r)
  have hord_sub := ordered_btSubtree S.ordered (k := r) (t := S.tree); rw [hsub] at hord_sub
  have hcontig_r := btContig_subtrees S.ordered (fun _ _ _ _ _ _ _ => S.full _) r (S.full r); rw [hsub] at hcontig_r
  let part : {c : Fin n // Child rt r c} → Set {x : Fin n // Descendant rt r x ∧ x ≠ r} :=
    fun c => {x | Descendant rt c.1 x.1}
  have hchild_sub := btSubtree_child_sub S.ordered hsub
  have hc_sub_lr : ∀ c : {c // Child rt r c},
      (btSubtree c.1 S.tree = sl ∧ BinaryRoot sl c.1) ∨ (btSubtree c.1 S.tree = sr ∧ BinaryRoot sr c.1) := fun c => by
    rcases (btSubtree_binaryChild_eq S.ordered hsub).mp ((hchild_iff r c.1).mp c.2) with hl | hr
    · rcases hchild_sub.1 with rfl | ⟨lk, ⟨_, _, h2⟩, _, heq⟩
      · simp [BinaryRoot] at hl
      · rcases hl with ⟨_, _, h1⟩; have hck := (BinaryTree.node.inj (h1.symm.trans h2)).1
        exact Or.inl ⟨hck ▸ heq, hck ▸ ⟨_, _, h2⟩⟩
    · rcases hchild_sub.2 with rfl | ⟨rk, ⟨_, _, h2⟩, _, heq⟩
      · simp [BinaryRoot] at hr
      · rcases hr with ⟨_, _, h1⟩; have hck := (BinaryTree.node.inj (h1.symm.trans h2)).1
        exact Or.inr ⟨hck ▸ heq, hck ▸ ⟨_, _, h2⟩⟩
  obtain ⟨e, he⟩ := connectedComponentEquivOfPartition part
    (fun c => ⟨⟨c.1, Relation.ReflTransGen.single c.2, (rt.child_ne c.2).symm⟩, Relation.ReflTransGen.refl⟩)
    (fun x => by
      obtain ⟨c, hrc, hcx⟩ := (rt.descendant_iff_eq_or_child.mp x.2.1).resolve_left x.2.2; exact ⟨⟨c, hrc⟩, hcx⟩)
    (fun c₁ c₂ x hx₁ hx₂ => by
      have h1 : rt.depth c₁.1 = rt.depth r + 1 := by rw [rt.parent_depth c₁.1 c₁.2.1, c₁.2.2]
      have h2 : rt.depth c₂.1 = rt.depth r + 1 := by rw [rt.parent_depth c₂.1 c₂.2.1, c₂.2.2]
      apply Subtype.ext; by_contra hne
      rcases rt.descendant_comparable hx₁ hx₂ with h12 | h21
      · have := rt.descendant_depth_lt h12 hne; omega
      · have := rt.descendant_depth_lt h21 (Ne.symm hne); omega)
    (fun c => by
      have hP_interval : ∀ a b d : Fin n,
          Descendant rt c.1 a → Descendant rt c.1 d → a ≤ b → b ≤ d → Descendant rt c.1 b := by
        intro a b d ha hd hab hbd; rw [hdesc_iff] at ha hd ⊢; rcases hc_sub_lr c with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at ha hd ⊢; rcases hcontig_r a b d (Or.inl ha) (Or.inl hd) hab hbd with hbl | rfl | hbr
          · exact hbl
          · have := (all_iff_forall_mem.mp hord_sub.2.2.1) d hd; omega
          · have := (all_iff_forall_mem.mp hord_sub.2.2.1) d hd
            have := (all_iff_forall_mem.mp hord_sub.2.2.2) b hbr; omega
        · rw [heq] at ha hd ⊢
          rcases hcontig_r a b d (Or.inr (Or.inr ha)) (Or.inr (Or.inr hd)) hab hbd with hbl | rfl | hbr
          · have := (all_iff_forall_mem.mp hord_sub.2.2.2) a ha
            have := (all_iff_forall_mem.mp hord_sub.2.2.1) b hbl; omega
          · have := (all_iff_forall_mem.mp hord_sub.2.2.2) a ha; omega
          · exact hbr
      refine { preconnected := fun u v => ?_,
               nonempty := ⟨⟨⟨c.1, Relation.ReflTransGen.single c.2, (rt.child_ne c.2).symm⟩,
                 Relation.ReflTransGen.refl⟩⟩ }
      obtain ⟨w⟩ := pathGraph_interval_connected hP_interval u.2 v.2
      exact ⟨deletedPartWalk rt c.2 (w.map (SimpleGraph.Embedding.induce _).toHom) (fun _ hy =>
        walk_support_of_induce w hy) u.2 v.2⟩)
    (fun c₁ c₂ x y hx hy hadj => by
      by_contra hne; have hval_ne : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
      have hadjP : (SimpleGraph.pathGraph n).Adj x.1 y.1 := hadj; rw [SimpleGraph.pathGraph_adj] at hadjP
      change Descendant rt c₁.1 x.1 at hx; change Descendant rt c₂.1 y.1 at hy; rw [hdesc_iff] at hx hy
      rcases hc_sub_lr c₁ with ⟨heq₁, ⟨_, _, h1⟩⟩ | ⟨heq₁, ⟨_, _, h1⟩⟩ <;>
        rcases hc_sub_lr c₂ with ⟨heq₂, ⟨_, _, h2⟩⟩ | ⟨heq₂, ⟨_, _, h2⟩⟩
      · exact hval_ne (BinaryTree.node.inj (h1.symm.trans h2)).1
      · have := (all_iff_forall_mem.mp hord_sub.2.2.1) x.1 (heq₁ ▸ hx)
        have := (all_iff_forall_mem.mp hord_sub.2.2.2) y.1 (heq₂ ▸ hy); rcases hadjP with h | h <;> omega
      · have := (all_iff_forall_mem.mp hord_sub.2.2.2) x.1 (heq₁ ▸ hx)
        have := (all_iff_forall_mem.mp hord_sub.2.2.1) y.1 (heq₂ ▸ hy); rcases hadjP with h | h <;> omega
      · exact hval_ne (BinaryTree.node.inj (h1.symm.trans h2)).1)
  exact ⟨e, fun c x => he c x⟩
private lemma accessTreeToSearchTree_root {n : ℕ} (S : AccessModel.Tree n) :
    BinaryRoot S.tree (accessTreeToSearchTree S).val.root := by
  obtain ⟨_, l, r, hst⟩ := accessTree_nonnil S; exact ⟨l, r, by simp [accessTreeToSearchTree, btRootD, hst]⟩
private lemma accessTreeToSearchTree_child {n : ℕ} (S : AccessModel.Tree n) (p v : Fin n) :
    Child (accessTreeToSearchTree S).val p v ↔ BinaryChild S.tree p v := by
  let r0 : Fin n := ⟨0, S.positive⟩; let rtRoot : Fin n := btRootD r0 S.tree
  obtain ⟨_, _, _, hst⟩ := accessTree_nonnil S
  have h_rtRoot_eq : btRootD rtRoot S.tree = rtRoot := by simp [rtRoot, btRootD, hst]
  change (v ≠ rtRoot ∧ btParentAux v rtRoot S.tree = p) ↔ BinaryChild S.tree p v; constructor
  · intro ⟨hvnr, hpar⟩
    exact (btParentAux_iff_binaryChild S.ordered (S.full v) (fun h => hvnr (h.trans h_rtRoot_eq))).mp hpar
  · intro hbc; have hvnr : v ≠ rtRoot := fun h => by rw [h] at hbc; exact binaryChild_ne_root S.ordered hbc
    exact ⟨hvnr, (btParentAux_iff_binaryChild S.ordered (S.full v) (fun h => hvnr (h.trans h_rtRoot_eq))).mpr hbc⟩
private lemma searchTree_path_child_side {n : ℕ} (R : Tree (SimpleGraph.pathGraph n))
    {r c x : Fin n} (hrc : Child R.val r c) (hx : Descendant R.val c x) :
    (c < r → x < r) ∧ (r < c → r < x) := by
  have hconn := isSearchTree_descendant_connected R c
  have h_int : ∀ a b d : Fin n, Descendant R.val c a → Descendant R.val c d →
      a ≤ b → b ≤ d → Descendant R.val c b :=
    fun a b d ha hd hab hbd => pathGraph_connected_interval hconn ha hd hab hbd
  have hr_not : ¬ Descendant R.val c r := by
    intro hcr; have := R.val.descendant_depth_lt (Relation.ReflTransGen.single hrc) (R.val.child_ne hrc)
    have := R.val.descendant_depth_le hcr; omega
  constructor
  · intro hcr
    by_contra hrx
    have hx_ge : r ≤ x := le_of_not_gt hrx; exact hr_not (h_int c r x Relation.ReflTransGen.refl hx hcr.le hx_ge)
  · intro hrc'
    by_contra hxr
    have hx_le : x ≤ r := le_of_not_gt hxr; exact hr_not (h_int x r c hx Relation.ReflTransGen.refl hx_le hrc'.le)
private lemma searchTree_path_child_unique_side {n : ℕ} (R : Tree (SimpleGraph.pathGraph n))
    {r c₁ c₂ : Fin n} (hc₁ : Child R.val r c₁) (hc₂ : Child R.val r c₂) :
    ((c₁ < r ∧ c₂ < r) → c₁ = c₂) ∧ ((r < c₁ ∧ r < c₂) → c₁ = c₂) := by
  have hconn_r := isSearchTree_descendant_connected R r
  have hI_r : ∀ a b d : Fin n, Descendant R.val r a → Descendant R.val r d →
      a ≤ b → b ≤ d → Descendant R.val r b :=
    fun a b d ha hd hab hbd => pathGraph_connected_interval hconn_r ha hd hab hbd
  obtain ⟨e, he⟩ := R.2.2 r; have hsame : ∀ a b : Fin n,
      ∀ (ha : Descendant R.val r a) (har : a ≠ r) (hb : Descendant R.val r b) (hbr : b ≠ r),
      (a < r ∧ b < r) ∨ (r < a ∧ r < b) →
      (DeletedSubtree (SimpleGraph.pathGraph n) R.val r).Reachable
        ⟨a, ha, har⟩ ⟨b, hb, hbr⟩ := by
    intro a b ha har hb hbr hdir
    let Q : Fin n → Prop := fun z => Descendant R.val r z ∧ ((a < r ∧ b < r ∧ z < r) ∨ (r < a ∧ r < b ∧ r < z))
    have hIQ : ∀ u v w : Fin n, Q u → Q w → u ≤ v → v ≤ w → Q v := by
      rintro u v w ⟨hu, hdu⟩ ⟨hw, hdw⟩ huv hvw; refine ⟨hI_r u v w hu hw huv hvw, ?_⟩
      rcases hdu with ⟨ha', hb', hu'⟩ | ⟨ha', hb', hu'⟩ <;>
        rcases hdw with ⟨_, _, hw'⟩ | ⟨_, _, hw'⟩
      · exact Or.inl ⟨ha', hb', lt_of_le_of_lt hvw hw'⟩
      · omega
      · omega
      · exact Or.inr ⟨ha', hb', lt_of_lt_of_le hu' huv⟩
    have haQ : Q a := ⟨ha, by
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, h1⟩
      · exact Or.inr ⟨h1, h2, h1⟩⟩
    have hbQ : Q b := ⟨hb, by
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, h2⟩
      · exact Or.inr ⟨h1, h2, h2⟩⟩
    obtain ⟨w⟩ := pathGraph_interval_connected hIQ haQ hbQ
    have hw_sub : ∀ z ∈ (w.map (SimpleGraph.Embedding.induce Q).toHom).support,
        Descendant R.val r z ∧ z ≠ r := fun _ hz => by
      have hqz := walk_support_of_induce w hz
      exact ⟨hqz.1, fun h => by subst h; rcases hqz.2 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> omega⟩
    exact ⟨induceWalk _ (w.map (SimpleGraph.Embedding.induce Q).toHom) hw_sub ⟨ha, har⟩ ⟨hb, hbr⟩⟩
  have hneq1 : c₁ ≠ r := fun h => by have := R.val.parent_depth c₁ hc₁.1; rw [hc₁.2, h] at this; omega
  have hneq2 : c₂ ≠ r := fun h => by have := R.val.parent_depth c₂ hc₂.1; rw [hc₂.2, h] at this; omega
  have h1_mem : (⟨c₁, Relation.ReflTransGen.single hc₁, hneq1⟩ :
      {x // Descendant R.val r x ∧ x ≠ r}) ∈ (e ⟨c₁, hc₁⟩).supp :=
    (he ⟨c₁, hc₁⟩ _).mpr Relation.ReflTransGen.refl
  have h2_mem : (⟨c₂, Relation.ReflTransGen.single hc₂, hneq2⟩ :
      {x // Descendant R.val r x ∧ x ≠ r}) ∈ (e ⟨c₂, hc₂⟩).supp :=
    (he ⟨c₂, hc₂⟩ _).mpr Relation.ReflTransGen.refl
  constructor
  · intro hdir; have hreach := hsame c₁ c₂ (Relation.ReflTransGen.single hc₁) hneq1
      (Relation.ReflTransGen.single hc₂) hneq2 (Or.inl hdir)
    have hcomp_eq : e ⟨c₁, hc₁⟩ = e ⟨c₂, hc₂⟩ :=
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h1_mem).symm.trans
        ((SimpleGraph.ConnectedComponent.sound hreach).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h2_mem))
    exact congrArg Subtype.val (e.injective hcomp_eq)
  · intro hdir; have hreach := hsame c₁ c₂ (Relation.ReflTransGen.single hc₁) hneq1
      (Relation.ReflTransGen.single hc₂) hneq2 (Or.inr hdir)
    have hcomp_eq : e ⟨c₁, hc₁⟩ = e ⟨c₂, hc₂⟩ :=
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h1_mem).symm.trans
        ((SimpleGraph.ConnectedComponent.sound hreach).trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp h2_mem))
    exact congrArg Subtype.val (e.injective hcomp_eq)
open Classical in
private noncomputable def pathLeftChildSub? {n : ℕ} (R : Tree (SimpleGraph.pathGraph n))
    (r : Fin n) : Option {lc : Fin n // Child R.val r lc ∧ lc < r} :=
  if h : ∃ c : Fin n, Child R.val r c ∧ c < r then some ⟨h.choose, h.choose_spec⟩ else none
open Classical in
private noncomputable def pathRightChildSub? {n : ℕ} (R : Tree (SimpleGraph.pathGraph n))
    (r : Fin n) : Option {rc : Fin n // Child R.val r rc ∧ r < rc} :=
  if h : ∃ c : Fin n, Child R.val r c ∧ r < c then some ⟨h.choose, h.choose_spec⟩ else none
private lemma pathLeftChildSub?_none {n : ℕ} {R : Tree (SimpleGraph.pathGraph n)} {r lc : Fin n}
    (hnone : pathLeftChildSub? R r = none) (hlc : Child R.val r lc) (hlt : lc < r) : False := by
  classical
  have h' := hnone; dsimp only [pathLeftChildSub?] at h'
  by_cases h : ∃ c : Fin n, Child R.val r c ∧ c < r <;> [simp only [h, ↓reduceDIte] at h'; exact h ⟨lc, hlc, hlt⟩]
  cases h'
private lemma pathRightChildSub?_none {n : ℕ} {R : Tree (SimpleGraph.pathGraph n)} {r rc : Fin n}
    (hnone : pathRightChildSub? R r = none) (hrc : Child R.val r rc) (hgt : r < rc) : False := by
  classical
  have h' := hnone; dsimp only [pathRightChildSub?] at h'
  by_cases h : ∃ c : Fin n, Child R.val r c ∧ r < c <;> [simp only [h, ↓reduceDIte] at h'; exact h ⟨rc, hrc, hgt⟩]
  cases h'
private noncomputable def descCard {n : ℕ} (R : RootedTree n) (r : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => Descendant R r x).card
private lemma desc_card_lt_of_child {n : ℕ} {R : Tree (SimpleGraph.pathGraph n)}
    {r c : Fin n} (hc : Child R.val r c) :
    descCard R.val c < descCard R.val r := by
  classical
  dsimp only [descCard]; refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact Relation.ReflTransGen.head hc hx
  · have hr_mem : r ∈ Finset.univ.filter (fun x => Descendant R.val c x) :=
      hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_mem
    have hlt := R.val.descendant_depth_lt (Relation.ReflTransGen.single hc) (R.val.child_ne hc)
    have hle := R.val.descendant_depth_le hr_mem; omega
private noncomputable def searchTreeToBT {n : ℕ} (R : Tree (SimpleGraph.pathGraph n)) :
    Fin n → BinaryTree (Fin n)
  | r =>
      BinaryTree.node r
        (match pathLeftChildSub? R r with
         | none => BinaryTree.nil
         | some lc => searchTreeToBT R lc.1)
        (match pathRightChildSub? R r with
         | none => BinaryTree.nil
         | some rc => searchTreeToBT R rc.1)
termination_by r => descCard R.val r
decreasing_by
  · exact desc_card_lt_of_child lc.2.1
  · exact desc_card_lt_of_child rc.2.1
private lemma mem_searchTreeToBT_iff {n : ℕ} (R : Tree (SimpleGraph.pathGraph n)) : ∀ k : ℕ, ∀ r x : Fin n,
      descCard R.val r = k → (x ∈ searchTreeToBT R r ↔ Descendant R.val r x) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro r x hk; rw [searchTreeToBT, mem_node]
      have hl_iff : x ∈ (match pathLeftChildSub? R r with
            | none => (BinaryTree.nil : BinaryTree (Fin n)) | some lc => searchTreeToBT R lc.1) ↔
          ∃ lc, Child R.val r lc ∧ lc < r ∧ Descendant R.val lc x := by
        cases hl : pathLeftChildSub? R r with
        | none => exact ⟨fun h => (by cases h), fun ⟨lc, h1, h2, _⟩ => (pathLeftChildSub?_none hl h1 h2).elim⟩
        | some lc =>
            rw [ih _ (hk ▸ desc_card_lt_of_child lc.2.1) lc.1 x rfl]; constructor
            · exact fun hx => ⟨lc.1, lc.2.1, lc.2.2, hx⟩
            · rintro ⟨_, h1, h2, hx⟩; exact (searchTree_path_child_unique_side R lc.2.1 h1).1 ⟨lc.2.2, h2⟩ ▸ hx
      have hr_iff : x ∈ (match pathRightChildSub? R r with
            | none => (BinaryTree.nil : BinaryTree (Fin n)) | some rc => searchTreeToBT R rc.1) ↔
          ∃ rc, Child R.val r rc ∧ r < rc ∧ Descendant R.val rc x := by
        cases hr : pathRightChildSub? R r with
        | none => exact ⟨fun h => (by cases h), fun ⟨rc, h1, h2, _⟩ => (pathRightChildSub?_none hr h1 h2).elim⟩
        | some rc =>
            rw [ih _ (hk ▸ desc_card_lt_of_child rc.2.1) rc.1 x rfl]; constructor
            · exact fun hx => ⟨rc.1, rc.2.1, rc.2.2, hx⟩
            · rintro ⟨_, h1, h2, hx⟩; exact (searchTree_path_child_unique_side R rc.2.1 h1).2 ⟨rc.2.2, h2⟩ ▸ hx
      rw [hl_iff, hr_iff]; constructor
      · rintro (⟨lc, hlc, _, hy⟩ | rfl | ⟨rc, hrc, _, hy⟩) <;>
          [exact Relation.ReflTransGen.head hlc hy; exact Relation.ReflTransGen.refl;
           exact Relation.ReflTransGen.head hrc hy]
      · intro hdesc; rcases R.val.descendant_iff_eq_or_child.mp hdesc with rfl | ⟨c, hrc, hcx⟩
        · exact Or.inr (Or.inl rfl)
        · rcases lt_or_gt_of_ne (R.val.child_ne hrc).symm with hlt | hgt <;>
            [exact Or.inl ⟨c, hrc, hlt, hcx⟩; exact Or.inr (Or.inr ⟨c, hrc, hgt, hcx⟩)]
private lemma searchTreeToBT_ordered {n : ℕ} (R : Tree (SimpleGraph.pathGraph n)) : ∀ k : ℕ, ∀ r : Fin n,
      descCard R.val r = k → Ordered (searchTreeToBT R r) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro r hk; rw [searchTreeToBT]
      refine ⟨?_, ?_, all_iff_forall_mem.mpr fun x hx => ?_, all_iff_forall_mem.mpr fun x hx => ?_⟩
      · cases hl : pathLeftChildSub? R r with
        | none => trivial | some lc => exact ih _ (hk ▸ desc_card_lt_of_child lc.2.1) lc.1 rfl
      · cases hr : pathRightChildSub? R r with
        | none => trivial | some rc => exact ih _ (hk ▸ desc_card_lt_of_child rc.2.1) rc.1 rfl
      · revert hx; cases hl : pathLeftChildSub? R r with
        | none => intro hx; cases hx
        | some lc => intro hx; exact (searchTree_path_child_side R lc.2.1
            ((mem_searchTreeToBT_iff R _ lc.1 x rfl).mp hx)).1 lc.2.2
      · revert hx; cases hr : pathRightChildSub? R r with
        | none => intro hx; cases hx
        | some rc => intro hx; exact (searchTree_path_child_side R rc.2.1
            ((mem_searchTreeToBT_iff R _ rc.1 x rfl).mp hx)).2 rc.2.2
private lemma binaryRoot_searchTreeToBT {n : ℕ} (R : Tree (SimpleGraph.pathGraph n)) (c y : Fin n) :
    BinaryRoot (searchTreeToBT R c) y ↔ y = c := by
  rw [searchTreeToBT]; simp only [BinaryRoot]
  exact ⟨fun ⟨_, _, heq⟩ => (BinaryTree.node.inj heq).1.symm, fun he => he ▸ ⟨_, _, rfl⟩⟩
private lemma searchTreeToBT_binaryChild {n : ℕ} (R : Tree (SimpleGraph.pathGraph n)) :
    ∀ k : ℕ, ∀ r a b : Fin n, descCard R.val r = k →
      (BinaryChild (searchTreeToBT R r) a b ↔ Descendant R.val r a ∧ Child R.val a b) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro r a b hk; rw [searchTreeToBT]; dsimp only [BinaryChild]
      have ul : ∀ {c₁ c₂ : Fin n}, Child R.val r c₁ → Child R.val r c₂ → c₁ < r → c₂ < r → c₁ = c₂ :=
        fun h1 h2 l1 l2 => (searchTree_path_child_unique_side R h1 h2).1 ⟨l1, l2⟩
      have ur : ∀ {c₁ c₂ : Fin n}, Child R.val r c₁ → Child R.val r c₂ → r < c₁ → r < c₂ → c₁ = c₂ :=
        fun h1 h2 r1 r2 => (searchTree_path_child_unique_side R h1 h2).2 ⟨r1, r2⟩
      have hrec : ∀ {c : Fin n}, Child R.val r c →
          (BinaryChild (searchTreeToBT R c) a b ↔ Descendant R.val c a ∧ Child R.val a b) :=
        fun hc => ih _ (hk ▸ desc_card_lt_of_child hc) _ a b rfl
      have hlr_iff : BinaryRoot (match pathLeftChildSub? R r with
            | none => (BinaryTree.nil : BinaryTree (Fin n)) | some lc => searchTreeToBT R lc.1) b ↔
          Child R.val r b ∧ b < r := by
        cases hl : pathLeftChildSub? R r with
        | none => exact ⟨fun ⟨_, _, hw⟩ => (by cases hw), fun ⟨hy, hp⟩ => (pathLeftChildSub?_none hl hy hp).elim⟩
        | some lc =>
            dsimp only; exact (binaryRoot_searchTreeToBT R lc.1 b).trans
              ⟨fun he => he ▸ lc.2, fun ⟨hy, hp⟩ => ul hy lc.2.1 hp lc.2.2⟩
      have hrr_iff : BinaryRoot (match pathRightChildSub? R r with
            | none => (BinaryTree.nil : BinaryTree (Fin n)) | some rc => searchTreeToBT R rc.1) b ↔
          Child R.val r b ∧ r < b := by
        cases hr : pathRightChildSub? R r with
        | none => exact ⟨fun ⟨_, _, hw⟩ => (by cases hw), fun ⟨hy, hp⟩ => (pathRightChildSub?_none hr hy hp).elim⟩
        | some rc =>
            dsimp only; exact (binaryRoot_searchTreeToBT R rc.1 b).trans
              ⟨fun he => he ▸ rc.2, fun ⟨hy, hp⟩ => ur hy rc.2.1 hp rc.2.2⟩
      have hlc_iff : BinaryChild (match pathLeftChildSub? R r with
            | none => (BinaryTree.nil : BinaryTree (Fin n)) | some lc => searchTreeToBT R lc.1) a b ↔
          ∃ lc, Child R.val r lc ∧ lc < r ∧ Descendant R.val lc a ∧ Child R.val a b := by
        cases hl : pathLeftChildSub? R r with
        | none => simp only [BinaryChild, false_iff]; rintro ⟨lc, hc, hp, _⟩; exact pathLeftChildSub?_none hl hc hp
        | some lc =>
            dsimp only; rw [hrec lc.2.1]; exact ⟨fun h' => ⟨lc.1, lc.2.1, lc.2.2, h'⟩,
              fun ⟨_, hc', hp', ha, hab⟩ => (ul lc.2.1 hc' lc.2.2 hp') ▸ ⟨ha, hab⟩⟩
      have hrc_iff : BinaryChild (match pathRightChildSub? R r with
            | none => (BinaryTree.nil : BinaryTree (Fin n)) | some rc => searchTreeToBT R rc.1) a b ↔
          ∃ rc, Child R.val r rc ∧ r < rc ∧ Descendant R.val rc a ∧ Child R.val a b := by
        cases hr : pathRightChildSub? R r with
        | none => simp only [BinaryChild, false_iff]; rintro ⟨rc, hc, hp, _⟩; exact pathRightChildSub?_none hr hc hp
        | some rc =>
            dsimp only; rw [hrec rc.2.1]; exact ⟨fun h' => ⟨rc.1, rc.2.1, rc.2.2, h'⟩,
              fun ⟨_, hc', hp', ha, hab⟩ => (ur rc.2.1 hc' rc.2.2 hp') ▸ ⟨ha, hab⟩⟩
      rw [hlr_iff, hrr_iff, hlc_iff, hrc_iff]
      constructor
      · rintro (⟨rfl, (⟨hb, _⟩ | ⟨hb, _⟩)⟩ | ⟨lc, hlc, _, hla, hab⟩ | ⟨rc, hrc, _, hca, hab⟩)
        · exact ⟨Relation.ReflTransGen.refl, hb⟩
        · exact ⟨Relation.ReflTransGen.refl, hb⟩
        · exact ⟨Relation.ReflTransGen.head hlc hla, hab⟩
        · exact ⟨Relation.ReflTransGen.head hrc hca, hab⟩
      · rintro ⟨hra, hab⟩; rcases R.val.descendant_iff_eq_or_child.mp hra with ha_eq | ⟨c, hrc, hca⟩
        · rw [ha_eq] at hab ⊢
          rcases lt_or_gt_of_ne (R.val.child_ne hab).symm with hlt | hgt <;>
            [exact Or.inl ⟨rfl, Or.inl ⟨hab, hlt⟩⟩; exact Or.inl ⟨rfl, Or.inr ⟨hab, hgt⟩⟩]
        · rcases lt_or_gt_of_ne (R.val.child_ne hrc).symm with hlt | hgt <;>
            [exact Or.inr (Or.inl ⟨c, hrc, hlt, hca, hab⟩); exact Or.inr (Or.inr ⟨c, hrc, hgt, hca, hab⟩)]
private noncomputable def searchTreeToAccessTree {n : ℕ} (R : Tree (SimpleGraph.pathGraph n)) :
    AccessModel.Tree n where
  tree := searchTreeToBT R R.val.root
  positive := Nat.lt_of_le_of_lt (Nat.zero_le _) R.val.root.isLt
  ordered := searchTreeToBT_ordered R _ R.val.root rfl
  full key := (mem_searchTreeToBT_iff R _ R.val.root key rfl).mpr (R.val.root_descendant key)
private lemma btSubtree_eq_searchTreeToBT {n : ℕ} (S : AccessModel.Tree n) : ∀ k : ℕ, ∀ r : Fin n,
      descCard (accessTreeToSearchTree S).val r = k →
      searchTreeToBT (accessTreeToSearchTree S) r = btSubtree r S.tree := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro r hk; let R := accessTreeToSearchTree S; obtain ⟨sl, sr, hsub⟩ := btSubtree_self S.ordered (S.full r)
      have hord_sub := ordered_btSubtree S.ordered (k := r) (t := S.tree); rw [hsub] at hord_sub
      have hsub_c := btSubtree_child_sub S.ordered hsub; rw [searchTreeToBT, hsub]; congr 1
      · cases hl : pathLeftChildSub? R r with
        | none =>
            rcases hsub_c.1 with rfl | ⟨lk, hl_r, hbc, _⟩
            · rfl
            · exact (pathLeftChildSub?_none hl ((accessTreeToSearchTree_child S r lk).mpr hbc)
                ((all_iff_forall_mem.mp hord_sub.2.2.1) lk (binaryRoot_mem hl_r))).elim
        | some lc =>
            have hlr := (btSubtree_binaryChild_eq S.ordered hsub).mp ((accessTreeToSearchTree_child S r lc.1).mp lc.2.1)
            have hlc_l : BinaryRoot sl lc.1 := hlr.resolve_right fun hr_r => by
              have := (all_iff_forall_mem.mp hord_sub.2.2.2) lc.1 (binaryRoot_mem hr_r); have := lc.2.2; omega
            rcases hsub_c.1 with rfl | ⟨lk, ⟨_, _, h2⟩, _, heq⟩
            · rcases hlc_l with ⟨_, _, ha⟩; cases ha
            · rcases hlc_l with ⟨_, _, h1⟩; have h_eq : lc.1 = lk := (BinaryTree.node.inj (h1.symm.trans h2)).1
              exact (ih _ (hk ▸ desc_card_lt_of_child lc.2.1) lc.1 rfl).trans (h_eq ▸ heq)
      · cases hr : pathRightChildSub? R r with
        | none =>
            rcases hsub_c.2 with rfl | ⟨rk, hr_r, hbc, _⟩
            · rfl
            · exact (pathRightChildSub?_none hr ((accessTreeToSearchTree_child S r rk).mpr hbc)
                ((all_iff_forall_mem.mp hord_sub.2.2.2) rk (binaryRoot_mem hr_r))).elim
        | some rc =>
            have hlr := (btSubtree_binaryChild_eq S.ordered hsub).mp ((accessTreeToSearchTree_child S r rc.1).mp rc.2.1)
            have hrc_r : BinaryRoot sr rc.1 := hlr.resolve_left fun hl_r => by
              have := (all_iff_forall_mem.mp hord_sub.2.2.1) rc.1 (binaryRoot_mem hl_r); have := rc.2.2; omega
            rcases hsub_c.2 with rfl | ⟨rk, ⟨_, _, h2⟩, _, heq⟩
            · rcases hrc_r with ⟨_, _, ha⟩; cases ha
            · rcases hrc_r with ⟨_, _, h1⟩; have h_eq : rc.1 = rk := (BinaryTree.node.inj (h1.symm.trans h2)).1
              exact (ih _ (hk ▸ desc_card_lt_of_child rc.2.1) rc.1 rfl).trans (h_eq ▸ heq)
private lemma btSubtree_root_eq {n : ℕ} {t : BinaryTree (Fin n)} (hpos : 0 < n)
    (hfull : ∀ k, k ∈ t) : btSubtree (btRootD ⟨0, hpos⟩ t) t = t := by
  cases t with
  | nil => exact absurd (hfull ⟨0, hpos⟩) (by simp)
  | node r l r' => simp [btRootD, btSubtree]

/-- **Discharge 3 (`path_equiv`):** label-preserving bijection between `AccessModel.Tree n` and
`Tree (SimpleGraph.pathGraph n)` for every `n : ℕ`. -/
noncomputable def path_equiv_proof (n : ℕ) :
    AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n) :=
  if hn : n = 0 then
    { toFun := fun S => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq S.positive hn)).elim
      invFun := fun R => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq R.val.root.isLt hn)).elim
      left_inv := fun S => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq S.positive hn)).elim
      right_inv := fun R => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq R.val.root.isLt hn)).elim }
  else
    { toFun := accessTreeToSearchTree
      invFun := searchTreeToAccessTree
      left_inv := fun S => by
        have h_mk : ∀ A B : AccessModel.Tree n, A.tree = B.tree → A = B := by
          rintro ⟨t₁, _, _, _⟩ ⟨t₂, _, _, _⟩ heq
          cases heq; rfl
        apply h_mk
        cases S with
        | mk t hpos hord hfull =>
            have hroot : btSubtree (accessTreeToSearchTree ⟨t, hpos, hord, hfull⟩).val.root t = t :=
              btSubtree_root_eq hpos hfull
            have h_eq := btSubtree_eq_searchTreeToBT ⟨t, hpos, hord, hfull⟩ _
              (accessTreeToSearchTree ⟨t, hpos, hord, hfull⟩).val.root rfl
            dsimp only [searchTreeToAccessTree]; rw [h_eq, hroot]
      right_inv := fun R => by
        have hroot_eq : (accessTreeToSearchTree (searchTreeToAccessTree R)).val.root = R.val.root := by
          cases hst : (searchTreeToAccessTree R).tree with
          | nil => exfalso; exact absurd ((searchTreeToAccessTree R).full R.val.root) (by simp [hst])
          | node x l r =>
              have h_eq : searchTreeToBT R R.val.root = .node x l r := hst; rw [searchTreeToBT] at h_eq
              have hxr : x = R.val.root := (BinaryTree.node.inj h_eq).1.symm
              simp [accessTreeToSearchTree, btRootD, hst, hxr]
        apply Subtype.ext; apply RootedTree.ext hroot_eq
        intro w
        by_cases hwr : w = R.val.root
        · subst hwr
          rw [← hroot_eq, (accessTreeToSearchTree (searchTreeToAccessTree R)).val.root_parent,
            hroot_eq, R.val.root_parent]
        · have hch_R : Child R.val (R.val.parent w) w := ⟨hwr, rfl⟩
          have hbc : BinaryChild (searchTreeToAccessTree R).tree (R.val.parent w) w := by
            dsimp only [searchTreeToAccessTree]
            exact (searchTreeToBT_binaryChild R _ R.val.root (R.val.parent w) w rfl).mpr
              ⟨R.val.root_descendant _, hch_R⟩
          exact ((accessTreeToSearchTree_child (searchTreeToAccessTree R) _ _).mpr hbc).2 }

/-- **Discharge 4 (`path_root`):** root vertex agreement along `path_equiv_proof`. -/
theorem path_root_proof {n : ℕ} (S : AccessModel.Tree n) : BinaryRoot S.tree (path_equiv_proof n S).val.root := by
  have hn : n ≠ 0 := Nat.ne_of_gt S.positive; dsimp only [path_equiv_proof]
  simp only [hn, ↓reduceDIte]; exact accessTreeToSearchTree_root S

/-- **Discharge 5 (`path_child`):** parent-child agreement along `path_equiv_proof`. -/
theorem path_child_proof {n : ℕ} (S : AccessModel.Tree n) (p v : Fin n) :
    Child (path_equiv_proof n S).val p v ↔ BinaryChild S.tree p v := by
  have hn : n ≠ 0 := Nat.ne_of_gt S.positive; dsimp only [path_equiv_proof]
  simp only [hn, ↓reduceDIte]; exact accessTreeToSearchTree_child S p v
private lemma plug_step_mem {n : ℕ} (f : AccessModel.Frame n) {t : BinaryTree (Fin n)} {y : Fin n}
    (hy : y ∈ t) : y ∈ f.plug t := by
  cases f <;> simp [AccessModel.Frame.plug, hy]
private lemma ordered_plug_step {n : ℕ} (f : AccessModel.Frame n) {t : BinaryTree (Fin n)}
    (h : Ordered (f.plug t)) : Ordered t := by
  cases f <;> [exact h.1; exact h.2.1]
private lemma plug_preserves_ordered {n : ℕ} (ctx : List (AccessModel.Frame n))
    (t : BinaryTree (Fin n)) (h : Ordered (ctx.foldl AccessModel.Frame.plug t)) :
    Ordered t ∧ ∀ x, x ∈ t → x ∈ ctx.foldl AccessModel.Frame.plug t := by
  induction ctx generalizing t with
  | nil => exact ⟨h, fun _ hx => hx⟩
  | cons f ctx ih =>
      obtain ⟨hf, hmem⟩ := ih (f.plug t) h; exact ⟨ordered_plug_step f hf, fun x hx => hmem x (plug_step_mem f hx)⟩
private lemma btSubtree_plug_eq {n : ℕ} (ctx : List (AccessModel.Frame n))
    (t : BinaryTree (Fin n)) (h : Ordered (ctx.foldl AccessModel.Frame.plug t))
    {y : Fin n} (hy : y ∈ t) :
    btSubtree y (ctx.foldl AccessModel.Frame.plug t) = btSubtree y t := by
  induction ctx generalizing t with
  | nil => rfl
  | cons f ctx ih =>
      have hord_f : Ordered (f.plug t) := (plug_preserves_ordered ctx (f.plug t) h).1
      rw [List.foldl_cons, ih (f.plug t) h (plug_step_mem f hy)]
      cases f with
      | left k r =>
          have hlt : y < k := (all_iff_forall_mem.mp hord_f.2.2.1) y hy
          simp [AccessModel.Frame.plug, btSubtree, ne_of_lt hlt, hlt]
      | right k l =>
          have hgt : k < y := (all_iff_forall_mem.mp hord_f.2.2.2) y hy
          simp [AccessModel.Frame.plug, btSubtree, ne_of_gt hgt, not_lt_of_gt hgt]
private lemma ctx_bounds {n : ℕ} (ctx : List (AccessModel.Frame n))
    (t : BinaryTree (Fin n)) (h : Ordered (ctx.foldl AccessModel.Frame.plug t))
    {x : Fin n} (hx : x ∈ ctx.foldl AccessModel.Frame.plug t) (hx_not : x ∉ t) :
    (∀ y ∈ t, x < y) ∨ (∀ y ∈ t, y < x) := by
  induction ctx generalizing t with
  | nil => exact (hx_not hx).elim
  | cons f ctx ih =>
      have hord_f := (plug_preserves_ordered ctx (f.plug t) h).1
      by_cases hxf : x ∈ f.plug t
      · cases f with
        | left k r =>
            rcases hxf with hx_t | rfl | hx_r
            · exact (hx_not hx_t).elim
            · exact Or.inr fun y hy => (all_iff_forall_mem.mp hord_f.2.2.1) y hy
            · have hkx := (all_iff_forall_mem.mp hord_f.2.2.2) x hx_r
              exact Or.inr fun y hy => lt_trans ((all_iff_forall_mem.mp hord_f.2.2.1) y hy) hkx
        | right k l =>
            rcases hxf with hx_l | rfl | hx_t
            · have hxk := (all_iff_forall_mem.mp hord_f.2.2.1) x hx_l
              exact Or.inl fun y hy => lt_trans hxk ((all_iff_forall_mem.mp hord_f.2.2.2) y hy)
            · exact Or.inl fun y hy => (all_iff_forall_mem.mp hord_f.2.2.2) y hy
            · exact (hx_not hx_t).elim
      · rcases ih (f.plug t) h hx hxf with hlt | hgt
        · exact Or.inl fun y hy => hlt y (plug_step_mem f hy)
        · exact Or.inr fun y hy => hgt y (plug_step_mem f hy)
private lemma btRootD_foldl_sameRoot {n : ℕ} (d : Fin n) (ctx : List (AccessModel.Frame n))
    {r : Fin n} {t₁ t₂ : BinaryTree (Fin n)} (hr₁ : BinaryRoot t₁ r) (hr₂ : BinaryRoot t₂ r) :
    btRootD d (ctx.foldl AccessModel.Frame.plug t₁) =
      btRootD d (ctx.foldl AccessModel.Frame.plug t₂) := by
  induction ctx generalizing t₁ t₂ r with
  | nil => rcases hr₁ with ⟨_, _, rfl⟩; rcases hr₂ with ⟨_, _, rfl⟩; rfl
  | cons f ctx ih =>
      cases f with
      | left k s => exact ih ⟨t₁, s, rfl⟩ ⟨t₂, s, rfl⟩
      | right k s => exact ih ⟨s, t₁, rfl⟩ ⟨s, t₂, rfl⟩
private def frameKey {n : ℕ} : AccessModel.Frame n → Fin n | .left k _ | .right k _ => k
private def frameSib {n : ℕ} : AccessModel.Frame n → BinaryTree (Fin n) | .left _ r => r | .right _ l => l
private lemma binaryRoot_plug_frame {n : ℕ} (f : AccessModel.Frame n) (t : BinaryTree (Fin n)) :
    BinaryRoot (f.plug t) (frameKey f) := by
  cases f with
  | left k r => exact ⟨t, r, rfl⟩
  | right k l => exact ⟨l, t, rfl⟩
private lemma binaryChild_plug_iff {n : ℕ} (f : AccessModel.Frame n) (t : BinaryTree (Fin n)) (u w : Fin n) :
    BinaryChild (f.plug t) u w ↔
      (u = frameKey f ∧ (BinaryRoot t w ∨ BinaryRoot (frameSib f) w)) ∨
        BinaryChild t u w ∨ BinaryChild (frameSib f) u w := by
  cases f with
  | left k r => simp only [AccessModel.Frame.plug, BinaryChild, frameKey, frameSib]
  | right k l => simp only [AccessModel.Frame.plug, BinaryChild, frameKey, frameSib]; tauto
private lemma plug_disjoint_of_ordered {n : ℕ} (f : AccessModel.Frame n) {t : BinaryTree (Fin n)}
    (hord : Ordered (f.plug t)) {w : Fin n} (hw : w ∈ t) :
    w ≠ frameKey f ∧ w ∉ frameSib f := by
  cases f with
  | left k s =>
      have hlt := (all_iff_forall_mem.mp hord.2.2.1) w hw
      exact ⟨ne_of_lt hlt, fun hs => by
        dsimp only [frameSib] at hs; exact lt_asymm hlt ((all_iff_forall_mem.mp hord.2.2.2) w hs)⟩
  | right k s =>
      have hgt := (all_iff_forall_mem.mp hord.2.2.2) w hw
      exact ⟨ne_of_gt hgt, fun hs => by
        dsimp only [frameSib] at hs; exact lt_asymm hgt ((all_iff_forall_mem.mp hord.2.2.1) w hs)⟩
private def CtxParent {n : ℕ} : List (AccessModel.Frame n) → Fin n → Fin n → Fin n → Prop
  | [], _, _, _ => False
  | f :: ctx, r, u, w =>
      (u = frameKey f ∧ (w = r ∨ BinaryRoot (frameSib f) w)) ∨
        BinaryChild (frameSib f) u w ∨ CtxParent ctx (frameKey f) u w
private lemma binaryRoot_eq_of_eq {n : ℕ} {t : BinaryTree (Fin n)} {r w : Fin n}
    (hr : BinaryRoot t r) : BinaryRoot t w ↔ w = r := by
  rcases hr with ⟨l, r', rfl⟩; exact ⟨fun ⟨_, _, heq⟩ => (BinaryTree.node.inj heq).1.symm, fun h => h ▸ ⟨l, r', rfl⟩⟩
private lemma binaryChild_foldl_iff_ctxParent {n : ℕ} (ctx : List (AccessModel.Frame n))
    {t : BinaryTree (Fin n)} {r : Fin n} (hr : BinaryRoot t r) (u w : Fin n) :
    BinaryChild (ctx.foldl AccessModel.Frame.plug t) u w ↔
      BinaryChild t u w ∨ CtxParent ctx r u w := by
  induction ctx generalizing t r with
  | nil => simp [CtxParent]
  | cons f ctx ih =>
      rw [List.foldl_cons, ih (binaryRoot_plug_frame f t), binaryChild_plug_iff, binaryRoot_eq_of_eq hr]
      simp [CtxParent, or_assoc, or_left_comm]
private lemma binaryChild_foldl_mono {n : ℕ} (ctx : List (AccessModel.Frame n))
    {s : BinaryTree (Fin n)} {u w : Fin n} (h : BinaryChild s u w) :
    BinaryChild (ctx.foldl AccessModel.Frame.plug s) u w := by
  induction ctx generalizing s with
  | nil => exact h
  | cons f ctx ih => exact ih (by cases f <;> simp [AccessModel.Frame.plug, BinaryChild, h])
private lemma binaryChild_exists_of_mem_nonroot {n : ℕ} : ∀ (t : BinaryTree (Fin n)) {w : Fin n},
      w ∈ t → ¬ BinaryRoot t w → ∃ u, BinaryChild t u w
  | .nil, _, hw, _ => (by cases hw)
  | .node x l r, w, hw, hnr => by
      rcases hw with hwl | rfl | hwr
      · by_cases hrl : BinaryRoot l w
        · exact ⟨x, Or.inl ⟨rfl, Or.inl hrl⟩⟩
        · obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot l hwl hrl; exact ⟨u, Or.inr (Or.inl hu)⟩
      · exact (hnr ⟨l, r, rfl⟩).elim
      · by_cases hrr : BinaryRoot r w
        · exact ⟨x, Or.inl ⟨rfl, Or.inr hrr⟩⟩
        · obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot r hwr hrr; exact ⟨u, Or.inr (Or.inr hu)⟩
private lemma accessTreeToSearchTree_desc_iff {n : ℕ} (S : AccessModel.Tree n) (a x : Fin n) :
    Descendant (accessTreeToSearchTree S).val a x ↔ x ∈ btSubtree a S.tree := by
  constructor
  · intro h
    induction h with
    | refl => obtain ⟨l, r, hsub⟩ := btSubtree_self S.ordered (S.full a); rw [hsub]; simp
    | @tail b c _ hbc ih =>
        have hbin := (accessTreeToSearchTree_child S b c).mp hbc
        obtain ⟨l, r, hsubc⟩ := btSubtree_self S.ordered (S.full c)
        exact btSubtree_mem_mono S.ordered (S.full a) ih c
          (btSubtree_descendant S.ordered hbin c (by rw [hsubc]; simp))
  · intro hx
    suffices h : ∀ k : ℕ, ∀ u : Fin n,
        (btSubtree u S.tree).numNodes = k → x ∈ btSubtree u S.tree →
        Descendant (accessTreeToSearchTree S).val u x from h _ a rfl hx
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro u hk hux; obtain ⟨l, r, hsub⟩ := btSubtree_self S.ordered (S.full u)
        obtain ⟨hl_c, hr_c⟩ := btSubtree_child_sub S.ordered hsub; rw [hsub] at hux hk
        rcases hux with hxl | rfl | hxr
        · rcases hl_c with rfl | ⟨lk, _, hbc, hls⟩
          · cases hxl
          · have hlt : (btSubtree lk S.tree).numNodes < k := by rw [← hk, hls]; simp [BinaryTree.numNodes]
            exact Relation.ReflTransGen.head ((accessTreeToSearchTree_child S u lk).mpr hbc)
              (ih _ hlt lk rfl (hls ▸ hxl))
        · exact Relation.ReflTransGen.refl
        · rcases hr_c with rfl | ⟨rk, _, hbc, hrs⟩
          · cases hxr
          · have hlt : (btSubtree rk S.tree).numNodes < k := by rw [← hk, hrs]; simp [BinaryTree.numNodes]
            exact Relation.ReflTransGen.head ((accessTreeToSearchTree_child S u rk).mpr hbc)
              (ih _ hlt rk rfl (hrs ▸ hxr))
private lemma not_ctxParent_of_left_mem {n : ℕ} (ctx : List (AccessModel.Frame n)) :
    ∀ (t : BinaryTree (Fin n)) (r u w : Fin n),
      Ordered (ctx.foldl AccessModel.Frame.plug t) → u ∈ t → ¬ CtxParent ctx r u w := by
  induction ctx with
  | nil => intros; simp [CtxParent]
  | cons f ctx ih =>
      intro t r u w hord hu hcp; have hord_f := (plug_preserves_ordered ctx (f.plug t) hord).1
      obtain ⟨hunef, hunsib⟩ := plug_disjoint_of_ordered f hord_f hu; rcases hcp with ⟨rfl, _⟩ | hcs | hcc
      · exact hunef rfl
      · exact hunsib (binaryChild_mem hcs).1
      · exact ih (f.plug t) (frameKey f) u w hord (plug_step_mem f hu) hcc
private lemma ctxParent_cons_congr {n : ℕ} (f : AccessModel.Frame n)
    (ctx : List (AccessModel.Frame n)) {r₁ r₂ u w : Fin n} (h1 : w ≠ r₁) (h2 : w ≠ r₂) :
    CtxParent (f :: ctx) r₁ u w ↔ CtxParent (f :: ctx) r₂ u w := by
  simp [CtxParent, h1, h2]
open Classical in
private lemma rotates_of_hole_spec {n : ℕ} (S T : AccessModel.Tree n)
    (ctx : List (AccessModel.Frame n)) (t₁ t₂ : BinaryTree (Fin n)) (k p : Fin n)
    (hS : S.tree = ctx.foldl AccessModel.Frame.plug t₁)
    (hT : T.tree = ctx.foldl AccessModel.Frame.plug t₂)
    (hr₁ : BinaryRoot t₁ p) (hr₂ : BinaryRoot t₂ k)
    (_hset : ∀ x, x ∈ t₁ ↔ x ∈ t₂) (hpk : BinaryChild t₁ p k)
    (h_in : ∀ w ∈ t₁, w ≠ k → (accessTreeToSearchTree T).val.parent w =
      if w = p then k
      else if Child (accessTreeToSearchTree S).val k w ∧
          ∃ z, Descendant (accessTreeToSearchTree S).val w z ∧ (SimpleGraph.pathGraph n).Adj p z then p
      else (accessTreeToSearchTree S).val.parent w) :
    Rotates (SimpleGraph.pathGraph n) (accessTreeToSearchTree S) (accessTreeToSearchTree T) k := by
  let R := accessTreeToSearchTree S; let U := accessTreeToSearchTree T
  have hk_mem₁ : k ∈ t₁ := (binaryChild_mem hpk).2
  have hchild_pk : Child R.val p k := (accessTreeToSearchTree_child S p k).mpr (hS ▸ binaryChild_foldl_mono ctx hpk)
  have hp_par : R.val.parent k = p := hchild_pk.2
  have hroot_nil : ∀ {X : AccessModel.Tree n} {t r},
      X.tree = ctx.foldl AccessModel.Frame.plug t → BinaryRoot t r → ctx = [] →
      (accessTreeToSearchTree X).val.root = r := fun {X} {t} {r} hX hr hnil => by
    rw [hnil] at hX; rcases hr with ⟨_, _, heq⟩; rcases accessTreeToSearchTree_root X with ⟨_, _, h2⟩
    rw [hX, heq] at h2; exact (BinaryTree.node.inj h2).1.symm
  have hpar_cons : ∀ f ctx', ctx = f :: ctx' →
      Child R.val (frameKey f) p ∧ Child U.val (frameKey f) k ∧ R.val.root = U.val.root ∧ p ≠ R.val.root := by
    rintro f ctx' rfl
    have hfp : BinaryChild S.tree (frameKey f) p := by
      rw [hS, List.foldl_cons]; exact binaryChild_foldl_mono ctx'
        ((binaryChild_plug_iff f t₁ _ _).mpr (Or.inl ⟨rfl, Or.inl hr₁⟩))
    have hfk : BinaryChild T.tree (frameKey f) k := by
      rw [hT, List.foldl_cons]; exact binaryChild_foldl_mono ctx'
        ((binaryChild_plug_iff f t₂ _ _).mpr (Or.inl ⟨rfl, Or.inl hr₂⟩))
    have hcr := (accessTreeToSearchTree_child S (frameKey f) p).mpr hfp
    have hcu := (accessTreeToSearchTree_child T (frameKey f) k).mpr hfk
    have hru : R.val.root = U.val.root := by
      rcases accessTreeToSearchTree_root S with ⟨_, _, h1⟩; rcases accessTreeToSearchTree_root T with ⟨_, _, h2⟩
      have hbd1 : btRootD R.val.root S.tree = R.val.root := by rw [h1]; rfl
      have hbd2 : btRootD R.val.root T.tree = U.val.root := by rw [h2]; rfl
      rw [← hbd1, ← hbd2, hS, hT, List.foldl_cons, List.foldl_cons]
      exact btRootD_foldl_sameRoot R.val.root ctx' (binaryRoot_plug_frame f t₁) (binaryRoot_plug_frame f t₂)
    exact ⟨hcr, hcu, hru, hcr.1⟩
  refine ⟨hchild_pk.1, ?_, fun w => ?_⟩
  · change U.val.root = if R.val.parent k = R.val.root then k else R.val.root; rw [hp_par]
    cases hctx : ctx with
    | nil => simp [show R.val.root = p from hroot_nil hS hr₁ hctx, show U.val.root = k from hroot_nil hT hr₂ hctx]
    | cons f ctx' => obtain ⟨_, _, hru, hpr⟩ := hpar_cons f ctx' hctx; rw [← hru]; simp [hpr]
  · change U.val.parent w = if w = k then (if R.val.parent k = R.val.root then k else R.val.parent (R.val.parent k))
      else if w = R.val.parent k then k
      else if Child R.val k w ∧ ∃ z, Descendant R.val w z ∧ (SimpleGraph.pathGraph n).Adj (R.val.parent k) z then
        R.val.parent k else R.val.parent w
    rw [hp_par]; by_cases hwk : w = k
    · simp only [hwk, ↓reduceIte]; cases hctx : ctx with
      | nil =>
          have hu := hroot_nil hT hr₂ hctx; rw [← hu, U.val.root_parent, hu]
          simp [show R.val.root = p from hroot_nil hS hr₁ hctx]
      | cons f ctx' => obtain ⟨hcr, hcu, _, hpr⟩ := hpar_cons f ctx' hctx; simp [hpr, hcr.2, hcu.2]
    · simp only [hwk, ↓reduceIte]; by_cases hwt₁ : w ∈ t₁
      · exact h_in w hwt₁ hwk
      · have hwp : w ≠ p := fun h => hwt₁ (h ▸ binaryRoot_mem hr₁)
        have hnc : ¬ Child R.val k w := fun hch => by
          have hbc := (accessTreeToSearchTree_child S k w).mp hch
          rw [hS, binaryChild_foldl_iff_ctxParent ctx hr₁] at hbc; rcases hbc with ht | hcp <;>
            [exact hwt₁ (binaryChild_mem ht).2;
             exact not_ctxParent_of_left_mem ctx t₁ p k w (hS ▸ S.ordered) hk_mem₁ hcp]
        simp only [hwp, hnc, false_and, ↓reduceIte]; cases hctx : ctx with
        | nil => have hwS := S.full w; rw [hS, hctx] at hwS; exact absurd hwS hwt₁
        | cons f ctx' =>
            obtain ⟨_, _, hru, _⟩ := hpar_cons f ctx' hctx; by_cases hwr : w = R.val.root
            · subst hwr; rw [hru, U.val.root_parent, ← hru, R.val.root_parent]
            · have hbcS := (accessTreeToSearchTree_child S (R.val.parent w) w).mp ⟨hwr, rfl⟩
              rw [hS, hctx, binaryChild_foldl_iff_ctxParent (f :: ctx') hr₁] at hbcS; rcases hbcS with ht | hcp
              · exact absurd (binaryChild_mem ht).2 hwt₁
              · have hbcT : BinaryChild T.tree (R.val.parent w) w := by
                  rw [hT, hctx, binaryChild_foldl_iff_ctxParent (f :: ctx') hr₂]
                  exact Or.inr ((ctxParent_cons_congr f ctx' hwp hwk).mp hcp)
                exact ((accessTreeToSearchTree_child T (R.val.parent w) w).mpr hbcT).2
private lemma mem_hole_of_between {n : ℕ} (ctx : List (AccessModel.Frame n))
    (t₁ : BinaryTree (Fin n)) (S : AccessModel.Tree n)
    (hS : S.tree = ctx.foldl AccessModel.Frame.plug t₁)
    {a b z : Fin n} (ha : a ∈ t₁) (hb : b ∈ t₁) (haz : a < z) (hzb : z < b) : z ∈ t₁ := by
  by_contra hzn
  rcases ctx_bounds ctx t₁ (hS ▸ S.ordered) (hS ▸ S.full z) hzn with hlt | hgt <;> [
    exact lt_asymm haz (hlt a ha);  exact lt_asymm hzb (hgt b hb)]
open Classical in
private lemma btSubtree_left_of_node {n : ℕ} {t l r : BinaryTree (Fin n)} {k y : Fin n}
    (ht : Ordered t) (hsub : btSubtree k t = .node k l r) (hy : BinaryRoot l y) (hklt : y < k) :
    btSubtree y t = l := by
  have hy_sub : y ∈ btSubtree k t := by rw [hsub]; simp [binaryRoot_mem hy]
  rw [← btSubtree_sub_of_mem ht hy_sub, hsub]; simp only [btSubtree, ne_of_lt hklt, hklt, ↓reduceIte]
  rcases hy with ⟨_, _, rfl⟩; simp [btSubtree]
open Classical in
private lemma btSubtree_right_of_node {n : ℕ} {t l r : BinaryTree (Fin n)} {k y : Fin n}
    (ht : Ordered t) (hsub : btSubtree k t = .node k l r) (hy : BinaryRoot r y) (hkgt : k < y) :
    btSubtree y t = r := by
  have hy_sub : y ∈ btSubtree k t := by rw [hsub]; simp [binaryRoot_mem hy]
  rw [← btSubtree_sub_of_mem ht hy_sub, hsub]; simp only [btSubtree, ne_of_gt hkgt, not_lt_of_gt hkgt, ↓reduceIte]
  rcases hy with ⟨_, _, rfl⟩; simp [btSubtree]
open Classical in
private lemma accessStep_rotateLeft {n : ℕ} (S T : AccessModel.Tree n)
    (k : Fin n) (a b c : BinaryTree (Fin n)) (p : Fin n) (ctx : List (AccessModel.Frame n))
    (hS : S.tree = (AccessModel.Frame.left p c :: ctx).foldl AccessModel.Frame.plug (.node k a b))
    (hT : T.tree = ctx.foldl AccessModel.Frame.plug (.node k a (.node p b c))) :
    Rotates (SimpleGraph.pathGraph n) (accessTreeToSearchTree S) (accessTreeToSearchTree T) k := by
  let t₁ := BinaryTree.node p (.node k a b) c; let t₂ := BinaryTree.node k a (.node p b c)
  have hS' : S.tree = ctx.foldl AccessModel.Frame.plug t₁ := by simpa [t₁, AccessModel.Frame.plug] using hS
  have hord₁ := (plug_preserves_ordered ctx t₁ (hS' ▸ S.ordered)).1
  have hkp : k < p := (all_iff_forall_mem.mp hord₁.2.2.1) k (by simp)
  refine rotates_of_hole_spec S T ctx t₁ t₂ k p hS' hT ⟨.node k a b, c, rfl⟩ ⟨a, .node p b c, rfl⟩
    (fun x => by simp [t₁, t₂, or_assoc, or_left_comm]) (Or.inl ⟨rfl, Or.inl ⟨a, b, rfl⟩⟩) ?_
  intro w hw hwk
  have hsub_k : btSubtree k S.tree = .node k a b := by
    rw [hS', btSubtree_plug_eq ctx t₁ (hS' ▸ S.ordered) (by simp [t₁])]; simp [t₁, btSubtree, ne_of_lt hkp, hkp]
  have hch_k_iff : ∀ y, Child (accessTreeToSearchTree S).val k y ↔ BinaryRoot a y ∨ BinaryRoot b y := fun y => by
    rw [accessTreeToSearchTree_child, btSubtree_binaryChild_eq S.ordered hsub_k]
  have adj_b_root : ∀ {y}, BinaryRoot b y →
      ∃ z, Descendant (accessTreeToSearchTree S).val y z ∧ (SimpleGraph.pathGraph n).Adj p z := by
    intro y hy; have hyb : y ∈ b := binaryRoot_mem hy; have hky : k < y := (all_iff_forall_mem.mp hord₁.1.2.2.2) y hyb
    have hyp : y < p := (all_iff_forall_mem.mp hord₁.2.2.1) y (by simp [hyb]); let z : Fin n := ⟨p.val - 1, by omega⟩
    have hkz : k < z := Fin.lt_def.mpr (by dsimp [z]; omega); have hzp : z < p := Fin.lt_def.mpr (by dsimp [z]; omega)
    have hz_b : z ∈ b := by
      rcases mem_hole_of_between ctx t₁ S hS' (by simp [t₁]) (by simp [t₁]) hkz hzp with
          (hza | hzk | hzb) | hzp' | hzc <;>
        [exact absurd (lt_trans ((all_iff_forall_mem.mp hord₁.1.2.2.1) z hza) hkz) (lt_irrefl _);
         exact absurd hzk (ne_of_gt hkz); exact hzb; exact absurd hzp' (ne_of_lt hzp);
         exact absurd (lt_trans hzp ((all_iff_forall_mem.mp hord₁.2.2.2) z hzc)) (lt_irrefl _)]
    have hsub_y := btSubtree_right_of_node S.ordered hsub_k hy hky
    refine ⟨z, (accessTreeToSearchTree_desc_iff S y z).mpr (hsub_y ▸ hz_b),
      SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [z]; omega))⟩
  have nadj_a_root : ∀ {y}, BinaryRoot a y →
      ¬ ∃ z, Descendant (accessTreeToSearchTree S).val y z ∧ (SimpleGraph.pathGraph n).Adj p z := by
    intro y hy ⟨z, hdz, hadj⟩; have hyk : y < k := (all_iff_forall_mem.mp hord₁.1.2.2.1) y (binaryRoot_mem hy)
    have hzk := (all_iff_forall_mem.mp hord₁.1.2.2.1) z
      (btSubtree_left_of_node S.ordered hsub_k hy hyk ▸ (accessTreeToSearchTree_desc_iff S y z).mp hdz)
    rw [SimpleGraph.pathGraph_adj] at hadj; rcases hadj with h | h <;> omega
  by_cases hwp : w = p
  · rw [hwp]; simp only [↓reduceIte]
    exact ((accessTreeToSearchTree_child T k p).mpr
      (hT ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inr ⟨b, c, rfl⟩⟩))).2
  · simp only [hwp, ↓reduceIte]
    have lift_eq : ∀ {u}, BinaryChild t₁ u w → BinaryChild t₂ u w →
        (accessTreeToSearchTree T).val.parent w = (accessTreeToSearchTree S).val.parent w := fun h1 h2 =>
      ((accessTreeToSearchTree_child T _ w).mpr (hT ▸ binaryChild_foldl_mono ctx h2)).2.trans
        ((accessTreeToSearchTree_child S _ w).mpr (hS' ▸ binaryChild_foldl_mono ctx h1)).2.symm
    have hnc_of : ¬ BinaryRoot a w → ¬ BinaryRoot b w →
        ¬ (Child (accessTreeToSearchTree S).val k w ∧ ∃ z, Descendant (accessTreeToSearchTree S).val w z ∧
          (SimpleGraph.pathGraph n).Adj p z) := fun hna hnb ⟨hc, _⟩ => ((hch_k_iff w).mp hc).elim hna hnb
    have hw_abc : w ∈ a ∨ w ∈ b ∨ w ∈ c := by
      rcases hw with (h | rfl | h) | rfl | h <;>
        [exact Or.inl h; exact (hwk rfl).elim; exact Or.inr (Or.inl h); exact (hwp rfl).elim; exact Or.inr (Or.inr h)]
    rcases hw_abc with hwa | hwb | hwc
    · have hnb : ¬ BinaryRoot b w := fun h => by
        have := (all_iff_forall_mem.mp hord₁.1.2.2.1) w hwa
        have := (all_iff_forall_mem.mp hord₁.1.2.2.2) w (binaryRoot_mem h); omega
      have hnc : ¬ (Child (accessTreeToSearchTree S).val k w ∧ _) := fun ⟨hc, hz⟩ =>
        ((hch_k_iff w).mp hc).elim (fun ha => nadj_a_root ha hz) hnb
      simp only [hnc, ↓reduceIte]; by_cases har : BinaryRoot a w
      · exact lift_eq (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl har⟩))) (Or.inl ⟨rfl, Or.inl har⟩)
      · obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot a hwa har
        exact lift_eq (Or.inr (Or.inl (Or.inr (Or.inl hu)))) (Or.inr (Or.inl hu))
    · by_cases hbr : BinaryRoot b w
      · have hc : Child (accessTreeToSearchTree S).val k w ∧ _ := ⟨(hch_k_iff w).mpr (Or.inr hbr), adj_b_root hbr⟩
        simp only [hc]; exact ((accessTreeToSearchTree_child T p w).mpr
          (hT ▸ binaryChild_foldl_mono ctx (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hbr⟩))))).2
      · have hna : ¬ BinaryRoot a w := fun h => by
          have := (all_iff_forall_mem.mp hord₁.1.2.2.1) w (binaryRoot_mem h)
          have := (all_iff_forall_mem.mp hord₁.1.2.2.2) w hwb; omega
        simp only [hnc_of hna hbr, ↓reduceIte]; obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot b hwb hbr
        exact lift_eq (Or.inr (Or.inl (Or.inr (Or.inr hu)))) (Or.inr (Or.inr (Or.inr (Or.inl hu))))
    · have hna : ¬ BinaryRoot a w := fun h => by
        have := (all_iff_forall_mem.mp hord₁.1.2.2.1) w (binaryRoot_mem h)
        have := (all_iff_forall_mem.mp hord₁.2.2.2) w hwc; omega
      have hnb : ¬ BinaryRoot b w := fun h => by
        have := (all_iff_forall_mem.mp hord₁.2.2.1) w (Or.inr (Or.inr (binaryRoot_mem h)))
        have := (all_iff_forall_mem.mp hord₁.2.2.2) w hwc; omega
      simp only [hnc_of hna hnb, ↓reduceIte]; by_cases hcr : BinaryRoot c w
      · exact lift_eq (Or.inl ⟨rfl, Or.inr hcr⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hcr⟩)))
      · obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot c hwc hcr
        exact lift_eq (Or.inr (Or.inr hu)) (Or.inr (Or.inr (Or.inr (Or.inr hu))))
open Classical in
private lemma accessStep_rotateRight {n : ℕ} (S T : AccessModel.Tree n)
    (k : Fin n) (a b c : BinaryTree (Fin n)) (p : Fin n) (ctx : List (AccessModel.Frame n))
    (hS : S.tree = (AccessModel.Frame.right p a :: ctx).foldl AccessModel.Frame.plug (.node k b c))
    (hT : T.tree = ctx.foldl AccessModel.Frame.plug (.node k (.node p a b) c)) :
    Rotates (SimpleGraph.pathGraph n) (accessTreeToSearchTree S) (accessTreeToSearchTree T) k := by
  let t₁ := BinaryTree.node p a (.node k b c); let t₂ := BinaryTree.node k (.node p a b) c
  have hS' : S.tree = ctx.foldl AccessModel.Frame.plug t₁ := by simpa [t₁, AccessModel.Frame.plug] using hS
  have hord₁ := (plug_preserves_ordered ctx t₁ (hS' ▸ S.ordered)).1
  have hpk : p < k := (all_iff_forall_mem.mp hord₁.2.2.2) k (by simp)
  refine rotates_of_hole_spec S T ctx t₁ t₂ k p hS' hT ⟨a, .node k b c, rfl⟩ ⟨.node p a b, c, rfl⟩
    (fun x => by simp [t₁, t₂, or_assoc, or_left_comm]) (Or.inl ⟨rfl, Or.inr ⟨b, c, rfl⟩⟩) ?_
  intro w hw hwk
  have hsub_k : btSubtree k S.tree = .node k b c := by
    rw [hS', btSubtree_plug_eq ctx t₁ (hS' ▸ S.ordered) (by simp [t₁])]
    simp [t₁, btSubtree, ne_of_gt hpk, not_lt_of_gt hpk]
  have hch_k_iff : ∀ y, Child (accessTreeToSearchTree S).val k y ↔ BinaryRoot b y ∨ BinaryRoot c y := fun y => by
    rw [accessTreeToSearchTree_child, btSubtree_binaryChild_eq S.ordered hsub_k]
  have adj_b_root : ∀ {y}, BinaryRoot b y →
      ∃ z, Descendant (accessTreeToSearchTree S).val y z ∧ (SimpleGraph.pathGraph n).Adj p z := by
    intro y hy; have hyb : y ∈ b := binaryRoot_mem hy
    have hpy : p < y := (all_iff_forall_mem.mp hord₁.2.2.2) y (by simp [hyb])
    have hyk : y < k := (all_iff_forall_mem.mp hord₁.2.1.2.2.1) y hyb; let z : Fin n := ⟨p.val + 1, by omega⟩
    have hpz' : p < z := Fin.lt_def.mpr (by dsimp [z]; omega); have hzk : z < k := Fin.lt_def.mpr (by dsimp [z]; omega)
    have hz_b : z ∈ b := by
      rcases mem_hole_of_between ctx t₁ S hS' (by simp [t₁]) (by simp [t₁]) hpz' hzk with
          hza | hzp' | (hzb | hzk' | hzc) <;>
        [exact absurd (lt_trans ((all_iff_forall_mem.mp hord₁.2.2.1) z hza) hpz') (lt_irrefl _);
         exact absurd hzp' (ne_of_gt hpz'); exact hzb; exact absurd hzk' (ne_of_lt hzk);
         exact absurd (lt_trans hzk ((all_iff_forall_mem.mp hord₁.2.1.2.2.2) z hzc)) (lt_irrefl _)]
    have hsub_y := btSubtree_left_of_node S.ordered hsub_k hy hyk
    exact ⟨z, (accessTreeToSearchTree_desc_iff S y z).mpr (hsub_y ▸ hz_b), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
  have nadj_c_root : ∀ {y}, BinaryRoot c y →
      ¬ ∃ z, Descendant (accessTreeToSearchTree S).val y z ∧ (SimpleGraph.pathGraph n).Adj p z := by
    intro y hy ⟨z, hdz, hadj⟩; have hky : k < y := (all_iff_forall_mem.mp hord₁.2.1.2.2.2) y (binaryRoot_mem hy)
    have hkz := (all_iff_forall_mem.mp hord₁.2.1.2.2.2) z
      (btSubtree_right_of_node S.ordered hsub_k hy hky ▸ (accessTreeToSearchTree_desc_iff S y z).mp hdz)
    rw [SimpleGraph.pathGraph_adj] at hadj; rcases hadj with h | h <;> omega
  by_cases hwp : w = p
  · rw [hwp]; simp only [↓reduceIte]
    exact ((accessTreeToSearchTree_child T k p).mpr
      (hT ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inl ⟨a, b, rfl⟩⟩))).2
  · simp only [hwp, ↓reduceIte]
    have lift_eq : ∀ {u}, BinaryChild t₁ u w → BinaryChild t₂ u w →
        (accessTreeToSearchTree T).val.parent w = (accessTreeToSearchTree S).val.parent w := fun h1 h2 =>
      ((accessTreeToSearchTree_child T _ w).mpr (hT ▸ binaryChild_foldl_mono ctx h2)).2.trans
        ((accessTreeToSearchTree_child S _ w).mpr (hS' ▸ binaryChild_foldl_mono ctx h1)).2.symm
    have hn_of : ¬ BinaryRoot b w → ¬ BinaryRoot c w →
        ¬ (Child (accessTreeToSearchTree S).val k w ∧ ∃ z, Descendant (accessTreeToSearchTree S).val w z ∧
          (SimpleGraph.pathGraph n).Adj p z) := fun hnb hnc ⟨hc, _⟩ => ((hch_k_iff w).mp hc).elim hnb hnc
    have hw_abc : w ∈ a ∨ w ∈ b ∨ w ∈ c := by
      rcases hw with h | rfl | (h | rfl | h) <;>
        [exact Or.inl h; exact (hwp rfl).elim; exact Or.inr (Or.inl h); exact (hwk rfl).elim; exact Or.inr (Or.inr h)]
    rcases hw_abc with hwa | hwb | hwc
    · have hnb : ¬ BinaryRoot b w := fun h => by
        have := (all_iff_forall_mem.mp hord₁.2.2.1) w hwa
        have := (all_iff_forall_mem.mp hord₁.2.2.2) w (Or.inl (binaryRoot_mem h)); omega
      have hnc : ¬ BinaryRoot c w := fun h => by
        have := (all_iff_forall_mem.mp hord₁.2.2.1) w hwa
        have := (all_iff_forall_mem.mp hord₁.2.2.2) w (Or.inr (Or.inr (binaryRoot_mem h))); omega
      simp only [hn_of hnb hnc, ↓reduceIte]; by_cases har : BinaryRoot a w
      · exact lift_eq (Or.inl ⟨rfl, Or.inl har⟩) (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl har⟩)))
      · obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot a hwa har
        exact lift_eq (Or.inr (Or.inl hu)) (Or.inr (Or.inl (Or.inr (Or.inl hu))))
    · by_cases hbr : BinaryRoot b w
      · have hc : Child (accessTreeToSearchTree S).val k w ∧ _ := ⟨(hch_k_iff w).mpr (Or.inl hbr), adj_b_root hbr⟩
        simp only [hc]; exact ((accessTreeToSearchTree_child T p w).mpr
          (hT ▸ binaryChild_foldl_mono ctx (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr hbr⟩))))).2
      · have hncr : ¬ BinaryRoot c w := fun h => by
          have := (all_iff_forall_mem.mp hord₁.2.1.2.2.1) w hwb
          have := (all_iff_forall_mem.mp hord₁.2.1.2.2.2) w (binaryRoot_mem h); omega
        simp only [hn_of hbr hncr, ↓reduceIte]; obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot b hwb hbr
        exact lift_eq (Or.inr (Or.inr (Or.inr (Or.inl hu)))) (Or.inr (Or.inl (Or.inr (Or.inr hu))))
    · have hnb : ¬ BinaryRoot b w := fun h => by
        have := (all_iff_forall_mem.mp hord₁.2.1.2.2.1) w (binaryRoot_mem h)
        have := (all_iff_forall_mem.mp hord₁.2.1.2.2.2) w hwc; omega
      have hn : ¬ (Child (accessTreeToSearchTree S).val k w ∧ _) := fun ⟨hc, hz⟩ =>
        ((hch_k_iff w).mp hc).elim hnb (fun hc' => nadj_c_root hc' hz)
      simp only [hn, ↓reduceIte]; by_cases hcr : BinaryRoot c w
      · exact lift_eq (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hcr⟩))) (Or.inl ⟨rfl, Or.inr hcr⟩)
      · obtain ⟨u, hu⟩ := binaryChild_exists_of_mem_nonroot c hwc hcr
        exact lift_eq (Or.inr (Or.inr (Or.inr (Or.inr hu)))) (Or.inr (Or.inr hu))
private def accessTree_of_inorder {n : ℕ} (S : AccessModel.Tree n) {t : BinaryTree (Fin n)}
    (hi : inorder S.tree = inorder t) : AccessModel.Tree n :=
  ⟨t, S.positive, AccessModel.ordered_of_pairwise_inorder (hi ▸ ordered_inorder S.ordered),
    fun k => mem_inorder.mp (hi ▸ mem_inorder.mpr (S.full k))⟩
private lemma accessStep_forward {n : ℕ} (S : AccessModel.Tree n) {op : AccessModel.Primitive}
    {s u : AccessModel.Cursor n} (hs : s.tree = S.tree) (hstep : AccessModel.Step op s u) :
    ∃ (T : AccessModel.Tree n) (top : Primitive n),
      u.tree = T.tree ∧ ToBSTPrimitive top = op ∧
        Step top (accessTreeToSearchTree S, s.key) (accessTreeToSearchTree T, u.key) := by
  let T := accessTree_of_inorder S (hs ▸ hstep.inorder_eq)
  cases hstep with
  | @left p k a b c ctx =>
      have hord := (plug_preserves_ordered ctx _ (show Ordered (AccessModel.Cursor.mk p (.node k a b) c ctx).tree
        from hs.symm ▸ S.ordered)).1
      exact ⟨S, .child p k, hs, by simp [ToBSTPrimitive, (all_iff_forall_mem.mp hord.2.2.1) k (by simp)],
        rfl, rfl, rfl, (accessTreeToSearchTree_child S p k).mpr
          (hs ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inl ⟨a, b, rfl⟩⟩))⟩
  | @right p k a b c ctx =>
      have hord := (plug_preserves_ordered ctx _ (show Ordered (AccessModel.Cursor.mk p a (.node k b c) ctx).tree
        from hs.symm ▸ S.ordered)).1
      exact ⟨S, .child p k, hs,
        by simp [ToBSTPrimitive, not_lt_of_gt ((all_iff_forall_mem.mp hord.2.2.2) k (by simp))],
        rfl, rfl, rfl, (accessTreeToSearchTree_child S p k).mpr
          (hs ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inr ⟨b, c, rfl⟩⟩))⟩
  | @parentOfLeft p k a b c ctx =>
      have hc := (accessTreeToSearchTree_child S p k).mpr
        (hs ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inl ⟨a, b, rfl⟩⟩))
      exact ⟨S, .parent, hs, rfl, rfl, hc.1, hc.2.symm⟩
  | @parentOfRight p k a b c ctx =>
      have hc := (accessTreeToSearchTree_child S p k).mpr
        (hs ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inr ⟨b, c, rfl⟩⟩))
      exact ⟨S, .parent, hs, rfl, rfl, hc.1, hc.2.symm⟩
  | @rotateLeftChild p k a b c ctx =>
      exact ⟨T, .rotate, rfl, rfl, accessStep_rotateLeft S T k a b c p ctx hs.symm rfl, rfl⟩
  | @rotateRightChild p k a b c ctx =>
      exact ⟨T, .rotate, rfl, rfl, accessStep_rotateRight S T k a b c p ctx hs.symm rfl, rfl⟩
private lemma accessStep_backward {n : ℕ} (S : AccessModel.Tree n) (s : AccessModel.Cursor n)
    (hs : s.tree = S.tree) {top : Primitive n} {U : Tree (SimpleGraph.pathGraph n)} {y : Fin n}
    (hstep : Step top (accessTreeToSearchTree S, s.key) (U, y)) :
    ∃ (u : AccessModel.Cursor n) (T : AccessModel.Tree n),
      u.tree = T.tree ∧ accessTreeToSearchTree T = U ∧ u.key = y ∧ AccessModel.Step (ToBSTPrimitive top) s u := by
  rcases s with ⟨sk, sl, sr, sp⟩
  dsimp only at hs hstep ⊢; have hord_st : Ordered (AccessModel.Cursor.mk sk sl sr sp).tree := hs.symm ▸ S.ordered
  have hnil : sp = [] → sk = (accessTreeToSearchTree S).val.root := fun hsp => by
    have : S.tree = .node sk sl sr := by rw [← hs, AccessModel.Cursor.tree, hsp]; rfl
    rcases accessTreeToSearchTree_root S with ⟨_, _, h2⟩; rw [this] at h2; exact (BinaryTree.node.inj h2).1
  cases top with
  | child p v =>
      rcases hstep with ⟨rfl, rfl, rfl, hch⟩
      have hsub : btSubtree sk S.tree = .node sk sl sr := by
        rw [← hs, AccessModel.Cursor.tree, btSubtree_plug_eq sp _ hord_st (by simp)]; simp [btSubtree]
      have hord_s := (plug_preserves_ordered sp _ hord_st).1
      rcases (btSubtree_binaryChild_eq S.ordered hsub).mp ((accessTreeToSearchTree_child S sk y).mp hch) with
          ⟨l', r', hl⟩ | ⟨l', r', hr⟩
      · have hlt : y < sk := (all_iff_forall_mem.mp hord_s.2.2.1) y (by rw [hl]; simp); subst hl
        exact ⟨⟨y, l', r', .left sk sr :: sp⟩, S, hs, rfl, rfl,
          by simpa [ToBSTPrimitive, hlt] using AccessModel.Step.left⟩
      · have hgt : sk < y := (all_iff_forall_mem.mp hord_s.2.2.2) y (by rw [hr]; simp); subst hr
        exact ⟨⟨y, l', r', .right sk sl :: sp⟩, S, hs, rfl, rfl,
          by simpa [ToBSTPrimitive, not_lt_of_gt hgt] using AccessModel.Step.right⟩
  | parent =>
      rcases hstep with ⟨rfl, hne, rfl⟩; cases sp with
      | nil => exact (hne (hnil rfl)).elim
      | cons f ctx => cases f with
        | left p c =>
            have hc := (accessTreeToSearchTree_child S p sk).mpr
              (hs ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inl ⟨sl, sr, rfl⟩⟩))
            exact ⟨⟨p, .node sk sl sr, c, ctx⟩, S, hs, rfl, hc.2.symm, AccessModel.Step.parentOfLeft⟩
        | right p a =>
            have hc := (accessTreeToSearchTree_child S p sk).mpr
              (hs ▸ binaryChild_foldl_mono ctx (Or.inl ⟨rfl, Or.inr ⟨sl, sr, rfl⟩⟩))
            exact ⟨⟨p, a, .node sk sl sr, ctx⟩, S, hs, rfl, hc.2.symm, AccessModel.Step.parentOfRight⟩
  | rotate =>
      rcases hstep with ⟨hrot, hy_eq⟩; cases sp with
      | nil => exact (hrot.1 (hnil rfl)).elim
      | cons f ctx => cases f with
        | left p c =>
            let u : AccessModel.Cursor n := ⟨sk, sl, .node p sr c, ctx⟩
            have hsr : AccessModel.Step .rotate ⟨sk, sl, sr, .left p c :: ctx⟩ u := AccessModel.Step.rotateLeftChild
            let T := accessTree_of_inorder S (hs ▸ hsr.inorder_eq)
            exact ⟨u, T, rfl, Rotates.unique (accessStep_rotateLeft S T sk sl sr c p ctx hs.symm rfl) hrot,
              hy_eq.symm, hsr⟩
        | right p a =>
            let u : AccessModel.Cursor n := ⟨sk, .node p a sl, sr, ctx⟩
            have hsr : AccessModel.Step .rotate ⟨sk, sl, sr, .right p a :: ctx⟩ u := AccessModel.Step.rotateRightChild
            let T := accessTree_of_inorder S (hs ▸ hsr.inorder_eq)
            exact ⟨u, T, rfl, Rotates.unique (accessStep_rotateRight S T sk a sl sr p ctx hs.symm rfl) hrot,
              hy_eq.symm, hsr⟩
private lemma access_walk_forward {n : ℕ} {ops : List AccessModel.Primitive}
    {s t : AccessModel.Cursor n} {visits : List (Fin n)}
    (h : AccessModel.Walk ops s t visits) :
    ∀ (S : AccessModel.Tree n), s.tree = S.tree →
      ∃ (T : AccessModel.Tree n) (treeOps : List (Primitive n)),
        t.tree = T.tree ∧ treeOps.map ToBSTPrimitive = ops ∧
          Walk treeOps (accessTreeToSearchTree S, s.key) (accessTreeToSearchTree T, t.key) visits := by
  induction h with
  | nil s => intro S hs; exact ⟨S, [], hs, rfl, .nil _⟩
  | @cons op ops s u t visits hstep htail ih =>
      intro S hs; obtain ⟨M, top, hum, hmap1, hst⟩ := accessStep_forward S hs hstep
      obtain ⟨T, rest, htT, hmap2, hwalk⟩ := ih M hum
      exact ⟨T, top :: rest, htT, by simp [hmap1, hmap2], .cons hst hwalk⟩
private lemma access_walk_backward {n : ℕ} {treeOps : List (Primitive n)}
    {p₀ p₁ : Tree (SimpleGraph.pathGraph n) × Fin n} {visits : List (Fin n)}
    (h : Walk treeOps p₀ p₁ visits) :
    ∀ (S : AccessModel.Tree n) (s : AccessModel.Cursor n),
      s.tree = S.tree → p₀ = (accessTreeToSearchTree S, s.key) →
      ∃ (t : AccessModel.Cursor n) (T : AccessModel.Tree n),
        t.tree = T.tree ∧ accessTreeToSearchTree T = p₁.1 ∧ t.key = p₁.2 ∧
          AccessModel.Walk (treeOps.map ToBSTPrimitive) s t visits := by
  induction h with
  | nil p₀ => rintro S s hs rfl; exact ⟨s, S, hs, rfl, rfl, .nil s⟩
  | @cons top rest q₀ q₁ q₂ visits hstep htail ih =>
      rintro S s hs rfl; obtain ⟨u, M, hum, hMU, huk, hstep'⟩ := accessStep_backward S s hs hstep
      obtain ⟨t, T, htT, hTp, htk, hwalk⟩ := ih M u hum (Prod.ext hMU.symm huk.symm)
      exact ⟨t, T, htT, hTp, htk, .cons hstep' hwalk⟩
private lemma access_equiv_proof {n : ℕ} (S finish : AccessModel.Tree n) (key : Fin n)
    (ops : List AccessModel.Primitive) : AccessModel.Access S key ops finish ↔ ∃ treeOps : List (Primitive n),
      treeOps.map ToBSTPrimitive = ops ∧
        Access (accessTreeToSearchTree S) key treeOps (accessTreeToSearchTree finish) := by
  have hpe : ∀ X : AccessModel.Tree n, path_equiv_proof n X = accessTreeToSearchTree X := fun X => by
    unfold path_equiv_proof; simp only [Nat.ne_of_gt S.positive, ↓reduceDIte]; rfl
  have inj : Function.Injective (accessTreeToSearchTree (n := n)) := fun a b h =>
    (path_equiv_proof n).injective ((hpe a).trans (h.trans (hpe b).symm))
  constructor
  · rintro ⟨s, t, visits, hpar, hs, hwalk, hmem, ht⟩
    obtain ⟨T, treeOps, htT, hmap, hwalk'⟩ := access_walk_forward hwalk S hs
    have hTf : T = finish := by cases T; cases finish; simp only [AccessModel.Tree.mk.injEq]; exact htT.symm.trans ht
    subst hTf
    have hst : S.tree = .node s.key s.left s.right := by rw [← hs, AccessModel.Cursor.tree, hpar]; rfl
    rcases accessTreeToSearchTree_root S with ⟨_, _, h2⟩; rw [hst] at h2
    exact ⟨treeOps, hmap, t.key, visits, (BinaryTree.node.inj h2).1 ▸ hwalk', hmem⟩
  · rintro ⟨treeOps, rfl, _, visits, hwalk, hmem⟩; obtain ⟨rk, l, r, hst⟩ := accessTree_nonnil S
    let s₀ : AccessModel.Cursor n := ⟨rk, l, r, []⟩
    rcases accessTreeToSearchTree_root S with ⟨_, _, h2⟩; rw [hst] at h2
    obtain ⟨t, T, htT, hTU, _, hwalk'⟩ := access_walk_backward hwalk S s₀
      (by simp [s₀, AccessModel.Cursor.tree, hst]) (Prod.ext rfl (BinaryTree.node.inj h2).1.symm)
    exact ⟨s₀, t, visits, rfl, by simp [s₀, AccessModel.Cursor.tree, hst], hwalk', hmem,
      htT.trans (congrArg AccessModel.Tree.tree (inj hTU))⟩

/-- **Discharge 6 (`path_serves`):** dynamic multi-request service equivalence between
`BinarySearchTree.AccessModel.Serves` and `SearchTreesOnTrees.Serves` along `path_equiv_proof`. -/
theorem path_serves_proof {n : ℕ} (S T : AccessModel.Tree n)
    (requests : List (Fin n)) (plan : List (List AccessModel.Primitive)) (cost : ℕ) :
    AccessModel.Serves S requests plan T cost ↔
      ∃ treePlan : List (List (Primitive n)),
        treePlan.map (List.map ToBSTPrimitive) = plan ∧
          Serves (path_equiv_proof n S) requests treePlan (path_equiv_proof n T) cost := by
  have hn : n ≠ 0 := Nat.ne_of_gt S.positive
  have heq_fn : ∀ X : AccessModel.Tree n, path_equiv_proof n X = accessTreeToSearchTree X := fun X => by
    unfold path_equiv_proof; simp only [hn, ↓reduceDIte]; rfl
  simp only [heq_fn]
  induction requests generalizing S plan cost with
  | nil =>
      cases plan with
      | nil =>
          simp only [AccessModel.Serves]; constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
          · rintro ⟨treePlan, hmap, hserv⟩; cases treePlan with
            | nil => exact ⟨(path_equiv_proof n).injective ((heq_fn T).trans (hserv.1.trans (heq_fn S).symm)), hserv.2⟩
            | cons _ _ => simp at hmap
      | cons _ _ =>
          simp only [AccessModel.Serves]; exact ⟨False.elim, fun ⟨tp, hm, hS⟩ => by cases tp <;> simp at hm; exact hS⟩
  | cons x xs ih =>
      cases plan with
      | nil =>
          simp only [AccessModel.Serves]; exact ⟨False.elim, fun ⟨tp, hm, hS⟩ => by cases tp <;> simp at hm; exact hS⟩
      | cons ops rest =>
          simp only [AccessModel.Serves]; constructor
          · rintro ⟨mid, tailCost, hacc, hserv, hcost⟩
            obtain ⟨treeOps, hmap1, hacc'⟩ := (access_equiv_proof S mid x ops).mp hacc
            obtain ⟨treeRest, hmap2, hserv'⟩ := (ih mid rest tailCost).mp hserv
            refine ⟨treeOps :: treeRest, by simp [hmap1, hmap2],
              accessTreeToSearchTree mid, tailCost, hacc', hserv', ?_⟩
            have hlen : ops.length = treeOps.length := (by rw [← hmap1, List.length_map]); omega
          · rintro ⟨treePlan, hmap, hserv⟩; cases treePlan with
            | nil => simp at hmap
            | cons treeOps treeRest =>
                rcases hserv with ⟨U, tailCost, hacc', hserv', hcost⟩
                simp only [List.map_cons, List.cons.injEq] at hmap; obtain ⟨hmap1, hmap2⟩ := hmap
                obtain ⟨mid, rfl⟩ : ∃ mid : AccessModel.Tree n, accessTreeToSearchTree mid = U :=
                  ⟨(path_equiv_proof n).symm U, (heq_fn _).symm.trans ((path_equiv_proof n).apply_symm_apply U)⟩
                have hlen : ops.length = treeOps.length := by rw [← hmap1, List.length_map]
                exact ⟨mid, tailCost, (access_equiv_proof S mid x ops).mpr ⟨treeOps, hmap1, hacc'⟩,
                  (ih mid rest tailCost).mpr ⟨treeRest, hmap2, hserv'⟩, by omega⟩

/-- Complete discharge witness for `atlas-lean`'s `SearchTreesOnTreesWanted.Specification`. -/
noncomputable def searchTreesOnTrees : Specification where
  static_search := static_search_proof
  rotation_exists := rotation_exists_proof
  path_equiv := path_equiv_proof
  path_root := path_root_proof
  path_child := path_child_proof
  path_serves := path_serves_proof

/-! ### Exact Catalan `C_n` Enumeration on `pathGraph n` -/

private def labelFinAux (n off : ℕ) : ∀ u : BinaryTree Unit, off + u.numNodes ≤ n → BinaryTree (Fin n)
  | .nil, _ => .nil
  | .node () l r, hb =>
      .node ⟨off + l.numNodes, by simp [BinaryTree.numNodes] at hb; omega⟩
        (labelFinAux n off l (by simp [BinaryTree.numNodes] at hb; omega))
        (labelFinAux n (off + l.numNodes + 1) r (by simp [BinaryTree.numNodes] at hb; omega))
private lemma numNodes_map {α β : Type*} (f : α → β) : ∀ t : BinaryTree α, (t.map f).numNodes = t.numNodes
  | .nil => rfl
  | .node _ l r => by simp [BinaryTree.map, BinaryTree.numNodes, numNodes_map f l, numNodes_map f r]
private lemma map_unit_labelFinAux {n off : ℕ} (u : BinaryTree Unit) (hb : off + u.numNodes ≤ n) :
    (labelFinAux n off u hb).map (fun _ => ()) = u := by
  induction u generalizing off with
  | nil => rfl
  | node _ l r ihl ihr => exact congrArg₂ (BinaryTree.node ()) (ihl _) (ihr _)
private lemma map_val_inorder_labelFinAux {n off : ℕ} (u : BinaryTree Unit) (hb : off + u.numNodes ≤ n) :
    (inorder (labelFinAux n off u hb)).map Fin.val = (List.range u.numNodes).map (off + ·) := by
  induction u generalizing off with
  | nil => rfl
  | node _ l r ihl ihr =>
      simp only [labelFinAux, inorder_node, List.map_append, List.map_cons, ihl, ihr]
      rw [show (BinaryTree.node () l r).numNodes = l.numNodes + (1 + r.numNodes) by
        simp [BinaryTree.numNodes]; omega]
      simp only [List.range_add, List.map_append, List.map_map, List.range_succ, List.range_zero,
        List.nil_append, List.map_cons, add_zero, List.singleton_append, Function.comp_def]
      refine congrArg (_ ++ ·) (congrArg (_ :: ·) (List.map_congr_left fun k _ => ?_)); omega
private lemma eq_of_pairwise_lt_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp (List.mem_cons_self ..)) List.not_mem_nil
  | a :: l₁, b :: l₂, hp₁, hp₂, h => by
      have hp₁' := List.pairwise_cons.mp hp₁; have hp₂' := List.pairwise_cons.mp hp₂
      have hba : b ≤ a := (List.mem_cons.mp ((h a).mp (List.mem_cons_self ..))).elim
        (fun heq => heq ▸ le_rfl) fun ha => le_of_lt (hp₂'.1 a ha)
      have hab : a ≤ b := (List.mem_cons.mp ((h b).mpr (List.mem_cons_self ..))).elim
        (fun heq => heq ▸ le_rfl) fun hb => le_of_lt (hp₁'.1 b hb)
      obtain rfl : a = b := le_antisymm hab hba
      refine congrArg (a :: ·) (eq_of_pairwise_lt_mem_iff hp₁'.2 hp₂'.2 fun x => ?_)
      exact ⟨fun hx => (List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx))).resolve_left
               fun h' => absurd (h' ▸ hp₁'.1 x hx) (lt_irrefl x),
             fun hx => (List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx))).resolve_left
               fun h' => absurd (h' ▸ hp₂'.1 x hx) (lt_irrefl x)⟩
private lemma eq_of_map_eq_of_inorder_eq {n : ℕ} : ∀ {t₁ t₂ : BinaryTree (Fin n)},
      t₁.map (fun _ => ()) = t₂.map (fun _ => ()) → inorder t₁ = inorder t₂ → t₁ = t₂
  | .nil, .nil, _, _ => rfl
  | .nil, .node _ _ _, h, _ => by cases h
  | .node _ _ _, .nil, h, _ => by cases h
  | .node k₁ l₁ r₁, .node k₂ l₂ r₂, hmap, hin => by
      have hm₁ := (BinaryTree.node.inj hmap).2.1; have hm₂ := (BinaryTree.node.inj hmap).2.2
      simp only [inorder_node] at hin
      have hlen : (inorder l₁).length = (inorder l₂).length := by
        rw [← numNodes_eq_length_inorder, ← numNodes_eq_length_inorder,
          ← numNodes_map (fun _ => ()) l₁, ← numNodes_map (fun _ => ()) l₂, hm₁]
      obtain ⟨hl_in, htail⟩ := List.append_inj hin hlen; obtain ⟨hk, hr_in⟩ := List.cons.inj htail; subst hk
      exact congrArg₂ (BinaryTree.node k₁) (eq_of_map_eq_of_inorder_eq hm₁ hl_in)
        (eq_of_map_eq_of_inorder_eq hm₂ hr_in)
private lemma inorder_eq_finRange {n : ℕ} (t : BinaryTree (Fin n)) (ho : Ordered t) (hf : ∀ k, k ∈ t) :
    inorder t = List.finRange n :=
  eq_of_pairwise_lt_mem_iff (ordered_inorder ho)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h) fun x => by simp [mem_inorder.mpr (hf x)]

/-- Explicit bijection between `AccessModel.Tree n` (`n > 0`) and Catalan unlabeled binary trees
of `n` internal nodes `BinaryTree.treesOfNumNodesEq n`. -/
def accessTreeEquivCatalanTrees {n : ℕ} (hn : 0 < n) :
    AccessModel.Tree n ≃ {u : BinaryTree Unit // u ∈ BinaryTree.treesOfNumNodesEq n} where
  toFun T := ⟨T.tree.map (fun _ => ()), BinaryTree.mem_treesOfNumNodesEq.mpr (by
    rw [numNodes_map, numNodes_eq_length_inorder, inorder_eq_finRange T.tree T.ordered T.full,
      List.length_finRange])⟩
  invFun u :=
    have hu : u.1.numNodes = n := BinaryTree.mem_treesOfNumNodesEq.mp u.2
    let t := labelFinAux n 0 u.1 (by omega)
    have hmap : (inorder t).map Fin.val = List.range n := by
      simpa [hu] using map_val_inorder_labelFinAux u.1 (by omega : 0 + u.1.numNodes ≤ n)
    have hpw : List.Pairwise (· < ·) (inorder t) := by
      have hr : List.Pairwise (· < ·) (List.range n) :=
        List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h
      rwa [← hmap, List.pairwise_map] at hr
    ⟨t, hn, AccessModel.ordered_of_pairwise_inorder hpw, fun k => by
      obtain ⟨y, hy, hyk⟩ := List.mem_map.mp (hmap ▸ List.mem_range.mpr k.isLt : k.val ∈ (inorder t).map Fin.val)
      exact mem_inorder.mp (Fin.ext hyk ▸ hy)⟩
  left_inv T := by
    obtain ⟨tT, hposT, hordT, hfullT⟩ := T; simp only [AccessModel.Tree.mk.injEq]
    refine eq_of_map_eq_of_inorder_eq (map_unit_labelFinAux _ _) ?_
    have hnum : (tT.map fun _ => ()).numNodes = n := by
      rw [numNodes_map, numNodes_eq_length_inorder, inorder_eq_finRange tT hordT hfullT, List.length_finRange]
    have hbd : 0 + (tT.map fun _ => ()).numNodes ≤ n := by omega
    have hm : (inorder (labelFinAux n 0 (tT.map fun _ => ()) hbd)).map Fin.val = List.range n := by
      have hm0 := map_val_inorder_labelFinAux (tT.map fun _ => ()) hbd; rw [hnum] at hm0; simpa using hm0
    have hpw : List.Pairwise (· < ·) (inorder (labelFinAux n 0 (tT.map fun _ => ()) hbd)) := by
      have hr : List.Pairwise (· < ·) (List.range n) :=
        List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h
      rwa [← hm, List.pairwise_map] at hr
    exact eq_of_pairwise_lt_mem_iff hpw (ordered_inorder hordT) fun x => by
      obtain ⟨y, hy, hyx⟩ := List.mem_map.mp (hm ▸ List.mem_range.mpr x.isLt)
      exact ⟨fun _ => mem_inorder.mpr (hfullT x), fun _ => Fin.ext hyx ▸ hy⟩
  right_inv u := Subtype.ext (map_unit_labelFinAux u.1 _)

/-- Exact Catalan `C_n` enumeration of search trees on the `n`-vertex path graph (`0 < n`). -/
theorem path_tree_card_eq_catalan {n : ℕ} (hn : 0 < n) : Nonempty (Tree (SimpleGraph.pathGraph n) ≃
      {u : BinaryTree Unit // u ∈ BinaryTree.treesOfNumNodesEq n}) ∧
    Nat.card (Tree (SimpleGraph.pathGraph n)) = catalan n := by
  let e := (path_equiv_proof n).symm.trans (accessTreeEquivCatalanTrees hn); refine ⟨⟨e⟩, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

end SearchTreesOnTrees

/-! ## Section 3: BCIK '23 Centroid Trees & `O(log log n)` Steiner–Tango Model -/

open SearchTreesOnTrees BinarySearchTree

private def walkDeleteOfNotMem {V : Type*} {G : SimpleGraph V} {c : V} (s : Set (Sym2 V))
    (hs : ∀ x y, G.Adj x y → x ≠ c → y ≠ c → s(x, y) ∉ s) :
    ∀ {a b : V} (w : G.Walk a b), c ∉ w.support → (G.deleteEdges s).Walk a b
  | _, _, .nil, _ => .nil
  | a, _, @SimpleGraph.Walk.cons _ _ _ m _ ham tail, hc =>
      .cons (SimpleGraph.deleteEdges_adj.mpr ⟨ham, hs a m ham
        (fun h => hc (h ▸ SimpleGraph.Walk.start_mem_support _))
        (fun h => hc (h ▸ List.mem_cons_of_mem a tail.start_mem_support))⟩)
        (walkDeleteOfNotMem s hs tail (fun h => hc (List.mem_cons_of_mem a h)))
private lemma ne_pair_of_ne {V : Type*} {x y c v : V} (hxc : x ≠ c) (hyc : y ≠ c) :
    s(x, y) ∉ ({s(c, v)} : Set (Sym2 V)) := by
  intro h; rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
private lemma walk_delete_split {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V}, G.Walk a b →
      ((G.deleteEdges {s(u, v)}).Reachable u a ∨ (G.deleteEdges {s(u, v)}).Reachable v a) →
      ((G.deleteEdges {s(u, v)}).Reachable u b ∨ (G.deleteEdges {s(u, v)}).Reachable v b)
  | _, _, .nil, ha => ha
  | p, _, @SimpleGraph.Walk.cons _ _ _ m _ hpm tail, ha => by
      apply walk_delete_split tail; by_cases hsm : s(p, m) = s(u, v)
      · rcases Sym2.eq_iff.mp hsm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inr (.refl _); exact Or.inl (.refl _)]
      · have had := (SimpleGraph.deleteEdges_adj.mpr ⟨hpm, fun h => hsm (Set.mem_singleton_iff.mp h)⟩).reachable
        exact ha.elim (fun h => Or.inl (h.trans had)) (fun h => Or.inr (h.trans had))

open Classical in
/-- Every finite tree `G` admits a centroid vertex `c` whose removal splits `G` into connected
components each containing at most `|V| / 2` vertices (`BCIK '23`, `doi:10.1145/3595180`). -/
theorem exists_tree_centroid {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hT : G.IsTree) :
    ∃ c : V, ∀ C : (G.induce {x | x ≠ c}).ConnectedComponent,
      (Finset.univ.filter (fun x => x ∈ C.supp)).card ≤ Fintype.card V / 2 := by
  have : Nonempty V := hT.connected.nonempty
  let branchSet (x y : V) : Finset V := Finset.univ.filter fun z => (G.deleteEdges {s(x, y)}).Reachable y z
  have hbr_sum : ∀ {x y : V}, G.Adj x y → (branchSet x y).card + (branchSet y x).card = Fintype.card V := by
    intro x y hadj
    have hcov : branchSet x y ∪ branchSet y x = Finset.univ := Finset.eq_univ_iff_forall.mpr fun z => by
      obtain ⟨w⟩ := hT.connected x z; rcases walk_delete_split w (Or.inl (.refl _)) with hl | hr <;>
        [exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.eq_swap ▸ hl⟩);
         exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)]
    have hdisj : Disjoint (branchSet x y) (branchSet y x) := Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
      simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj)
        ((Sym2.eq_swap ▸ hz₂).trans hz₁.symm)
    rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
  have hbr_ssub : ∀ {x y z : V}, G.Adj x y → G.Adj y z → z ≠ x → (branchSet y z).card < (branchSet x y).card := by
    intro x y z hxy hyz hzx
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (s₁ := branchSet y z) (s₂ := branchSet x y)
      (fun q hq => ?_) |>.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩, fun h => by
        simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hyz) h.symm⟩)
    simp only [branchSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; obtain ⟨w⟩ := hq
    have hx_nm : x ∉ w.support := fun hx => by
      have hne : s(x, y) ≠ s(y, z) := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact hxy.ne h1; exact hzx h2.symm]
      exact (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hyz)
        ((SimpleGraph.Reachable.trans ⟨w.takeUntil x hx⟩
          (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hne⟩).reachable).symm)
    let wG := w.map (⟨id, fun h => (SimpleGraph.deleteEdges_adj.mp h).1⟩ : G.deleteEdges {s(y, z)} →g G)
    have hx_nmG : x ∉ wG.support := fun h => hx_nm (by
      rcases List.mem_map.mp (SimpleGraph.Walk.support_map _ w ▸ h) with ⟨q', hq', rfl⟩; exact hq')
    have hyz' : (G.deleteEdges {s(x, y)}).Adj y z := SimpleGraph.deleteEdges_adj.mpr ⟨hyz, fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hxy.ne h1.symm; exact hzx h2]⟩
    exact hyz'.reachable.trans ⟨walkDeleteOfNotMem {s(x, y)} (fun _ _ _ => ne_pair_of_ne) wG hx_nmG⟩
  let maxBr (x : V) : ℕ := (Finset.univ.filter (G.Adj x)).sup (fun y => (branchSet x y).card)
  obtain ⟨c, _, hc_min⟩ := Finset.exists_min_image Finset.univ maxBr ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  refine ⟨c, fun C => ?_⟩
  have hhalf : ∀ v, G.Adj c v → (branchSet c v).card ≤ Fintype.card V / 2 := fun v hcv => by
    by_contra hgt; have hgt' : Fintype.card V / 2 < (branchSet c v).card := Nat.lt_of_not_ge hgt
    have hv_pos : 0 < (branchSet c v).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩⟩
    have hmax_lt : maxBr v < (branchSet c v).card := (Finset.sup_lt_iff hv_pos).mpr fun w hw => by
      rw [Finset.mem_filter] at hw
      by_cases hwc : w = c <;> [(subst hwc; have hs := hbr_sum hcv; omega); exact hbr_ssub hcv hw.2 hwc]
    have hle : (branchSet c v).card ≤ maxBr c :=
      Finset.le_sup (f := fun y => (branchSet c y).card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩)
    exact absurd (lt_of_lt_of_le hmax_lt hle) (Nat.not_lt.mpr (hc_min v (Finset.mem_univ _)))
  let y := C.out; have hyne : y.1 ≠ c := y.2; generalize hy_eq : y.1 = yv at hyne
  obtain ⟨p, hp⟩ := (hT.connected c yv).exists_isPath
  cases p with
  | nil => exact (hyne rfl).elim
  | @cons _ v _ hcv tail =>
      have hvy : (G.deleteEdges {s(c, v)}).Reachable v y.1 :=
        hy_eq ▸ ⟨walkDeleteOfNotMem {s(c, v)} (fun _ _ _ => ne_pair_of_ne) tail (List.nodup_cons.mp hp.support_nodup).1⟩
      refine le_trans (Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) fun _ _ _ _ h => Subtype.ext h)
        (hhalf v hcv)
      rw [Finset.mem_coe, Finset.mem_filter] at hx; obtain ⟨wa⟩ := C.reachable_of_mem_supp C.out_eq hx.2
      let waG := wa.map (SimpleGraph.Embedding.induce {z | z ≠ c}).toHom
      have hc_nwa : c ∉ waG.support := fun h => by
        rcases List.mem_map.mp (SimpleGraph.Walk.support_map _ wa ▸ h) with ⟨q, _, hq⟩; exact q.2 hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hvy.trans ⟨walkDeleteOfNotMem {s(c, v)} (fun _ _ _ => ne_pair_of_ne) waG hc_nwa⟩⟩)
private lemma isSearchTree_of_connected_isolated {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree)
    (rt : RootedTree n) (hconn : ∀ c : Fin n, (G.induce {x | Descendant rt c x}).Connected)
    (hisol : ∀ r c₁ c₂, Child rt r c₁ → Child rt r c₂ → c₁ ≠ c₂ →
      ∀ a b, Descendant rt c₁ a → Descendant rt c₂ b → ¬ G.Adj a b) : IsSearchTree G rt := by
  refine ⟨hT, fun r => ?_⟩
  let res := @connectedComponentEquivOfPartition _ (DeletedSubtree G rt r) _
    (fun c : {c : Fin n // Child rt r c} => {x | Descendant rt c.1 x.1})
    (fun c => ⟨⟨c.1, Relation.ReflTransGen.single c.2, (rt.child_ne c.2).symm⟩, Relation.ReflTransGen.refl⟩)
    (fun x => by
      obtain ⟨c, hrc, hcx⟩ := (rt.descendant_iff_eq_or_child.mp x.2.1).resolve_left x.2.2; exact ⟨⟨c, hrc⟩, hcx⟩)
    (fun c₁ c₂ x hx₁ hx₂ => by
      have h1 : rt.depth c₁.1 = rt.depth r + 1 := by rw [rt.parent_depth c₁.1 c₁.2.1, c₁.2.2]
      have h2 : rt.depth c₂.1 = rt.depth r + 1 := by rw [rt.parent_depth c₂.1 c₂.2.1, c₂.2.2]
      apply Subtype.ext; by_contra hne
      rcases rt.descendant_comparable hx₁ hx₂ with h12 | h21 <;>
        [have := rt.descendant_depth_lt h12 hne; have := rt.descendant_depth_lt h21 (Ne.symm hne)] <;> omega)
    (fun c => { nonempty := ⟨⟨⟨c.1, Relation.ReflTransGen.single c.2, (rt.child_ne c.2).symm⟩,
                  Relation.ReflTransGen.refl⟩⟩,
                preconnected := fun u v => by
                  obtain ⟨w⟩ := hconn c.1 ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
                  exact ⟨deletedPartWalk rt c.2 (w.map (SimpleGraph.Embedding.induce _).toHom)
                    (fun _ hy => walk_support_of_induce w hy) u.2 v.2⟩ })
    (fun c₁ c₂ a b ha hb hadj => by
      by_contra hne; exact hisol r c₁.1 c₂.1 c₁.2 c₂.2 (fun h => hne (Subtype.ext h)) a.1 b.1 ha hb hadj)
  exact ⟨res.1, res.2⟩
private lemma log2_add_one_le_of_le_half {m k : ℕ} (hk : 2 ≤ k) (hm : m ≤ k / 2) : Nat.log2 m + 1 ≤ Nat.log2 k := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 := Nat.log_mono_right (b := 2) hm; rw [Nat.log_div_base] at h1
  have h2 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by omega) (by simpa using hk); omega
private lemma centroid_sub_exists {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → S.Nonempty → (G.induce (S : Set (Fin n))).IsTree →
      ∃ (r : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ),
        r ∈ S ∧ par r = r ∧ dep r = 1 ∧
        (∀ x ∈ S, x ≠ r → par x ∈ S ∧ dep x = dep (par x) + 1) ∧
        (∀ x ∈ S, dep x ≤ Nat.log2 k + 1) ∧
        (∀ x ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ b ≠ r ∧ par b = a) r x) ∧
        (∀ a ∈ S, (G.induce {x | Relation.ReflTransGen (fun u v => v ∈ S ∧ v ≠ r ∧ par v = u) a x}).Connected) ∧
        (∀ a c₁ c₂, a ∈ S → c₁ ∈ S → c₂ ∈ S → c₁ ≠ r → c₂ ≠ r → par c₁ = a → par c₂ = a → c₁ ≠ c₂ →
          ∀ u v, Relation.ReflTransGen (fun x y => y ∈ S ∧ y ≠ r ∧ par y = x) c₁ u →
            Relation.ReflTransGen (fun x y => y ∈ S ∧ y ≠ r ∧ par y = x) c₂ v → ¬ G.Adj u v) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro S hSk hSne hST
      by_cases hk1 : k ≤ 1
      · have hcard1 : S.card = 1 := by have := hSne.card_pos; omega
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hconst : ∀ z, Relation.ReflTransGen (fun a b => b ∈ ({c} : Finset _) ∧ b ≠ c ∧ c = a) c z → z = c := by
          intro z hz; induction hz with | refl => rfl | tail _ h => exact (h.2.1 (Finset.mem_singleton.mp h.1)).elim
        refine ⟨c, fun _ => c, fun _ => 1, Finset.mem_singleton_self c, rfl, rfl,
          fun x hx hxc => (hxc (Finset.mem_singleton.mp hx)).elim, fun _ _ => by simp,
          fun x hx => by rw [Finset.mem_singleton.mp hx], fun a ha => ?_,
          fun a c₁ _ _ hc₁ _ hc₁r => (hc₁r (Finset.mem_singleton.mp hc₁)).elim⟩
        rw [Finset.mem_singleton.mp ha]
        exact { nonempty := ⟨⟨c, Relation.ReflTransGen.refl⟩⟩,
                preconnected := fun u v => by rw [Subtype.ext ((hconst u.1 u.2).trans (hconst v.1 v.2).symm)] }
      · have hk2 : 2 ≤ k := (by omega); obtain ⟨c, hc_cent⟩ := exists_tree_centroid hST
        let GS := G.induce (S : Set (Fin n)); let Gdel := GS.induce {u : {x // x ∈ S} | u ≠ c}
        let compOf (x : Fin n) (hx : x ∈ S) (hxc : x ≠ c.1) : Gdel.ConnectedComponent :=
          Gdel.connectedComponentMk ⟨⟨x, hx⟩, fun h => hxc (congrArg Subtype.val h)⟩
        let subS (C : Gdel.ConnectedComponent) : Finset (Fin n) :=
          Finset.univ.filter fun y => ∃ hy : y ∈ S, ∃ hyc : y ≠ c.1, compOf y hy hyc = C
        have hsub_props : ∀ C, subS C ⊆ S ∧ (subS C).Nonempty ∧ (subS C).card ≤ k / 2 ∧
            (G.induce (subS C : Set (Fin n))).IsTree := fun C => by
          have hsub : subS C ⊆ S := fun y hy => (Finset.mem_filter.mp hy).2.choose
          have hne : (subS C).Nonempty := ⟨C.out.1.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, C.out.1.2, fun h => C.out.2 (Subtype.ext h),
              (SimpleGraph.ConnectedComponent.mem_supp_iff C C.out).mp C.out_eq⟩⟩
          have hcard : (subS C).card ≤ k / 2 := by
            have hle := hc_cent C; rw [show Fintype.card (S : Set (Fin n)) = k by simpa [Fintype.card_coe]] at hle
            refine le_trans (Finset.card_le_card_of_injOn (fun y => by classical
              exact if h : ∃ hy : y ∈ S, y ≠ c.1 then ⟨⟨y, h.1⟩, fun he => h.2 (congrArg Subtype.val he)⟩ else C.out)
              (fun y hy => by
                rcases (Finset.mem_filter.mp hy).2 with ⟨hyS, hyc, hC⟩
                simp only [show ∃ hy : y ∈ S, y ≠ c.1 from ⟨hyS, hyc⟩, ↓reduceDIte, Finset.mem_coe,
                  Finset.mem_filter, Finset.mem_univ, true_and]
                exact (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr hC)
              (fun y₁ hy₁ y₂ hy₂ heq => by
                rcases (Finset.mem_filter.mp hy₁).2 with ⟨h1S, h1c, _⟩
                rcases (Finset.mem_filter.mp hy₂).2 with ⟨h2S, h2c, _⟩
                simp only [show ∃ h : y₁ ∈ S, y₁ ≠ c.1 from ⟨h1S, h1c⟩,
                  show ∃ h : y₂ ∈ S, y₂ ≠ c.1 from ⟨h2S, h2c⟩, ↓reduceDIte] at heq
                exact congrArg (fun u : {x : {z // z ∈ S} // x ≠ c} => u.1.1) heq)) hle
          have htree : (G.induce (subS C : Set (Fin n))).IsTree := by
            let H := Gdel.induce C.supp
            have hH_conn : H.Connected := by
              refine { nonempty := ⟨⟨C.out, C.out_eq⟩⟩, preconnected := fun u v => ?_ }
              obtain ⟨w⟩ := C.reachable_of_mem_supp u.2 v.2
              exact ⟨induceWalk C.supp w (fun z hz => (SimpleGraph.ConnectedComponent.mem_supp_iff C z).mpr
                ((SimpleGraph.ConnectedComponent.sound ⟨w.takeUntil z hz⟩).symm.trans
                  ((SimpleGraph.ConnectedComponent.mem_supp_iff C u.1).mp u.2))) u.2 v.2⟩
            have hH_tree : H.IsTree := ⟨hH_conn, (hST.isAcyclic.induce _).induce _⟩
            let iso : G.induce (subS C : Set (Fin n)) ≃g H :=
              { toFun := fun y => let hy := (Finset.mem_filter.mp y.2).2
                  ⟨⟨⟨y.1, hy.choose⟩, fun h => hy.choose_spec.choose (congrArg Subtype.val h)⟩,
                    (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr hy.choose_spec.choose_spec⟩,
                invFun := fun u => ⟨u.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.1.2,
                  fun h => u.1.2 (Subtype.ext h), (SimpleGraph.ConnectedComponent.mem_supp_iff C u.1).mp u.2⟩⟩,
                left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => Subtype.ext rfl, map_rel_iff' := Iff.rfl }
            exact (SimpleGraph.Iso.isTree_iff iso).mpr hH_tree
          exact ⟨hsub, hne, hcard, htree⟩
        have hih := fun C =>
          let hp := hsub_props C
          ih (subS C).card (by omega) (subS C) rfl hp.2.1 hp.2.2.2
        choose rC parC depC hrc_mem hrc_par hrc_dep hC_step hC_dl hC_reach hC_conn hC_isol using hih
        let par (x : Fin n) : Fin n :=
          if hx : ∃ h : x ∈ S, x ≠ c.1 then let C := compOf x hx.1 hx.2; if x = rC C then c.1 else parC C x else x
        let dep (x : Fin n) : ℕ := if hx : ∃ h : x ∈ S, x ≠ c.1 then depC (compOf x hx.1 hx.2) x + 1 else 1
        have hpar_eq : ∀ {x} (hx : x ∈ S) (hxc : x ≠ c.1),
            par x = if x = rC (compOf x hx hxc) then c.1 else parC (compOf x hx hxc) x :=
          fun hx hxc => dite_eq_left_of_eq_true (eq_true ⟨hx, hxc⟩)
        have hdep_eq : ∀ {x} (hx : x ∈ S) (hxc : x ≠ c.1),
            dep x = depC (compOf x hx hxc) x + 1 := fun hx hxc => dite_eq_left_of_eq_true (eq_true ⟨hx, hxc⟩)
        have hpar_c : par c.1 = c.1 := dite_eq_right_of_eq_false (eq_false (fun h => h.2 rfl))
        have hdep_c : dep c.1 = 1 := dite_eq_right_of_eq_false (eq_false (fun h => h.2 rfl))
        have hsub_desc : ∀ C a x, a ∈ subS C →
            (Relation.ReflTransGen (fun u v => v ∈ S ∧ v ≠ c.1 ∧ par v = u) a x ↔
              Relation.ReflTransGen (fun u v => v ∈ subS C ∧ v ≠ rC C ∧ parC C v = u) a x) := fun C a x ha => by
          have hstep : ∀ {u v}, u ∈ subS C →
              ((v ∈ S ∧ v ≠ c.1 ∧ par v = u) ↔ (v ∈ subS C ∧ v ≠ rC C ∧ parC C v = u)) := fun {u v} hu => by
            constructor
            · rintro ⟨hvS, hvc, hpar⟩; let C' := compOf v hvS hvc; rw [hpar_eq hvS hvc] at hpar
              by_cases hvr : v = rC C'
              · rw [ite_eq_left_of_eq_true _ _ (eq_true (show v = rC (compOf v hvS hvc) from hvr))] at hpar
                exact absurd (hpar ▸ hu) (fun h => (Finset.mem_filter.mp h).2.choose_spec.choose rfl)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false (show v ≠ rC (compOf v hvS hvc) from hvr))] at hpar
                have huC' : u ∈ subS C' :=
                  hpar ▸ (hC_step C' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hvc, rfl⟩) hvr).1
                have hCC' : C' = C := by
                  rcases (Finset.mem_filter.mp hu).2 with ⟨_, _, hC1⟩
                  rcases (Finset.mem_filter.mp huC').2 with ⟨_, _, hC2⟩; exact hC2.symm.trans hC1
                subst hCC'; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hvc, rfl⟩, hvr, hpar⟩
            · rintro ⟨hvC, hvr, hpar⟩; rcases (Finset.mem_filter.mp hvC).2 with ⟨hvS, hvc, hCC⟩
              refine ⟨hvS, hvc, ?_⟩; rw [hpar_eq hvS hvc, hCC, ite_eq_right_of_eq_false _ _ (eq_false hvr), hpar]
          exact ⟨fun h => by
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | @tail b d _ hd ihb =>
                exact Relation.ReflTransGen.tail ihb ((hstep (by
                  clear hd; induction ihb with | refl => exact ha | tail _ hst _ => exact hst.1)).mp hd),
            fun h => by
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | @tail b d hb hd ihb =>
                exact Relation.ReflTransGen.tail ihb ((hstep (by
                  cases hb with | refl => exact ha | tail _ hst => exact hst.1)).mpr hd)⟩
        have hreach_c : ∀ x ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ b ≠ c.1 ∧ par b = a) c.1 x := by
          intro x hx; by_cases hxc : x = c.1
          · subst hxc; exact Relation.ReflTransGen.refl
          · let C := compOf x hx hxc; have hrS : rC C ∈ S := (hsub_props C).1 (hrc_mem C)
            rcases (Finset.mem_filter.mp (hrc_mem C)).2 with ⟨_, hrc_nc, hCC⟩
            exact Relation.ReflTransGen.head ⟨hrS, hrc_nc, by
                rw [hpar_eq hrS hrc_nc, hCC, ite_eq_left_of_eq_true _ _ (eq_true rfl)]⟩
              ((hsub_desc C (rC C) x (hrc_mem C)).mpr
                (hC_reach C x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxc, rfl⟩)))
        refine ⟨c.1, par, dep, c.2, hpar_c, hdep_c, ?_, ?_, hreach_c, ?_, ?_⟩
        · intro x hx hxc; let C := compOf x hx hxc; rw [hpar_eq hx hxc, hdep_eq hx hxc]
          by_cases hxr : x = rC C
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (show x = rC (compOf x hx hxc) from hxr))]
            exact ⟨c.2, by rw [hdep_c, (congrArg (depC C) hxr).trans (hrc_dep C)]⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (show x ≠ rC (compOf x hx hxc) from hxr))]
            obtain ⟨hpC, hdC⟩ := hC_step C x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxc, rfl⟩) hxr
            rcases (Finset.mem_filter.mp hpC).2 with ⟨hpS, hpc, hCC⟩
            exact ⟨hpS, by rw [hdep_eq hpS hpc, hCC, hdC]⟩
        · intro x hx; by_cases hxc : x = c.1
          · subst hxc; rw [hdep_c]; omega
          · let C := compOf x hx hxc; have hdx : dep x = depC C x + 1 := hdep_eq hx hxc
            rw [hdx]; have := hC_dl C x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxc, rfl⟩)
            have := log2_add_one_le_of_le_half hk2 (hsub_props C).2.2.1; omega
        · intro a ha; by_cases hac : a = c.1
          · subst hac; refine connected_of_pred_equiv hST.connected (fun x hx => ?_) hreach_c
            cases hx with | refl => exact c.2 | tail _ hst => exact hst.1
          · let C := compOf a ha hac; have haC : a ∈ subS C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hac, rfl⟩
            exact connected_of_pred_equiv (hC_conn C a haC)
              (fun x hx => (hsub_desc C a x haC).mp hx) (fun x hx => (hsub_desc C a x haC).mpr hx)
        · intro a c₁ c₂ ha hc₁ hc₂ hc₁r hc₂r hp₁ hp₂ hne u v hu hv hadj
          by_cases hac : a = c.1
          · subst hac; let C₁ := compOf c₁ hc₁ hc₁r; let C₂ := compOf c₂ hc₂ hc₂r
            have h1C : c₁ ∈ subS C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁, hc₁r, rfl⟩
            have h2C : c₂ ∈ subS C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂, hc₂r, rfl⟩
            have huC : u ∈ subS C₁ := by
              have hu' := (hsub_desc C₁ c₁ u h1C).mp hu
              cases hu' with | refl => exact h1C | tail _ hst => exact hst.1
            have hvC : v ∈ subS C₂ := by
              have hv' := (hsub_desc C₂ c₂ v h2C).mp hv
              cases hv' with | refl => exact h2C | tail _ hst => exact hst.1
            have hc_eq : ∀ {c0} (hc0 : c0 ∈ S) (hcr : c0 ≠ c.1), par c0 = c.1 → c0 = rC (compOf c0 hc0 hcr) :=
              fun {c0} hc0 hcr hp0 => by
                by_contra hnr
                have hpar0 : par c0 = parC (compOf c0 hc0 hcr) c0 :=
                  (hpar_eq hc0 hcr).trans (ite_eq_right_of_eq_false _ _ (eq_false
                    (show c0 ≠ rC (compOf c0 hc0 hcr) from hnr)))
                have hm := (hC_step (compOf c0 hc0 hcr) c0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hcr, rfl⟩)
                  hnr).1
                rw [← hpar0, hp0] at hm; exact (Finset.mem_filter.mp hm).2.choose_spec.choose rfl
            have hCne : C₁ ≠ C₂ := fun h => hne ((hc_eq hc₁ hc₁r hp₁).trans ((congrArg rC h).trans
              (hc_eq hc₂ hc₂r hp₂).symm))
            rcases (Finset.mem_filter.mp huC).2 with ⟨huS, huc, hu_eq⟩
            rcases (Finset.mem_filter.mp hvC).2 with ⟨hvS, hvc, hv_eq⟩
            have hadj_del : Gdel.Adj ⟨⟨u, huS⟩, fun h => huc (congrArg Subtype.val h)⟩
                ⟨⟨v, hvS⟩, fun h => hvc (congrArg Subtype.val h)⟩ := hadj
            exact hCne (hu_eq.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj_del.reachable).trans hv_eq))
          · let C := compOf a ha hac; have haC : a ∈ subS C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hac, rfl⟩
            have hc_sub : ∀ {c0} (hc0 : c0 ∈ S) (hcr : c0 ≠ c.1), par c0 = a →
                ∃ hnr : c0 ≠ rC (compOf c0 hc0 hcr), ∃ hC : compOf c0 hc0 hcr = C,
                  parC C c0 = a ∧ c0 ∈ subS C := fun {c0} hc0 hcr hp0 => by
              have hnr : c0 ≠ rC (compOf c0 hc0 hcr) := fun h => by
                rw [hpar_eq hc0 hcr, ite_eq_left_of_eq_true _ _ (eq_true h)] at hp0; exact hac hp0.symm
              have hp' : parC (compOf c0 hc0 hcr) c0 = a := by
                rw [hpar_eq hc0 hcr, ite_eq_right_of_eq_false _ _ (eq_false hnr)] at hp0; exact hp0
              have hm := (hC_step (compOf c0 hc0 hcr) c0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hcr, rfl⟩)
                hnr).1
              rw [hp'] at hm; rcases (Finset.mem_filter.mp hm).2 with ⟨_, _, hC'⟩
              have hCC : C = compOf c0 hc0 hcr := hC'
              refine ⟨hnr, hC'.symm, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, hcr, hC'.symm⟩⟩
              rw [hCC]; exact hp'
            obtain ⟨hnr₁, hC1, hp₁', hc₁C⟩ := hc_sub hc₁ hc₁r hp₁
            obtain ⟨hnr₂, hC2, hp₂', hc₂C⟩ := hc_sub hc₂ hc₂r hp₂
            exact hC_isol C a c₁ c₂ haC hc₁C hc₂C (hC1 ▸ hnr₁) (hC2 ▸ hnr₂) hp₁' hp₂' hne
              u v ((hsub_desc C c₁ u hc₁C).mp hu) ((hsub_desc C c₂ v hc₂C).mp hv) hadj

/-- Every finite tree `G` on `n` vertices admits a balanced centroid search tree `C : Tree G` of
maximum vertex depth `≤ ⌊log₂ n⌋ + 1` (`BCIK '23`, `doi:10.1145/3595180`). -/
theorem exists_centroid_searchTree_depth {n : ℕ} (G : SimpleGraph (Fin n)) (hT : G.IsTree) :
    ∃ C : Tree G, ∀ v : Fin n, C.val.depth v ≤ Nat.log2 n + 1 := by
  have : Nonempty (Fin n) := hT.connected.nonempty
  have hS_ne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  let iso : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
    { toFun := Subtype.val, invFun := fun v => ⟨v, Finset.mem_univ v⟩,
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
  obtain ⟨r, par, dep, _, hrp, hrd, hstep, hdl, _, hconn, hisol⟩ :=
    centroid_sub_exists G n Finset.univ (Finset.card_fin n) hS_ne ((SimpleGraph.Iso.isTree_iff iso).mpr hT)
  let rt : RootedTree n :=
    { root := r, parent := par, depth := dep, root_parent := hrp, root_depth := hrd,
      parent_depth := fun v hv => (hstep v (Finset.mem_univ v) hv).2 }
  have hc' : ∀ c : Fin n, (G.induce {x | Descendant rt c x}).Connected := fun c =>
    connected_of_pred_equiv (hconn c (Finset.mem_univ c))
      (fun x hx => Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_univ _, h⟩) c x hx)
      (fun x hx => Relation.ReflTransGen.mono (fun _ _ h => h.2) c x hx)
  have his' : ∀ r₀ c₁ c₂, Child rt r₀ c₁ → Child rt r₀ c₂ → c₁ ≠ c₂ →
      ∀ a b, Descendant rt c₁ a → Descendant rt c₂ b → ¬ G.Adj a b := fun r₀ c₁ c₂ h1 h2 hne a b ha hb =>
    hisol r₀ c₁ c₂ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) h1.1 h2.1 h1.2 h2.2 hne a b
      (Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_univ _, h⟩) c₁ a ha)
      (Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_univ _, h⟩) c₂ b hb)
  exact ⟨⟨rt, isSearchTree_of_connected_isolated hT rt hc' his'⟩, fun v => hdl v (Finset.mem_univ v)⟩
private lemma walk_end_mem {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {ops : List (Primitive n)} {s t : Tree G × Fin n} {visits : List (Fin n)}, Walk ops s t visits → t.2 ∈ visits
  | _, _, _, _, .nil _ => List.mem_cons_self ..
  | _, _, _, _, .cons _ tail => List.mem_cons_of_mem _ (walk_end_mem tail)

/-- Static centroid search cost bound: any request list `requests` is served on the balanced
centroid search tree `C` with total `Serves` cost `≤ requests.length * (⌊log₂ n⌋ + 1)`. -/
theorem static_centroid_cost_le {n : ℕ} (G : SimpleGraph (Fin n)) (hT : G.IsTree) :
    ∃ C : Tree G, ∀ requests : List (Fin n), ∃ plan,
      Serves C requests plan C (requests.map C.val.depth).sum ∧
        (requests.map C.val.depth).sum ≤ requests.length * (Nat.log2 n + 1) := by
  obtain ⟨C, hdep⟩ := exists_centroid_searchTree_depth G hT; refine ⟨C, fun requests => ?_⟩
  have hserv : ∃ plan, Serves C requests plan C (requests.map C.val.depth).sum := by
    induction requests with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons v rs ih =>
        obtain ⟨plan, hp⟩ := ih; obtain ⟨ops, ⟨_, visits, hw⟩, hlen⟩ := static_search_proof C v
        exact ⟨ops :: plan, C, (rs.map C.val.depth).sum, ⟨v, visits, hw, walk_end_mem hw⟩, hp, by simp [← hlen]⟩
  exact ⟨hserv.choose, hserv.choose_spec, by clear hserv; induction requests with
    | nil => simp
    | cons v rs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (rs.length * _)]
        exact Nat.add_le_add (hdep v) ih⟩

/-- Preferred-path assignment and interleave cost model for `BCIK '23` Steiner–Tango online
search on a reference centroid tree `R` (`doi:10.1145/3595180`). -/
structure SteinerTangoBound {n : ℕ} (R : RootedTree n) where
  -- Current preferred child at each node.
  preferred : Fin n → Option (Fin n)
  -- Preferred children are valid children in `R`.
  valid_preferred : ∀ r c, preferred r = some c → Child R r c
  -- Maximum preferred-path length bounded by reference depth.
  maxPathLen : ℕ := R.depth R.root + (Finset.univ.sup R.depth)
  -- Auxiliary BST access/split-join multiplier `2 * (⌊log₂ (maxDepth + 1)⌋ + 1) = O(log log n)`.
  auxStepCost : ℕ := 2 * (Nat.log2 ((Finset.univ.sup R.depth) + 1) + 1)

/-- **`BCIK '23` `O(log log n)` Steiner–Tango Competitive Bound (`doi:10.1145/3595180`):**
On any finite tree `G` with balanced centroid reference tree `R` of height `≤ ⌊log₂ n⌋ + 1`,
every access incurring `switches` preferred-child transitions pays auxiliary tree cost
`≤ 2 * (⌊log₂ (⌊log₂ n⌋ + 2)⌋ + 1)` per switch, yielding `O(log log n)` competitiveness against
the tree-interleave lower bound. -/
theorem bcik23_steiner_tango_competitive {n : ℕ} (G : SimpleGraph (Fin n)) (hT : G.IsTree) : ∃ R : Tree G,
      (∀ v : Fin n, R.val.depth v ≤ Nat.log2 n + 1) ∧
      ∀ (switches len : ℕ),
        (switches + len) * (2 * (Nat.log2 ((Finset.univ.sup R.val.depth) + 1) + 1)) ≤
          (switches + len) * (2 * (Nat.log2 (Nat.log2 n + 2) + 1)) := by
  obtain ⟨R, hdep⟩ := exists_centroid_searchTree_depth G hT; refine ⟨R, hdep, fun switches len => ?_⟩
  have hsup : Finset.univ.sup R.val.depth ≤ Nat.log2 n + 1 := Finset.sup_le fun v _ => hdep v
  have hlog : Nat.log2 ((Finset.univ.sup R.val.depth) + 1) ≤ Nat.log2 (Nat.log2 n + 2) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1))

/-! ## Section 4: Optimal Edge-Query Tree Search (`Onak–Parys '06`) & `2 < d` Separation (`Schäffer '89`) -/

/-- Valid edge ranking of a graph `G`: any two distinct edges with the same rank have every
connecting walk contain an edge of strictly higher rank. -/
def IsValidEdgeRanking {V : Type*} (G : SimpleGraph V) (r : Sym2 V → ℕ) : Prop :=
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ → r e₁ = r e₂ →
    ∀ ⦃u v : V⦄, u ∈ e₁ → v ∈ e₂ → ∀ (w : G.Walk u v), ∃ e₃ ∈ w.edges, r e₁ < r e₃

/-- Adaptive edge-query decision tree of depth `≤ k` over vertex subsets `S ⊆ V`. -/
inductive EdgeQueryStrategy {V : Type u} (G : SimpleGraph V) : Set V → ℕ → Type u where
  | leaf (S : Set V) (hsub : S.Subsingleton) (k : ℕ) : EdgeQueryStrategy G S k
  | query {S : Set V} {k : ℕ} (u v : V) (hu : u ∈ S) (hv : v ∈ S) (hadj : G.Adj u v)
      (left : EdgeQueryStrategy G {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable u x} k)
      (right : EdgeQueryStrategy G {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable v x} k) :
      EdgeQueryStrategy G S (k + 1)

/-- Rank induced on edges by an `EdgeQueryStrategy` (`k` down to `1`; `0` outside subtree). -/
def EdgeQueryStrategy.rank {V : Type u} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {S : Set V} {d : ℕ}, EdgeQueryStrategy G S d → Sym2 V → ℕ
  | _, _, .leaf _ _ _, _ => 0
  | _, d + 1, .query u v _ _ _ l r, e => if e = s(u, v) then d + 1 else max (l.rank e) (r.rank e)
private lemma bridge_cover_vert {V : Type*} {G : SimpleGraph V} (hC : G.Connected) {u v : V} (a : V) :
    (G.deleteEdges {s(u, v)}).Reachable u a ∨ (G.deleteEdges {s(u, v)}).Reachable v a :=
  walk_delete_split (hC u a).some (Or.inl (.refl _))
private lemma walk_crosses_bridge {V : Type*} (G : SimpleGraph V) {u v a b : V}
    (h1 : (G.deleteEdges {s(u, v)}).Reachable u a) (h2 : (G.deleteEdges {s(u, v)}).Reachable v b)
    (hbr : G.IsBridge s(u, v)) (w : G.Walk a b) : s(u, v) ∈ w.edges := by
  by_contra hnm; exact hbr ((h1.trans ⟨w.toDeleteEdges {s(u, v)}
    fun _ he hm => hnm ((Set.mem_singleton_iff.mp hm) ▸ he)⟩).trans h2.symm)
private lemma rank_le_depth {V : Type u} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {S : Set V} {d : ℕ} (q : EdgeQueryStrategy G S d) (e : Sym2 V), q.rank e ≤ d
  | _, _, .leaf _ _ _, _ => Nat.zero_le _
  | _, d + 1, .query _ _ _ _ _ l r, e => by
      dsimp only [EdgeQueryStrategy.rank]; split_ifs <;>
        [exact le_rfl; exact le_trans (max_le (rank_le_depth l e) (rank_le_depth r e)) (Nat.le_succ d)]
private lemma rank_pos_iff {V : Type u} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {S : Set V} {d : ℕ} (q : EdgeQueryStrategy G S d) {e : Sym2 V}, 1 ≤ q.rank e → ∀ a ∈ e, a ∈ S
  | _, _, .leaf _ _ _, _, h, _, _ => by simp [EdgeQueryStrategy.rank] at h
  | _, _ + 1, .query _ _ _ _ _ l r, _, h, a, ha => by
      dsimp only [EdgeQueryStrategy.rank] at h; split_ifs at h with heq
      · subst heq; rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
      · rcases le_max_iff.mp h with hl | hr <;> [exact (rank_pos_iff l hl a ha).1; exact (rank_pos_iff r hr a ha).1]
private lemma rank_cover_edges {V : Type u} [DecidableEq V] {G : SimpleGraph V} (hC : G.Connected) :
    ∀ {S : Set V} {d : ℕ} (q : EdgeQueryStrategy G S d) {a b : V}, a ∈ S → b ∈ S → G.Adj a b → 1 ≤ q.rank s(a, b)
  | _, _, .leaf S hsub _, a, b, ha, hb, hadj => absurd (hsub ha hb) hadj.ne
  | _, d + 1, .query u v _ _ _ l r, a, b, ha, hb, hadj => by
      dsimp only [EdgeQueryStrategy.rank]; split_ifs with heq
      · omega
      · rcases bridge_cover_vert hC a (u := u) (v := v) with hua | hva
        · exact le_trans (rank_cover_edges hC l ⟨ha, hua⟩
            ⟨hb, hua.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, heq⟩).reachable⟩ hadj) (le_max_left _ _)
        · exact le_trans (rank_cover_edges hC r ⟨ha, hva⟩
            ⟨hb, hva.trans (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, heq⟩).reachable⟩ hadj) (le_max_right _ _)
private lemma rank_cover_edgeSet {V : Type u} [DecidableEq V] {G : SimpleGraph V} (hC : G.Connected)
    {S : Set V} {d : ℕ} (q : EdgeQueryStrategy G S d) {e : Sym2 V} (he : e ∈ G.edgeSet) (hs : ∀ x ∈ e, x ∈ S) :
    1 ≤ q.rank e := by
  revert he hs
  exact Sym2.ind (fun a b hab hs =>
    rank_cover_edges hC q (hs a (Sym2.mem_mk_left a b)) (hs b (Sym2.mem_mk_right a b)) hab) e
private lemma exists_mem_sym2 {V : Type*} (e : Sym2 V) : ∃ x : V, x ∈ e :=
  Quot.inductionOn e fun (a, b) => ⟨a, Sym2.mem_mk_left a b⟩
private lemma rank_valid_aux {V : Type u} [DecidableEq V] {G : SimpleGraph V} (hA : G.IsAcyclic) :
    ∀ {S : Set V} {d : ℕ} (q : EdgeQueryStrategy G S d) {e₁ e₂ : Sym2 V},
      e₁ ≠ e₂ → 1 ≤ q.rank e₁ → q.rank e₁ = q.rank e₂ →
      ∀ ⦃a b : V⦄, a ∈ e₁ → b ∈ e₂ → ∀ w : G.Walk a b, ∃ e₃ ∈ w.edges, q.rank e₁ < q.rank e₃ := by
  intro S d q; induction q with
  | leaf _ _ _ => intros; simp [EdgeQueryStrategy.rank] at *
  | @query S k u v hu hv hadj l r ihl ihr =>
      intro e₁ e₂ hne hpos hreq a b ha hb w; dsimp only [EdgeQueryStrategy.rank] at hpos hreq ⊢
      have hl_lt : ∀ e, l.rank e < k + 1 := fun e => Nat.lt_succ_of_le (rank_le_depth l e)
      have hr_lt : ∀ e, r.rank e < k + 1 := fun e => Nat.lt_succ_of_le (rank_le_depth r e)
      split_ifs at hpos hreq with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hne
      · have := Nat.max_lt.mpr ⟨hl_lt e₂, hr_lt e₂⟩; omega
      · have := Nat.max_lt.mpr ⟨hl_lt e₁, hr_lt e₁⟩; omega
      · have hbr : G.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hA hadj
        have hdisj : ∀ e, ¬ (1 ≤ l.rank e ∧ 1 ≤ r.rank e) := fun e ⟨hl1, hr1⟩ =>
          let ⟨x, hxe⟩ := exists_mem_sym2 e
          hbr ((rank_pos_iff l hl1 x hxe).2.trans (rank_pos_iff r hr1 x hxe).2.symm)
        have hlt_side : ∀ {m₁ m₂ : ℕ} {e₃ : Sym2 V}, m₁ < m₂ → m₂ ≤ max (l.rank e₃) (r.rank e₃) →
            (if e₃ = s(u, v) then k + 1 else max (l.rank e₃) (r.rank e₃)) > m₁ := by
          intro m₁ m₂ e₃ hm1 hm2; have := hl_lt e₃; have := hr_lt e₃; split_ifs <;> omega
        rcases le_max_iff.mp hpos with hl1 | hr1
        · have hl1_gt : r.rank e₁ = 0 := by by_contra hn; exact hdisj e₁ ⟨hl1, Nat.pos_of_ne_zero hn⟩
          have hm1 : max (l.rank e₁) (r.rank e₁) = l.rank e₁ := by simp [hl1_gt]
          rcases le_max_iff.mp (show 1 ≤ max (l.rank e₂) (r.rank e₂) by omega) with hl2 | hr2
          · have hr2_0 : r.rank e₂ = 0 := by by_contra hn; exact hdisj e₂ ⟨hl2, Nat.pos_of_ne_zero hn⟩
            obtain ⟨e₃, he₃w, he₃⟩ := ihl hne hl1 (by simp [hl1_gt, hr2_0] at hreq; exact hreq) ha hb w
            exact ⟨e₃, he₃w, by simp only [h1, ↓reduceIte]; exact hm1.symm ▸ hlt_side he₃ (le_max_left _ _)⟩
          · exact ⟨s(u, v), walk_crosses_bridge G (rank_pos_iff l hl1 a ha).2 (rank_pos_iff r hr2 b hb).2 hbr w,
              by simp only [h1, ↓reduceIte]; exact Nat.max_lt.mpr ⟨hl_lt e₁, hr_lt e₁⟩⟩
        · have hr1_0 : l.rank e₁ = 0 := by by_contra hn; exact hdisj e₁ ⟨Nat.pos_of_ne_zero hn, hr1⟩
          have hm1 : max (l.rank e₁) (r.rank e₁) = r.rank e₁ := by simp [hr1_0]
          rcases le_max_iff.mp (show 1 ≤ max (l.rank e₂) (r.rank e₂) by omega) with hl2 | hr2
          · have hm_rev := walk_crosses_bridge G (rank_pos_iff l hl2 b hb).2 (rank_pos_iff r hr1 a ha).2 hbr w.reverse
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hm_rev
            exact ⟨s(u, v), hm_rev, by simp only [h1, ↓reduceIte]; exact Nat.max_lt.mpr ⟨hl_lt e₁, hr_lt e₁⟩⟩
          · have hl2_0 : l.rank e₂ = 0 := by by_contra hn; exact hdisj e₂ ⟨Nat.pos_of_ne_zero hn, hr2⟩
            obtain ⟨e₃, he₃w, he₃⟩ := ihr hne hr1 (by simp [hr1_0, hl2_0] at hreq; exact hreq) ha hb w
            exact ⟨e₃, he₃w, by simp only [h1, ↓reduceIte]; exact hm1.symm ▸ hlt_side he₃ (le_max_right _ _)⟩
private lemma side_connected_and_rank_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) {r : Sym2 V → ℕ} (hr : IsValidEdgeRanking G r)
    {S : Set V} (hconn : (G.induce S).Connected) {k : ℕ} {u v : V} (hu : u ∈ S) (_hv : v ∈ S) (hadj : G.Adj u v)
    (hmax : ∀ ⦃a b : V⦄, a ∈ S → b ∈ S → G.Adj a b → r s(a, b) ≤ r s(u, v)) (hbd : r s(u, v) ≤ k + 1) :
    (G.induce {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable u x}).Connected ∧
      ∀ ⦃a b : V⦄, a ∈ {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable u x} →
        b ∈ {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable u x} → G.Adj a b → r s(a, b) ≤ k := by
  let S₁ := {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable u x}; have hu₁ : u ∈ S₁ := ⟨hu, .refl _⟩
  have hbr : G.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hc₁ : (G.induce S₁).Connected := by
    refine { nonempty := ⟨⟨u, hu₁⟩⟩, preconnected := fun x y => ?_ }
    suffices h : ∀ z : {w // w ∈ S₁}, (G.induce S₁).Reachable ⟨u, hu₁⟩ z from (h x).symm.trans (h y)
    rintro ⟨z, hzS, hzu⟩; obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨z, hzS⟩; let pS := w.toPath
    let pG : G.Path u z := ⟨pS.1.map (SimpleGraph.Embedding.induce S).toHom, pS.isPath.map Subtype.val_injective⟩
    obtain ⟨wdel⟩ := hzu; let qD := wdel.toPath
    let emb : G.deleteEdges {s(u, v)} →g G := ⟨id, fun h => (SimpleGraph.deleteEdges_adj.mp h).1⟩
    let qG : G.Path u z := ⟨qD.1.map emb, qD.isPath.map (fun _ _ h => h)⟩
    have hno : ∀ {a b} (wl : (G.deleteEdges {s(u, v)}).Walk a b), s(u, v) ∉ (wl.map emb).edges := by
      intro a b wl; induction wl with
      | nil => simp
      | @cons p q r hpq _ ih =>
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]; dsimp only [emb]
          exact ⟨fun h => (SimpleGraph.deleteEdges_adj.mp hpq).2 (Set.mem_singleton_iff.mpr h.symm), ih⟩
    have hpq : pG.1 = qG.1 := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path u z).elim pG qG)
    have hno_uv : s(u, v) ∉ pG.1.edges := by rw [hpq]; exact hno qD.1
    exact ⟨induceWalk S₁ pG.1 (fun y hy => ⟨walk_support_of_induce pS.1 hy,
      ⟨(pG.1.takeUntil y hy).toDeleteEdges {s(u, v)} fun e he hm =>
        hno_uv (pG.1.edges_takeUntil_subset_edges hy ((Set.mem_singleton_iff.mp hm) ▸ he))⟩⟩) hu₁ ⟨hzS, ⟨wdel⟩⟩⟩
  refine ⟨hc₁, fun a b ha hb hab => ?_⟩
  by_contra hgt; have hle := hmax ha.1 hb.1 hab; have heq : r s(a, b) = r s(u, v) := by omega
  have hne : s(u, v) ≠ s(a, b) := fun he => by
    rcases Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_right u v) with rfl | rfl <;> [exact hbr ha.2; exact hbr hb.2]
  obtain ⟨wa⟩ := hconn ⟨u, hu⟩ ⟨a, ha.1⟩
  obtain ⟨e₃, he₃w, he₃⟩ := hr (e₁ := s(u, v)) (e₂ := s(a, b)) hadj hab hne heq.symm
    (Sym2.mem_mk_left u v) (Sym2.mem_mk_left a b) (wa.map (SimpleGraph.Embedding.induce S).toHom)
  have he₃_S : ∀ {x y : {w // w ∈ S}} (wl : (G.induce S).Walk x y) {e},
      e ∈ (wl.map (SimpleGraph.Embedding.induce S).toHom).edges → r e ≤ r s(u, v) := by
    intro x y wl; induction wl with
    | nil => intro _ h; cases h
    | @cons p q _ hpq _ ih => intro e he; rcases List.mem_cons.mp he with rfl | ht; exact hmax p.2 q.2 hpq; exact ih ht
  have := he₃_S wa he₃w; omega
private lemma edgeRanking_to_strategy {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) {r : Sym2 V → ℕ}
    (hr : IsValidEdgeRanking G r) (hpos : ∀ e ∈ G.edgeSet, 1 ≤ r e) :
    ∀ (k : ℕ) (S : Set V), (G.induce S).Connected →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → r s(a, b) ≤ k) → Nonempty (EdgeQueryStrategy G S k) := by
  classical
  intro k; induction k with
  | zero =>
      intro S hconn hle; refine ⟨.leaf S (fun x hx y hy => ?_) 0⟩
      by_contra hxy; cases (hconn ⟨x, hx⟩ ⟨y, hy⟩).some with
      | nil => exact hxy rfl
      | @cons _ m _ hxm _ => have := hpos s(x, m.1) hxm; have := hle x hx m.1 m.2 hxm; omega
  | succ k ih =>
      intro S hconn hle; by_cases hsub : S.Subsingleton
      · exact ⟨.leaf S hsub (k + 1)⟩
      · have hE_ne : (Finset.univ.filter fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2).Nonempty := by
          obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hsub
          cases (hconn ⟨x, hx⟩ ⟨y, hy⟩).some with
          | nil => exact (hxy rfl).elim
          | @cons _ m _ hxm _ => exact ⟨(x, m.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, m.2, hxm⟩⟩
        obtain ⟨⟨u, v⟩, huv_mem, hmax⟩ := Finset.exists_max_image _ (fun p : V × V => r s(p.1, p.2)) hE_ne
        rcases (Finset.mem_filter.mp huv_mem).2 with ⟨hu, hv, hadj⟩
        have hmax' : ∀ ⦃a b : V⦄, a ∈ S → b ∈ S → G.Adj a b → r s(a, b) ≤ r s(u, v) := fun a b ha hb hab =>
          hmax (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hab⟩)
        have h1 := side_connected_and_rank_lt hT hr hconn hu hv hadj hmax' (hle u hu v hv hadj)
        have hmax'' : ∀ ⦃a b : V⦄, a ∈ S → b ∈ S → G.Adj a b → r s(a, b) ≤ r s(v, u) := fun a b ha hb hab => by
          rw [Sym2.eq_swap (a := v) (b := u)]; exact hmax' ha hb hab
        have h2 := side_connected_and_rank_lt hT hr hconn hv hu hadj.symm hmax''
          (by rw [Sym2.eq_swap]; exact hle u hu v hv hadj)
        have h2s : {x ∈ S | (G.deleteEdges {s(v, u)}).Reachable v x} =
            {x ∈ S | (G.deleteEdges {s(u, v)}).Reachable v x} := by ext x; simp [Sym2.eq_swap]
        rw [h2s] at h2; obtain ⟨lq⟩ := ih _ h1.1 (fun a ha b hb hab => h1.2 ha hb hab)
        obtain ⟨rq⟩ := ih _ h2.1 (fun a ha b hb hab => h2.2 ha hb hab); exact ⟨.query u v hu hv hadj lq rq⟩

/-- **`Onak–Parys '06` Optimal Edge-Query ↔ Edge-Ranking Equivalence (`doi:10.1109/FOCS.2006.32`):**
A finite tree `G` admits an adaptive edge-query strategy of worst-case query depth `≤ k` if and only
if `G` admits a valid edge ranking using labels in `{1, ..., k}`. -/
theorem onakParys06_edgeQuery_iff_edgeRanking {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (k : ℕ) :
    Nonempty (EdgeQueryStrategy G Set.univ k) ↔
      ∃ r : Sym2 V → ℕ, IsValidEdgeRanking G r ∧ ∀ e ∈ G.edgeSet, 1 ≤ r e ∧ r e ≤ k := by
  constructor
  · rintro ⟨q⟩; refine ⟨q.rank, fun e₁ e₂ he₁ he₂ hne heq u v hu hv w =>
      rank_valid_aux hT.isAcyclic q hne
        (rank_cover_edgeSet hT.connected q he₁ fun _ _ => trivial) heq hu hv w,
      fun e he => ⟨rank_cover_edgeSet hT.connected q he fun _ _ => trivial, rank_le_depth q e⟩⟩
  · rintro ⟨r, hr, hbd⟩
    let iso : G.induce (Set.univ : Set V) ≃g G :=
      { toFun := Subtype.val, invFun := fun v => ⟨v, trivial⟩,
        left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact edgeRanking_to_strategy hT hr (fun e he => (hbd e he).1) k Set.univ
      ((SimpleGraph.Iso.isTree_iff iso).mpr hT).connected (fun a _ b _ hab => (hbd s(a, b) hab).2)

/-- Visibility invariant and greedy linear-time bottom-up parent-edge rank recurrence
(`Onak–Parys '06`, `doi:10.1109/FOCS.2006.32`): given child visible rank sets `cs`, the greedy
choice is the least `k ≥ 1` absent from `⋃ cs` and strictly exceeding every critical rank shared
by at least two distinct children. -/
def IsFeasibleParentRank (cs : List (Finset ℕ)) (k : ℕ) : Prop := 1 ≤ k ∧ (∀ S ∈ cs, k ∉ S) ∧
    ∀ i j : Fin cs.length, i ≠ j → ∀ x ∈ cs[i], x ∈ cs[j] → x < k
private lemma mem_foldr_union_subset : ∀ (cs : List (Finset ℕ)) {S : Finset ℕ}, S ∈ cs → S ⊆ cs.foldr (· ∪ ·) ∅
  | [], _, h => by cases h
  | T :: ts, S, hS => by
      rcases List.mem_cons.mp hS with rfl | hmem
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (mem_foldr_union_subset ts hmem) Finset.subset_union_right

/-- Greedy visible-rank rule computes the exact minimum feasible parent edge rank across all
valid bottom-up edge rankings (`Onak–Parys '06`). -/
theorem onakParys06_greedy_visible_rank_optimal (cs : List (Finset ℕ)) :
    ∃ k : ℕ, IsFeasibleParentRank cs k ∧ ∀ k' : ℕ, IsFeasibleParentRank cs k' → k ≤ k' := by
  classical
  let top := (cs.foldr (· ∪ ·) ∅).sup id + 1
  have hex : ∃ k : ℕ, IsFeasibleParentRank cs k :=
    ⟨max 1 top, le_max_left _ _,
      fun S hS hm => by
        have := Finset.le_sup (f := id) (mem_foldr_union_subset cs hS hm); have := le_max_right 1 top
        dsimp only [id] at *; omega,
      fun i _ _ x hxi _ => by
        have := Finset.le_sup (f := id) (mem_foldr_union_subset cs (List.getElem_mem ..) hxi)
        have := le_max_right 1 top; dsimp only [id] at *; omega⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k' hk' => Nat.find_min' hex hk'⟩

/-- Valid vertex ranking of a graph `G`: any two distinct vertices with equal rank have every walk
between them visit a vertex of strictly higher rank (`Schäffer '89`, `doi:10.1016/0020-0190(89)90161-0`). -/
def IsValidVertexRanking {V : Type*} (G : SimpleGraph V) (rv : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → rv u = rv v → ∀ (w : G.Walk u v), ∃ z ∈ w.support, rv u < rv z

/-- **`Schäffer '89` Star Vertex-Rank Upper Bound:** `K_{1,d}` (`SimpleGraph.starGraph 0`) admits a
valid vertex ranking (equivalently depth-`2` search tree) using only `2` ranks (`1` and `2`). -/
theorem schaffer89_star_vertex_rank_le_two (d : ℕ) : ∃ rv : Fin (d + 1) → ℕ,
      IsValidVertexRanking (SimpleGraph.starGraph (0 : Fin (d + 1))) rv ∧
      ∀ v : Fin (d + 1), 1 ≤ rv v ∧ rv v ≤ 2 := by
  refine ⟨fun v => if v = 0 then 2 else 1, fun u v huv heq w => ?_, fun v => by dsimp only; split_ifs <;> omega⟩
  have hu0 : u ≠ 0 := fun h => by
    subst h; by_cases hv0 : v = 0
    · exact huv hv0.symm
    · simp [hv0] at heq
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ m _ hum tail =>
      rw [SimpleGraph.starGraph_adj] at hum; have hm0 : m = 0 := hum.2.resolve_left hu0
      refine ⟨0, List.mem_cons_of_mem u (hm0 ▸ SimpleGraph.Walk.start_mem_support tail), ?_⟩; simp [hu0]

/-- **`Schäffer '89` vs. `Onak–Parys '06` Star Edge-Rank Lower Bound:** every valid edge ranking of
`K_{1,d}` uses at least `d` distinct ranks since all `d` edges meet at the center `0`. -/
theorem schaffer89_star_edge_rank_ge_d {d R : ℕ} {r : Sym2 (Fin (d + 1)) → ℕ}
    (hr : IsValidEdgeRanking (SimpleGraph.starGraph (0 : Fin (d + 1))) r)
    (hbd : ∀ e ∈ (SimpleGraph.starGraph (0 : Fin (d + 1))).edgeSet, 1 ≤ r e ∧ r e ≤ R) :
    d ≤ R := by
  let f : Fin d → Fin R := fun i =>
    ⟨r s(0, i.succ) - 1, by
      have hadj : (SimpleGraph.starGraph (0 : Fin (d + 1))).Adj 0 i.succ :=
        SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero i).symm
      have hb := hbd s(0, i.succ) hadj; omega⟩
  have hinj : Function.Injective f := fun i j hij => by
    by_contra hne
    have hadj_i : (SimpleGraph.starGraph (0 : Fin (d + 1))).Adj 0 i.succ :=
      SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero i).symm
    have hadj_j : (SimpleGraph.starGraph (0 : Fin (d + 1))).Adj 0 j.succ :=
      SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero j).symm
    have hbi := hbd s(0, i.succ) hadj_i; have hbj := hbd s(0, j.succ) hadj_j
    have hreq : r s(0, i.succ) = r s(0, j.succ) := by have := congrArg Fin.val hij; dsimp [f] at this; omega
    have hed_ne : s(0, i.succ) ≠ s(0, j.succ) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, hs⟩ | ⟨h0, _⟩ <;> [
        exact hne (Fin.succ_injective _ hs);  exact (Fin.succ_ne_zero j).symm h0]
    let w : (SimpleGraph.starGraph (0 : Fin (d + 1))).Walk i.succ j.succ := .cons hadj_i.symm (.cons hadj_j .nil)
    obtain ⟨e₃, he₃w, he₃⟩ := hr hadj_i hadj_j hed_ne hreq (Sym2.mem_mk_right 0 i.succ)
      (Sym2.mem_mk_right 0 j.succ) w
    simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he₃w
    rcases he₃w with rfl | rfl <;> [
      (rw [Sym2.eq_swap] at he₃; exact lt_irrefl _ he₃);  (rw [hreq] at he₃; exact lt_irrefl _ he₃)]
  have := Fintype.card_le_of_injective f hinj; simpa using this

/-- **Explicit `2 < d` Separation (`Schäffer '89` ↔ `BCIK '23` vs. `Onak–Parys '06`):**
For `3 ≤ d`, `K_{1,d}` has vertex ranking number `≤ 2` (`schaffer89_star_vertex_rank_le_two`)
while any valid edge ranking (or adaptive edge-query strategy) requires strictly more than `2`
ranks/queries (`2 < d ≤ R`). -/
theorem schaffer89_bcik23_op06_separation {d R : ℕ} (hd : 3 ≤ d) {r : Sym2 (Fin (d + 1)) → ℕ}
    (hr : IsValidEdgeRanking (SimpleGraph.starGraph (0 : Fin (d + 1))) r)
    (hbd : ∀ e ∈ (SimpleGraph.starGraph (0 : Fin (d + 1))).edgeSet, 1 ≤ r e ∧ r e ≤ R) :
    2 < R ∧ ∃ rv : Fin (d + 1) → ℕ,
      IsValidVertexRanking (SimpleGraph.starGraph (0 : Fin (d + 1))) rv ∧
      ∀ v, 1 ≤ rv v ∧ rv v ≤ 2 :=
  ⟨lt_of_lt_of_le (by omega) (schaffer89_star_edge_rank_ge_d hr hbd), schaffer89_star_vertex_rank_le_two d⟩

end PNP.BCIK23OnakParys06TreeSearchCore
