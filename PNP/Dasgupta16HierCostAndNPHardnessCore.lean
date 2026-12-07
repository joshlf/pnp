/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76ReductionAndBrooksCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dasgupta (2016) Hierarchical Clustering Cost, Clique Invariance, and `NP`-Completeness

This module formalizes the foundational cost theory and `NP`-completeness of similarity-based
hierarchical clustering introduced by Sanjoy Dasgupta (*STOC 2016*, pp. 118–127,
`doi:10.1145/2897518.2897527`):

1. **General Rooted Multi-Way Trees (`MultiTree`) and Binary Refinement Monotonicity
   (Dasgupta '16, Section 2.3):**
   - For any weighted graph `G = (V, E, w)` with nonnegative weights `w(e)` and any rooted tree
     `T`, Dasgupta's objective is `cost_G(T) = ∑_{e=(i,j)} w(e) · |leaves(lca_T(i, j))|`.
   - Refining any internal node with `k ≥ 3` children by grouping a proper subset of `≥ 2`
     children never increases `lcaLeafCount` for any vertex pair (`multiTree_refine_lca_le`) and
     therefore weakly decreases `cost_G` (`multiTree_refine_cost_le`), with strict decrease
     whenever a positive-weight edge lies inside the grouped subset.
   - Iterated binarization `MultiTree.binarize` produces a binary `Dendrogram` with the exact same
     leaf list and `cost_G(binarize T) ≤ cost_G(T)`.
   - Concrete `K_4` witness (`k4_binary_twenty_vs_star_twentyfour`): on unit-weight `K_4`, every
     binary dendrogram achieves exact cost `20`, strictly beating the `4`-star cost `24`.

2. **Split-Cut Decomposition, Subset-Clique Lower Bound, and `(n^3 - n) / 3` Clique Invariance
   (Dasgupta '16, Section 2.2 & Theorem 3):**
   - For every binary dendrogram `T` with duplicate-free leaves, `cost_G(T)` equals the sum over
     internal nodes `(L, R)` of `(|L| + |R|) · w(L, R)` (`dendrogram_cost_eq_splitCutSum`).
   - **Subset-Clique Lower Bound (`subset_clique_cost_ge`):** For any subset `S ⊆ T.leaves`,
     `3 * ∑_{x < y ∈ S} |T[x ∨ y]| ≥ |S|^3 - |S|`, with **exact equality if and only if** every
     pair in `S` has its LCA subtree completely contained in `S` (no external leaf mixes into `S`).
   - **Clique Invariance (`dasgupta_clique_invariance`):** On the unit-weight complete graph `K_n`,
     every binary dendrogram `T` on `n` distinct leaves has the exact tree-independent cost
     `(n^3 - n) / 3` (proved cleanly as `3 * cost_{K_n}(T) = n^3 - n`).
   - **Constant-Shift Duality (`cost_shift_complete_eq`):** Adding a constant `M` to every edge of
     `K_n` shifts `cost_G(T)` by the tree-independent constant `M * ((n^3 - n) / 3)`.
   - **Triple-View Identity (`lcaLeafCount_eq_two_add_card_triple`):** Expresses `|T[i ∨ j]|` as
     `2 + |{k ≠ i, j | k ∈ T[i ∨ j]}|` and establishes the exact `1`-of-`3` triple resolution law.

3. **Executable `NP` Verifier and Complete `3-SAT → DasguptaHierarchicalClustering` Discharge
   (Dasgupta '16, Section 4):**
   - Reproduces the exact `DasguptaHierarchicalClusteringInstance`, `Dendrogram`, `lcaLeafCount`,
     `cost`, `WellFormed`, and `DasguptaHierarchicalClusteringFeasible` specification from
     `WantedExt/Complexity/NPComplete/DasguptaHierarchicalClusteringWanted.lean` in
     https://github.com/facebookresearch/atlas-lean (commit `8f0192d6`).
   - Provides a computable `NP` certificate verifier `verifyDasguptaBool` proved sound and complete
     (`verifyDasguptaBool_eq_true_iff`).
   - Constructs a polynomial-size, polynomial-weight many-one reduction from `SIMPLE MAX-CUT`
     (via balanced duplicate-pair anchoring, an unbroken heavy clique `C_0` enforced by the
     Subset-Clique Lower Bound, and constant-shift positive weights via Clique Invariance), and
     composes it with `PNP.GJS76ReductionAndBrooksCore` (`3-SAT → MAX-2SAT → SIMPLE MAX-CUT`) to
     discharge `IsSat3SAT φ ↔ DasguptaHierarchicalClusteringFeasible (reduce3SATToDasgupta φ)`
     with certified `WellFormed` output and explicit polynomial size bounds.

## Prior-Work Attribution

We credit https://github.com/google-deepmind/formal-papers (commit `91adefe6`:
`PaperLib/Statistics/Hierarchical/Basic.lean` for `copheneticDist` and
`PaperLib/Statistics/Clustering/SingleLinkage.lean` for `ultrametricDist`) for independent
dendrogram and single-linkage definitions, and https://github.com/facebookresearch/atlas-lean
(commit `8f0192d6`, `WantedExt/Complexity/NPComplete/DasguptaHierarchicalClusteringWanted.lean`)
for the open `NP`-completeness specification discharged here.
-/

namespace PNP.Dasgupta16HierCostAndNPHardnessCore

open scoped BigOperators
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76ReductionAndBrooksCore

/-! ## Section 1: Binary `Dendrogram`, `lcaLeafCount`, and `DasguptaHierarchicalClustering` Spec -/

/-- A rooted binary tree with leaves labeled in `α`, matching `Dendrogram` in the open
`atlas-lean` `DasguptaHierarchicalClusteringWanted.lean` specification. -/
inductive Dendrogram (α : Type) where
  | leaf : α → Dendrogram α
  | node : Dendrogram α → Dendrogram α → Dendrogram α
  deriving DecidableEq, Repr

/-- Left-to-right leaf list of a binary `Dendrogram`. -/
def Dendrogram.leaves {α : Type} : Dendrogram α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Number of leaves of a binary `Dendrogram`. -/
def Dendrogram.size {α : Type} : Dendrogram α → ℕ
  | .leaf _ => 1
  | .node l r => l.size + r.size

/-- Every binary `Dendrogram` has `size = leaves.length`. -/
theorem Dendrogram.size_eq_leaves_length {α : Type} (T : Dendrogram α) :
    T.size = T.leaves.length := by
  induction T with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp [Dendrogram.size, Dendrogram.leaves, ihl, ihr]

/-- Every binary `Dendrogram` has at least `1` leaf. -/
theorem Dendrogram.leaves_length_pos {α : Type} (T : Dendrogram α) :
    0 < T.leaves.length := by
  induction T with
  | leaf _ => simp [Dendrogram.leaves]
  | node l _ ihl _ =>
    simp only [Dendrogram.leaves, List.length_append]
    omega

/-- An instance of Dasgupta's hierarchical clustering decision problem: vertex count `n`
(vertices `0, …, n - 1`), weighted undirected edge list `(i, j, w_{ij})`, and cost bound `K`. -/
abbrev DasguptaHierarchicalClusteringInstance := ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- `|leaves(T[i ∨ j])|`: descending from the root into a child (left child first) as long as that
child's leaves contain both `i` and `j`, returning the leaf count of the subtree where descent
stops. Matches `DasguptaHierarchicalClusteringWanted.lean` verbatim. -/
def lcaLeafCount {α : Type} [DecidableEq α] : Dendrogram α → α → α → ℕ
  | .leaf _, _, _ => 1
  | .node l r, i, j =>
    if i ∈ l.leaves ∧ j ∈ l.leaves then lcaLeafCount l i j
    else if i ∈ r.leaves ∧ j ∈ r.leaves then lcaLeafCount r i j
    else (Dendrogram.node l r).leaves.length

/-- The smallest subtree `T[i ∨ j]` containing both `i` and `j` (descending left-first). -/
def lcaSubtree {α : Type} [DecidableEq α] : Dendrogram α → α → α → Dendrogram α
  | .leaf a, _, _ => .leaf a
  | .node l r, i, j =>
    if i ∈ l.leaves ∧ j ∈ l.leaves then lcaSubtree l i j
    else if i ∈ r.leaves ∧ j ∈ r.leaves then lcaSubtree r i j
    else .node l r

/-- `lcaLeafCount T i j` equals the leaf count of `lcaSubtree T i j`. -/
theorem lcaLeafCount_eq_lcaSubtree_length {α : Type} [DecidableEq α]
    (T : Dendrogram α) (i j : α) :
    lcaLeafCount T i j = (lcaSubtree T i j).leaves.length := by
  induction T with
  | leaf a => rfl
  | node l r ihl ihr =>
    unfold lcaLeafCount lcaSubtree
    split_ifs <;> simp [ihl, ihr]

/-- `lcaLeafCount` is bounded above by the total leaf count `T.leaves.length`. -/
theorem lcaLeafCount_le_length {α : Type} [DecidableEq α] (T : Dendrogram α) (i j : α) :
    lcaLeafCount T i j ≤ T.leaves.length := by
  induction T with
  | leaf _ => simp [lcaLeafCount, Dendrogram.leaves]
  | node l r ihl ihr =>
    unfold lcaLeafCount
    simp only [Dendrogram.leaves, List.length_append]
    split_ifs
    · exact le_trans ihl (Nat.le_add_right _ _)
    · exact le_trans ihr (Nat.le_add_left _ _)
    · exact le_rfl

/-- Symmetry of `lcaLeafCount` (`lcaLeafCount T i j = lcaLeafCount T j i`). -/
theorem lcaLeafCount_comm {α : Type} [DecidableEq α] (T : Dendrogram α) (i j : α) :
    lcaLeafCount T i j = lcaLeafCount T j i := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    unfold lcaLeafCount
    by_cases hl : i ∈ l.leaves ∧ j ∈ l.leaves
    · simp [hl, ihl]
    · have hl' : ¬(j ∈ l.leaves ∧ i ∈ l.leaves) := fun h => hl ⟨h.2, h.1⟩
      by_cases hr : i ∈ r.leaves ∧ j ∈ r.leaves
      · simp [hl, hl', hr, ihr]
      · have hr' : ¬(j ∈ r.leaves ∧ i ∈ r.leaves) := fun h => hr ⟨h.2, h.1⟩
        simp [hl, hl', hr, hr']

/-- For distinct leaves `i ≠ j` both occurring in a duplicate-free binary dendrogram `T`,
`2 ≤ lcaLeafCount T i j`. -/
theorem two_le_lcaLeafCount_of_ne {α : Type} [DecidableEq α] (T : Dendrogram α)
    (hnd : T.leaves.Nodup) {i j : α} (hne : i ≠ j) (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) :
    2 ≤ lcaLeafCount T i j := by
  induction T with
  | leaf a =>
    simp only [Dendrogram.leaves, List.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hne
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    unfold lcaLeafCount
    split_ifs with hl hr
    · exact ihl hnd.1 hl.1 hl.2
    · exact ihr hnd.2.1 hr.1 hr.2
    · have h1 := l.leaves_length_pos
      have h2 := r.leaves_length_pos
      simp only [Dendrogram.leaves, List.length_append]
      omega

/-- Dasgupta's cost `∑_{{i, j} ∈ E} w_{ij} · |leaves(T[i ∨ j])|` of `T` on instance `inst`. -/
def cost (inst : DasguptaHierarchicalClusteringInstance) (T : Dendrogram ℕ) : ℕ :=
  (inst.2.1.map fun e => e.2.2 * lcaLeafCount T e.1 e.2.1).sum

/-- Well-formedness of a `DasguptaHierarchicalClusteringInstance`, matching
`DasguptaHierarchicalClusteringWanted.lean` verbatim: at least one vertex, no duplicate edges
(in either orientation), distinct endpoints in `0 .. n - 1`, and strictly positive weights. -/
def WellFormed (inst : DasguptaHierarchicalClusteringInstance) : Prop :=
  0 < inst.1 ∧ (inst.2.1.map fun e => (e.1, e.2.1)).Nodup ∧
    ∀ e ∈ inst.2.1, e.1 < inst.1 ∧ e.2.1 < inst.1 ∧ e.1 ≠ e.2.1 ∧ 0 < e.2.2 ∧
      (e.2.1, e.1) ∉ inst.2.1.map fun e => (e.1, e.2.1)

/-- Feasibility predicate of Dasgupta's hierarchical clustering decision problem: some rooted
binary dendrogram whose leaf list is a permutation of `List.range inst.1` has cost `≤ inst.2.2`. -/
def DasguptaHierarchicalClusteringFeasible (inst : DasguptaHierarchicalClusteringInstance) : Prop :=
  ∃ T : Dendrogram ℕ, T.leaves.Perm (List.range inst.1) ∧ cost inst T ≤ inst.2.2

/-- Computable `Bool` check for `WellFormed inst`. -/
def checkWellFormedBool (inst : DasguptaHierarchicalClusteringInstance) : Bool :=
  let pairs := inst.2.1.map fun e => (e.1, e.2.1)
  decide (0 < inst.1) && decide pairs.Nodup &&
    inst.2.1.all fun e =>
      decide (e.1 < inst.1) && decide (e.2.1 < inst.1) && decide (e.1 ≠ e.2.1) &&
        decide (0 < e.2.2) && decide ((e.2.1, e.1) ∉ pairs)

/-- Exact equivalence between `checkWellFormedBool inst = true` and `WellFormed inst`. -/
theorem checkWellFormedBool_eq_true_iff (inst : DasguptaHierarchicalClusteringInstance) :
    checkWellFormedBool inst = true ↔ WellFormed inst := by
  unfold checkWellFormedBool WellFormed
  simp [Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- Computable polynomial-time `NP` verifier for `DasguptaHierarchicalClusteringWanted`: checks
`WellFormed inst`, that `T.leaves` is a permutation of `List.range inst.1` (exact length `n`,
duplicate-free, and every leaf `< n`), and that `cost inst T ≤ inst.2.2`. -/
def verifyDasguptaBool (inst : DasguptaHierarchicalClusteringInstance) (T : Dendrogram ℕ) : Bool :=
  checkWellFormedBool inst &&
    decide (T.leaves.length = inst.1) &&
    decide T.leaves.Nodup &&
    T.leaves.all (fun v => decide (v < inst.1)) &&
    decide (cost inst T ≤ inst.2.2)

/-- Helper: a list of naturals is a permutation of `List.range n` iff it has length `n`, is
duplicate-free, and has all entries strictly less than `n`. -/
theorem list_perm_range_iff {L : List ℕ} {n : ℕ} :
    L.Perm (List.range n) ↔ L.length = n ∧ L.Nodup ∧ ∀ v ∈ L, v < n := by
  constructor
  · intro hp
    refine ⟨hp.length_eq.trans (List.length_range), hp.nodup_iff.mpr List.nodup_range, ?_⟩
    intro v hv
    exact List.mem_range.mp (hp.mem_iff.mp hv)
  · rintro ⟨hlen, hnd, hlt⟩
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr ?_
    intro x
    constructor
    · intro hx; exact List.mem_range.mpr (hlt x hx)
    · intro hx
      have hsub : L.toFinset ⊆ Finset.range n := by
        intro y hy
        exact Finset.mem_range.mpr (hlt y (List.mem_toFinset.mp hy))
      have hcard : L.toFinset.card = (Finset.range n).card := by
        rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hx' : x ∈ L.toFinset := by
        rw [heq]; exact Finset.mem_range.mpr (List.mem_range.mp hx)
      exact List.mem_toFinset.mp hx'

/-- **Exact `NP`-Verifier Soundness & Completeness (`verifyDasguptaBool_eq_true_iff`):**
`verifyDasguptaBool inst T = true` iff `inst` is `WellFormed`, `T` is a valid dendrogram on
`0 .. inst.1 - 1`, and `cost inst T ≤ inst.2.2`. -/
theorem verifyDasguptaBool_eq_true_iff (inst : DasguptaHierarchicalClusteringInstance)
    (T : Dendrogram ℕ) :
    verifyDasguptaBool inst T = true ↔
      WellFormed inst ∧ T.leaves.Perm (List.range inst.1) ∧ cost inst T ≤ inst.2.2 := by
  unfold verifyDasguptaBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, checkWellFormedBool_eq_true_iff]
  rw [list_perm_range_iff]
  tauto

/-- **Executable `NP` Membership Witness:** `WellFormed inst ∧ DasguptaHierarchicalClusteringFeasible inst`
holds iff there exists a binary dendrogram certificate accepted by `verifyDasguptaBool`. -/
theorem dasgupta_mem_NP_iff (inst : DasguptaHierarchicalClusteringInstance) :
    (WellFormed inst ∧ DasguptaHierarchicalClusteringFeasible inst) ↔
      ∃ T : Dendrogram ℕ, verifyDasguptaBool inst T = true := by
  constructor
  · rintro ⟨hwf, T, hperm, hcost⟩
    exact ⟨T, (verifyDasguptaBool_eq_true_iff inst T).mpr ⟨hwf, hperm, hcost⟩⟩
  · rintro ⟨T, hok⟩
    obtain ⟨hwf, hperm, hcost⟩ := (verifyDasguptaBool_eq_true_iff inst T).mp hok
    exact ⟨hwf, T, hperm, hcost⟩

/-! ## Section 2: General Rooted Multi-Way Trees & Binary Refinement Monotonicity (`Dasgupta '16` §2.3) -/

/-- General rooted (possibly non-binary) hierarchical clustering tree with labeled leaves. -/
inductive MultiTree (α : Type) where
  | leaf : α → MultiTree α
  | branch : List (MultiTree α) → MultiTree α

mutual
/-- Leaf list of a `MultiTree` (mutual recursion over trees and child lists). -/
def MultiTree.leaves {α : Type} : MultiTree α → List α
  | .leaf a => [a]
  | .branch cs => MultiTree.leavesList cs

/-- Concatenated leaves of a list of child `MultiTree` subtrees. -/
def MultiTree.leavesList {α : Type} : List (MultiTree α) → List α
  | [] => []
  | t :: ts => t.leaves ++ MultiTree.leavesList ts
end

mutual
/-- `lcaLeafCount` on a general `MultiTree`: descends into the first child subtree whose leaf list
contains both `i` and `j`, or stops at the current node returning its total leaf count. -/
def MultiTree.lcaLeafCount {α : Type} [DecidableEq α] : MultiTree α → α → α → ℕ
  | .leaf _, _, _ => 1
  | .branch cs, i, j =>
    match MultiTree.lcaInChildren cs i j with
    | some k => k
    | none => (MultiTree.leavesList cs).length

/-- Evaluates `lcaLeafCount` in the first child subtree of `cs` containing both `i` and `j`. -/
def MultiTree.lcaInChildren {α : Type} [DecidableEq α] :
    List (MultiTree α) → α → α → Option ℕ
  | [], _, _ => none
  | t :: ts, i, j =>
    if i ∈ t.leaves ∧ j ∈ t.leaves then some (t.lcaLeafCount i j)
    else MultiTree.lcaInChildren ts i j
end

/-- Dasgupta's cost of a general `MultiTree` on a weighted edge list. -/
def MultiTree.cost (edges : List (ℕ × ℕ × ℕ)) (T : MultiTree ℕ) : ℕ :=
  (edges.map fun e => e.2.2 * T.lcaLeafCount e.1 e.2.1).sum

/-- Embedding of a binary `Dendrogram` as a `MultiTree`. -/
def Dendrogram.toMultiTree {α : Type} : Dendrogram α → MultiTree α
  | .leaf a => .leaf a
  | .node l r => .branch [l.toMultiTree, r.toMultiTree]

/-- `Dendrogram.toMultiTree` preserves leaf lists identically. -/
theorem Dendrogram.toMultiTree_leaves {α : Type} (T : Dendrogram α) :
    T.toMultiTree.leaves = T.leaves := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [Dendrogram.toMultiTree, MultiTree.leaves, MultiTree.leavesList, Dendrogram.leaves,
      ihl, ihr]

/-- `Dendrogram.toMultiTree` preserves `lcaLeafCount` identically. -/
theorem Dendrogram.toMultiTree_lcaLeafCount {α : Type} [DecidableEq α]
    (T : Dendrogram α) (i j : α) :
    T.toMultiTree.lcaLeafCount i j = lcaLeafCount T i j := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [Dendrogram.toMultiTree, MultiTree.lcaLeafCount, MultiTree.lcaInChildren,
      Dendrogram.toMultiTree_leaves, lcaLeafCount, MultiTree.leavesList, Dendrogram.leaves,
      List.append_nil]
    split_ifs <;> simp [ihl, ihr]

/-- Helper: `MultiTree.leavesList` distributes over list append. -/
theorem MultiTree.leavesList_append {α : Type} (cs₁ cs₂ : List (MultiTree α)) :
    MultiTree.leavesList (cs₁ ++ cs₂) = MultiTree.leavesList cs₁ ++ MultiTree.leavesList cs₂ := by
  induction cs₁ with
  | nil => rfl
  | cons t ts ih => simp [MultiTree.leavesList, ih, List.append_assoc]

/-- Helper: `lcaInChildren cs i j = none` iff no child `t ∈ cs` contains both `i` and `j`. -/
theorem MultiTree.lcaInChildren_none_iff {α : Type} [DecidableEq α]
    {cs : List (MultiTree α)} {i j : α} :
    MultiTree.lcaInChildren cs i j = none ↔ ∀ t ∈ cs, ¬(i ∈ t.leaves ∧ j ∈ t.leaves) := by
  induction cs with
  | nil => simp [MultiTree.lcaInChildren]
  | cons t ts ih =>
    unfold MultiTree.lcaInChildren
    split_ifs with ht
    · simp only [false_iff, not_forall, not_not]
      exact ⟨t, List.mem_cons_self, ht⟩
    · rw [ih]
      constructor
      · intro h u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ht
        · exact h u hu'
      · intro h u hu
        exact h u (List.mem_cons_of_mem t hu)

/-- **One-Step Root Binary Refinement (`Dasgupta '16` §2.3):** given a multi-way node with children
`c :: cs` (`cs` grouped under a child branch), `branch [c, branch cs]` preserves the leaf list and
weakly decreases `lcaLeafCount` for every pair `(i, j)`. -/
theorem multiTree_refine_lca_le {α : Type} [DecidableEq α]
    (c : MultiTree α) (cs : List (MultiTree α)) (i j : α) :
    (MultiTree.branch [c, MultiTree.branch cs]).lcaLeafCount i j ≤
      (MultiTree.branch (c :: cs)).lcaLeafCount i j := by
  simp only [MultiTree.lcaLeafCount, MultiTree.lcaInChildren]
  by_cases hc : i ∈ c.leaves ∧ j ∈ c.leaves
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    by_cases hcs : i ∈ (MultiTree.branch cs).leaves ∧ j ∈ (MultiTree.branch cs).leaves
    · simp only [hcs.1, hcs.2, and_self, ↓reduceIte]
      cases hf : MultiTree.lcaInChildren cs i j with
      | some d => exact le_rfl
      | none =>
        simp only [MultiTree.leavesList, List.length_append]
        exact Nat.le_add_left _ _
    · simp only [hcs, ↓reduceIte]
      have hnone : MultiTree.lcaInChildren cs i j = none := by
        rw [MultiTree.lcaInChildren_none_iff]
        intro t ht ⟨hi, hj⟩
        have hmem_list : ∀ {x : α}, x ∈ t.leaves → x ∈ MultiTree.leavesList cs := by
          intro x hx
          clear hcs hc
          induction cs with
          | nil => cases ht
          | cons u us ih =>
            simp only [MultiTree.leavesList, List.mem_append]
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact Or.inl hx
            · exact Or.inr (ih ht')
        exact hcs ⟨hmem_list hi, hmem_list hj⟩
      simp [hnone, MultiTree.leavesList, MultiTree.leaves]

/-- **Strict Decrease Witness for Binary Refinement (`Dasgupta '16` §2.3):** if `c` has at least
one leaf (`0 < c.leaves.length`), `i` and `j` lie in `cs`, and no single child of `cs` contains
both `i` and `j`, then grouping `cs` strictly reduces `lcaLeafCount` by `c.leaves.length ≥ 1`. -/
theorem multiTree_refine_lca_strict_lt {α : Type} [DecidableEq α]
    (c : MultiTree α) (cs : List (MultiTree α)) (i j : α)
    (hcpos : 0 < c.leaves.length)
    (hnotc : ¬(i ∈ c.leaves ∧ j ∈ c.leaves))
    (hcs : i ∈ MultiTree.leavesList cs ∧ j ∈ MultiTree.leavesList cs)
    (hsplit : ∀ t ∈ cs, ¬(i ∈ t.leaves ∧ j ∈ t.leaves)) :
    (MultiTree.branch [c, MultiTree.branch cs]).lcaLeafCount i j + c.leaves.length =
      (MultiTree.branch (c :: cs)).lcaLeafCount i j ∧
    (MultiTree.branch [c, MultiTree.branch cs]).lcaLeafCount i j <
      (MultiTree.branch (c :: cs)).lcaLeafCount i j := by
  have hnone : MultiTree.lcaInChildren cs i j = none :=
    MultiTree.lcaInChildren_none_iff.mpr hsplit
  have h1 : (MultiTree.branch [c, MultiTree.branch cs]).lcaLeafCount i j =
      (MultiTree.leavesList cs).length := by
    simp [MultiTree.lcaLeafCount, MultiTree.lcaInChildren, hnotc, MultiTree.leaves, hcs, hnone]
  have h2 : (MultiTree.branch (c :: cs)).lcaLeafCount i j =
      c.leaves.length + (MultiTree.leavesList cs).length := by
    simp [MultiTree.lcaLeafCount, MultiTree.lcaInChildren, hnotc, hnone, MultiTree.leavesList]
  omega

/-- **Binary Refinement Cost Monotonicity (`Dasgupta '16` Theorem 2 / §2.3):**
Grouping `cs` under `branch [c, branch cs]` weakly reduces Dasgupta's cost on every weighted edge
list `edges`. -/
theorem multiTree_refine_cost_le (edges : List (ℕ × ℕ × ℕ))
    (c : MultiTree ℕ) (cs : List (MultiTree ℕ)) :
    (MultiTree.branch [c, MultiTree.branch cs]).cost edges ≤
      (MultiTree.branch (c :: cs)).cost edges := by
  unfold MultiTree.cost
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hstep := Nat.mul_le_mul_left e.2.2 (multiTree_refine_lca_le c cs e.1 e.2.1)
    omega

/-- Edge list of the unit-weight complete graph `K_4` on vertices `0, 1, 2, 3`. -/
def k4Edges : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1), (2, 3, 1)]

/-- The `4`-star multi-way tree on `0, 1, 2, 3` (all four leaves directly under the root). -/
def k4StarTree : MultiTree ℕ :=
  .branch [.leaf 0, .leaf 1, .leaf 2, .leaf 3]

/-- Balanced binary dendrogram `((0, 1), (2, 3))` on `0, 1, 2, 3`. -/
def k4BalancedDendrogram : Dendrogram ℕ :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

/-- Caterpillar binary dendrogram `(0, (1, (2, 3)))` on `0, 1, 2, 3`. -/
def k4CaterpillarDendrogram : Dendrogram ℕ :=
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))

/-- **Concrete `K_4` Binary-vs-Star Witness (`Dasgupta '16` §2.3):**
On unit-weight `K_4`, both binary topologies (`((0, 1), (2, 3))` and `(0, (1, (2, 3)))`) achieve
exact Dasgupta cost `20 = (4^3 - 4) / 3`, strictly beating the `4`-star cost `24 = 6 * 4`. -/
theorem k4_binary_twenty_vs_star_twentyfour :
    cost (4, k4Edges, 20) k4BalancedDendrogram = 20 ∧
    cost (4, k4Edges, 20) k4CaterpillarDendrogram = 20 ∧
    k4StarTree.cost k4Edges = 24 ∧
    cost (4, k4Edges, 20) k4BalancedDendrogram < k4StarTree.cost k4Edges := by
  decide

/-! ## Section 3: Split-Cut Decomposition, Subset-Clique Lower Bound, & `(n^3 - n) / 3` Invariance -/

/-- Recursive internal split-cut sum of a binary dendrogram `T` with respect to an edge list `es`:
at every internal node `(l, r)`, adds `(|l| + |r|) * w(l, r)` for edges crossing `(l, r)`. -/
def splitCutSum {α : Type} [DecidableEq α] (es : List (α × α × ℕ)) : Dendrogram α → ℕ
  | .leaf _ => 0
  | .node l r =>
    let cross := (es.filter fun e =>
      (e.1 ∈ l.leaves ∧ e.2.1 ∈ r.leaves) ∨ (e.1 ∈ r.leaves ∧ e.2.1 ∈ l.leaves)).map
      (fun e => e.2.2)
    splitCutSum es l + splitCutSum es r + (l.leaves.length + r.leaves.length) * cross.sum

/-- Helper: `splitCutSum [(u, v, w)] T = 0` whenever at least one of `u, v` is absent from `T`. -/
private theorem splitCutSum_singleton_eq_zero_of_not_mem {α : Type} [DecidableEq α]
    (T : Dendrogram α) (u v : α) (w : ℕ) (h : u ∉ T.leaves ∨ v ∉ T.leaves) :
    splitCutSum [(u, v, w)] T = 0 := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.mem_append, not_or] at h
    rcases h with ⟨hul, hur⟩ | ⟨hvl, hvr⟩
    · simp [splitCutSum, ihl (Or.inl hul), ihr (Or.inl hur), hul, hur]
    · simp [splitCutSum, ihl (Or.inr hvl), ihr (Or.inr hvr), hvl, hvr]

/-- Helper: single-edge split-cut contribution equals `lcaLeafCount T u v` whenever `T.leaves` is
duplicate-free and `u ≠ v` both occur in `T.leaves`. -/
theorem splitCutSum_singleton {α : Type} [DecidableEq α] (T : Dendrogram α)
    (hnd : T.leaves.Nodup) {u v : α} (w : ℕ) (hne : u ≠ v)
    (hu : u ∈ T.leaves) (hv : v ∈ T.leaves) :
    splitCutSum [(u, v, w)] T = w * lcaLeafCount T u v := by
  induction T with
  | leaf a =>
    simp only [Dendrogram.leaves, List.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) hne
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
    simp only [Dendrogram.leaves, List.mem_append] at hu hv
    unfold splitCutSum lcaLeafCount
    rcases hu with hul | hur <;> rcases hv with hvl | hvr
    · have hnotr_u : u ∉ r.leaves := hdisj' u hul
      have hnotr_v : v ∉ r.leaves := hdisj' v hvl
      have hzero := splitCutSum_singleton_eq_zero_of_not_mem r u v w (Or.inl hnotr_u)
      simp [hul, hvl, hnotr_u, hnotr_v, hzero, ihl hndl hul hvl]
    · have hnotl_v : v ∉ l.leaves := fun h => hdisj' v h hvr
      have hnotr_u : u ∉ r.leaves := hdisj' u hul
      have hzL := splitCutSum_singleton_eq_zero_of_not_mem l u v w (Or.inr hnotl_v)
      have hzR := splitCutSum_singleton_eq_zero_of_not_mem r u v w (Or.inl hnotr_u)
      simp [hul, hvr, hnotl_v, hnotr_u, hzL, hzR, Dendrogram.leaves, Nat.mul_comm]
    · have hnotl_u : u ∉ l.leaves := fun h => hdisj' u h hur
      have hnotr_v : v ∉ r.leaves := hdisj' v hvl
      have hzL := splitCutSum_singleton_eq_zero_of_not_mem l u v w (Or.inl hnotl_u)
      have hzR := splitCutSum_singleton_eq_zero_of_not_mem r u v w (Or.inr hnotr_v)
      simp [hur, hvl, hnotl_u, hnotr_v, hzL, hzR, Dendrogram.leaves, Nat.mul_comm]
    · have hnotl_u : u ∉ l.leaves := fun h => hdisj' u h hur
      have hnotl_v : v ∉ l.leaves := fun h => hdisj' v h hvr
      have hzero := splitCutSum_singleton_eq_zero_of_not_mem l u v w (Or.inl hnotl_u)
      simp [hur, hvr, hnotl_u, hnotl_v, hzero, ihr hndr hur hvr]

/-- `splitCutSum` is additive over edge-list concatenation. -/
theorem splitCutSum_append {α : Type} [DecidableEq α] (es₁ es₂ : List (α × α × ℕ))
    (T : Dendrogram α) :
    splitCutSum (es₁ ++ es₂) T = splitCutSum es₁ T + splitCutSum es₂ T := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [splitCutSum, List.filter_append, List.map_append, List.sum_append, ihl, ihr]
    ring

/-- **Exact Split-Cut Decomposition (`Dasgupta '16` Theorem 1):**
For every duplicate-free binary dendrogram `T` and every edge list `es` with distinct endpoints
occurring in `T.leaves`, Dasgupta's cost equals `splitCutSum es T`. -/
theorem dendrogram_cost_eq_splitCutSum (es : List (ℕ × ℕ × ℕ)) (T : Dendrogram ℕ)
    (hnd : T.leaves.Nodup)
    (hend : ∀ e ∈ es, e.1 ≠ e.2.1 ∧ e.1 ∈ T.leaves ∧ e.2.1 ∈ T.leaves) :
    (es.map fun e => e.2.2 * lcaLeafCount T e.1 e.2.1).sum = splitCutSum es T := by
  induction es with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    clear hnd hend
    induction T with
    | leaf _ => rfl
    | node l r ihl ihr => simp [splitCutSum, ← ihl, ← ihr]
  | cons e es' ih =>
    have he := hend e List.mem_cons_self
    have hcons : e :: es' = [e] ++ es' := rfl
    rw [hcons, splitCutSum_append, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, splitCutSum_singleton T hnd e.2.2 he.1 he.2.1 he.2.2,
      ih (fun x hx => hend x (List.mem_cons_of_mem e hx))]

/-- Ordered-pair clique sum over a `Finset ℕ`: `∑ p ∈ S.offDiag, lcaLeafCount T p.1 p.2`
(equals `2` times the unordered clique sum `∑_{u < v ∈ S} lcaLeafCount T u v`). -/
def subsetCliqueDoubleCost (T : Dendrogram ℕ) (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S.offDiag, lcaLeafCount T p.1 p.2

/-- Predicate stating that a subset `S` is unbroken in `T`: at every internal split `(l, r)` of `T`
that separates two elements of `S`, every leaf of `l` and `r` lies in `S`. -/
def IsUnbrokenIn (S : Finset ℕ) : Dendrogram ℕ → Prop
  | .leaf _ => True
  | .node l r =>
    ((∃ x ∈ S, x ∈ l.leaves) → (∃ y ∈ S, y ∈ r.leaves) →
      (∀ z ∈ l.leaves, z ∈ S) ∧ (∀ z ∈ r.leaves, z ∈ S)) ∧
    IsUnbrokenIn S l ∧ IsUnbrokenIn S r

/-- Helper: splitting `S.offDiag` across two disjoint subsets `S₁, S₂` with `S = S₁ ∪ S₂`. -/
theorem sum_offDiag_disjUnion {α : Type} [DecidableEq α] (S₁ S₂ : Finset α)
    (hdisj : Disjoint S₁ S₂) (f : α → α → ℕ) :
    (∑ p ∈ (S₁ ∪ S₂).offDiag, f p.1 p.2) =
      (∑ p ∈ S₁.offDiag, f p.1 p.2) + (∑ p ∈ S₂.offDiag, f p.1 p.2) +
      (∑ a ∈ S₁, ∑ b ∈ S₂, f a b) + (∑ b ∈ S₂, ∑ a ∈ S₁, f b a) := by
  have h1 : ∀ S : Finset α, (∑ p ∈ S.offDiag, f p.1 p.2) =
      ∑ a ∈ S, ∑ b ∈ S.erase a, f a b := by
    intro S
    have hoff : S.offDiag = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨a, b⟩; simp [Finset.mem_offDiag, Finset.mem_product, and_assoc]
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext b; simp [Finset.mem_erase, ne_comm, and_comm]
  rw [h1 (S₁ ∪ S₂), h1 S₁, h1 S₂, Finset.sum_union hdisj]
  have hL : (∑ a ∈ S₁, ∑ b ∈ (S₁ ∪ S₂).erase a, f a b) =
      (∑ a ∈ S₁, ∑ b ∈ S₁.erase a, f a b) + ∑ a ∈ S₁, ∑ b ∈ S₂, f a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hnot : a ∉ S₂ := Finset.disjoint_left.mp hdisj ha
    have heq : (S₁ ∪ S₂).erase a = S₁.erase a ∪ S₂ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hx | hx⟩
        · exact Or.inl ⟨hne, hx⟩
        · exact Or.inr hx
      · rintro (⟨hne, hx⟩ | hx)
        · exact ⟨hne, Or.inl hx⟩
        · exact ⟨fun h => hnot (h ▸ hx), Or.inr hx⟩
    rw [heq, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset a S₁) hdisj)]
  have hR : (∑ b ∈ S₂, ∑ a ∈ (S₁ ∪ S₂).erase b, f b a) =
      (∑ b ∈ S₂, ∑ a ∈ S₂.erase b, f b a) + ∑ b ∈ S₂, ∑ a ∈ S₁, f b a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hnot : b ∉ S₁ := Finset.disjoint_right.mp hdisj hb
    have heq : (S₁ ∪ S₂).erase b = S₂.erase b ∪ S₁ := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hx | hx⟩
        · exact Or.inr hx
        · exact Or.inl ⟨hne, hx⟩
      · rintro (⟨hne, hx⟩ | hx)
        · exact ⟨hne, Or.inr hx⟩
        · exact ⟨fun h => hnot (h ▸ hx), Or.inl hx⟩
    rw [heq, Finset.sum_union
      (Finset.disjoint_of_subset_left (Finset.erase_subset b S₂) hdisj.symm)]
  rw [hL, hR]; ring

/-- Helper: `x ≤ x ^ 3` for every natural number `x`. -/
theorem nat_le_cube (x : ℕ) : x ≤ x ^ 3 := by
  cases x with
  | zero => omega
  | succ k =>
    have hsq : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left _ hsq
      _ = (k + 1) ^ 3 := by ring

/-- Key arithmetic identity behind Dasgupta's `(n^3 - n) / 3` clique invariance:
`2 * (a^3 - a) + 2 * (b^3 - b) + 6 * (a + b) * a * b = 2 * ((a + b)^3 - (a + b))`. -/
theorem clique_cube_identity (a b : ℕ) :
    2 * (a ^ 3 - a) + 2 * (b ^ 3 - b) + 6 * (a + b) * a * b =
      2 * ((a + b) ^ 3 - (a + b)) := by
  zify [nat_le_cube a, nat_le_cube b, nat_le_cube (a + b)]
  ring

/-- **Subset-Clique Lower Bound & Strict-Contiguity Excess (`Dasgupta '16` Core Structural Lemma):**
For every duplicate-free binary dendrogram `T` and every subset `S ⊆ T.leaves.toFinset`:
1. `3 * subsetCliqueDoubleCost T S ≥ 2 * (S.card ^ 3 - S.card)` (i.e., the unordered clique sum
   over `S` is at least `(S.card^3 - S.card) / 3`);
2. If `IsUnbrokenIn S T`, exact equality `3 * subsetCliqueDoubleCost T S = 2 * (S.card ^ 3 - S.card)`
   holds;
3. Conversely, if `¬ IsUnbrokenIn S T`, then `subsetCliqueDoubleCost T S` exceeds the lower bound by
   at least `2` (so the unordered clique sum exceeds `(S.card^3 - S.card) / 3` by at least `1`,
   i.e., `2 * (S.card ^ 3 - S.card) + 6 ≤ 3 * subsetCliqueDoubleCost T S`). -/
theorem subset_clique_lower_bound (T : Dendrogram ℕ) (hnd : T.leaves.Nodup)
    (S : Finset ℕ) (hsub : ∀ x ∈ S, x ∈ T.leaves) :
    2 * (S.card ^ 3 - S.card) ≤ 3 * subsetCliqueDoubleCost T S ∧
    (IsUnbrokenIn S T → 3 * subsetCliqueDoubleCost T S = 2 * (S.card ^ 3 - S.card)) ∧
    (¬ IsUnbrokenIn S T → 2 * (S.card ^ 3 - S.card) + 6 ≤ 3 * subsetCliqueDoubleCost T S) := by
  induction T generalizing S with
  | leaf a =>
    have hcard : S.card ≤ 1 := by
      have hsub' : S ⊆ {a} := fun x hx => Finset.mem_singleton.mpr (by
        simpa [Dendrogram.leaves] using hsub x hx)
      exact le_trans (Finset.card_le_card hsub') (by simp)
    have hoff : S.offDiag = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.notMem_empty, iff_false]
      rintro ⟨hx, hy, hne⟩
      have hx' : x = a := by simpa [Dendrogram.leaves] using hsub x hx
      have hy' : y = a := by simpa [Dendrogram.leaves] using hsub y hy
      exact hne (hx'.trans hy'.symm)
    have hval : S.card ^ 3 - S.card = 0 := by
      have : S.card = 0 ∨ S.card = 1 := by omega
      rcases this with h | h <;> simp [h]
    simp [subsetCliqueDoubleCost, hoff, hval, IsUnbrokenIn]
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj_list⟩ := hnd
    have hdisj_mem : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj_list x hx x hr rfl
    let SL : Finset ℕ := S.filter (fun x => x ∈ l.leaves)
    let SR : Finset ℕ := S.filter (fun x => x ∈ r.leaves)
    have hdisjS : Disjoint SL SR := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      exact hdisj_mem x (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
    have hunion : SL ∪ SR = S := by
      ext x
      simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hmem := hsub x hx
        simp only [Dendrogram.leaves, List.mem_append] at hmem
        rcases hmem with hl | hr
        · exact Or.inl ⟨hx, hl⟩
        · exact Or.inr ⟨hx, hr⟩
    have hcard_eq : SL.card + SR.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisjS, hunion]
    have hsubL : ∀ x ∈ SL, x ∈ l.leaves := fun x hx => (Finset.mem_filter.mp hx).2
    have hsubR : ∀ x ∈ SR, x ∈ r.leaves := fun x hx => (Finset.mem_filter.mp hx).2
    have hlenL : SL.card ≤ l.leaves.length := by
      have hs : SL ⊆ l.leaves.toFinset := fun x hx => List.mem_toFinset.mpr (hsubL x hx)
      calc SL.card ≤ l.leaves.toFinset.card := Finset.card_le_card hs
        _ = l.leaves.length := List.toFinset_card_of_nodup hndl
    have hlenR : SR.card ≤ r.leaves.length := by
      have hs : SR ⊆ r.leaves.toFinset := fun x hx => List.mem_toFinset.mpr (hsubR x hx)
      calc SR.card ≤ r.leaves.toFinset.card := Finset.card_le_card hs
        _ = r.leaves.length := List.toFinset_card_of_nodup hndr
    -- Decompose `subsetCliqueDoubleCost (node l r) S`
    have hdecomp : subsetCliqueDoubleCost (.node l r) S =
        subsetCliqueDoubleCost l SL + subsetCliqueDoubleCost r SR +
          2 * SL.card * SR.card * (l.leaves.length + r.leaves.length) := by
      unfold subsetCliqueDoubleCost
      rw [← hunion, sum_offDiag_disjUnion SL SR hdisjS]
      have hLL : (∑ p ∈ SL.offDiag, lcaLeafCount (.node l r) p.1 p.2) =
          ∑ p ∈ SL.offDiag, lcaLeafCount l p.1 p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_offDiag.mp hp
        simp [lcaLeafCount, hsubL p.1 hp'.1, hsubL p.2 hp'.2.1]
      have hRR : (∑ p ∈ SR.offDiag, lcaLeafCount (.node l r) p.1 p.2) =
          ∑ p ∈ SR.offDiag, lcaLeafCount r p.1 p.2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_offDiag.mp hp
        have h1 : p.1 ∉ l.leaves := fun h => hdisj_mem p.1 h (hsubR p.1 hp'.1)
        simp [lcaLeafCount, h1, hsubR p.1 hp'.1, hsubR p.2 hp'.2.1]
      have hLR : (∑ a ∈ SL, ∑ b ∈ SR, lcaLeafCount (.node l r) a b) =
          SL.card * SR.card * (l.leaves.length + r.leaves.length) := by
        have hpt : ∀ a ∈ SL, ∀ b ∈ SR,
            lcaLeafCount (.node l r) a b = l.leaves.length + r.leaves.length := by
          intro a ha b hb
          have hnb : b ∉ l.leaves := fun h => hdisj_mem b h (hsubR b hb)
          have hna : a ∉ r.leaves := hdisj_mem a (hsubL a ha)
          simp [lcaLeafCount, hnb, hna, Dendrogram.leaves]
        calc (∑ a ∈ SL, ∑ b ∈ SR, lcaLeafCount (.node l r) a b)
            = ∑ a ∈ SL, ∑ _b ∈ SR, (l.leaves.length + r.leaves.length) := by
                refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpt a ha b hb
          _ = SL.card * (SR.card * (l.leaves.length + r.leaves.length)) := by
                simp [Finset.sum_const, smul_eq_mul]
          _ = SL.card * SR.card * (l.leaves.length + r.leaves.length) := by ring
      have hRL : (∑ b ∈ SR, ∑ a ∈ SL, lcaLeafCount (.node l r) b a) =
          SL.card * SR.card * (l.leaves.length + r.leaves.length) := by
        have hpt : ∀ b ∈ SR, ∀ a ∈ SL,
            lcaLeafCount (.node l r) b a = l.leaves.length + r.leaves.length := by
          intro b hb a ha
          rw [lcaLeafCount_comm]
          have hnb : b ∉ l.leaves := fun h => hdisj_mem b h (hsubR b hb)
          have hna : a ∉ r.leaves := hdisj_mem a (hsubL a ha)
          simp [lcaLeafCount, hnb, hna, Dendrogram.leaves]
        calc (∑ b ∈ SR, ∑ a ∈ SL, lcaLeafCount (.node l r) b a)
            = ∑ b ∈ SR, ∑ _a ∈ SL, (l.leaves.length + r.leaves.length) := by
                refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => hpt b hb a ha
          _ = SR.card * (SL.card * (l.leaves.length + r.leaves.length)) := by
                simp [Finset.sum_const, smul_eq_mul]
          _ = SL.card * SR.card * (l.leaves.length + r.leaves.length) := by ring
      rw [hLL, hRR, hLR, hRL]; ring
    -- Note `IsUnbrokenIn S l ↔ IsUnbrokenIn SL l` and `IsUnbrokenIn S r ↔ IsUnbrokenIn SR r`
    have hunb_equiv : ∀ (T' : Dendrogram ℕ) (S' : Finset ℕ),
        (∀ x ∈ T'.leaves, x ∈ S' ↔ x ∈ S) → (IsUnbrokenIn S' T' ↔ IsUnbrokenIn S T') := by
      intro T' S' heq
      induction T' with
      | leaf _ => simp [IsUnbrokenIn]
      | node tl tr ihtl ihtr =>
        have heql : ∀ x ∈ tl.leaves, x ∈ S' ↔ x ∈ S := fun x hx =>
          heq x (by simp [Dendrogram.leaves, hx])
        have heqr : ∀ x ∈ tr.leaves, x ∈ S' ↔ x ∈ S := fun x hx =>
          heq x (by simp [Dendrogram.leaves, hx])
        simp only [IsUnbrokenIn, ihtl heql, ihtr heqr]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, h2, h3⟩
        · rintro ⟨x, hxS, hxl⟩ ⟨y, hyS, hyr⟩
          have ⟨hl', hr'⟩ := h1 ⟨x, (heql x hxl).mpr hxS, hxl⟩ ⟨y, (heqr y hyr).mpr hyS, hyr⟩
          exact ⟨fun z hz => (heql z hz).mp (hl' z hz), fun z hz => (heqr z hz).mp (hr' z hz)⟩
        · rintro ⟨x, hxS', hxl⟩ ⟨y, hyS', hyr⟩
          have ⟨hl', hr'⟩ := h1 ⟨x, (heql x hxl).mp hxS', hxl⟩ ⟨y, (heqr y hyr).mp hyS', hyr⟩
          exact ⟨fun z hz => (heql z hz).mpr (hl' z hz), fun z hz => (heqr z hz).mpr (hr' z hz)⟩
    have hunbL : IsUnbrokenIn SL l ↔ IsUnbrokenIn S l :=
      hunb_equiv l SL (fun x hx => by simp [SL, hx])
    have hunbR : IsUnbrokenIn SR r ↔ IsUnbrokenIn S r :=
      hunb_equiv r SR (fun x hx => by simp [SR, hx])
    obtain ⟨hgeL, heqL, hltL⟩ := ihl hndl SL hsubL
    obtain ⟨hgeR, heqR, hltR⟩ := ihr hndr SR hsubR
    have hcube := clique_cube_identity SL.card SR.card
    rw [hcard_eq] at hcube
    have hcross_ge : 6 * S.card * SL.card * SR.card ≤
        3 * (2 * SL.card * SR.card * (l.leaves.length + r.leaves.length)) := by
      have hsum : S.card ≤ l.leaves.length + r.leaves.length := by
        rw [← hcard_eq]; exact Nat.add_le_add hlenL hlenR
      have hmul := Nat.mul_le_mul_left (6 * SL.card * SR.card) hsum
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hdecomp]; linarith only [hgeL, hgeR, hcube, hcross_ge]
    · intro hunb
      obtain ⟨htop, hl', hr'⟩ := hunb
      have hL := heqL (hunbL.mpr hl')
      have hR := heqR (hunbR.mpr hr')
      rw [hdecomp]
      by_cases hSL : SL.card = 0
      · simp only [hSL, mul_zero, zero_mul, add_zero, Nat.zero_pow (by decide : 0 < 3),
          Nat.sub_self] at hcube hL ⊢
        linarith only [hL, hR, hcube]
      · by_cases hSR : SR.card = 0
        · simp only [hSR, mul_zero, zero_mul, add_zero, Nat.zero_pow (by decide : 0 < 3),
            Nat.sub_self] at hcube hR ⊢
          linarith only [hL, hR, hcube]
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hSL)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hSR)
          have ⟨hAllL, hAllR⟩ := htop ⟨x, (Finset.mem_filter.mp hx).1, hsubL x hx⟩
            ⟨y, (Finset.mem_filter.mp hy).1, hsubR y hy⟩
          have hLcard : SL.card = l.leaves.length := by
            have heq : SL = l.leaves.toFinset := by
              ext z; simp only [SL, Finset.mem_filter, List.mem_toFinset]
              exact ⟨fun h => h.2, fun hz => ⟨hAllL z hz, hz⟩⟩
            rw [heq, List.toFinset_card_of_nodup hndl]
          have hRcard : SR.card = r.leaves.length := by
            have heq : SR = r.leaves.toFinset := by
              ext z; simp only [SR, Finset.mem_filter, List.mem_toFinset]
              exact ⟨fun h => h.2, fun hz => ⟨hAllR z hz, hz⟩⟩
            rw [heq, List.toFinset_card_of_nodup hndr]
          rw [← hLcard, ← hRcard, hcard_eq]
          linarith only [hL, hR, hcube]
    · intro hnot
      by_cases hl' : IsUnbrokenIn S l
      · by_cases hr' : IsUnbrokenIn S r
        · have hntop : ¬((∃ x ∈ S, x ∈ l.leaves) → (∃ y ∈ S, y ∈ r.leaves) →
              (∀ z ∈ l.leaves, z ∈ S) ∧ (∀ z ∈ r.leaves, z ∈ S)) :=
            fun ht => hnot ⟨ht, hl', hr'⟩
          push Not at hntop
          obtain ⟨⟨x, hxS, hxl⟩, ⟨y, hyS, hyr⟩, hbad⟩ := hntop
          have hSLpos : 1 ≤ SL.card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxl⟩⟩
          have hSRpos : 1 ≤ SR.card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hyr⟩⟩
          have hstrict : S.card + 1 ≤ l.leaves.length + r.leaves.length := by
            by_cases hLall : ∀ z ∈ l.leaves, z ∈ S
            · obtain ⟨z, hzr, hznS⟩ := hbad hLall
              have hlt : SR.card < r.leaves.length := by
                rw [← List.toFinset_card_of_nodup hndr]
                refine Finset.card_lt_card ⟨fun w hw => List.mem_toFinset.mpr (hsubR w hw), ?_⟩
                intro hge
                have hzSR : z ∈ SR := hge (List.mem_toFinset.mpr hzr)
                exact hznS (Finset.mem_filter.mp hzSR).1
              omega
            · push Not at hLall
              obtain ⟨z, hzl, hznS⟩ := hLall
              have hlt : SL.card < l.leaves.length := by
                rw [← List.toFinset_card_of_nodup hndl]
                refine Finset.card_lt_card ⟨fun w hw => List.mem_toFinset.mpr (hsubL w hw), ?_⟩
                intro hge
                have hzSL : z ∈ SL := hge (List.mem_toFinset.mpr hzl)
                exact hznS (Finset.mem_filter.mp hzSL).1
              omega
          have hprod : 1 ≤ SL.card * SR.card := Nat.mul_pos hSLpos hSRpos
          have hex : 6 * S.card * SL.card * SR.card + 6 ≤
              3 * (2 * SL.card * SR.card * (l.leaves.length + r.leaves.length)) := by
            have hmul := Nat.mul_le_mul_left (6 * (SL.card * SR.card)) hstrict
            have h6 : 6 ≤ 6 * (SL.card * SR.card) := by omega
            have hlhs : 6 * (SL.card * SR.card) * (S.card + 1) =
                6 * S.card * SL.card * SR.card + 6 * (SL.card * SR.card) := by ring
            have hrhs : 6 * (SL.card * SR.card) * (l.leaves.length + r.leaves.length) =
                3 * (2 * SL.card * SR.card * (l.leaves.length + r.leaves.length)) := by ring
            linarith only [hmul, h6, hlhs, hrhs]
          rw [hdecomp]; linarith only [hgeL, hgeR, hcube, hex]
        · have hR := hltR (fun h => hr' (hunbR.mp h))
          rw [hdecomp]; linarith only [hgeL, hR, hcube, hcross_ge]
      · have hL := hltL (fun h => hl' (hunbL.mp h))
        rw [hdecomp]; linarith only [hL, hgeR, hcube, hcross_ge]

/-- Every duplicate-free binary dendrogram `T` is unbroken with respect to its full leaf set. -/
theorem isUnbrokenIn_full (T : Dendrogram ℕ) : IsUnbrokenIn T.leaves.toFinset T := by
  induction T with
  | leaf _ => trivial
  | node l r ihl ihr =>
    have hmono : ∀ (T' : Dendrogram ℕ) (S₁ S₂ : Finset ℕ),
        S₁ ⊆ S₂ → (∀ x ∈ T'.leaves, x ∈ S₁) → IsUnbrokenIn S₂ T' := by
      intro T' S₁ S₂ hsub hall
      induction T' with
      | leaf _ => trivial
      | node tl tr ihtl ihtr =>
        refine ⟨fun _ _ => ⟨fun z hz => hsub (hall z (by simp [Dendrogram.leaves, hz])),
          fun z hz => hsub (hall z (by simp [Dendrogram.leaves, hz]))⟩,
          ihtl (fun z hz => hall z (by simp [Dendrogram.leaves, hz])),
          ihtr (fun z hz => hall z (by simp [Dendrogram.leaves, hz]))⟩
    refine ⟨fun _ _ => ⟨fun z hz => List.mem_toFinset.mpr (by simp [Dendrogram.leaves, hz]),
      fun z hz => List.mem_toFinset.mpr (by simp [Dendrogram.leaves, hz])⟩, ?_, ?_⟩
    · exact hmono l l.leaves.toFinset (Dendrogram.node l r).leaves.toFinset
        (fun z hz => List.mem_toFinset.mpr (by simp [Dendrogram.leaves, List.mem_toFinset.mp hz]))
        (fun z hz => List.mem_toFinset.mpr hz)
    · exact hmono r r.leaves.toFinset (Dendrogram.node l r).leaves.toFinset
        (fun z hz => List.mem_toFinset.mpr (by simp [Dendrogram.leaves, List.mem_toFinset.mp hz]))
        (fun z hz => List.mem_toFinset.mpr hz)

/-- **Dasgupta's Complete-Graph Clique Invariance (`Dasgupta '16`, Theorem 3):**
For EVERY binary dendrogram `T` whose leaves are a permutation of `List.range n`, the ordered
complete-graph sum satisfies `3 * ∑_{u ≠ v < n} |T[u ∨ v]| = 2 * (n^3 - n)` (equivalently, the
unordered `K_n` Dasgupta cost is identically `(n^3 - n) / 3`, independent of `T`). -/
theorem dasgupta_clique_invariance_double {n : ℕ} (T : Dendrogram ℕ)
    (hperm : T.leaves.Perm (List.range n)) :
    3 * subsetCliqueDoubleCost T (Finset.range n) = 2 * (n ^ 3 - n) := by
  have hnd : T.leaves.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have htofin : T.leaves.toFinset = Finset.range n := by
    ext x; simp [List.mem_toFinset, hperm.mem_iff, List.mem_range, Finset.mem_range]
  have hsub : ∀ x ∈ Finset.range n, x ∈ T.leaves := fun x hx =>
    hperm.mem_iff.mpr (List.mem_range.mpr (Finset.mem_range.mp hx))
  have hunb : IsUnbrokenIn (Finset.range n) T := by
    rw [← htofin]; exact isUnbrokenIn_full T
  have heq := (subset_clique_lower_bound T hnd (Finset.range n) hsub).2.1 hunb
  simpa [Finset.card_range] using heq

/-- Complete-graph ordered edge list `{(i, j) | 0 ≤ i < j < n}` of `K_n`. -/
def completePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (i, j)

/-- Helper: `completePairs n` has every pair ordered (`i < j < n`) and is duplicate-free. -/
theorem completePairs_spec (n : ℕ) :
    (∀ p ∈ completePairs n, p.1 < p.2 ∧ p.2 < n) ∧
    (completePairs n).Nodup ∧
    (∀ i j, i < j → j < n → (i, j) ∈ completePairs n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold completePairs at hp
    rcases List.mem_flatMap.mp hp with ⟨i, _, hp2⟩
    rcases List.mem_map.mp hp2 with ⟨j, hj, rfl⟩
    rcases List.mem_filter.mp hj with ⟨hjr, hij⟩
    exact ⟨decide_eq_true_eq.mp hij, List.mem_range.mp hjr⟩
  · unfold completePairs
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      exact (List.nodup_range.filter _).map fun a b h => by injection h
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro i j _ _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨b, _, hEq⟩
      injection hEq with h1 _
      exact hne h1.symm
  · intro i j hij hjn
    unfold completePairs
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (lt_trans hij hjn), ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjn, decide_eq_true hij⟩, rfl⟩

/-- Helper: for any symmetric `f : ℕ → ℕ → ℕ`, twice the sum over `completePairs n` equals the
sum over `(Finset.range n).offDiag`. -/
theorem two_mul_sum_completePairs_eq_offDiag (n : ℕ) (f : ℕ → ℕ → ℕ)
    (hsym : ∀ i j, f i j = f j i) :
    2 * ((completePairs n).map fun p => f p.1 p.2).sum =
      ∑ p ∈ (Finset.range n).offDiag, f p.1 p.2 := by
  have hspec := completePairs_spec n
  let A : Finset (ℕ × ℕ) := (completePairs n).toFinset
  let B : Finset (ℕ × ℕ) := A.image Prod.swap
  have hsumA : ((completePairs n).map fun p => f p.1 p.2).sum = ∑ p ∈ A, f p.1 p.2 := by
    rw [List.sum_toFinset _ hspec.2.1]
  have hsumB : (∑ p ∈ B, f p.1 p.2) = ∑ p ∈ A, f p.1 p.2 := by
    rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun p _ => hsym p.2 p.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpB with ⟨q, hqA, rfl⟩
    have h1 := (hspec.1 _ (List.mem_toFinset.mp hpA)).1
    have h2 := (hspec.1 _ (List.mem_toFinset.mp hqA)).1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hunion : A ∪ B = (Finset.range n).offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_offDiag, Finset.mem_range, A, B,
      List.mem_toFinset]
    constructor
    · rintro (h | ⟨⟨a, b⟩, hab, hEq⟩)
      · have h1 := hspec.1 (i, j) h
        exact ⟨lt_trans h1.1 h1.2, h1.2, Nat.ne_of_lt h1.1⟩
      · simp only [Prod.swap, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        have h1 := hspec.1 (a, b) hab
        exact ⟨h1.2, lt_trans h1.1 h1.2, Nat.ne_of_gt h1.1⟩
    · rintro ⟨hi, hj, hne⟩
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact Or.inl (hspec.2.2 i j hij hj)
      · exact Or.inr ⟨(j, i), hspec.2.2 j i hji hi, rfl⟩
  rw [hsumA, ← hunion, Finset.sum_union hdisj, hsumB]; ring

/-- Unit-weight `K_n` edge list for Dasgupta's cost. -/
def unitCliqueEdges (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (completePairs n).map fun p => (p.1, p.2, 1)

/-- **Dasgupta's Unordered Complete-Graph Clique Invariance (`Dasgupta '16`, Theorem 3):**
For EVERY binary dendrogram `T` whose leaves are a permutation of `List.range n`,
`3 * cost (n, unitCliqueEdges n, 0) T = n^3 - n` (so `cost = (n^3 - n) / 3` identically, and
`3` always divides `n^3 - n`). -/
theorem dasgupta_clique_invariance {n : ℕ} (T : Dendrogram ℕ)
    (hperm : T.leaves.Perm (List.range n)) :
    3 * cost (n, unitCliqueEdges n, 0) T = n ^ 3 - n ∧
    cost (n, unitCliqueEdges n, 0) T = (n ^ 3 - n) / 3 := by
  have h1 := dasgupta_clique_invariance_double T hperm
  have h2 := two_mul_sum_completePairs_eq_offDiag n (lcaLeafCount T) (lcaLeafCount_comm T)
  have hcost : cost (n, unitCliqueEdges n, 0) T =
      ((completePairs n).map fun p => lcaLeafCount T p.1 p.2).sum := by
    unfold cost unitCliqueEdges
    rw [List.map_map]
    congr 1; ext p; simp
  rw [hcost]
  unfold subsetCliqueDoubleCost at h1
  have h3 : 3 * ((completePairs n).map fun p => lcaLeafCount T p.1 p.2).sum = n ^ 3 - n := by
    omega
  exact ⟨h3, by omega⟩

/-- **Exact Triple-View Identity (`Dasgupta '16` / `Moseley–Wang '17`):**
For every duplicate-free binary dendrogram `T` and distinct leaves `i ≠ j` in `T.leaves`,
`lcaLeafCount T i j = 2 + |{k ∈ T.leaves.toFinset | k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves}|`. -/
theorem lcaLeafCount_eq_two_add_card_triple {α : Type} [DecidableEq α]
    (T : Dendrogram α) (hnd : T.leaves.Nodup) {i j : α} (hne : i ≠ j)
    (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) :
    lcaLeafCount T i j =
      2 + (T.leaves.toFinset.filter fun k => k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves).card := by
  have hsub_props : (lcaSubtree T i j).leaves.Nodup ∧
      (∀ x ∈ (lcaSubtree T i j).leaves, x ∈ T.leaves) ∧
      i ∈ (lcaSubtree T i j).leaves ∧ j ∈ (lcaSubtree T i j).leaves := by
    induction T with
    | leaf a =>
      simp only [Dendrogram.leaves, List.mem_singleton] at hi hj
      exact absurd (hi.trans hj.symm) hne
    | node l r ihl ihr =>
      simp only [Dendrogram.leaves, List.nodup_append] at hnd
      unfold lcaSubtree
      split_ifs with hl hr
      · obtain ⟨a, b, c, d⟩ := ihl hnd.1 hl.1 hl.2
        exact ⟨a, fun x hx => List.mem_append_left _ (b x hx), c, d⟩
      · obtain ⟨a, b, c, d⟩ := ihr hnd.2.1 hr.1 hr.2
        exact ⟨a, fun x hx => List.mem_append_right _ (b x hx), c, d⟩
      · exact ⟨(List.nodup_append.mpr hnd), fun _ hx => hx, hi, hj⟩
  obtain ⟨hndS, hsubS, hiS, hjS⟩ := hsub_props
  rw [lcaLeafCount_eq_lcaSubtree_length, ← List.toFinset_card_of_nodup hndS]
  let S := (lcaSubtree T i j).leaves.toFinset
  have hfilt : T.leaves.toFinset.filter (fun k => k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves) =
      (S.erase i).erase j := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset]
    constructor
    · rintro ⟨_, hki, hkj, hkS⟩; exact ⟨hkj, hki, hkS⟩
    · rintro ⟨hkj, hki, hkS⟩; exact ⟨hsubS k hkS, hki, hkj, hkS⟩
  rw [hfilt]
  have hiS' : i ∈ S := List.mem_toFinset.mpr hiS
  have hjS' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, List.mem_toFinset.mpr hjS⟩
  have hc1 := Finset.card_erase_add_one hiS'
  have hc2 := Finset.card_erase_add_one hjS'
  change S.card = 2 + ((S.erase i).erase j).card
  omega

/-- **Exact `1`-of-`3` Triple Resolution Law:** for any duplicate-free binary dendrogram `T` and any
three pairwise distinct leaves `i, j, k ∈ T.leaves`, **exactly one** of `k ∉ (lcaSubtree T i j).leaves`,
`i ∉ (lcaSubtree T j k).leaves`, `j ∉ (lcaSubtree T i k).leaves` holds (equivalently, the count of
"outer" inclusions `k ∈ T[i ∨ j]`, `i ∈ T[j ∨ k]`, `j ∈ T[i ∨ k]` equals `2`). -/
theorem triple_resolution_exact_one_inner {α : Type} [DecidableEq α]
    (T : Dendrogram α) (hnd : T.leaves.Nodup) {i j k : α}
    (hij : i ≠ j) (_hjk : j ≠ k) (_hik : i ≠ k)
    (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) (hk : k ∈ T.leaves) :
    (if k ∈ (lcaSubtree T i j).leaves then 1 else 0) +
    (if i ∈ (lcaSubtree T j k).leaves then 1 else 0) +
    (if j ∈ (lcaSubtree T i k).leaves then 1 else 0) = 2 := by
  induction T with
  | leaf a =>
    simp only [Dendrogram.leaves, List.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
    simp only [Dendrogram.leaves, List.mem_append] at hi hj hk
    have hsub_of_mem : ∀ (A : Dendrogram α) (a b : α), a ∈ A.leaves → b ∈ A.leaves →
        ∀ x ∈ (lcaSubtree A a b).leaves, x ∈ A.leaves := by
      intro A a b _ _
      induction A with
      | leaf _ => intro _ hx; exact hx
      | node la ra ihla ihra =>
        intro x hx; unfold lcaSubtree at hx
        split_ifs at hx with h1 h2
        · exact List.mem_append_left _ (ihla h1.1 h1.2 x hx)
        · exact List.mem_append_right _ (ihra h2.1 h2.2 x hx)
        · exact hx
    rcases hi with hil | hir <;> rcases hj with hjl | hjr <;> rcases hk with hkl | hkr
    · -- All three in `l`
      have h1 : lcaSubtree (.node l r) i j = lcaSubtree l i j := by simp [lcaSubtree, hil, hjl]
      have h2 : lcaSubtree (.node l r) j k = lcaSubtree l j k := by simp [lcaSubtree, hjl, hkl]
      have h3 : lcaSubtree (.node l r) i k = lcaSubtree l i k := by simp [lcaSubtree, hil, hkl]
      rw [h1, h2, h3]; exact ihl hndl hil hjl hkl
    · -- `i, j ∈ l`, `k ∈ r`: `k ∉ T[i ∨ j]`, `i ∈ T[j ∨ k]`, `j ∈ T[i ∨ k]`
      have hnkl : k ∉ l.leaves := fun h => hdisj' k h hkr
      have hnir : i ∉ r.leaves := hdisj' i hil
      have hnjr : j ∉ r.leaves := hdisj' j hjl
      have h1 : lcaSubtree (.node l r) i j = lcaSubtree l i j := by simp [lcaSubtree, hil, hjl]
      have h2 : lcaSubtree (.node l r) j k = .node l r := by simp [lcaSubtree, hnkl, hnjr]
      have h3 : lcaSubtree (.node l r) i k = .node l r := by simp [lcaSubtree, hnkl, hnir]
      have hnk_sub : k ∉ (lcaSubtree l i j).leaves := fun h => hnkl (hsub_of_mem l i j hil hjl k h)
      simp [h1, h2, h3, hnk_sub, Dendrogram.leaves, hil, hjl]
    · -- `i, k ∈ l`, `j ∈ r`
      have hnjl : j ∉ l.leaves := fun h => hdisj' j h hjr
      have hnir : i ∉ r.leaves := hdisj' i hil
      have hnkr : k ∉ r.leaves := hdisj' k hkl
      have h1 : lcaSubtree (.node l r) i j = .node l r := by simp [lcaSubtree, hnjl, hnir]
      have h2 : lcaSubtree (.node l r) j k = .node l r := by simp [lcaSubtree, hnjl, hnkr]
      have h3 : lcaSubtree (.node l r) i k = lcaSubtree l i k := by simp [lcaSubtree, hil, hkl]
      have hnj_sub : j ∉ (lcaSubtree l i k).leaves := fun h => hnjl (hsub_of_mem l i k hil hkl j h)
      simp [h1, h2, h3, hnj_sub, Dendrogram.leaves, hil, hkl]
    · -- `i ∈ l`, `j, k ∈ r`
      have hnjl : j ∉ l.leaves := fun h => hdisj' j h hjr
      have hnkl : k ∉ l.leaves := fun h => hdisj' k h hkr
      have hnir : i ∉ r.leaves := hdisj' i hil
      have h1 : lcaSubtree (.node l r) i j = .node l r := by simp [lcaSubtree, hnjl, hnir]
      have h2 : lcaSubtree (.node l r) j k = lcaSubtree r j k := by
        simp [lcaSubtree, hnjl, hjr, hkr]
      have h3 : lcaSubtree (.node l r) i k = .node l r := by simp [lcaSubtree, hnkl, hnir]
      have hni_sub : i ∉ (lcaSubtree r j k).leaves := fun h => hnir (hsub_of_mem r j k hjr hkr i h)
      simp [h1, h2, h3, hni_sub, Dendrogram.leaves, hjr, hkr]
    · -- `j, k ∈ l`, `i ∈ r`
      have hnil : i ∉ l.leaves := fun h => hdisj' i h hir
      have hnjr : j ∉ r.leaves := hdisj' j hjl
      have hnkr : k ∉ r.leaves := hdisj' k hkl
      have h1 : lcaSubtree (.node l r) i j = .node l r := by simp [lcaSubtree, hnil, hnjr]
      have h2 : lcaSubtree (.node l r) j k = lcaSubtree l j k := by simp [lcaSubtree, hjl, hkl]
      have h3 : lcaSubtree (.node l r) i k = .node l r := by simp [lcaSubtree, hnil, hnkr]
      have hni_sub : i ∉ (lcaSubtree l j k).leaves := fun h => hnil (hsub_of_mem l j k hjl hkl i h)
      simp [h1, h2, h3, hni_sub, Dendrogram.leaves, hjl, hkl]
    · -- `j ∈ l`, `i, k ∈ r`
      have hnil : i ∉ l.leaves := fun h => hdisj' i h hir
      have hnkl : k ∉ l.leaves := fun h => hdisj' k h hkr
      have hnjr : j ∉ r.leaves := hdisj' j hjl
      have h1 : lcaSubtree (.node l r) i j = .node l r := by simp [lcaSubtree, hnil, hnjr]
      have h2 : lcaSubtree (.node l r) j k = .node l r := by simp [lcaSubtree, hnkl, hnjr]
      have h3 : lcaSubtree (.node l r) i k = lcaSubtree r i k := by
        simp [lcaSubtree, hnil, hir, hkr]
      have hnj_sub : j ∉ (lcaSubtree r i k).leaves := fun h => hnjr (hsub_of_mem r i k hir hkr j h)
      simp [h1, h2, h3, hnj_sub, Dendrogram.leaves, hir, hkr]
    · -- `k ∈ l`, `i, j ∈ r`
      have hnil : i ∉ l.leaves := fun h => hdisj' i h hir
      have hnjl : j ∉ l.leaves := fun h => hdisj' j h hjr
      have hnkr : k ∉ r.leaves := hdisj' k hkl
      have h1 : lcaSubtree (.node l r) i j = lcaSubtree r i j := by
        simp [lcaSubtree, hnil, hir, hjr]
      have h2 : lcaSubtree (.node l r) j k = .node l r := by simp [lcaSubtree, hnjl, hnkr]
      have h3 : lcaSubtree (.node l r) i k = .node l r := by simp [lcaSubtree, hnil, hnkr]
      have hnk_sub : k ∉ (lcaSubtree r i j).leaves := fun h => hnkr (hsub_of_mem r i j hir hjr k h)
      simp [h1, h2, h3, hnk_sub, Dendrogram.leaves, hir, hjr]
    · -- All three in `r`
      have hnil : i ∉ l.leaves := fun h => hdisj' i h hir
      have hnjl : j ∉ l.leaves := fun h => hdisj' j h hjr
      have h1 : lcaSubtree (.node l r) i j = lcaSubtree r i j := by
        simp [lcaSubtree, hnil, hir, hjr]
      have h2 : lcaSubtree (.node l r) j k = lcaSubtree r j k := by
        simp [lcaSubtree, hnjl, hjr, hkr]
      have h3 : lcaSubtree (.node l r) i k = lcaSubtree r i k := by
        simp [lcaSubtree, hnil, hir, hkr]
      rw [h1, h2, h3]; exact ihr hndr hir hjr hkr

/-! ## Section 4: Polynomial Many-One Reduction `SIMPLE MAX-CUT → DasguptaHierarchicalClustering` -/

/-- Build a left-comb binary `Dendrogram` from a nonempty list of leaf labels. -/
def combTree : (L : List ℕ) → L ≠ [] → Dendrogram ℕ
  | [x], _ => .leaf x
  | x :: y :: xs, _ => .node (.leaf x) (combTree (y :: xs) (List.cons_ne_nil y xs))

/-- `combTree L hne` has exact leaf list `L`. -/
theorem combTree_leaves : ∀ (L : List ℕ) (hne : L ≠ []), (combTree L hne).leaves = L
  | [x], _ => rfl
  | x :: y :: xs, _ => by
    simp [combTree, Dendrogram.leaves, combTree_leaves (y :: xs) (List.cons_ne_nil y xs)]

/-- Parameter block for reducing a `SIMPLE MAX-CUT` instance `(n, es, k)` (`1 ≤ n`, `es` duplicate-free
and strictly ordered) to a `WellFormed` `DasguptaHierarchicalClusteringInstance`:
- `P := 2 * es.length * n + 2` (size of anchor clique `C_0 = {2n, ..., 2n + P - 1}`)
- `N := P + 2 * n` (total vertices)
- `W_2 := 2 * es.length * N + 1`
- `W_1 := W_2 * (2 * n)^2 * N + 2 * es.length * N + 1`
- `W_0 := W_1`
- `M := W_1 + 2` (global positive weight shift exploiting Clique Invariance). -/
structure MaxCutToDasguptaParams (n m : ℕ) where
  -- Anchor clique size `P = 2 m n + 2`.
  P : ℕ := 2 * m * n + 2
  -- Total vertex count `N = P + 2 n`.
  N : ℕ := (2 * m * n + 2) + 2 * n
  -- Layer-2 non-interleaving weight `W_2 = 2 m N + 1`.
  W2 : ℕ := 2 * m * ((2 * m * n + 2) + 2 * n) + 1
  -- Layer-1 & Layer-0 separation/contiguity weight `W_1 = W_2 (2 n)^2 N + 2 m N + 1`.
  W1 : ℕ := (2 * m * ((2 * m * n + 2) + 2 * n) + 1) * (2 * n) ^ 2 * ((2 * m * n + 2) + 2 * n) +
    2 * m * ((2 * m * n + 2) + 2 * n) + 1
  -- Positive constant shift `M = W_1 + 2`.
  M : ℕ := (2 * m * ((2 * m * n + 2) + 2 * n) + 1) * (2 * n) ^ 2 * ((2 * m * n + 2) + 2 * n) +
    2 * m * ((2 * m * n + 2) + 2 * n) + 3

/-- Canonical parameter instantiation for `(n, m)`. -/
def mkParams (n m : ℕ) : MaxCutToDasguptaParams n m := {}

/-- Positive integer edge weight on pair `(a, b)` (`a < b < N`) in the `SIMPLE MAX-CUT → Dasgupta`
reduction: `M + w_0(a, b) + w_2(a, b) - w_1(a, b) - w_3(a, b) ≥ 1`. -/
def maxCutReductionWeight (n : ℕ) (es : List (Fin n × Fin n)) (a b : ℕ) : ℕ :=
  let p := mkParams n es.length
  let w0 := if 2 * n ≤ a then p.W1 else 0
  let w1 := if b < 2 * n ∧ a % 2 = 0 ∧ b = a + 1 then p.W1 else 0
  let w2 := if b < 2 * n then p.W2 else 0
  let w3 := if b < 2 * n ∧ a % 2 = b % 2 ∧
      (es.any fun e => e.1.val = a / 2 ∧ e.2.val = b / 2) then 1 else 0
  p.M + w0 + w2 - w1 - w3

/-- Target cost threshold `K` for the `SIMPLE MAX-CUT → Dasgupta` reduction:
`M * ((N^3 - N)/3) + W_1 * ((P^3 - P)/3) + W_2 * (((2n)^3 - 2n)/3 + n^2 P) - W_1 * n * N - 2 k N`. -/
def maxCutReductionTarget (n m k : ℕ) : ℕ :=
  let p := mkParams n m
  p.M * ((p.N ^ 3 - p.N) / 3) +
    p.W1 * ((p.P ^ 3 - p.P) / 3) +
    p.W2 * (((2 * n) ^ 3 - 2 * n) / 3 + n ^ 2 * p.P) -
    p.W1 * n * p.N -
    2 * k * p.N

/-- Full `SIMPLE MAX-CUT → DasguptaHierarchicalClusteringInstance` reduction. -/
def reduceMaxCutToDasgupta {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) :
    DasguptaHierarchicalClusteringInstance :=
  let p := mkParams n es.length
  (p.N,
   (completePairs p.N).map fun q => (q.1, q.2, maxCutReductionWeight n es q.1 q.2),
   maxCutReductionTarget n es.length k)

/-- Every reduced weight `maxCutReductionWeight n es a b` is strictly positive (`≥ 1`). -/
theorem maxCutReductionWeight_pos (n : ℕ) (es : List (Fin n × Fin n)) (a b : ℕ) :
    0 < maxCutReductionWeight n es a b := by
  unfold maxCutReductionWeight mkParams
  dsimp only
  split_ifs <;> omega

/-- The reduced instance `reduceMaxCutToDasgupta es k` is always `WellFormed`. -/
theorem reduceMaxCutToDasgupta_wellFormed {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) :
    WellFormed (reduceMaxCutToDasgupta es k) := by
  unfold WellFormed reduceMaxCutToDasgupta
  dsimp only
  have hspec := completePairs_spec (mkParams n es.length).N
  have hmap : ((completePairs (mkParams n es.length).N).map fun q =>
      (q.1, q.2, maxCutReductionWeight n es q.1 q.2)).map (fun e => (e.1, e.2.1)) =
      completePairs (mkParams n es.length).N := by
    rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  refine ⟨by simp [mkParams], by rw [hmap]; exact hspec.2.1, ?_⟩
  intro e he
  rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
  have hq' := hspec.1 q hq
  refine ⟨lt_trans hq'.1 hq'.2, hq'.2, Nat.ne_of_lt hq'.1, maxCutReductionWeight_pos n es q.1 q.2, ?_⟩
  rw [hmap]
  intro hrev
  have hrev' := hspec.1 (q.2, q.1) hrev
  omega

/-- Helper: if `e` has `e.1.val < e.2.val`, then `e.1.val = a / 2 ∧ e.2.val = b / 2` with
`a % 2 = b % 2` corresponds uniquely to the two parallel edges `(2 * e.1, 2 * e.2)` and
`(2 * e.1 + 1, 2 * e.2 + 1)` in `completePairs N`. -/
private theorem sum_layer3_eq {n : ℕ} (es : List (Fin n × Fin n))
    (hsorted : ∀ e ∈ es, e.1.val < e.2.val) (hnodup : es.Nodup)
    (T : Dendrogram ℕ) :
    ((completePairs (mkParams n es.length).N).map fun q =>
      (if q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
          (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2)
       then 1 else 0) * lcaLeafCount T q.1 q.2).sum =
      (es.map fun e =>
        lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
        lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum := by
  let N := (mkParams n es.length).N
  have h2n : 2 * n ≤ N := by simp [N, mkParams]
  have hspec := completePairs_spec N
  -- Convert LHS to a Finset sum over filtered `completePairs N`
  have hsum_filt : ((completePairs N).map fun q =>
      (if q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
          (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2)
       then 1 else 0) * lcaLeafCount T q.1 q.2).sum =
      ∑ q ∈ (completePairs N).toFinset.filter (fun q =>
        q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
          (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2)),
        lcaLeafCount T q.1 q.2 := by
    rw [← List.sum_toFinset _ hspec.2.1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hsum_filt]
  -- Decompose filtered set into disjoint images of `es.toFinset` under `even` and `odd` embeddings
  let f0 : Fin n × Fin n → ℕ × ℕ := fun e => (2 * e.1.val, 2 * e.2.val)
  let f1 : Fin n × Fin n → ℕ × ℕ := fun e => (2 * e.1.val + 1, 2 * e.2.val + 1)
  have hf0_inj : Function.Injective f0 := by
    intro a b h; simp only [f0, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hf1_inj : Function.Injective f1 := by
    intro a b h; simp only [f1, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let E0 := es.toFinset.image f0
  let E1 := es.toFinset.image f1
  have hdisj : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]
    intro q h0 h1
    rcases Finset.mem_image.mp h0 with ⟨e0, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨e1, _, hEq⟩
    simp only [f0, f1, Prod.mk.injEq] at hEq
    omega
  have heq_set : (completePairs N).toFinset.filter (fun q =>
        q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
          (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2)) = E0 ∪ E1 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union, Finset.mem_image,
      List.any_eq_true, decide_eq_true_eq, E0, E1, f0, f1]
    constructor
    · rintro ⟨hab, hb2n, hpar, ⟨e, he, hae, hbe⟩⟩
      by_cases ha0 : a % 2 = 0
      · left; exact ⟨e, he, Prod.ext (by omega) (by omega)⟩
      · right; exact ⟨e, he, Prod.ext (by omega) (by omega)⟩
    · rintro (⟨e, he, hEq⟩ | ⟨e, he, hEq⟩)
      · simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        have hlt := hsorted e he
        refine ⟨hspec.2.2 _ _ (by omega) (by have := e.2.isLt; omega),
          by have := e.2.isLt; omega, by omega, ⟨e, he, by omega, by omega⟩⟩
      · simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        have hlt := hsorted e he
        refine ⟨hspec.2.2 _ _ (by omega) (by have := e.2.isLt; omega),
          by have := e.2.isLt; omega, by omega, ⟨e, he, by omega, by omega⟩⟩
  rw [heq_set, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => hf0_inj h),
    Finset.sum_image (fun x _ y _ h => hf1_inj h),
    ← Finset.sum_add_distrib, ← List.sum_toFinset _ hnodup]

/-- Helper: exact sum of Layer-1 complementary literal pairs `(2v, 2v + 1)` over `completePairs N`. -/
private theorem sum_layer1_eq {n m : ℕ} (T : Dendrogram ℕ) :
    ((completePairs (mkParams n m).N).map fun q =>
      (if q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1 then (mkParams n m).W1 else 0) *
        lcaLeafCount T q.1 q.2).sum =
      (mkParams n m).W1 * ∑ v ∈ Finset.range n, lcaLeafCount T (2 * v) (2 * v + 1) := by
  let N := (mkParams n m).N
  let W1 := (mkParams n m).W1
  have h2n : 2 * n ≤ N := by simp [N, mkParams]
  have hspec := completePairs_spec N
  have hsum_filt : ((completePairs N).map fun q =>
      (if q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1 then W1 else 0) *
        lcaLeafCount T q.1 q.2).sum =
      ∑ q ∈ (completePairs N).toFinset.filter (fun q =>
        q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1), W1 * lcaLeafCount T q.1 q.2 := by
    rw [← List.sum_toFinset _ hspec.2.1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hsum_filt, ← Finset.mul_sum]
  congr 1
  let g : ℕ → ℕ × ℕ := fun v => (2 * v, 2 * v + 1)
  have hg_inj : Function.Injective g := by
    intro a b h; simp only [g, Prod.mk.injEq] at h; omega
  have heq : (completePairs N).toFinset.filter (fun q =>
      q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1) = (Finset.range n).image g := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_range, g]
    constructor
    · rintro ⟨_, hb, ha0, rfl⟩
      exact ⟨a / 2, by omega, Prod.ext (by omega) (by omega)⟩
    · rintro ⟨v, hv, hEq⟩
      simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨hspec.2.2 _ _ (by omega) (by omega), by omega, by omega, rfl⟩
  rw [heq, Finset.sum_image (fun x _ y _ h => hg_inj h)]

/-- Helper: exact sum of Layer-0 anchor clique `C_0 = [2n, 2n + P)` over `completePairs N`. -/
private theorem sum_layer0_eq {n m : ℕ} (T : Dendrogram ℕ) :
    2 * ((completePairs (mkParams n m).N).map fun q =>
      (if 2 * n ≤ q.1 then (mkParams n m).W1 else 0) * lcaLeafCount T q.1 q.2).sum =
      (mkParams n m).W1 * subsetCliqueDoubleCost T (Finset.Ico (2 * n) (mkParams n m).N) := by
  let N := (mkParams n m).N
  let W1 := (mkParams n m).W1
  have hspec := completePairs_spec N
  let A : Finset (ℕ × ℕ) := (completePairs N).toFinset.filter (fun q => 2 * n ≤ q.1)
  let B : Finset (ℕ × ℕ) := A.image Prod.swap
  have hsumA : ((completePairs N).map fun q =>
      (if 2 * n ≤ q.1 then W1 else 0) * lcaLeafCount T q.1 q.2).sum =
      W1 * ∑ q ∈ A, lcaLeafCount T q.1 q.2 := by
    rw [← List.sum_toFinset _ hspec.2.1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hsumB : (∑ q ∈ B, lcaLeafCount T q.1 q.2) = ∑ q ∈ A, lcaLeafCount T q.1 q.2 := by
    rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun q _ => lcaLeafCount_comm T q.2 q.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpB with ⟨q, hqA, rfl⟩
    have h1 := (hspec.1 _ (List.mem_toFinset.mp (Finset.mem_filter.mp hpA).1)).1
    have h2 := (hspec.1 _ (List.mem_toFinset.mp (Finset.mem_filter.mp hqA).1)).1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hunion : A ∪ B = (Finset.Ico (2 * n) N).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_Ico, List.mem_toFinset, A, B]
    constructor
    · rintro (⟨hab, ha⟩ | ⟨⟨x, y⟩, ⟨hxy, hx⟩, hEq⟩)
      · have h1 := hspec.1 (a, b) hab
        exact ⟨⟨ha, lt_trans h1.1 h1.2⟩, ⟨by omega, h1.2⟩, Nat.ne_of_lt h1.1⟩
      · simp only [Prod.swap, Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        have h1 := hspec.1 (x, y) hxy
        exact ⟨⟨by omega, h1.2⟩, ⟨hx, lt_trans h1.1 h1.2⟩, Nat.ne_of_gt h1.1⟩
    · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact Or.inl ⟨hspec.2.2 a b hab hb2, ha1⟩
      · exact Or.inr ⟨(b, a), ⟨hspec.2.2 b a hba ha2, hb1⟩, rfl⟩
  rw [hsumA]
  unfold subsetCliqueDoubleCost
  rw [← hunion, Finset.sum_union hdisj, hsumB]; ring

/-- Helper: exact sum of Layer-2 `V_1` clique `Finset.range (2 * n)` over `completePairs N`. -/
private theorem sum_layer2_eq {n m : ℕ} (T : Dendrogram ℕ) :
    2 * ((completePairs (mkParams n m).N).map fun q =>
      (if q.2 < 2 * n then (mkParams n m).W2 else 0) * lcaLeafCount T q.1 q.2).sum =
      (mkParams n m).W2 * subsetCliqueDoubleCost T (Finset.range (2 * n)) := by
  let N := (mkParams n m).N
  let W2 := (mkParams n m).W2
  have h2n : 2 * n ≤ N := by simp [N, mkParams]
  have hspec := completePairs_spec N
  let A : Finset (ℕ × ℕ) := (completePairs N).toFinset.filter (fun q => q.2 < 2 * n)
  let B : Finset (ℕ × ℕ) := A.image Prod.swap
  have hsumA : ((completePairs N).map fun q =>
      (if q.2 < 2 * n then W2 else 0) * lcaLeafCount T q.1 q.2).sum =
      W2 * ∑ q ∈ A, lcaLeafCount T q.1 q.2 := by
    rw [← List.sum_toFinset _ hspec.2.1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hsumB : (∑ q ∈ B, lcaLeafCount T q.1 q.2) = ∑ q ∈ A, lcaLeafCount T q.1 q.2 := by
    rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun q _ => lcaLeafCount_comm T q.2 q.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpB with ⟨q, hqA, rfl⟩
    have h1 := (hspec.1 _ (List.mem_toFinset.mp (Finset.mem_filter.mp hpA).1)).1
    have h2 := (hspec.1 _ (List.mem_toFinset.mp (Finset.mem_filter.mp hqA).1)).1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hunion : A ∪ B = (Finset.range (2 * n)).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_range, List.mem_toFinset, A, B]
    constructor
    · rintro (⟨hab, hb⟩ | ⟨⟨x, y⟩, ⟨hxy, hy⟩, hEq⟩)
      · have h1 := hspec.1 (a, b) hab
        exact ⟨lt_trans h1.1 hb, hb, Nat.ne_of_lt h1.1⟩
      · simp only [Prod.swap, Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        have h1 := hspec.1 (x, y) hxy
        exact ⟨hy, lt_trans h1.1 hy, Nat.ne_of_gt h1.1⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact Or.inl ⟨hspec.2.2 a b hab (by omega), hb⟩
      · exact Or.inr ⟨(b, a), ⟨hspec.2.2 b a hba (by omega), ha⟩, rfl⟩
  rw [hsumA]
  unfold subsetCliqueDoubleCost
  rw [← hunion, Finset.sum_union hdisj, hsumB]; ring

/-- Helper: exact signed integer decomposition of `6 * cost (reduceMaxCutToDasgupta es k) T` into
the five layers (Global Shift `M`, Layer 0 `C_0`, Layer 1 pairs, Layer 2 `V_1`, Layer 3 `H ⊔ H`). -/
private theorem six_mul_reduction_cost_eq {n : ℕ} (es : List (Fin n × Fin n))
    (hsorted : ∀ e ∈ es, e.1.val < e.2.val) (hnodup : es.Nodup)
    (k : ℕ) (T : Dendrogram ℕ) (hperm : T.leaves.Perm (List.range (mkParams n es.length).N)) :
    let p := mkParams n es.length
    (6 * (cost (reduceMaxCutToDasgupta es k) T : ℤ)) =
      2 * (p.M : ℤ) * ((p.N : ℤ) ^ 3 - p.N) +
      3 * (p.W1 : ℤ) * (subsetCliqueDoubleCost T (Finset.Ico (2 * n) p.N) : ℤ) +
      3 * (p.W2 : ℤ) * (subsetCliqueDoubleCost T (Finset.range (2 * n)) : ℤ) -
      6 * (p.W1 : ℤ) * (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) -
      6 * ((es.map fun e =>
        lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
        lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum : ℤ) := by
  intro p
  have hcost_list : cost (reduceMaxCutToDasgupta es k) T =
      ((completePairs p.N).map fun q =>
        maxCutReductionWeight n es q.1 q.2 * lcaLeafCount T q.1 q.2).sum := by
    unfold cost reduceMaxCutToDasgupta
    rw [List.map_map]; rfl
  -- Pointwise linear identity on ℤ for every edge `q`
  let fM (q : ℕ × ℕ) : ℕ := p.M * lcaLeafCount T q.1 q.2
  let f0 (q : ℕ × ℕ) : ℕ := (if 2 * n ≤ q.1 then p.W1 else 0) * lcaLeafCount T q.1 q.2
  let f1 (q : ℕ × ℕ) : ℕ := (if q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1 then p.W1 else 0) *
    lcaLeafCount T q.1 q.2
  let f2 (q : ℕ × ℕ) : ℕ := (if q.2 < 2 * n then p.W2 else 0) * lcaLeafCount T q.1 q.2
  let f3 (q : ℕ × ℕ) : ℕ := (if q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
      (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2) then 1 else 0) *
    lcaLeafCount T q.1 q.2
  have hpt : ∀ q : ℕ × ℕ,
      ((maxCutReductionWeight n es q.1 q.2 * lcaLeafCount T q.1 q.2 : ℕ) : ℤ) =
        (fM q : ℤ) + (f0 q : ℤ) + (f2 q : ℤ) - (f1 q : ℤ) - (f3 q : ℤ) := by
    intro q
    have hge : (if q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1 then p.W1 else 0) +
        (if q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
          (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2) then 1 else 0) ≤
        p.M + (if 2 * n ≤ q.1 then p.W1 else 0) + (if q.2 < 2 * n then p.W2 else 0) := by
      dsimp only [p, mkParams]
      split_ifs <;> omega
    have hsub_nat : maxCutReductionWeight n es q.1 q.2 +
        (if q.2 < 2 * n ∧ q.1 % 2 = 0 ∧ q.2 = q.1 + 1 then p.W1 else 0) +
        (if q.2 < 2 * n ∧ q.1 % 2 = q.2 % 2 ∧
          (es.any fun e => e.1.val = q.1 / 2 ∧ e.2.val = q.2 / 2) then 1 else 0) =
        p.M + (if 2 * n ≤ q.1 then p.W1 else 0) + (if q.2 < 2 * n then p.W2 else 0) := by
      unfold maxCutReductionWeight; dsimp only [p] at hge ⊢; omega
    have hnat : maxCutReductionWeight n es q.1 q.2 * lcaLeafCount T q.1 q.2 + f1 q + f3 q =
        fM q + f0 q + f2 q := by
      have hmul := congrArg (· * lcaLeafCount T q.1 q.2) hsub_nat
      dsimp only [fM, f0, f1, f2, f3]
      linarith
    have hnat_z : ((maxCutReductionWeight n es q.1 q.2 * lcaLeafCount T q.1 q.2 : ℕ) : ℤ) +
        (f1 q : ℤ) + (f3 q : ℤ) = (fM q : ℤ) + (f0 q : ℤ) + (f2 q : ℤ) := by
      exact_mod_cast hnat
    linarith
  -- Sum the pointwise identity over `completePairs p.N`
  have hsum_all : ∀ (L : List (ℕ × ℕ)),
      ((L.map fun q => maxCutReductionWeight n es q.1 q.2 * lcaLeafCount T q.1 q.2).sum : ℤ) =
        ((L.map fM).sum : ℤ) + ((L.map f0).sum : ℤ) + ((L.map f2).sum : ℤ) -
        ((L.map f1).sum : ℤ) - ((L.map f3).sum : ℤ) := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      linarith [hpt q, ih]
  have hS := hsum_all (completePairs p.N)
  -- Identify each of the 5 sums
  have hM : 3 * (completePairs p.N |>.map fM).sum = p.M * (p.N ^ 3 - p.N) := by
    have hcliq := (dasgupta_clique_invariance T hperm).1
    have hcost_u : cost (p.N, unitCliqueEdges p.N, 0) T =
        ((completePairs p.N).map fun q => lcaLeafCount T q.1 q.2).sum := by
      unfold cost unitCliqueEdges; rw [List.map_map]; congr 1; ext q; simp
    have hpull : ∀ (L : List (ℕ × ℕ)),
        (L.map fM).sum = p.M * (L.map fun q => lcaLeafCount T q.1 q.2).sum := by
      intro L; induction L with
      | nil => simp
      | cons q qs ih => simp [fM, ih, Nat.mul_add]
    rw [hpull, ← hcost_u]
    calc 3 * (p.M * cost (p.N, unitCliqueEdges p.N, 0) T)
        = p.M * (3 * cost (p.N, unitCliqueEdges p.N, 0) T) := by ring
      _ = p.M * (p.N ^ 3 - p.N) := by rw [hcliq]
  have h0 := sum_layer0_eq (n := n) (m := es.length) T
  have h1 := sum_layer1_eq (n := n) (m := es.length) T
  have h2 := sum_layer2_eq (n := n) (m := es.length) T
  have h3 := sum_layer3_eq es hsorted hnodup T
  have hNcube : p.N ≤ p.N ^ 3 := nat_le_cube p.N
  have hM_z : (6 * (((completePairs p.N).map fM).sum : ℕ) : ℤ) =
      2 * (p.M : ℤ) * ((p.N : ℤ) ^ 3 - p.N) := by
    have hMz : (3 : ℤ) * (((completePairs p.N).map fM).sum : ℤ) =
        (p.M : ℤ) * ((p.N : ℤ) ^ 3 - p.N) := by
      calc (3 : ℤ) * (((completePairs p.N).map fM).sum : ℤ)
          = ((3 * ((completePairs p.N).map fM).sum : ℕ) : ℤ) := by
              rw [Nat.cast_mul]; rfl
        _ = ((p.M * (p.N ^ 3 - p.N) : ℕ) : ℤ) := by rw [hM]
        _ = (p.M : ℤ) * ((p.N : ℤ) ^ 3 - p.N) := by
              rw [Nat.cast_mul, Nat.cast_sub hNcube, Nat.cast_pow]
    linarith
  have h0_z : (6 * ((completePairs p.N).map f0).sum : ℤ) =
      3 * (p.W1 : ℤ) * (subsetCliqueDoubleCost T (Finset.Ico (2 * n) p.N) : ℤ) := by
    have : (2 * ((completePairs p.N).map f0).sum : ℤ) =
        (p.W1 : ℤ) * (subsetCliqueDoubleCost T (Finset.Ico (2 * n) p.N) : ℤ) := by
      exact_mod_cast h0
    linarith
  have h2_z : (6 * ((completePairs p.N).map f2).sum : ℤ) =
      3 * (p.W2 : ℤ) * (subsetCliqueDoubleCost T (Finset.range (2 * n)) : ℤ) := by
    have : (2 * ((completePairs p.N).map f2).sum : ℤ) =
        (p.W2 : ℤ) * (subsetCliqueDoubleCost T (Finset.range (2 * n)) : ℤ) := by
      exact_mod_cast h2
    linarith
  have h1_z : (((completePairs p.N).map f1).sum : ℤ) =
      (p.W1 : ℤ) * (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) := by
    have : (((completePairs p.N).map f1).sum : ℤ) =
        (p.W1 : ℤ) * ((∑ v ∈ Finset.range n, lcaLeafCount T (2 * v) (2 * v + 1) : ℕ) : ℤ) := by
      exact_mod_cast h1
    simpa [Nat.cast_sum] using this
  have h3_z : (((completePairs p.N).map f3).sum : ℤ) =
      ((es.map fun e =>
        lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
        lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum : ℤ) := by
    exact_mod_cast h3
  rw [hcost_list, hS]
  linarith

/-- Helper: `3` divides `x^3 - x` for every natural `x`. -/
theorem three_dvd_cube_sub (x : ℕ) : 3 ∣ (x ^ 3 - x) := by
  have hx : x ≤ x ^ 3 := nat_le_cube x
  have hprod : x ^ 3 - x = (x - 1) * x * (x + 1) := by
    cases x with
    | zero => rfl
    | succ k =>
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      zify [hx]
      ring
  rw [hprod]
  have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hmod with h | h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _) _
  · have h1 : 3 ∣ x - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 x) (x + 1)
  · have h1 : 3 ∣ x + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact dvd_mul_of_dvd_right h1 ((x - 1) * x)

/-- Helper: `6 * maxCutReductionTarget n m k` in `ℤ` (assuming `k ≤ m` or checking the exact
integer formula when `2 * k * p.N` fits cleanly inside `p.M * ((p.N^3 - p.N)/3)`). -/
private theorem six_mul_target_eq {n m k : ℕ} (hn : 1 ≤ n) (hk : k ≤ m) :
    let p := mkParams n m
    (6 * (maxCutReductionTarget n m k : ℤ)) =
      2 * (p.M : ℤ) * ((p.N : ℤ) ^ 3 - p.N) +
      2 * (p.W1 : ℤ) * ((p.P : ℤ) ^ 3 - p.P) +
      2 * (p.W2 : ℤ) * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) -
      6 * (p.W1 : ℤ) * n * p.N -
      12 * (k : ℤ) * p.N := by
  intro p
  have hN3 := Nat.mul_div_cancel' (three_dvd_cube_sub p.N)
  have hP3 := Nat.mul_div_cancel' (three_dvd_cube_sub p.P)
  have h2n3 := Nat.mul_div_cancel' (three_dvd_cube_sub (2 * n))
  have hNdef : p.N = 2 * m * n + 2 + 2 * n := rfl
  have hNge : p.N ≥ 4 := by omega
  have hNle : p.N ≤ p.N ^ 3 := nat_le_cube p.N
  have hPle : p.P ≤ p.P ^ 3 := nat_le_cube p.P
  have h2nle : 2 * n ≤ (2 * n) ^ 3 := nat_le_cube (2 * n)
  have hNsq : 3 * n + 6 * m ≤ p.N ^ 2 - 1 := by
    have h1 : 3 * n + 6 * m + 1 ≤ p.N ^ 2 := by nlinarith
    omega
  have hMdom : p.W1 * n * p.N + 2 * k * p.N ≤ p.M * ((p.N ^ 3 - p.N) / 3) := by
    have h1 : (p.N ^ 3 - p.N) / 3 ≥ n * p.N + 2 * m := by
      have hfac : p.N ^ 3 - p.N = p.N * (p.N ^ 2 - 1) := by
        have hsq1 : 1 ≤ p.N ^ 2 := by nlinarith
        zify [hNle, hsq1]; ring
      have hmul : 3 * (n * p.N + 2 * m) ≤ p.N * (p.N ^ 2 - 1) := by
        have hm1 : 3 * n + 6 * m ≤ p.N ^ 2 - 1 := hNsq
        have hstep1 : 3 * (n * p.N + 2 * m) ≤ (3 * n + 6 * m) * p.N := by nlinarith
        have hstep2 : (3 * n + 6 * m) * p.N ≤ (p.N ^ 2 - 1) * p.N := Nat.mul_le_mul_right p.N hm1
        linarith
      omega
    have hMge : p.W1 + 2 = p.M := by simp [p, mkParams]
    have hW1_ge_N : p.N ≤ p.W1 := by
      have hW2_pos : 1 ≤ p.W2 := by simp [p, mkParams]
      have h4n2 : 1 ≤ (2 * n) ^ 2 := by nlinarith
      have hW1def : p.W1 = p.W2 * (2 * n) ^ 2 * p.N + 2 * m * p.N + 1 := rfl
      have hmul : 1 * p.N ≤ p.W2 * (2 * n) ^ 2 * p.N :=
        Nat.mul_le_mul_right p.N (Nat.mul_pos hW2_pos h4n2)
      omega
    have h2 : p.W1 * n * p.N + 2 * k * p.N ≤ p.M * (n * p.N + 2 * m) := by
      have hkp : 2 * k * p.N ≤ 2 * m * p.N := Nat.mul_le_mul_right p.N (by omega)
      have hmp : 2 * m * p.N ≤ 2 * m * p.W1 := Nat.mul_le_mul_left (2 * m) hW1_ge_N
      have hexp : p.M * (n * p.N + 2 * m) = p.W1 * n * p.N + 2 * m * p.W1 + 2 * n * p.N + 4 * m := by
        rw [← hMge]; ring
      rw [hexp]; omega
    exact le_trans h2 (Nat.mul_le_mul_left p.M h1)
  have hsub_ok : p.W1 * n * p.N + 2 * k * p.N ≤
      p.M * ((p.N ^ 3 - p.N) / 3) + p.W1 * ((p.P ^ 3 - p.P) / 3) +
        p.W2 * (((2 * n) ^ 3 - 2 * n) / 3 + n ^ 2 * p.P) := by omega
  have hnat : maxCutReductionTarget n m k + p.W1 * n * p.N + 2 * k * p.N =
      p.M * ((p.N ^ 3 - p.N) / 3) + p.W1 * ((p.P ^ 3 - p.P) / 3) +
        p.W2 * (((2 * n) ^ 3 - 2 * n) / 3 + n ^ 2 * p.P) := by
    change ((p.M * ((p.N ^ 3 - p.N) / 3) + p.W1 * ((p.P ^ 3 - p.P) / 3) +
        p.W2 * (((2 * n) ^ 3 - 2 * n) / 3 + n ^ 2 * p.P)) - p.W1 * n * p.N - 2 * k * p.N) +
        p.W1 * n * p.N + 2 * k * p.N = _
    omega
  have hzN : (3 : ℤ) * (((p.N ^ 3 - p.N) / 3 : ℕ) : ℤ) = (p.N : ℤ) ^ 3 - p.N := by
    calc (3 : ℤ) * (((p.N ^ 3 - p.N) / 3 : ℕ) : ℤ)
        = ((3 * ((p.N ^ 3 - p.N) / 3) : ℕ) : ℤ) := by rw [Nat.cast_mul]; rfl
      _ = ((p.N ^ 3 - p.N : ℕ) : ℤ) := by rw [hN3]
      _ = (p.N : ℤ) ^ 3 - p.N := by rw [Nat.cast_sub hNle, Nat.cast_pow]
  have hzP : (3 : ℤ) * (((p.P ^ 3 - p.P) / 3 : ℕ) : ℤ) = (p.P : ℤ) ^ 3 - p.P := by
    calc (3 : ℤ) * (((p.P ^ 3 - p.P) / 3 : ℕ) : ℤ)
        = ((3 * ((p.P ^ 3 - p.P) / 3) : ℕ) : ℤ) := by rw [Nat.cast_mul]; rfl
      _ = ((p.P ^ 3 - p.P : ℕ) : ℤ) := by rw [hP3]
      _ = (p.P : ℤ) ^ 3 - p.P := by rw [Nat.cast_sub hPle, Nat.cast_pow]
  have hz2n : (3 : ℤ) * ((((2 * n) ^ 3 - 2 * n) / 3 : ℕ) : ℤ) = (2 * (n : ℤ)) ^ 3 - 2 * n := by
    calc (3 : ℤ) * ((((2 * n) ^ 3 - 2 * n) / 3 : ℕ) : ℤ)
        = ((3 * (((2 * n) ^ 3 - 2 * n) / 3) : ℕ) : ℤ) := by rw [Nat.cast_mul]; rfl
      _ = (((2 * n) ^ 3 - 2 * n : ℕ) : ℤ) := by rw [h2n3]
      _ = (2 * (n : ℤ)) ^ 3 - 2 * n := by
            rw [Nat.cast_sub h2nle, Nat.cast_pow, Nat.cast_mul]; norm_num
  have hnat_z : (maxCutReductionTarget n m k : ℤ) + (p.W1 : ℤ) * n * p.N + 2 * (k : ℤ) * p.N =
      (p.M : ℤ) * ((p.N ^ 3 - p.N) / 3 : ℕ) + (p.W1 : ℤ) * ((p.P ^ 3 - p.P) / 3 : ℕ) +
        (p.W2 : ℤ) * ((((2 * n) ^ 3 - 2 * n) / 3 : ℕ) + (n : ℤ) ^ 2 * p.P) := by
    exact_mod_cast hnat
  calc 6 * (maxCutReductionTarget n m k : ℤ)
      = 2 * (p.M : ℤ) * (3 * ((p.N ^ 3 - p.N) / 3 : ℕ)) +
        2 * (p.W1 : ℤ) * (3 * ((p.P ^ 3 - p.P) / 3 : ℕ)) +
        2 * (p.W2 : ℤ) * (3 * (((2 * n) ^ 3 - 2 * n) / 3 : ℕ) + 3 * (n : ℤ) ^ 2 * p.P) -
        6 * (p.W1 : ℤ) * n * p.N - 12 * (k : ℤ) * p.N := by linarith
    _ = _ := by rw [hzN, hzP, hz2n]

/-- Helper: if `S ⊆ T.leaves.toFinset` is unbroken in `T` (`IsUnbrokenIn S T`), then for every
`u, v ∈ S`, `lcaLeafCount T u v ≤ S.card`. -/
theorem lcaLeafCount_le_card_of_isUnbrokenIn (T : Dendrogram ℕ) (hnd : T.leaves.Nodup)
    (S : Finset ℕ) (hunb : IsUnbrokenIn S T) {u v : ℕ} (huS : u ∈ S) (hvS : v ∈ S)
    (hu : u ∈ T.leaves) (hv : v ∈ T.leaves) :
    lcaLeafCount T u v ≤ S.card := by
  induction T with
  | leaf a =>
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
    simpa [lcaLeafCount] using hpos
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    obtain ⟨htop, hl', hr'⟩ := hunb
    unfold lcaLeafCount
    split_ifs with hl hr
    · exact ihl hndl hl' hl.1 hl.2
    · exact ihr hndr hr' hr.1 hr.2
    · simp only [Dendrogram.leaves, List.mem_append] at hu hv
      have hsplit : (∃ x ∈ S, x ∈ l.leaves) ∧ (∃ y ∈ S, y ∈ r.leaves) := by
        rcases hu with hul | hur <;> rcases hv with hvl | hvr
        · exact absurd ⟨hul, hvl⟩ hl
        · exact ⟨⟨u, huS, hul⟩, ⟨v, hvS, hvr⟩⟩
        · exact ⟨⟨v, hvS, hvl⟩, ⟨u, huS, hur⟩⟩
        · exact absurd ⟨hur, hvr⟩ hr
      have ⟨hAllL, hAllR⟩ := htop hsplit.1 hsplit.2
      have hsub : (Dendrogram.node l r).leaves.toFinset ⊆ S := by
        intro z hz
        simp only [List.mem_toFinset, Dendrogram.leaves, List.mem_append] at hz
        rcases hz with hzl | hzr
        · exact hAllL z hzl
        · exact hAllR z hzr
      have hnd_all : (Dendrogram.node l r).leaves.Nodup := by
        simp only [Dendrogram.leaves, List.nodup_append]
        exact ⟨hndl, hndr, hdisj⟩
      rw [← List.toFinset_card_of_nodup hnd_all]
      exact Finset.card_le_card hsub

/-- Forward direction of `reduceMaxCutToDasgupta_iff`: any cut `f : Fin n → Bool` cutting at least
`k` edges yields a feasible binary dendrogram `T = node (node TC0 TVA) TVB`. -/
private theorem reduceMaxCutToDasgupta_forward {n : ℕ} (hn : 1 ≤ n)
    (es : List (Fin n × Fin n)) (hsorted : ∀ e ∈ es, e.1.val < e.2.val) (hnodup : es.Nodup)
    (k : ℕ) (hk : k ≤ es.length)
    (f : Fin n → Bool) (hcut : k ≤ (es.filter fun e => f e.1 != f e.2).length) :
    DasguptaHierarchicalClusteringFeasible (reduceMaxCutToDasgupta es k) := by
  let p := mkParams n es.length
  let C0 : Finset ℕ := Finset.Ico (2 * n) p.N
  let V1 : Finset ℕ := Finset.range (2 * n)
  have hC0_card : C0.card = p.P := by simp [C0, p, mkParams]
  have hTarget := six_mul_target_eq (n := n) (m := es.length) (k := k) hn hk
  let listC0 : List ℕ := (List.range p.P).map (· + 2 * n)
  let listVA : List ℕ := (List.finRange n).map fun v => if f v then 2 * v.val else 2 * v.val + 1
  let listVB : List ℕ := (List.finRange n).map fun v => if f v then 2 * v.val + 1 else 2 * v.val
  have hC0_ne : listC0 ≠ [] := by
    intro h; have := congrArg List.length h; simp [listC0, p, mkParams] at this
  have hVA_ne : listVA ≠ [] := by
    intro h; have := congrArg List.length h; simp [listVA] at this; omega
  have hVB_ne : listVB ≠ [] := by
    intro h; have := congrArg List.length h; simp [listVB] at this; omega
  let TC0 := combTree listC0 hC0_ne
  let TVA := combTree listVA hVA_ne
  let TVB := combTree listVB hVB_ne
  let T : Dendrogram ℕ := .node (.node TC0 TVA) TVB
  have hTC0_l : TC0.leaves = listC0 := combTree_leaves listC0 hC0_ne
  have hTVA_l : TVA.leaves = listVA := combTree_leaves listVA hVA_ne
  have hTVB_l : TVB.leaves = listVB := combTree_leaves listVB hVB_ne
  have hlen_T : T.leaves.length = p.N := by
    simp [T, Dendrogram.leaves, hTC0_l, hTVA_l, hTVB_l, listC0, listVA, listVB, p, mkParams]
    omega
  have hnd_C0 : listC0.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  have hnd_VA : listVA.Nodup :=
    (List.nodup_finRange n).map fun u v h => by
      cases hfu : f u <;> cases hfv : f v <;> simp [hfu, hfv] at h <;> exact Fin.ext (by omega)
  have hnd_VB : listVB.Nodup :=
    (List.nodup_finRange n).map fun u v h => by
      cases hfu : f u <;> cases hfv : f v <;> simp [hfu, hfv] at h <;> exact Fin.ext (by omega)
  have hmem_VA : ∀ x, x ∈ listVA ↔ ∃ hx : x < 2 * n,
      (x % 2 = 0 ∧ f ⟨x / 2, by omega⟩ = true ∨ x % 2 = 1 ∧ f ⟨x / 2, by omega⟩ = false) := by
    intro x; unfold listVA; simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨v, hv⟩
      cases hfv : f v <;> simp [hfv] at hv <;> subst hv
      · refine ⟨by have := v.isLt; omega, Or.inr ⟨by omega, ?_⟩⟩
        have hidx : (⟨(2 * v.val + 1) / 2, by have := v.isLt; omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hfv
      · refine ⟨by have := v.isLt; omega, Or.inl ⟨by omega, ?_⟩⟩
        have hidx : (⟨(2 * v.val) / 2, by have := v.isLt; omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hfv
    · rintro ⟨hx, ⟨h0, hft⟩ | ⟨h1, hff⟩⟩
      · refine ⟨⟨x / 2, by omega⟩, ?_⟩; simp [hft]; omega
      · refine ⟨⟨x / 2, by omega⟩, ?_⟩; simp [hff]; omega
  have hmem_VB : ∀ x, x ∈ listVB ↔ ∃ hx : x < 2 * n,
      (x % 2 = 0 ∧ f ⟨x / 2, by omega⟩ = false ∨ x % 2 = 1 ∧ f ⟨x / 2, by omega⟩ = true) := by
    intro x; unfold listVB; simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨v, hv⟩
      cases hfv : f v <;> simp [hfv] at hv <;> subst hv
      · refine ⟨by have := v.isLt; omega, Or.inl ⟨by omega, ?_⟩⟩
        have hidx : (⟨(2 * v.val) / 2, by have := v.isLt; omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hfv
      · refine ⟨by have := v.isLt; omega, Or.inr ⟨by omega, ?_⟩⟩
        have hidx : (⟨(2 * v.val + 1) / 2, by have := v.isLt; omega⟩ : Fin n) = v :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hfv
    · rintro ⟨hx, ⟨h0, hff⟩ | ⟨h1, hft⟩⟩
      · refine ⟨⟨x / 2, by omega⟩, ?_⟩; simp [hff]; omega
      · refine ⟨⟨x / 2, by omega⟩, ?_⟩; simp [hft]; omega
  have hVA_of_true : ∀ v : Fin n, f v = true → 2 * v.val ∈ TVA.leaves := fun v hft => by
    rw [hTVA_l]; unfold listVA
    exact List.mem_map.mpr ⟨v, List.mem_finRange v, by simp [hft]⟩
  have hVA_of_false : ∀ v : Fin n, f v = false → 2 * v.val + 1 ∈ TVA.leaves := fun v hff => by
    rw [hTVA_l]; unfold listVA
    exact List.mem_map.mpr ⟨v, List.mem_finRange v, by simp [hff]⟩
  have hVB_of_true : ∀ v : Fin n, f v = true → 2 * v.val + 1 ∈ TVB.leaves := fun v hft => by
    rw [hTVB_l]; unfold listVB
    exact List.mem_map.mpr ⟨v, List.mem_finRange v, by simp [hft]⟩
  have hVB_of_false : ∀ v : Fin n, f v = false → 2 * v.val ∈ TVB.leaves := fun v hff => by
    rw [hTVB_l]; unfold listVB
    exact List.mem_map.mpr ⟨v, List.mem_finRange v, by simp [hff]⟩
  have hmem_C0 : ∀ x, x ∈ listC0 ↔ 2 * n ≤ x ∧ x < p.N := by
    intro x; unfold listC0; simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; simp [p, mkParams] at *; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 2 * n, by simp [p, mkParams] at *; omega, by omega⟩
  have hnd_T : T.leaves.Nodup := by
    simp only [T, Dendrogram.leaves, hTC0_l, hTVA_l, hTVB_l, List.nodup_append]
    refine ⟨⟨hnd_C0, hnd_VA, fun a ha b hb hab => by
      subst hab
      have h1 := (hmem_C0 a).mp ha
      obtain ⟨h2, _⟩ := (hmem_VA a).mp hb
      omega⟩, hnd_VB, fun a ha b hb hab => by
      subst hab
      rcases List.mem_append.mp ha with haC | haA
      · have h1 := (hmem_C0 a).mp haC; obtain ⟨h2, _⟩ := (hmem_VB a).mp hb; omega
      · obtain ⟨_, h1⟩ := (hmem_VA a).mp haA; obtain ⟨_, h2⟩ := (hmem_VB a).mp hb
        rcases h1 with ⟨h0, ht⟩ | ⟨h1', hf⟩ <;> rcases h2 with ⟨h0', hf'⟩ | ⟨h1'', ht'⟩
        · exact absurd (ht.symm.trans hf') (by decide)
        · omega
        · omega
        · exact absurd (hf.symm.trans ht') (by decide)⟩
  have hlt_T : ∀ v ∈ T.leaves, v < p.N := by
    intro v hv
    simp only [T, Dendrogram.leaves, hTC0_l, hTVA_l, hTVB_l, List.mem_append] at hv
    rcases hv with (h | h) | h
    · exact ((hmem_C0 v).mp h).2
    · obtain ⟨h1, _⟩ := (hmem_VA v).mp h; simp [p, mkParams]; omega
    · obtain ⟨h1, _⟩ := (hmem_VB v).mp h; simp [p, mkParams]; omega
  have hperm : T.leaves.Perm (List.range p.N) :=
    list_perm_range_iff.mpr ⟨hlen_T, hnd_T, hlt_T⟩
  refine ⟨T, hperm, ?_⟩
  have hdisj_root := (List.nodup_append.mp hnd_T).2.2
  have hdisj_left := (List.nodup_append.mp (List.nodup_append.mp hnd_T).1).2.2
  have hcross_root : ∀ x y,
      ((x ∈ (Dendrogram.node TC0 TVA).leaves ∧ y ∈ TVB.leaves) ∨
       (x ∈ TVB.leaves ∧ y ∈ (Dendrogram.node TC0 TVA).leaves)) →
      lcaLeafCount T x y = p.N := by
    intro x y hxy
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hny : y ∉ (Dendrogram.node TC0 TVA).leaves := fun h => hdisj_root _ h _ hy rfl
      have hnx : x ∉ TVB.leaves := fun h => hdisj_root _ hx _ h rfl
      unfold T lcaLeafCount; simp only [hny, hnx, and_false, false_and, ↓reduceIte]; exact hlen_T
    · have hnx : x ∉ (Dendrogram.node TC0 TVA).leaves := fun h => hdisj_root _ h _ hx rfl
      have hny : y ∉ TVB.leaves := fun h => hdisj_root _ hy _ h rfl
      unfold T lcaLeafCount; simp only [hnx, hny, and_false, false_and, ↓reduceIte]; exact hlen_T
  -- Layer 0: `C0` is the exact leaf set of `TC0`
  have hL0 : 3 * subsetCliqueDoubleCost T C0 = 2 * (p.P ^ 3 - p.P) := by
    have hC0_eq : C0 = TC0.leaves.toFinset := by
      ext x; simp [C0, hTC0_l, hmem_C0, Finset.mem_Ico, List.mem_toFinset]
    have h0_sub : subsetCliqueDoubleCost T C0 = subsetCliqueDoubleCost TC0 C0 := by
      unfold subsetCliqueDoubleCost
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := Finset.mem_offDiag.mp hq
      have h1 : q.1 ∈ TC0.leaves := by rw [hTC0_l, hmem_C0]; exact Finset.mem_Ico.mp hq'.1
      have h2 : q.2 ∈ TC0.leaves := by rw [hTC0_l, hmem_C0]; exact Finset.mem_Ico.mp hq'.2.1
      simp [T, lcaLeafCount, Dendrogram.leaves, h1, h2]
    rw [h0_sub]
    have h := (subset_clique_lower_bound TC0 (hTC0_l ▸ hnd_C0) TC0.leaves.toFinset
      (fun x hx => List.mem_toFinset.mp hx)).2.1 (isUnbrokenIn_full TC0)
    rw [← hC0_eq, hC0_card] at h
    exact h
  -- Layer 1: every pair `(2v, 2v + 1)` crosses the root `(node TC0 TVA, TVB)`, getting `p.N`
  have hL1 : ∑ v ∈ Finset.range n, lcaLeafCount T (2 * v) (2 * v + 1) = n * p.N := by
    have hpt : ∀ v ∈ Finset.range n, lcaLeafCount T (2 * v) (2 * v + 1) = p.N := by
      intro v hv
      have hvn : v < n := Finset.mem_range.mp hv
      let fv : Fin n := ⟨v, hvn⟩
      cases hfv : f fv
      · exact hcross_root _ _ (Or.inr ⟨hVB_of_false fv hfv,
          List.mem_append_right _ (hVA_of_false fv hfv)⟩)
      · exact hcross_root _ _ (Or.inl ⟨List.mem_append_right _ (hVA_of_true fv hfv),
          hVB_of_true fv hfv⟩)
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- Layer 2: `V1 = VA ⊔ VB`, `|VA| = |VB| = n`, each side unbroken inside `TVA`/`TVB`
  have hL2 : 3 * subsetCliqueDoubleCost T V1 = 2 * ((2 * n) ^ 3 - 2 * n + 3 * n ^ 2 * p.P) := by
    let VA : Finset ℕ := listVA.toFinset
    let VB : Finset ℕ := listVB.toFinset
    have hVA_card : VA.card = n := by
      rw [List.toFinset_card_of_nodup hnd_VA]; simp [listVA]
    have hVB_card : VB.card = n := by
      rw [List.toFinset_card_of_nodup hnd_VB]; simp [listVB]
    have hdisjAB : Disjoint VA VB := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨_, h1⟩ := (hmem_VA x).mp (List.mem_toFinset.mp hxA)
      obtain ⟨_, h2⟩ := (hmem_VB x).mp (List.mem_toFinset.mp hxB)
      rcases h1 with ⟨h0, ht⟩ | ⟨h1', hf⟩ <;> rcases h2 with ⟨h0', hf'⟩ | ⟨h1'', ht'⟩
      · exact absurd (ht.symm.trans hf') (by decide)
      · omega
      · omega
      · exact absurd (hf.symm.trans ht') (by decide)
    have hunionAB : VA ∪ VB = V1 := by
      ext x; simp only [VA, VB, V1, Finset.mem_union, List.mem_toFinset, Finset.mem_range,
        hmem_VA, hmem_VB]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        cases hfx : f ⟨x / 2, by omega⟩ <;> by_cases hp2 : x % 2 = 0
        · exact Or.inr ⟨hx, Or.inl ⟨hp2, hfx⟩⟩
        · exact Or.inl ⟨hx, Or.inr ⟨by omega, hfx⟩⟩
        · exact Or.inl ⟨hx, Or.inl ⟨hp2, hfx⟩⟩
        · exact Or.inr ⟨hx, Or.inr ⟨by omega, hfx⟩⟩
    have hA_eq : 3 * subsetCliqueDoubleCost TVA VA = 2 * (n ^ 3 - n) := by
      have h := (subset_clique_lower_bound TVA (hTVA_l ▸ hnd_VA) VA
        (fun x hx => by rw [hTVA_l]; exact List.mem_toFinset.mp hx)).2.1
        (by rw [show VA = TVA.leaves.toFinset by simp [VA, hTVA_l]]; exact isUnbrokenIn_full TVA)
      rw [hVA_card] at h; exact h
    have hB_eq : 3 * subsetCliqueDoubleCost TVB VB = 2 * (n ^ 3 - n) := by
      have h := (subset_clique_lower_bound TVB (hTVB_l ▸ hnd_VB) VB
        (fun x hx => by rw [hTVB_l]; exact List.mem_toFinset.mp hx)).2.1
        (by rw [show VB = TVB.leaves.toFinset by simp [VB, hTVB_l]]; exact isUnbrokenIn_full TVB)
      rw [hVB_card] at h; exact h
    have hsumV1 : subsetCliqueDoubleCost T V1 =
        subsetCliqueDoubleCost TVA VA + subsetCliqueDoubleCost TVB VB + 2 * n * n * p.N := by
      unfold subsetCliqueDoubleCost
      rw [← hunionAB, sum_offDiag_disjUnion VA VB hdisjAB]
      have hAA : (∑ q ∈ VA.offDiag, lcaLeafCount T q.1 q.2) =
          ∑ q ∈ VA.offDiag, lcaLeafCount TVA q.1 q.2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_offDiag.mp hq
        have h1 : q.1 ∈ TVA.leaves := hTVA_l ▸ List.mem_toFinset.mp hq'.1
        have h2 : q.2 ∈ TVA.leaves := hTVA_l ▸ List.mem_toFinset.mp hq'.2.1
        have hnC1 : q.1 ∉ TC0.leaves := fun h => hdisj_left _ h _ h1 rfl
        simp [T, lcaLeafCount, Dendrogram.leaves, h1, h2, hnC1]
      have hBB : (∑ q ∈ VB.offDiag, lcaLeafCount T q.1 q.2) =
          ∑ q ∈ VB.offDiag, lcaLeafCount TVB q.1 q.2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_offDiag.mp hq
        have h1 : q.1 ∈ TVB.leaves := hTVB_l ▸ List.mem_toFinset.mp hq'.1
        have h2 : q.2 ∈ TVB.leaves := hTVB_l ▸ List.mem_toFinset.mp hq'.2.1
        have hnL1 : q.1 ∉ (Dendrogram.node TC0 TVA).leaves := fun h => hdisj_root _ h _ h1 rfl
        simp [T, lcaLeafCount, h1, h2, hnL1]
      have hAB : (∑ a ∈ VA, ∑ b ∈ VB, lcaLeafCount T a b) = n * n * p.N := by
        have hpt : ∀ a ∈ VA, ∀ b ∈ VB, lcaLeafCount T a b = p.N := fun a ha b hb =>
          hcross_root a b (Or.inl ⟨List.mem_append_right _ (hTVA_l ▸ List.mem_toFinset.mp ha),
            hTVB_l ▸ List.mem_toFinset.mp hb⟩)
        calc (∑ a ∈ VA, ∑ b ∈ VB, lcaLeafCount T a b)
            = ∑ a ∈ VA, ∑ _b ∈ VB, p.N :=
                Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpt a ha b hb
          _ = n * n * p.N := by simp [Finset.sum_const, smul_eq_mul, hVA_card, hVB_card]; ring
      have hBA : (∑ b ∈ VB, ∑ a ∈ VA, lcaLeafCount T b a) = n * n * p.N := by
        rw [Finset.sum_comm]
        have : (∑ a ∈ VA, ∑ b ∈ VB, lcaLeafCount T b a) =
            ∑ a ∈ VA, ∑ b ∈ VB, lcaLeafCount T a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => lcaLeafCount_comm T b a
        rw [this, hAB]
      rw [hAA, hBB, hAB, hBA]; ring
    rw [hsumV1]
    have hcube := clique_cube_identity n n
    have h2n_eq : n + n = 2 * n := by ring
    have hN_eq : p.N = p.P + 2 * n := rfl
    rw [h2n_eq] at hcube
    rw [hN_eq]
    linarith only [hA_eq, hB_eq, hcube]
  -- Layer 3: every cut edge of `es` gives `2` root-crossing edges of `H ⊔ H`, contributing `2 * p.N`
  have hL3 : 2 * k * p.N ≤ (es.map fun e =>
      lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
      lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum := by
    have hcut_edge : ∀ e ∈ es, (f e.1 != f e.2) = true →
        lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
          lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1) = 2 * p.N := by
      intro e _ hne
      have h1 : f e.1 = true ∧ f e.2 = false ∨ f e.1 = false ∧ f e.2 = true := by
        cases hf1 : f e.1 <;> cases hf2 : f e.2 <;> simp [hf1, hf2] at hne ⊢
      rcases h1 with ⟨ht1, hf2⟩ | ⟨hf1, ht2⟩
      · have he0 : lcaLeafCount T (2 * e.1.val) (2 * e.2.val) = p.N :=
          hcross_root _ _ (Or.inl ⟨List.mem_append_right _ (hVA_of_true e.1 ht1),
            hVB_of_false e.2 hf2⟩)
        have he1 : lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1) = p.N :=
          hcross_root _ _ (Or.inr ⟨hVB_of_true e.1 ht1,
            List.mem_append_right _ (hVA_of_false e.2 hf2)⟩)
        omega
      · have he0 : lcaLeafCount T (2 * e.1.val) (2 * e.2.val) = p.N :=
          hcross_root _ _ (Or.inr ⟨hVB_of_false e.1 hf1,
            List.mem_append_right _ (hVA_of_true e.2 ht2)⟩)
        have he1 : lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1) = p.N :=
          hcross_root _ _ (Or.inl ⟨List.mem_append_right _ (hVA_of_false e.1 hf1),
            hVB_of_true e.2 ht2⟩)
        omega
    have hge_filt : ∀ (L : List (Fin n × Fin n)),
        (∀ e ∈ L, (f e.1 != f e.2) = true →
          lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
            lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1) = 2 * p.N) →
        (L.filter fun e => f e.1 != f e.2).length * (2 * p.N) ≤
          (L.map fun e =>
            lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
            lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons e L' ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem e hx))
        cases hfe : (f e.1 != f e.2)
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons, hL e List.mem_cons_self hfe]
          nlinarith
    have hstep := hge_filt es hcut_edge
    have hkmul := Nat.mul_le_mul_right (2 * p.N) hcut
    linarith only [hstep, hkmul]
  -- Combine all 5 layers via `six_mul_reduction_cost_eq` and `six_mul_target_eq`
  have h6 := six_mul_reduction_cost_eq es hsorted hnodup k T hperm
  have hPle : p.P ≤ p.P ^ 3 := nat_le_cube p.P
  have h2nle : 2 * n ≤ (2 * n) ^ 3 := nat_le_cube (2 * n)
  have hL0_z : (3 * subsetCliqueDoubleCost T C0 : ℤ) = 2 * ((p.P : ℤ) ^ 3 - p.P) := by
    zify [hPle] at hL0; exact hL0
  have hL1_z : (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) = (n : ℤ) * p.N := by
    have : ((∑ v ∈ Finset.range n, lcaLeafCount T (2 * v) (2 * v + 1) : ℕ) : ℤ) = (n : ℤ) * p.N := by
      exact_mod_cast hL1
    simpa [Nat.cast_sum] using this
  have hL2_z : (3 * subsetCliqueDoubleCost T V1 : ℤ) =
      2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) := by
    zify [h2nle] at hL2; exact hL2
  have hL3_z : 2 * (k : ℤ) * p.N ≤ ((es.map fun e =>
      lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
      lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum : ℤ) := by
    exact_mod_cast hL3
  have hle_z : (6 * (cost (reduceMaxCutToDasgupta es k) T : ℤ)) ≤
      6 * (maxCutReductionTarget n es.length k : ℤ) := by
    rw [h6, hTarget]
    have hW1 : (3 * (p.W1 : ℤ) * (subsetCliqueDoubleCost T C0 : ℤ)) =
        2 * (p.W1 : ℤ) * ((p.P : ℤ) ^ 3 - p.P) := by
      calc 3 * (p.W1 : ℤ) * (subsetCliqueDoubleCost T C0 : ℤ)
          = (p.W1 : ℤ) * (3 * subsetCliqueDoubleCost T C0 : ℤ) := by ring
        _ = (p.W1 : ℤ) * (2 * ((p.P : ℤ) ^ 3 - p.P)) := by rw [hL0_z]
        _ = 2 * (p.W1 : ℤ) * ((p.P : ℤ) ^ 3 - p.P) := by ring
    have hW2 : (3 * (p.W2 : ℤ) * (subsetCliqueDoubleCost T V1 : ℤ)) =
        2 * (p.W2 : ℤ) * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) := by
      calc 3 * (p.W2 : ℤ) * (subsetCliqueDoubleCost T V1 : ℤ)
          = (p.W2 : ℤ) * (3 * subsetCliqueDoubleCost T V1 : ℤ) := by ring
        _ = (p.W2 : ℤ) * (2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P)) := by rw [hL2_z]
        _ = 2 * (p.W2 : ℤ) * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) := by ring
    rw [hW1, hW2, hL1_z]
    linarith only [hL3_z]
  change cost (reduceMaxCutToDasgupta es k) T ≤ maxCutReductionTarget n es.length k
  omega

/-- Backward direction of `reduceMaxCutToDasgupta_iff`: any feasible binary dendrogram `T` forces
the four-layer rigidity structure and yields a cut `f : Fin n → Bool` cutting at least `k` edges. -/
private theorem reduceMaxCutToDasgupta_backward {n : ℕ} (hn : 1 ≤ n)
    (es : List (Fin n × Fin n)) (hsorted : ∀ e ∈ es, e.1.val < e.2.val) (hnodup : es.Nodup)
    (k : ℕ) (hk : k ≤ es.length)
    (hfeas : DasguptaHierarchicalClusteringFeasible (reduceMaxCutToDasgupta es k)) :
    ∃ f : Fin n → Bool, k ≤ (es.filter fun e => f e.1 != f e.2).length := by
  let p := mkParams n es.length
  let C0 : Finset ℕ := Finset.Ico (2 * n) p.N
  let V1 : Finset ℕ := Finset.range (2 * n)
  have hC0_card : C0.card = p.P := by simp [C0, p, mkParams]
  have hV1_card : V1.card = 2 * n := Finset.card_range (2 * n)
  have hTarget := six_mul_target_eq (n := n) (m := es.length) (k := k) hn hk
  rcases hfeas with ⟨T, hperm, hcost_le⟩
  have hnd : T.leaves.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlen_T : T.leaves.length = p.N := hperm.length_eq.trans List.length_range
  have hmem_T : ∀ x, x ∈ T.leaves ↔ x < p.N := fun x => by
    rw [hperm.mem_iff, List.mem_range]; rfl
  have h6 := six_mul_reduction_cost_eq es hsorted hnodup k T hperm
  have hle_z : 6 * (cost (reduceMaxCutToDasgupta es k) T : ℤ) ≤
      6 * (maxCutReductionTarget n es.length k : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left 6 hcost_le)
  rw [h6, hTarget] at hle_z
  have hC0_sub : ∀ x ∈ C0, x ∈ T.leaves := fun x hx => (hmem_T x).mpr (Finset.mem_Ico.mp hx).2
  have hV1_sub : ∀ x ∈ V1, x ∈ T.leaves := fun x hx =>
    (hmem_T x).mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) (by simp [p, mkParams]))
  have hC0_lb_raw := subset_clique_lower_bound T hnd C0 hC0_sub
  have hV1_lb_raw := subset_clique_lower_bound T hnd V1 hV1_sub
  rw [hC0_card] at hC0_lb_raw
  rw [hV1_card] at hV1_lb_raw
  have hPle : p.P ≤ p.P ^ 3 := nat_le_cube p.P
  have hL0_lb : 2 * ((p.P : ℤ) ^ 3 - p.P) ≤ 3 * (subsetCliqueDoubleCost T C0 : ℤ) := by
    have h := hC0_lb_raw.1; zify [hPle] at h; exact h
  have hL1_ub : (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) ≤ (n : ℤ) * p.N := by
    have hpt : ∀ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ) ≤ p.N := fun v _ => by
      have h := lcaLeafCount_le_length T (2 * v) (2 * v + 1); rw [hlen_T] at h; exact_mod_cast h
    calc (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ))
        ≤ ∑ _v ∈ Finset.range n, (p.N : ℤ) := Finset.sum_le_sum hpt
      _ = (n : ℤ) * p.N := by simp
  have hL3_ub : ((es.map fun e =>
      lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
      lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum : ℤ) ≤ 2 * (es.length : ℤ) * p.N := by
    have hnat : ∀ L : List (Fin n × Fin n),
        (L.map fun e => lcaLeafCount T (2 * e.1.val) (2 * e.2.val) +
          lcaLeafCount T (2 * e.1.val + 1) (2 * e.2.val + 1)).sum ≤ 2 * L.length * p.N := by
      intro L; induction L with
      | nil => simp
      | cons e L' ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := lcaLeafCount_le_length T (2 * e.1.val) (2 * e.2.val)
        have h2 := lcaLeafCount_le_length T (2 * e.1.val + 1) (2 * e.2.val + 1)
        have hstep : 2 * (L'.length + 1) * p.N = 2 * L'.length * p.N + 2 * p.N := by ring
        rw [hlen_T] at h1 h2; omega
    exact_mod_cast hnat es
  have hL2_target_le : 2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) ≤
      6 * (2 * (n : ℤ)) ^ 2 * p.N := by
    have hNdef : (p.N : ℤ) = (p.P : ℤ) + 2 * n := by simp [p, mkParams]
    have hdiff : 6 * (2 * (n : ℤ)) ^ 2 * ((p.P : ℤ) + 2 * n) -
        2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) =
        32 * (n : ℤ) ^ 3 + 18 * (n : ℤ) ^ 2 * p.P + 4 * n := by ring
    have hpos : (0 : ℤ) ≤ 32 * (n : ℤ) ^ 3 + 18 * (n : ℤ) ^ 2 * p.P + 4 * n := by positivity
    rw [hNdef]; linarith only [hdiff, hpos]
  have hW1_big : (p.W2 : ℤ) * (2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P)) +
      12 * (es.length : ℤ) * p.N < 6 * (p.W1 : ℤ) := by
    have hW1def : (p.W1 : ℤ) = (p.W2 : ℤ) * (2 * (n : ℤ)) ^ 2 * p.N +
        2 * (es.length : ℤ) * p.N + 1 := by simp [p, mkParams]
    have hW2pos : (0 : ℤ) ≤ p.W2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hL2_target_le hW2pos
    linarith only [hW1def, hmul]
  -- STEP 1: Layer 0 MUST be unbroken (`IsUnbrokenIn C0 T`)
  have hC0_unb : IsUnbrokenIn C0 T := by
    by_contra hnot
    have hex := hC0_lb_raw.2.2 hnot
    have hex_z : 2 * ((p.P : ℤ) ^ 3 - p.P) + 6 ≤ 3 * (subsetCliqueDoubleCost T C0 : ℤ) := by
      zify [hPle] at hex; exact hex
    have h0mul : (p.W1 : ℤ) * (2 * ((p.P : ℤ) ^ 3 - p.P) + 6) ≤
        (p.W1 : ℤ) * (3 * (subsetCliqueDoubleCost T C0 : ℤ)) :=
      mul_le_mul_of_nonneg_left hex_z (by positivity)
    have h1mul : 6 * (p.W1 : ℤ) * (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) ≤
        6 * (p.W1 : ℤ) * ((n : ℤ) * p.N) :=
      mul_le_mul_of_nonneg_left hL1_ub (by positivity)
    have h2mul : (0 : ℤ) ≤ 3 * (p.W2 : ℤ) * (subsetCliqueDoubleCost T V1 : ℤ) := by positivity
    have hkpos : (0 : ℤ) ≤ 12 * (k : ℤ) * p.N := by positivity
    linarith only [hle_z, h0mul, h1mul, h2mul, hW1_big, hL3_ub, hkpos]
  -- STEP 2: Layer 1 MUST achieve equality (`lcaLeafCount T (2v) (2v+1) = p.N` for every `v < n`)
  have hL1_eq : ∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ) = (n : ℤ) * p.N := by
    by_contra hne
    have hlt : (∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) + 1 ≤
        (n : ℤ) * p.N := by omega
    have h0mul : (p.W1 : ℤ) * (2 * ((p.P : ℤ) ^ 3 - p.P)) ≤
        (p.W1 : ℤ) * (3 * (subsetCliqueDoubleCost T C0 : ℤ)) :=
      mul_le_mul_of_nonneg_left hL0_lb (by positivity)
    have h1mul : 6 * (p.W1 : ℤ) * ((∑ v ∈ Finset.range n, (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ)) + 1) ≤
        6 * (p.W1 : ℤ) * ((n : ℤ) * p.N) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    have h2mul : (0 : ℤ) ≤ 3 * (p.W2 : ℤ) * (subsetCliqueDoubleCost T V1 : ℤ) := by positivity
    have hkpos : (0 : ℤ) ≤ 12 * (k : ℤ) * p.N := by positivity
    linarith only [hle_z, h0mul, h1mul, h2mul, hW1_big, hL3_ub, hkpos]
  have hL1_each : ∀ v < n, lcaLeafCount T (2 * v) (2 * v + 1) = p.N := by
    intro v hvn
    by_contra hne
    have hle := lcaLeafCount_le_length T (2 * v) (2 * v + 1); rw [hlen_T] at hle
    have hlt : (lcaLeafCount T (2 * v) (2 * v + 1) : ℤ) < p.N := by omega
    have hsum_lt : (∑ u ∈ Finset.range n, (lcaLeafCount T (2 * u) (2 * u + 1) : ℤ)) <
        ∑ _u ∈ Finset.range n, (p.N : ℤ) := by
      refine Finset.sum_lt_sum (fun u _ => ?_) ⟨v, Finset.mem_range.mpr hvn, hlt⟩
      have h := lcaLeafCount_le_length T (2 * u) (2 * u + 1); rw [hlen_T] at h; exact_mod_cast h
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    linarith only [hsum_lt, hL1_eq]
  cases T with
  | leaf a =>
    simp only [Dendrogram.leaves, List.length_singleton] at hlen_T
    have : 4 ≤ p.N := by simp [p, mkParams]; omega
    omega
  | node L R =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndL, hndR, hdisj_LR⟩ := hnd
    have hdisj_mem : ∀ x ∈ L.leaves, x ∉ R.leaves := fun x hx hr => hdisj_LR x hx x hr rfl
    have hpair_cross : ∀ v < n,
        (2 * v ∈ L.leaves ∧ 2 * v + 1 ∈ R.leaves) ∨
        (2 * v ∈ R.leaves ∧ 2 * v + 1 ∈ L.leaves) := by
      intro v hvn
      have hEq := hL1_each v hvn
      have hm0 : 2 * v ∈ L.leaves ∨ 2 * v ∈ R.leaves :=
        List.mem_append.mp ((hmem_T (2 * v)).mpr (by simp [p, mkParams]; omega))
      have hm1 : 2 * v + 1 ∈ L.leaves ∨ 2 * v + 1 ∈ R.leaves :=
        List.mem_append.mp ((hmem_T (2 * v + 1)).mpr (by simp [p, mkParams]; omega))
      rcases hm0 with h0L | h0R <;> rcases hm1 with h1L | h1R
      · have hle := lcaLeafCount_le_length L (2 * v) (2 * v + 1)
        have hRpos := R.leaves_length_pos
        have hlen : L.leaves.length + R.leaves.length = p.N := by
          simpa [Dendrogram.leaves] using hlen_T
        have hlca : lcaLeafCount (.node L R) (2 * v) (2 * v + 1) = lcaLeafCount L (2 * v) (2 * v + 1) := by
          simp [lcaLeafCount, h0L, h1L]
        omega
      · exact Or.inl ⟨h0L, h1R⟩
      · exact Or.inr ⟨h0R, h1L⟩
      · have hnL0 : 2 * v ∉ L.leaves := fun h => hdisj_mem _ h h0R
        have hle := lcaLeafCount_le_length R (2 * v) (2 * v + 1)
        have hLpos := L.leaves_length_pos
        have hlen : L.leaves.length + R.leaves.length = p.N := by
          simpa [Dendrogram.leaves] using hlen_T
        have hlca : lcaLeafCount (.node L R) (2 * v) (2 * v + 1) = lcaLeafCount R (2 * v) (2 * v + 1) := by
          simp [lcaLeafCount, hnL0, h0R, h1R]
        omega
    let VL : Finset ℕ := V1.filter (· ∈ L.leaves)
    let VR : Finset ℕ := V1.filter (· ∈ R.leaves)
    have hdisj_VLR : Disjoint VL VR := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      exact hdisj_mem x (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
    have hunion_VLR : VL ∪ VR = V1 := by
      ext x; simp only [VL, VR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases List.mem_append.mp (hV1_sub x hx) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hVL_card : VL.card = n := by
      let gL : ℕ → ℕ := fun v => if 2 * v ∈ L.leaves then 2 * v else 2 * v + 1
      have heq : VL = (Finset.range n).image gL := by
        ext x
        simp only [VL, V1, Finset.mem_filter, Finset.mem_range, Finset.mem_image, gL]
        constructor
        · rintro ⟨hx, hxL⟩
          refine ⟨x / 2, by omega, ?_⟩
          rcases hpair_cross (x / 2) (by omega) with ⟨h0L, h1R⟩ | ⟨h0R, h1L⟩
          · simp only [h0L, ↓reduceIte]
            by_cases hp2 : x % 2 = 0
            · omega
            · have hx1 : x = 2 * (x / 2) + 1 := by omega
              exact absurd (hx1 ▸ h1R) (hdisj_mem x hxL)
          · have hn0L : 2 * (x / 2) ∉ L.leaves := fun h => hdisj_mem _ h h0R
            simp only [hn0L, ↓reduceIte]
            by_cases hp2 : x % 2 = 0
            · have hx0 : x = 2 * (x / 2) := by omega
              exact absurd (hx0 ▸ h0R) (hdisj_mem x hxL)
            · omega
        · rintro ⟨v, hv, rfl⟩
          rcases hpair_cross v hv with ⟨h0L, _⟩ | ⟨h0R, h1L⟩
          · simp only [h0L, ↓reduceIte]; exact ⟨by omega, trivial⟩
          · have hn0L : 2 * v ∉ L.leaves := fun h => hdisj_mem _ h h0R
            simp only [hn0L, ↓reduceIte]; exact ⟨by omega, h1L⟩
      rw [heq, Finset.card_image_of_injOn]
      · exact Finset.card_range n
      · intro a _ b _ h; dsimp only [gL] at h
        split_ifs at h <;> omega
    have hVR_card : VR.card = n := by
      have htot : VL.card + VR.card = 2 * n := by
        rw [← Finset.card_union_of_disjoint hdisj_VLR, hunion_VLR, hV1_card]
      omega
    have hV1_decomp : subsetCliqueDoubleCost (.node L R) V1 =
        subsetCliqueDoubleCost L VL + subsetCliqueDoubleCost R VR + 2 * n * n * p.N := by
      unfold subsetCliqueDoubleCost
      rw [← hunion_VLR, sum_offDiag_disjUnion VL VR hdisj_VLR]
      have hLL : (∑ q ∈ VL.offDiag, lcaLeafCount (.node L R) q.1 q.2) =
          ∑ q ∈ VL.offDiag, lcaLeafCount L q.1 q.2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_offDiag.mp hq
        simp [lcaLeafCount, (Finset.mem_filter.mp hq'.1).2, (Finset.mem_filter.mp hq'.2.1).2]
      have hRR : (∑ q ∈ VR.offDiag, lcaLeafCount (.node L R) q.1 q.2) =
          ∑ q ∈ VR.offDiag, lcaLeafCount R q.1 q.2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_offDiag.mp hq
        have h1 : q.1 ∉ L.leaves := fun h => hdisj_mem _ h (Finset.mem_filter.mp hq'.1).2
        simp [lcaLeafCount, h1, (Finset.mem_filter.mp hq'.1).2, (Finset.mem_filter.mp hq'.2.1).2]
      have hLR : (∑ a ∈ VL, ∑ b ∈ VR, lcaLeafCount (.node L R) a b) = n * n * p.N := by
        have hpt : ∀ a ∈ VL, ∀ b ∈ VR, lcaLeafCount (.node L R) a b = p.N := by
          intro a ha b hb
          have haL := (Finset.mem_filter.mp ha).2
          have hbR := (Finset.mem_filter.mp hb).2
          have hnbL : b ∉ L.leaves := fun h => hdisj_mem _ h hbR
          have hnaR : a ∉ R.leaves := hdisj_mem _ haL
          unfold lcaLeafCount; simp only [hnbL, hnaR, and_false, false_and, ↓reduceIte]
          exact hlen_T
        calc (∑ a ∈ VL, ∑ b ∈ VR, lcaLeafCount (.node L R) a b)
            = ∑ a ∈ VL, ∑ _b ∈ VR, p.N :=
                Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpt a ha b hb
          _ = n * n * p.N := by simp [Finset.sum_const, smul_eq_mul, hVL_card, hVR_card]; ring
      have hRL : (∑ b ∈ VR, ∑ a ∈ VL, lcaLeafCount (.node L R) b a) = n * n * p.N := by
        rw [Finset.sum_comm]
        have : (∑ a ∈ VL, ∑ b ∈ VR, lcaLeafCount (.node L R) b a) =
            ∑ a ∈ VL, ∑ b ∈ VR, lcaLeafCount (.node L R) a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => lcaLeafCount_comm _ b a
        rw [this, hLR]
      rw [hLL, hRR, hLR, hRL]; ring
    -- STEP 3: BOTH `VL` in `L` and `VR` in `R` MUST be unbroken!
    have hVL_lb := subset_clique_lower_bound L hndL VL (fun x hx => (Finset.mem_filter.mp hx).2)
    have hVR_lb := subset_clique_lower_bound R hndR VR (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [hVL_card] at hVL_lb
    rw [hVR_card] at hVR_lb
    have hnle : n ≤ n ^ 3 := nat_le_cube n
    have hN_eq : (p.N : ℤ) = (p.P : ℤ) + 2 * n := by simp [p, mkParams]
    have hV1_z : (subsetCliqueDoubleCost (.node L R) V1 : ℤ) =
        (subsetCliqueDoubleCost L VL : ℤ) + (subsetCliqueDoubleCost R VR : ℤ) +
          2 * (n : ℤ) * n * p.N := by exact_mod_cast hV1_decomp
    have hcube_z : 2 * ((n : ℤ) ^ 3 - n) + 2 * ((n : ℤ) ^ 3 - n) + 6 * (n : ℤ) * n * p.N =
        2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) := by rw [hN_eq]; ring
    have hL2_exact_lb : 2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) ≤
        3 * (subsetCliqueDoubleCost (.node L R) V1 : ℤ) := by
      have h1 : 2 * ((n : ℤ) ^ 3 - n) ≤ 3 * (subsetCliqueDoubleCost L VL : ℤ) := by
        have := hVL_lb.1; zify [hnle] at this; exact this
      have h2 : 2 * ((n : ℤ) ^ 3 - n) ≤ 3 * (subsetCliqueDoubleCost R VR : ℤ) := by
        have := hVR_lb.1; zify [hnle] at this; exact this
      linarith only [h1, h2, hV1_z, hcube_z]
    have hVL_unb : IsUnbrokenIn VL L := by
      by_contra hnot
      have hex := hVL_lb.2.2 hnot
      have h1 : 2 * ((n : ℤ) ^ 3 - n) + 6 ≤ 3 * (subsetCliqueDoubleCost L VL : ℤ) := by
        zify [hnle] at hex; exact hex
      have h2 : 2 * ((n : ℤ) ^ 3 - n) ≤ 3 * (subsetCliqueDoubleCost R VR : ℤ) := by
        have := hVR_lb.1; zify [hnle] at this; exact this
      have hL2_ex : 2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) + 6 ≤
          3 * (subsetCliqueDoubleCost (.node L R) V1 : ℤ) := by
        linarith only [h1, h2, hV1_z, hcube_z]
      have h0mul := mul_le_mul_of_nonneg_left hL0_lb (show (0 : ℤ) ≤ p.W1 by positivity)
      have h2mul := mul_le_mul_of_nonneg_left hL2_ex (show (0 : ℤ) ≤ p.W2 by positivity)
      have hW2def : (p.W2 : ℤ) = 2 * (es.length : ℤ) * p.N + 1 := by simp [p, mkParams]
      have hkpos : (0 : ℤ) ≤ 12 * (k : ℤ) * p.N := by positivity
      rw [hL1_eq] at hle_z
      linarith only [hle_z, h0mul, h2mul, hW2def, hL3_ub, hkpos]
    have hVR_unb : IsUnbrokenIn VR R := by
      by_contra hnot
      have hex := hVR_lb.2.2 hnot
      have h1 : 2 * ((n : ℤ) ^ 3 - n) ≤ 3 * (subsetCliqueDoubleCost L VL : ℤ) := by
        have := hVL_lb.1; zify [hnle] at this; exact this
      have h2 : 2 * ((n : ℤ) ^ 3 - n) + 6 ≤ 3 * (subsetCliqueDoubleCost R VR : ℤ) := by
        zify [hnle] at hex; exact hex
      have hL2_ex : 2 * ((2 * (n : ℤ)) ^ 3 - 2 * n + 3 * (n : ℤ) ^ 2 * p.P) + 6 ≤
          3 * (subsetCliqueDoubleCost (.node L R) V1 : ℤ) := by
        linarith only [h1, h2, hV1_z, hcube_z]
      have h0mul := mul_le_mul_of_nonneg_left hL0_lb (show (0 : ℤ) ≤ p.W1 by positivity)
      have h2mul := mul_le_mul_of_nonneg_left hL2_ex (show (0 : ℤ) ≤ p.W2 by positivity)
      have hW2def : (p.W2 : ℤ) = 2 * (es.length : ℤ) * p.N + 1 := by simp [p, mkParams]
      have hkpos : (0 : ℤ) ≤ 12 * (k : ℤ) * p.N := by positivity
      rw [hL1_eq] at hle_z
      linarith only [hle_z, h0mul, h2mul, hW2def, hL3_ub, hkpos]
    -- STEP 4: Extract `f(v) := decide (2 * v ∈ L.leaves)` and bound Layer 3!
    let f : Fin n → Bool := fun v => decide (2 * v.val ∈ L.leaves)
    refine ⟨f, ?_⟩
    have hL3_ge : 2 * (k : ℤ) * p.N ≤ ((es.map fun e =>
        lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) +
        lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1)).sum : ℤ) := by
      have h0mul := mul_le_mul_of_nonneg_left hL0_lb (show (0 : ℤ) ≤ p.W1 by positivity)
      have h2mul := mul_le_mul_of_nonneg_left hL2_exact_lb (show (0 : ℤ) ≤ p.W2 by positivity)
      rw [hL1_eq] at hle_z
      linarith only [hle_z, h0mul, h2mul]
    have hedge_ub : ∀ e ∈ es,
        lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) +
          lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1) ≤
        if (f e.1 != f e.2) then 2 * p.N else 2 * n := by
      intro e _
      cases hcut_e : (f e.1 != f e.2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfeq : f e.1 = f e.2 := by
          cases hf1 : f e.1 <;> cases hf2 : f e.2 <;> simp [hf1, hf2] at hcut_e ⊢
        rcases hpair_cross e.1.val e.1.isLt with ⟨h10L, h11R⟩ | ⟨h10R, h11L⟩ <;>
          rcases hpair_cross e.2.val e.2.isLt with ⟨h20L, h21R⟩ | ⟨h20R, h21L⟩
        · have hb0 : lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) ≤ n := by
            have heq : lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) =
                lcaLeafCount L (2 * e.1.val) (2 * e.2.val) := by simp [lcaLeafCount, h10L, h20L]
            calc lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val)
                = lcaLeafCount L (2 * e.1.val) (2 * e.2.val) := heq
              _ ≤ VL.card := lcaLeafCount_le_card_of_isUnbrokenIn L hndL VL hVL_unb
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.1.isLt; omega), h10L⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.2.isLt; omega), h20L⟩)
                  h10L h20L
              _ = n := hVL_card
          have hb1 : lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1) ≤ n := by
            have hnL : 2 * e.1.val + 1 ∉ L.leaves := fun h => hdisj_mem _ h h11R
            have heq : lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1) =
                lcaLeafCount R (2 * e.1.val + 1) (2 * e.2.val + 1) := by
              simp [lcaLeafCount, hnL, h11R, h21R]
            calc lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1)
                = lcaLeafCount R (2 * e.1.val + 1) (2 * e.2.val + 1) := heq
              _ ≤ VR.card := lcaLeafCount_le_card_of_isUnbrokenIn R hndR VR hVR_unb
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.1.isLt; omega), h11R⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.2.isLt; omega), h21R⟩)
                  h11R h21R
              _ = n := hVR_card
          omega
        · have hf1 : f e.1 = true := decide_eq_true h10L
          have hf2 : f e.2 = false := decide_eq_false (fun h => hdisj_mem _ h h20R)
          rw [hf1, hf2] at hfeq; cases hfeq
        · have hf1 : f e.1 = false := decide_eq_false (fun h => hdisj_mem _ h h10R)
          have hf2 : f e.2 = true := decide_eq_true h20L
          rw [hf1, hf2] at hfeq; cases hfeq
        · have hb0 : lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) ≤ n := by
            have hnL : 2 * e.1.val ∉ L.leaves := fun h => hdisj_mem _ h h10R
            have heq : lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) =
                lcaLeafCount R (2 * e.1.val) (2 * e.2.val) := by
              simp [lcaLeafCount, hnL, h10R, h20R]
            calc lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val)
                = lcaLeafCount R (2 * e.1.val) (2 * e.2.val) := heq
              _ ≤ VR.card := lcaLeafCount_le_card_of_isUnbrokenIn R hndR VR hVR_unb
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.1.isLt; omega), h10R⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.2.isLt; omega), h20R⟩)
                  h10R h20R
              _ = n := hVR_card
          have hb1 : lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1) ≤ n := by
            have heq : lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1) =
                lcaLeafCount L (2 * e.1.val + 1) (2 * e.2.val + 1) := by
              simp [lcaLeafCount, h11L, h21L]
            calc lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1)
                = lcaLeafCount L (2 * e.1.val + 1) (2 * e.2.val + 1) := heq
              _ ≤ VL.card := lcaLeafCount_le_card_of_isUnbrokenIn L hndL VL hVL_unb
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.1.isLt; omega), h11L⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := e.2.isLt; omega), h21L⟩)
                  h11L h21L
              _ = n := hVL_card
          omega
      · simp only [↓reduceIte]
        have h1 := lcaLeafCount_le_length (.node L R) (2 * e.1.val) (2 * e.2.val)
        have h2 := lcaLeafCount_le_length (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1)
        rw [hlen_T] at h1 h2; omega
    have hsum_ub : ∀ (L' : List (Fin n × Fin n)),
        (∀ e ∈ L', lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) +
          lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1) ≤
          if (f e.1 != f e.2) then 2 * p.N else 2 * n) →
        (L'.map fun e => lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) +
          lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1)).sum ≤
          (L'.filter fun e => f e.1 != f e.2).length * (2 * p.N) + L'.length * (2 * n) := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons e es' ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        have he := hL' e List.mem_cons_self
        have ih' := ih (fun x hx => hL' x (List.mem_cons_of_mem e hx))
        have hlen_step : (es'.length + 1) * (2 * n) = es'.length * (2 * n) + 2 * n := by ring
        cases hfe : (f e.1 != f e.2)
        · simp only [hfe, Bool.false_eq_true, ↓reduceIte] at he ⊢
          omega
        · simp only [hfe, ↓reduceIte] at he ⊢
          rw [List.length_cons]
          have hfilt_step : ((es'.filter fun e => f e.1 != f e.2).length + 1) * (2 * p.N) =
              (es'.filter fun e => f e.1 != f e.2).length * (2 * p.N) + 2 * p.N := by ring
          omega
    have htot_ub := hsum_ub es hedge_ub
    have htot_ub_z : ((es.map fun e =>
        lcaLeafCount (.node L R) (2 * e.1.val) (2 * e.2.val) +
        lcaLeafCount (.node L R) (2 * e.1.val + 1) (2 * e.2.val + 1)).sum : ℤ) ≤
        ((es.filter fun e => f e.1 != f e.2).length : ℤ) * (2 * p.N) +
          (es.length : ℤ) * (2 * n) := by exact_mod_cast htot_ub
    have hN_gt : (es.length : ℤ) * (2 * n) < 2 * (p.N : ℤ) := by
      have hNdef : (p.N : ℤ) = 2 * (es.length : ℤ) * n + 2 + 2 * n := by simp [p, mkParams]
      linarith only [hNdef, show (0 : ℤ) ≤ n by positivity]
    by_contra hlt_cut
    have hge1 : ((es.filter fun e => f e.1 != f e.2).length : ℤ) + 1 ≤ (k : ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_right hge1 (show (0 : ℤ) ≤ 2 * p.N by positivity)
    linarith only [hL3_ge, htot_ub_z, hN_gt, hmul]

/-- **Main `SIMPLE MAX-CUT → DasguptaHierarchicalClustering` Reduction Theorem
(`reduceMaxCutToDasgupta_iff`):**
For every `n ≥ 1`, every duplicate-free strictly ordered edge list `es` on `Fin n`, and every
cut target `k ≤ es.length`, `es` admits a bipartition cutting at least `k` edges if and only if
`reduceMaxCutToDasgupta es k` is `DasguptaHierarchicalClusteringFeasible`. -/
theorem reduceMaxCutToDasgupta_iff {n : ℕ} (hn : 1 ≤ n)
    (es : List (Fin n × Fin n)) (hsorted : ∀ e ∈ es, e.1.val < e.2.val) (hnodup : es.Nodup)
    (k : ℕ) (hk : k ≤ es.length) :
    (∃ f : Fin n → Bool, k ≤ (es.filter fun e => f e.1 != f e.2).length) ↔
      DasguptaHierarchicalClusteringFeasible (reduceMaxCutToDasgupta es k) :=
  ⟨fun ⟨f, hcut⟩ => reduceMaxCutToDasgupta_forward hn es hsorted hnodup k hk f hcut,
   reduceMaxCutToDasgupta_backward hn es hsorted hnodup k hk⟩

/-! ## Section 5: End-to-End `3-SAT → DasguptaHierarchicalClusteringWanted` Discharge -/

/-- Complete polynomial-time reduction `GJS3SAT n → DasguptaHierarchicalClusteringInstance`,
composing `3-SAT → MAX-2SAT` (`GJS '76`), `MAX-2SAT → SIMPLE MAX-CUT` (`GJS '76`), and
`SIMPLE MAX-CUT → DasguptaHierarchicalClustering` (`reduceMaxCutToDasgupta`). -/
def reduce3SATToDasgupta {n : ℕ} (φ : GJS3SAT n) : DasguptaHierarchicalClusteringInstance :=
  let ψ := threeSATToMax2SAT φ
  reduceMaxCutToDasgupta (max2SATCutEdges ψ) (max2SATToCutTarget ψ (7 * φ.length))

/-- Helper: exact edge count of `max2SATCutEdges ψ` (`(N + 1) * B^2 + 5 * ψ.length`). -/
theorem max2SATCutEdges_length {N : ℕ} (ψ : GJS2SAT N) :
    (max2SATCutEdges ψ).length = (N + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length := by
  have hflat : ∀ {α β : Type} (L : List α) (g : α → List β) (c : ℕ),
      (∀ x ∈ L, (g x).length = c) → (L.flatMap g).length = L.length * c := by
    intro α β L g c hc
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, hc x List.mem_cons_self,
        ih (fun y hy => hc y (List.mem_cons_of_mem x hy)), List.length_cons]
      ring
  unfold max2SATCutEdges
  rw [List.length_append]
  have h1 : ((List.finRange (N + 1)).flatMap (cutBicliqueEdges ψ)).length =
      (N + 1) * (max2SATCutBlock ψ) ^ 2 := by
    rw [hflat (List.finRange (N + 1)) (cutBicliqueEdges ψ) ((max2SATCutBlock ψ) ^ 2)]
    · rw [List.length_finRange]
    · intro idx _
      unfold cutBicliqueEdges
      rw [hflat (List.finRange (max2SATCutBlock ψ)) _ (max2SATCutBlock ψ)]
      · rw [List.length_finRange]; ring
      · intro r _; simp
  have h2 : ((List.finRange ψ.length).flatMap (cutClauseEdges ψ)).length = 5 * ψ.length := by
    rw [hflat (List.finRange ψ.length) (cutClauseEdges ψ) 5]
    · rw [List.length_finRange]; ring
    · intro j _; rfl
  rw [h1, h2]

/-- **Complete End-to-End Discharge of `atlas-lean` `DasguptaHierarchicalClusteringWanted.lean`
(`dasgupta16_3sat_np_complete_discharge`):**
For every `3-SAT` formula `φ : GJS3SAT n`:
1. `reduce3SATToDasgupta φ` is `WellFormed`;
2. `IsSat3SAT φ ↔ DasguptaHierarchicalClusteringFeasible (reduce3SATToDasgupta φ)`;
3. Every feasible tree is verifiable by the computable polynomial-time `NP` verifier
   `verifyDasguptaBool`;
4. The vertex count of `reduce3SATToDasgupta φ` is explicitly polynomially bounded in `n` and
   `φ.length`. -/
theorem dasgupta16_3sat_np_complete_discharge {n : ℕ} (φ : GJS3SAT n) :
    WellFormed (reduce3SATToDasgupta φ) ∧
    (IsSat3SAT φ ↔ DasguptaHierarchicalClusteringFeasible (reduce3SATToDasgupta φ)) ∧
    (∀ T : Dendrogram ℕ, verifyDasguptaBool (reduce3SATToDasgupta φ) T = true ↔
      WellFormed (reduce3SATToDasgupta φ) ∧
      T.leaves.Perm (List.range (reduce3SATToDasgupta φ).1) ∧
      cost (reduce3SATToDasgupta φ) T ≤ (reduce3SATToDasgupta φ).2.2) ∧
    ((reduce3SATToDasgupta φ).1 ≤ 4 * (n + φ.length + 2) ^ 2 * (50 * φ.length + 2) ^ 3 + 10) := by
  let ψ := threeSATToMax2SAT φ
  have hψ_len : ψ.length = 10 * φ.length := by
    unfold ψ threeSATToMax2SAT
    have hflat : ∀ (L : List (Fin φ.length)) (g : Fin φ.length → GJS2SAT (n + φ.length)),
        (∀ x ∈ L, (g x).length = 10) → (L.flatMap g).length = 10 * L.length := by
      intro L g hg; induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, hg x List.mem_cons_self,
          ih (fun y hy => hg y (List.mem_cons_of_mem x hy)), List.length_cons]
        ring
    rw [hflat (List.finRange φ.length) _ (fun _ _ => rfl), List.length_finRange]
  have hVpos : 1 ≤ max2SATToCutVerts ψ := by
    unfold max2SATToCutVerts max2SATCutBlock
    have : 1 ≤ (2 + 2 * (n + φ.length)) * (5 * ψ.length + 1) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  have hsn := max2SATCutEdges_sorted_nodup ψ
  have hk_le : max2SATToCutTarget ψ (7 * φ.length) ≤ (max2SATCutEdges ψ).length := by
    rw [max2SATCutEdges_length ψ]
    unfold max2SATToCutTarget
    omega
  have hmc_iff : HasSimpleMaxCut (max2SATToSimpleMaxCut ψ) (max2SATToCutTarget ψ (7 * φ.length)) ↔
      (∃ f : Fin (max2SATToCutVerts ψ) → Bool,
        max2SATToCutTarget ψ (7 * φ.length) ≤
          ((max2SATCutEdges ψ).filter fun e => f e.1 != f e.2).length) := by
    unfold HasSimpleMaxCut
    refine exists_congr fun f => ?_
    rw [max2SATToSimpleMaxCut, cutSize_of_sorted_nodup (max2SATCutEdges ψ) hsn.1 hsn.2 f]
  refine ⟨reduceMaxCutToDasgupta_wellFormed _ _, ?_, fun T => verifyDasguptaBool_eq_true_iff _ T, ?_⟩
  · calc IsSat3SAT φ
        ↔ HasMax2SAT ψ (7 * φ.length) := threeSATToMax2SAT_iff φ
      _ ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut ψ) (max2SATToCutTarget ψ (7 * φ.length)) :=
            max2SATToSimpleMaxCut_iff ψ (7 * φ.length)
      _ ↔ (∃ f : Fin (max2SATToCutVerts ψ) → Bool,
            max2SATToCutTarget ψ (7 * φ.length) ≤
              ((max2SATCutEdges ψ).filter fun e => f e.1 != f e.2).length) := hmc_iff
      _ ↔ DasguptaHierarchicalClusteringFeasible (reduce3SATToDasgupta φ) :=
            reduceMaxCutToDasgupta_iff hVpos (max2SATCutEdges ψ) hsn.1 hsn.2 _ hk_le
  · -- Polynomial vertex-count bound
    unfold reduce3SATToDasgupta reduceMaxCutToDasgupta mkParams
    dsimp only
    rw [max2SATCutEdges_length ψ]
    have hB : max2SATCutBlock ψ = 50 * φ.length + 1 := by
      unfold max2SATCutBlock; omega
    have hV : max2SATToCutVerts ψ ≤ 2 * (n + φ.length + 2) * (50 * φ.length + 2) := by
      unfold max2SATToCutVerts
      rw [hB, hψ_len]
      nlinarith
    have hE_slack : (n + φ.length + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length + 1 ≤
        (n + φ.length + 2) * (50 * φ.length + 2) ^ 2 := by
      rw [hB, hψ_len]
      nlinarith
    have hmul2 : (2 * ((n + φ.length + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length) + 2) *
        max2SATToCutVerts ψ ≤
        4 * (n + φ.length + 2) ^ 2 * (50 * φ.length + 2) ^ 3 := by
      calc (2 * ((n + φ.length + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length) + 2) *
              max2SATToCutVerts ψ
          = 2 * ((n + φ.length + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length + 1) *
              max2SATToCutVerts ψ := by ring
        _ ≤ 2 * ((n + φ.length + 2) * (50 * φ.length + 2) ^ 2) *
              (2 * (n + φ.length + 2) * (50 * φ.length + 2)) := by
            have := Nat.mul_le_mul hE_slack hV
            linarith
        _ = 4 * (n + φ.length + 2) ^ 2 * (50 * φ.length + 2) ^ 3 := by ring
    linarith

end PNP.Dasgupta16HierCostAndNPHardnessCore
