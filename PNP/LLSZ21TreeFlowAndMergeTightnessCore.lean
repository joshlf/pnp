/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21NearMinCutPhaseTransitionCore
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Relation

/-!
# LLSZ '21 Module 2A: Faithful Tree Representation, Path-Sum Independence, & Tree-Flow Realizability

This module formalizes Section 5 of Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang,
*On the Cut Dimension of a Graph*, 36th Computational Complexity Conference (CCC 2021), LIPIcs
Vol. 200, Art. 15, pp. 15:1–15:35 (`https://doi.org/10.4230/LIPIcs.CCC.2021.15`;
arXiv:2011.05085, `https://doi.org/10.48550/arXiv.2011.05085`), completely eliminating all
textbook/external black-boxes (`Proposition 23` and `Theorem 30` inlined from first principles):

1. **Inlined Hasse-Diagram Faithful Tree Representation (`Section 1`, `Prop 23`, `Lem 24`, `Cor 25`):**
   - Defines `Arborescence`, ancestor reachability, undirected path edges `pathEdges`, and
     `TreeRep`; constructs the Hasse arborescence on `insert Finset.univ 𝒢` for any proper laminar
     family `𝒢`, proving faithfulness (`|E(T)| = |𝒢|`), binary internal-node structure for maximal
     cross-free beaches (`Lemma 24`), and exact cardinality `|𝒢| = 2n - 3` (`Corollary 25`).
2. **Repaired Path-Sum Linear Independence (`Section 2`, `Lemmas 26–27`):**
   - Formalizes `Lemma 26` with an explicit leaf-child guard for `n = 2` (fixing the `n = 2`
     assumption that the root's child is internal) and deduces `Lemma 27`: in any complete weighted
     graph, the characteristic vectors of any cross-free cut family are linearly independent.
3. **Tree-Flow Realizability & First Extremal Tightness Proof (`Section 3`, `Lem 29`, `Thms 30–31, 2`):**
   - Proves cross-free uniform-weight optimality (`Lemma 29`), inlines the 5-line complete-graph
     cross-freeness theorem (`Theorem 30`) directly from `Proposition 45`, proves `Theorem 31`
     (`w(e) = 2^{1 - z(e)}` realizes every maximal cross-free family `L` with `M(G) = L` and
     `cdim(G) = 2n - 3`), and instantiates it on the caterpillar cross-free family (`Theorem 2`).

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21TreeFlowAndMergeTightnessCore

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21NearMinCutPhaseTransitionCore

/-! ## Section 1: Arborescences & Inlined Hasse Tree Representation (`Prop 23`, `Lem 24`, `Cor 25`) -/

/-- Rooted arborescence on a finite vertex type `V`, encoded by its root, parent map, and
strictly decreasing depth to the root (`Definitions 20–21`). -/
structure Arborescence (V : Type) [Fintype V] [DecidableEq V] where
  -- Unique root node of the arborescence.
  root : V
  -- Parent pointer (with `parent root = root`).
  parent : V → V
  -- Root is a fixed point of `parent`.
  parent_root : parent root = root
  -- Tree depth from the root (`depth root = 0`).
  depth : V → ℕ
  -- Depth of root is zero.
  depth_root : depth root = 0
  -- Every non-root node has depth strictly one larger than its parent.
  depth_parent : ∀ v : V, v ≠ root → depth (parent v) + 1 = depth v

/-- Non-root vertices of an arborescence `T`, canonically indexing the directed edges
`e = (T.parent v, v)` of `T`. -/
abbrev NonRoot {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) : Type :=
  { v : V // v ≠ T.root }

/-- Outgoing children `δ⁺(u)` of node `u` in arborescence `T`. -/
def children {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u : V) : Finset V :=
  Finset.univ.filter fun v => v ≠ T.root ∧ T.parent v = u

/-- A node `u` is a leaf of `T` iff it has no children. -/
def IsLeaf {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u : V) : Prop :=
  children T u = ∅

/-- Decidability instance for `IsLeaf`. -/
instance instDecidableIsLeaf {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u : V) :
    Decidable (IsLeaf T u) :=
  inferInstanceAs (Decidable (children T u = ∅))

/-- A node `u` is internal iff `u ≠ T.root` and `u` has at least one child. -/
def IsInternal {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u : V) : Prop :=
  u ≠ T.root ∧ (children T u).Nonempty

/-- Decidability instance for `IsInternal`. -/
instance instDecidableIsInternal {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    (u : V) : Decidable (IsInternal T u) :=
  inferInstanceAs (Decidable (u ≠ T.root ∧ (children T u).Nonempty))

/-- Ancestor relation in an arborescence: `u` is an ancestor of `v` iff iterating `T.parent`
`k ≤ T.depth v` times from `v` reaches `u`. -/
def isAncestor {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u v : V) : Prop :=
  ∃ k ∈ Finset.range (T.depth v + 1), (T.parent^[k]) v = u

/-- Decidability instance for `isAncestor`. -/
instance instDecidableIsAncestor {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    (u v : V) : Decidable (isAncestor T u v) :=
  inferInstanceAs (Decidable (∃ k ∈ Finset.range (T.depth v + 1), (T.parent^[k]) v = u))

/-- Iterating `T.parent` strictly lowers depth by `k` until reaching `T.root`. -/
theorem iter_parent_depth_eq {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) :
    ∀ (k : ℕ) (v : V), k ≤ T.depth v → T.depth ((T.parent^[k]) v) + k = T.depth v
  | 0, v, _ => by simp
  | k + 1, v, hk => by
      have hv_ne : v ≠ T.root := by
        intro h; rw [h, T.depth_root] at hk; omega
      have hdp := T.depth_parent v hv_ne
      rw [Function.iterate_succ_apply]
      have ih := iter_parent_depth_eq T k (T.parent v) (by omega)
      omega

/-- Every node `v` reaches `T.root` in `T.depth v` parent steps. -/
theorem iter_parent_depth_eq_root {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    (v : V) : (T.parent^[T.depth v]) v = T.root := by
  have hd := iter_parent_depth_eq T (T.depth v) v le_rfl
  by_contra hne
  have := T.depth_parent _ hne
  omega

/-- Reflexivity of `isAncestor`. -/
theorem isAncestor_refl {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (v : V) :
    isAncestor T v v :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩

/-- `T.root` is an ancestor of every vertex `v`. -/
theorem isAncestor_root {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (v : V) :
    isAncestor T T.root v :=
  ⟨T.depth v, Finset.mem_range.mpr (Nat.lt_succ_self _), iter_parent_depth_eq_root T v⟩

/-- If `isAncestor T u v`, then `T.depth u ≤ T.depth v`, with equality iff `u = v`. -/
theorem isAncestor_depth_le {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {u v : V} (h : isAncestor T u v) :
    T.depth u ≤ T.depth v ∧ (T.depth u = T.depth v → u = v) := by
  obtain ⟨k, hk, hku⟩ := h
  have hkle : k ≤ T.depth v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd := iter_parent_depth_eq T k v hkle
  rw [hku] at hd
  refine ⟨by omega, fun heq => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  exact hku.symm

/-- `u` is a proper ancestor of `v` iff `u` is an ancestor of `T.parent v` (for `v ≠ T.root`). -/
theorem isAncestor_iff_eq_or_parent {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {u v : V} (hv : v ≠ T.root) :
    isAncestor T u v ↔ u = v ∨ isAncestor T u (T.parent v) := by
  have hdp := T.depth_parent v hv
  constructor
  · rintro ⟨k, hk, hku⟩
    cases k with
    | zero => exact Or.inl hku.symm
    | succ k' =>
        right
        have hk' : k' < T.depth (T.parent v) + 1 := by
          have := Finset.mem_range.mp hk; omega
        rw [Function.iterate_succ_apply] at hku
        exact ⟨k', Finset.mem_range.mpr hk', hku⟩
  · rintro (rfl | ⟨k, hk, hku⟩)
    · exact isAncestor_refl T u
    · refine ⟨k + 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ?_⟩
      rw [Function.iterate_succ_apply]
      exact hku

/-- Transitivity of `isAncestor`. -/
theorem isAncestor_trans {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {u v w : V} (huv : isAncestor T u v) (hvw : isAncestor T v w) :
    isAncestor T u w := by
  obtain ⟨k₁, hk₁, h1⟩ := huv
  obtain ⟨k₂, hk₂, h2⟩ := hvw
  have h1le : k₁ ≤ T.depth v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have h2le : k₂ ≤ T.depth w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  have hd2 := iter_parent_depth_eq T k₂ w h2le
  rw [h2] at hd2
  refine ⟨k₁ + k₂, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Function.iterate_add_apply, h2, h1]

/-- Antisymmetry of `isAncestor`. -/
theorem isAncestor_antisymm {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {u v : V} (huv : isAncestor T u v) (hvu : isAncestor T v u) : u = v := by
  have h1 := isAncestor_depth_le T huv
  have h2 := isAncestor_depth_le T hvu
  exact h1.2 (le_antisymm h1.1 h2.1)

/-- If `u` and `v` are both ancestors of `w`, then one is an ancestor of the other. -/
theorem isAncestor_total_of_common_desc {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {u v w : V} (hu : isAncestor T u w) (hv : isAncestor T v w) :
    isAncestor T u v ∨ isAncestor T v u := by
  obtain ⟨k₁, hk₁, h1⟩ := hu
  obtain ⟨k₂, hk₂, h2⟩ := hv
  have h1le : k₁ ≤ T.depth w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have h2le : k₂ ≤ T.depth w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
  rcases le_total k₁ k₂ with hle | hle
  · right
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd1 := iter_parent_depth_eq T k₁ w h1le
    rw [h1] at hd1
    refine ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← h1, ← Function.iterate_add_apply, show d + k₁ = k₂ by omega, h2]
  · left
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd2 := iter_parent_depth_eq T k₂ w h2le
    rw [h2] at hd2
    refine ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← h2, ← Function.iterate_add_apply, show d + k₂ = k₁ by omega, h1]

/-- Subtree of `T` rooted at `u`: all vertices having `u` as an ancestor. -/
def subtree {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u : V) : Finset V :=
  Finset.univ.filter fun v => isAncestor T u v

/-- Distinct children of the same node have disjoint subtrees. -/
theorem subtree_disjoint_of_children {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {p u v : V} (hu : u ∈ children T p) (hv : v ∈ children T p) (hne : u ≠ v) :
    Disjoint (subtree T u) (subtree T v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have hau : isAncestor T u w := (Finset.mem_filter.mp hwu).2
  have hav : isAncestor T v w := (Finset.mem_filter.mp hwv).2
  have hdu : T.depth p + 1 = T.depth u := by
    have := Finset.mem_filter.mp hu
    rw [← this.2.2]; exact T.depth_parent u this.2.1
  have hdv : T.depth p + 1 = T.depth v := by
    have := Finset.mem_filter.mp hv
    rw [← this.2.2]; exact T.depth_parent v this.2.1
  rcases isAncestor_total_of_common_desc T hau hav with h | h
  · exact hne ((isAncestor_depth_le T h).2 (by omega))
  · exact hne ((isAncestor_depth_le T h).2 (by omega)).symm

/-- Every vertex in `subtree T u` is either `u` itself or lies in `subtree T c` for some child
`c ∈ children T u`. -/
theorem subtree_decomp_children {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    (u : V) :
    subtree T u = insert u ((children T u).biUnion (subtree T)) := by
  ext w
  simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_biUnion]
  constructor
  · intro haw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      obtain ⟨k, hk, hku⟩ := haw
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0; exact hwu (by simpa using hku)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      let c := (T.parent^[k']) w
      have hkle : k' + 1 ≤ T.depth w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdc : T.depth c + k' = T.depth w := iter_parent_depth_eq T k' w (by omega)
      have hc_ne : c ≠ T.root := by
        intro hcr; rw [hcr, T.depth_root] at hdc; omega
      have hpc : T.parent c = u := by
        dsimp only [c]; rw [← Function.iterate_succ_apply' T.parent k' w]; exact hku
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_ne, hpc⟩,
        ⟨k', Finset.mem_range.mpr (by omega), rfl⟩⟩
  · rintro (rfl | ⟨c, hc, hcw⟩)
    · exact isAncestor_refl T w
    · have hcf := Finset.mem_filter.mp hc
      have huc : isAncestor T u c :=
        (isAncestor_iff_eq_or_parent T hcf.2.1).mpr (Or.inr (hcf.2.2 ▸ isAncestor_refl T u))
      exact isAncestor_trans T huc hcw

/-- Every vertex `u` has a leaf descendant in `subtree T u`. -/
theorem exists_leaf_in_subtree {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) :
    ∀ (k : ℕ) (u : V), (subtree T u).card = k → ∃ x ∈ subtree T u, IsLeaf T x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro u hcard
      by_cases hl : IsLeaf T u
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, isAncestor_refl T u⟩, hl⟩
      · unfold IsLeaf at hl
        obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hl
        have hsub : subtree T c ⊂ subtree T u := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, isAncestor_refl T u⟩, ?_⟩
            intro hmem
            have hau : isAncestor T c u := (Finset.mem_filter.mp hmem).2
            have hcf := Finset.mem_filter.mp hc
            have hdu : T.depth u + 1 = T.depth c := by
              rw [← hcf.2.2]; exact T.depth_parent c hcf.2.1
            have := (isAncestor_depth_le T hau).1
            omega
          · intro x hx
            rw [subtree_decomp_children]
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)
        have hlt : (subtree T c).card < k := hcard ▸ Finset.card_lt_card hsub
        obtain ⟨x, hxc, hxl⟩ := ih _ hlt c rfl
        exact ⟨x, hsub.subset hxc, hxl⟩

/-- Undirected path edges between nodes `u` and `v` in arborescence `T`: the symmetric difference
of the root-to-`u` and root-to-`v` edge sets. -/
def pathEdges {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u v : V) :
    Finset (NonRoot T) :=
  Finset.univ.filter fun e => isAncestor T e.val u ≠ isAncestor T e.val v

/-- `pathEdges T u v` is symmetric in `u` and `v`. -/
theorem pathEdges_comm {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u v : V) :
    pathEdges T u v = pathEdges T v u := by
  ext e
  simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- `pathEdges T u u = ∅`. -/
@[simp] theorem pathEdges_self {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V) (u : V) :
    pathEdges T u u = ∅ := by
  ext e; simp [pathEdges]

/-- If `a` is an ancestor of `b`, then `pathEdges T a b` consists of all edges strictly below `a`
and above `b`. -/
theorem pathEdges_of_ancestor {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {a b : V} (hab : isAncestor T a b) :
    pathEdges T a b = Finset.univ.filter fun e : NonRoot T =>
      isAncestor T e.val b ∧ ¬isAncestor T e.val a := by
  ext e
  simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hne
    by_cases hea : isAncestor T e.val a
    · exact False.elim (hne (propext ⟨fun _ => isAncestor_trans T hea hab, fun _ => hea⟩))
    · by_cases heb : isAncestor T e.val b
      · exact ⟨heb, hea⟩
      · exact False.elim (hne (by simp [hea, heb]))
  · rintro ⟨heb, hea⟩
    simp [hea, heb]

/-- Path splitting across a tree edge `(p, v)` (`v ≠ T.root`, `p = T.parent v`): for any `x` inside
`subtree T v` and any `y` outside `subtree T v`, `pathEdges T x y` is the disjoint union of
`{⟨v, hv⟩}`, `pathEdges T v x`, and `pathEdges T p y`. -/
theorem pathEdges_split_edge {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {v : V} (hv : v ≠ T.root) {x y : V}
    (hx : isAncestor T v x) (hy : ¬isAncestor T v y) :
    pathEdges T x y =
      insert ⟨v, hv⟩ (pathEdges T v x ∪ pathEdges T (T.parent v) y) ∧
      (⟨v, hv⟩ : NonRoot T) ∉ pathEdges T v x ∧
      (⟨v, hv⟩ : NonRoot T) ∉ pathEdges T (T.parent v) y ∧
      Disjoint (pathEdges T v x) (pathEdges T (T.parent v) y) := by
  have hnot1 : (⟨v, hv⟩ : NonRoot T) ∉ pathEdges T v x := by
    rw [pathEdges_of_ancestor T hx]
    simp [isAncestor_refl]
  have hnot2 : (⟨v, hv⟩ : NonRoot T) ∉ pathEdges T (T.parent v) y := by
    simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    have hnot_vp : ¬isAncestor T v (T.parent v) := by
      intro h; have := (isAncestor_depth_le T h).1; have := T.depth_parent v hv; omega
    simp [hnot_vp, hy]
  have hdisj : Disjoint (pathEdges T v x) (pathEdges T (T.parent v) y) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [pathEdges_of_ancestor T hx] at he1
    have he1' := (Finset.mem_filter.mp he1).2
    have hve : isAncestor T v e.val := by
      rcases isAncestor_total_of_common_desc T hx he1'.1 with h | h
      · exact h
      · exact False.elim (he1'.2 h)
    have hnot_ey : ¬isAncestor T e.val y := fun hey => hy (isAncestor_trans T hve hey)
    have hnot_ep : ¬isAncestor T e.val (T.parent v) := by
      intro hep
      have h1 := (isAncestor_depth_le T hve).1
      have h2 := (isAncestor_depth_le T hep).1
      have h3 := T.depth_parent v hv
      omega
    have he2' := (Finset.mem_filter.mp he2).2
    exact he2' (by simp [hnot_ep, hnot_ey])
  refine ⟨?_, hnot1, hnot2, hdisj⟩
  ext e
  rw [Finset.mem_insert, Finset.mem_union, pathEdges_of_ancestor T hx]
  simp only [pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hanc_vp : ∀ w : V, isAncestor T w v → w ≠ v → isAncestor T w (T.parent v) := fun w h hne =>
    ((isAncestor_iff_eq_or_parent T hv).mp h).resolve_left hne
  by_cases hev : e = ⟨v, hv⟩
  · subst hev
    simp [hx, hy]
  · have hev' : e.val ≠ v := fun h => hev (Subtype.ext h)
    simp only [hev, false_or]
    by_cases hex : isAncestor T e.val x
    · rcases isAncestor_total_of_common_desc T hx hex with hve | hev_anc
      · have hnot_ev : ¬isAncestor T e.val v := fun h => hev' (isAncestor_antisymm T h hve)
        have hnot_ey : ¬isAncestor T e.val y := fun hey => hy (isAncestor_trans T hve hey)
        simp [hex, hnot_ev, hnot_ey]
      · have hep : isAncestor T e.val (T.parent v) := hanc_vp e.val hev_anc hev'
        simp [hex, hev_anc, hep]
    · have hnot_ev : ¬isAncestor T e.val v := fun h => hex (isAncestor_trans T h hx)
      have hnot_ep : ¬isAncestor T e.val (T.parent v) := fun hep =>
        hnot_ev ((isAncestor_iff_eq_or_parent T hv).mpr (Or.inr hep))
      simp [hex, hnot_ep]

/-- Path splitting across two distinct children `u, v ∈ children T p` of a common parent `p`:
for any `x ∈ subtree T u` and `y ∈ subtree T v`, `pathEdges T x y` is the pairwise disjoint union
of `{⟨u, hu⟩}`, `{⟨v, hv⟩}`, `pathEdges T u x`, and `pathEdges T v y`. -/
theorem pathEdges_split_siblings {V : Type} [Fintype V] [DecidableEq V] (T : Arborescence V)
    {p u v : V} (hu : u ∈ children T p) (hv : v ∈ children T p) (huv : u ≠ v)
    {x y : V} (hx : isAncestor T u x) (hy : isAncestor T v y) :
    let hu_ne : u ≠ T.root := (Finset.mem_filter.mp hu).2.1
    let hv_ne : v ≠ T.root := (Finset.mem_filter.mp hv).2.1
    pathEdges T x y =
      insert ⟨u, hu_ne⟩ (insert ⟨v, hv_ne⟩ (pathEdges T u x ∪ pathEdges T v y)) ∧
      (⟨u, hu_ne⟩ : NonRoot T) ≠ ⟨v, hv_ne⟩ ∧
      (⟨u, hu_ne⟩ : NonRoot T) ∉ pathEdges T u x ∧
      (⟨u, hu_ne⟩ : NonRoot T) ∉ pathEdges T v y ∧
      (⟨v, hv_ne⟩ : NonRoot T) ∉ pathEdges T u x ∧
      (⟨v, hv_ne⟩ : NonRoot T) ∉ pathEdges T v y ∧
      Disjoint (pathEdges T u x) (pathEdges T v y) := by
  intro hu_ne hv_ne
  have hpu : T.parent u = p := (Finset.mem_filter.mp hu).2.2
  have hpv : T.parent v = p := (Finset.mem_filter.mp hv).2.2
  have hnot_uy : ¬isAncestor T u y := fun huy =>
    Finset.disjoint_left.mp (subtree_disjoint_of_children T hu hv huv)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  have hnot_vx : ¬isAncestor T v x := fun hvx =>
    Finset.disjoint_left.mp (subtree_disjoint_of_children T hu hv huv)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩)
  have hsp1 := pathEdges_split_edge T hu_ne hx hnot_uy
  rw [hpu] at hsp1
  have hnot_vp : ¬isAncestor T v p := by
    intro h; have := (isAncestor_depth_le T h).1; have := T.depth_parent v hv_ne; rw [hpv] at this
    omega
  have hsp2 := pathEdges_split_edge T hv_ne hy hnot_vp
  rw [hpv, pathEdges_self, Finset.union_empty] at hsp2
  have hpy : pathEdges T p y = insert ⟨v, hv_ne⟩ (pathEdges T v y) := by
    rw [pathEdges_comm, hsp2.1]
  have hne_nr : (⟨u, hu_ne⟩ : NonRoot T) ≠ ⟨v, hv_ne⟩ := fun h => huv (congrArg Subtype.val h)
  have h1 : pathEdges T x y =
      insert ⟨u, hu_ne⟩ (insert ⟨v, hv_ne⟩ (pathEdges T u x ∪ pathEdges T v y)) := by
    rw [hsp1.1, hpy, Finset.union_insert]
  have hu_nvy : (⟨u, hu_ne⟩ : NonRoot T) ∉ pathEdges T v y := fun h =>
    hsp1.2.2.1 (hpy.symm ▸ Finset.mem_insert_of_mem h)
  have hv_nux : (⟨v, hv_ne⟩ : NonRoot T) ∉ pathEdges T u x := fun h =>
    Finset.disjoint_left.mp hsp1.2.2.2 h (hpy.symm ▸ Finset.mem_insert_self _ _)
  have hdisj : Disjoint (pathEdges T u x) (pathEdges T v y) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact Finset.disjoint_left.mp hsp1.2.2.2 he1 (hpy.symm ▸ Finset.mem_insert_of_mem he2)
  exact ⟨h1, hne_nr, hsp1.2.1, hu_nvy, hv_nux, hsp2.2.1, hdisj⟩

/-- Tree representation `(T, ϕ)` of a set family on `Fin n` (`Definition 22`). -/
structure TreeRep (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] where
  -- Underlying arborescence.
  T : Arborescence V
  -- Vertex labeling `ϕ : Fin n → V`.
  label : Fin n → V

/-- Set `S_e = {i : Fin n | e.val is an ancestor of label i}` represented by edge `e` of `R`. -/
def TreeRep.edgeSet {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (R : TreeRep n V)
    (e : NonRoot R.T) : Finset (Fin n) :=
  Finset.univ.filter fun i => isAncestor R.T e.val (R.label i)

/-- Family `ℱ(T, ϕ) = {S_e : e ∈ E(T)}` represented by `R`. -/
def TreeRep.family {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (R : TreeRep n V) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image R.edgeSet

/-- A tree representation `R` is faithful iff distinct edges represent distinct sets
(`|ℱ(T, ϕ)| = |E(T)|`). -/
def TreeRep.IsFaithful {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (R : TreeRep n V) : Prop :=
  R.family.card = Fintype.card (NonRoot R.T)

/-- Vertex type for the Hasse-diagram tree representation of a laminar family `𝒢`: `insert univ 𝒢`. -/
abbrev HasseNode {n : ℕ} (𝒢 : Finset (Finset (Fin n))) : Type :=
  { S : Finset (Fin n) // S ∈ insert Finset.univ 𝒢 }

/-- Strict supersets of `X` in `insert univ 𝒢`. -/
def hasseSupersets {n : ℕ} (𝒢 : Finset (Finset (Fin n))) (X : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (insert Finset.univ 𝒢).filter fun Y => X ⊂ Y

/-- Any two elements of `insert univ 𝒢` containing a common nonempty subset (or common point)
are comparable by inclusion whenever `𝒢` is laminar. -/
theorem hasse_comparable_of_inter_nonempty {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hlam : IsLaminar 𝒢) {A B : Finset (Fin n)}
    (hA : A ∈ insert Finset.univ 𝒢) (hB : B ∈ insert Finset.univ 𝒢)
    (hne : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  rcases Finset.mem_insert.mp hA with rfl | hAG
  · exact Or.inr (Finset.subset_univ B)
  · rcases Finset.mem_insert.mp hB with rfl | hBG
    · exact Or.inl (Finset.subset_univ A)
    · rcases not_setsOverlap_iff.mp (hlam A hAG B hBG) with hdisj | hsub | hsub
      · exact False.elim (Finset.not_disjoint_iff_nonempty_inter.mpr hne hdisj)
      · exact Or.inl hsub
      · exact Or.inr hsub

/-- Unique minimum-cardinality (equivalently inclusion-minimal) member of a nonempty family of
sets in `insert univ 𝒢` that all share a common nonempty subset. -/
theorem exists_unique_min_in_hasse {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hlam : IsLaminar 𝒢) {S : Finset (Finset (Fin n))} (hSsub : S ⊆ insert Finset.univ 𝒢)
    (hSne : S.Nonempty) (hcom : ∃ x : Fin n, ∀ Y ∈ S, x ∈ Y) :
    ∃ M ∈ S, ∀ Y ∈ S, M ⊆ Y := by
  obtain ⟨M, hMS, hMmin⟩ := Finset.exists_min_image S Finset.card hSne
  obtain ⟨x, hx⟩ := hcom
  refine ⟨M, hMS, fun Y hYS => ?_⟩
  rcases hasse_comparable_of_inter_nonempty hlam (hSsub hMS) (hSsub hYS)
      ⟨x, Finset.mem_inter.mpr ⟨hx M hMS, hx Y hYS⟩⟩ with hMY | hYM
  · exact hMY
  · have hle := hMmin Y hYS
    exact (Finset.eq_of_subset_of_card_le hYM hle) ▸ Finset.Subset.refl M

/-- Hasse parent of a node `X : HasseNode 𝒢`: the unique inclusion-minimal strict superset of `X`
in `insert univ 𝒢` (or `univ` if `X = univ`). -/
noncomputable def hasseParent {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hprop : IsProperOn Finset.univ 𝒢) (hlam : IsLaminar 𝒢)
    (X : HasseNode 𝒢) : HasseNode 𝒢 :=
  if hU : X.val = Finset.univ then ⟨Finset.univ, Finset.mem_insert_self _ _⟩
  else
    have hXG : X.val ∈ 𝒢 := (Finset.mem_insert.mp X.property).resolve_left hU
    have hne_sup : (hasseSupersets 𝒢 X.val).Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hU⟩⟩⟩
    have hcom : ∃ x : Fin n, ∀ Y ∈ hasseSupersets 𝒢 X.val, x ∈ Y := by
      obtain ⟨x, hx⟩ := (hprop X.val hXG).2.1
      exact ⟨x, fun Y hY => (Finset.mem_filter.mp hY).2.subset hx⟩
    let h := exists_unique_min_in_hasse hlam (Finset.filter_subset _ _) hne_sup hcom
    ⟨Classical.choose h, (Finset.mem_filter.mp (Classical.choose_spec h).1).1⟩

/-- Defining characterization of `hasseParent`: for `X ≠ univ`, `X ⊂ hasseParent X`, and every
strict superset `Y` of `X` in `insert univ 𝒢` satisfies `hasseParent X ⊆ Y`. -/
theorem hasseParent_spec {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hprop : IsProperOn Finset.univ 𝒢) (hlam : IsLaminar 𝒢)
    {X : HasseNode 𝒢} (hU : X.val ≠ Finset.univ) :
    X.val ⊂ (hasseParent hprop hlam X).val ∧
      ∀ Y ∈ insert Finset.univ 𝒢, X.val ⊂ Y → (hasseParent hprop hlam X).val ⊆ Y := by
  unfold hasseParent
  simp only [hU, ↓reduceDIte]
  have hspec := Classical.choose_spec
    (exists_unique_min_in_hasse hlam (Finset.filter_subset _ _)
      (⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hU⟩⟩⟩ :
        (hasseSupersets 𝒢 X.val).Nonempty)
      (by
        have hXG : X.val ∈ 𝒢 := (Finset.mem_insert.mp X.property).resolve_left hU
        obtain ⟨x, hx⟩ := (hprop X.val hXG).2.1
        exact ⟨x, fun Y hY => (Finset.mem_filter.mp hY).2.subset hx⟩))
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun Y hY hXY => ?_⟩
  exact hspec.2 Y (Finset.mem_filter.mpr ⟨hY, hXY⟩)

/-- Hasse arborescence on `HasseNode 𝒢` for any proper laminar family `𝒢` on `Fin n`. -/
noncomputable def hasseArborescence {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hprop : IsProperOn Finset.univ 𝒢) (hlam : IsLaminar 𝒢) :
    Arborescence (HasseNode 𝒢) where
  root := ⟨Finset.univ, Finset.mem_insert_self _ _⟩
  parent := hasseParent hprop hlam
  parent_root := by
    unfold hasseParent
    simp
  depth X := (hasseSupersets 𝒢 X.val).card
  depth_root := by
    have hempty : hasseSupersets 𝒢 (Finset.univ : Finset (Fin n)) = ∅ := by
      ext Y
      simp only [hasseSupersets, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hss
      exact hss.ne (Finset.eq_univ_iff_forall.mpr fun x => hss.subset (Finset.mem_univ x)).symm
    simp [hempty]
  depth_parent X hne := by
    have hU : X.val ≠ Finset.univ := fun h => hne (Subtype.ext h)
    obtain ⟨hXP, hPmin⟩ := hasseParent_spec hprop hlam hU
    have hsplit : hasseSupersets 𝒢 X.val =
        insert (hasseParent hprop hlam X).val (hasseSupersets 𝒢 (hasseParent hprop hlam X).val) := by
      ext Y
      rw [Finset.mem_insert]
      simp only [hasseSupersets, Finset.mem_filter]
      constructor
      · rintro ⟨hY, hXY⟩
        have hPY : (hasseParent hprop hlam X).val ⊆ Y := hPmin Y hY hXY
        by_cases heq : Y = (hasseParent hprop hlam X).val
        · exact Or.inl heq
        · exact Or.inr ⟨hY, Finset.ssubset_iff_subset_ne.mpr ⟨hPY, Ne.symm heq⟩⟩
      · rintro (rfl | ⟨hY, hPY⟩)
        · exact ⟨(hasseParent hprop hlam X).property, hXP⟩
        · exact ⟨hY, lt_trans hXP hPY⟩
    have hnotmem : (hasseParent hprop hlam X).val ∉
        hasseSupersets 𝒢 (hasseParent hprop hlam X).val := by
      simp [hasseSupersets]
    rw [hsplit, Finset.card_insert_of_notMem hnotmem]

/-- In `hasseArborescence`, `isAncestor Y X` holds iff `X.val ⊆ Y.val`. -/
theorem hasse_isAncestor_iff_subset {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hprop : IsProperOn Finset.univ 𝒢) (hlam : IsLaminar 𝒢)
    (Y X : HasseNode 𝒢) :
    isAncestor (hasseArborescence hprop hlam) Y X ↔ X.val ⊆ Y.val := by
  let T := hasseArborescence hprop hlam
  constructor
  · intro h
    obtain ⟨k, hk, hku⟩ := h
    have hkle : k ≤ T.depth X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hiter : ∀ (m : ℕ) (Z : HasseNode 𝒢), Z.val ⊆ ((T.parent^[m]) Z).val := by
      intro m
      induction m with
      | zero => intro Z; exact Finset.Subset.refl _
      | succ m ih =>
          intro Z
          rw [Function.iterate_succ_apply]
          have hstep : Z.val ⊆ (T.parent Z).val := by
            by_cases hU : Z.val = Finset.univ
            · have : Z = T.root := Subtype.ext hU
              rw [this, T.parent_root]
            · exact (hasseParent_spec hprop hlam hU).1.subset
          exact hstep.trans (ih (T.parent Z))
    rw [← hku]
    exact hiter k X
  · intro hsub
    have haux : ∀ (d : ℕ) (Z : HasseNode 𝒢),
        T.depth Z = d → Z.val ⊆ Y.val → isAncestor T Y Z := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro Z hZd hZY
          by_cases heq : Z = Y
          · subst heq; exact isAncestor_refl T Z
          · have hZne_root : Z ≠ T.root := by
              intro hZr
              have hZU : Z.val = Finset.univ := congrArg Subtype.val hZr
              apply heq; apply Subtype.ext
              rw [hZU] at hZY ⊢
              exact (Finset.eq_univ_iff_forall.mpr fun x => hZY (Finset.mem_univ x)).symm
            have hZneU : Z.val ≠ Finset.univ := fun h => hZne_root (Subtype.ext h)
            have hZltY : Z.val ⊂ Y.val :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hZY, fun h => heq (Subtype.ext h)⟩
            have hPY : (T.parent Z).val ⊆ Y.val :=
              (hasseParent_spec hprop hlam hZneU).2 Y.val Y.property hZltY
            have hdp : T.depth (T.parent Z) < d := by
              have := T.depth_parent Z hZne_root; omega
            exact (isAncestor_iff_eq_or_parent T hZne_root).mpr
              (Or.inr (ih _ hdp (T.parent Z) rfl hPY))
    exact haux (T.depth X) X rfl hsub

/-- Canonical Hasse label map sending each vertex `v : Fin n` to the unique inclusion-minimal
element of `insert univ 𝒢` containing `v`. -/
noncomputable def hasseLabel {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hlam : IsLaminar 𝒢) (v : Fin n) : HasseNode 𝒢 :=
  let S := (insert Finset.univ 𝒢).filter fun Y => v ∈ Y
  have hSne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _, Finset.mem_univ v⟩⟩
  have hcom : ∃ x : Fin n, ∀ Y ∈ S, x ∈ Y := ⟨v, fun _ hY => (Finset.mem_filter.mp hY).2⟩
  let h := exists_unique_min_in_hasse hlam (Finset.filter_subset _ _) hSne hcom
  ⟨Classical.choose h, (Finset.mem_filter.mp (Classical.choose_spec h).1).1⟩

/-- Defining property of `hasseLabel`: `v ∈ (hasseLabel hlam v).val`, and for every
`Y ∈ insert univ 𝒢`, `v ∈ Y ↔ (hasseLabel hlam v).val ⊆ Y`. -/
theorem hasseLabel_subset_iff {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hlam : IsLaminar 𝒢) (v : Fin n) {Y : Finset (Fin n)} (hY : Y ∈ insert Finset.univ 𝒢) :
    (hasseLabel hlam v).val ⊆ Y ↔ v ∈ Y := by
  unfold hasseLabel
  have hspec := Classical.choose_spec
    (exists_unique_min_in_hasse hlam (Finset.filter_subset _ _)
      (⟨Finset.univ, Finset.mem_filter.mpr
        ⟨Finset.mem_insert_self _ _, Finset.mem_univ v⟩⟩ :
        ((insert Finset.univ 𝒢).filter fun Y => v ∈ Y).Nonempty)
      ⟨v, fun _ hY => (Finset.mem_filter.mp hY).2⟩)
  have hv_mem : v ∈ Classical.choose _ := (Finset.mem_filter.mp hspec.1).2
  constructor
  · intro hsub; exact hsub hv_mem
  · intro hvY; exact hspec.2 Y (Finset.mem_filter.mpr ⟨hY, hvY⟩)

/-- Complete Hasse-diagram `TreeRep` of a proper laminar family `𝒢` on `Fin n`. -/
noncomputable def hasseTreeRep {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hprop : IsProperOn Finset.univ 𝒢) (hlam : IsLaminar 𝒢) :
    TreeRep n (HasseNode 𝒢) where
  T := hasseArborescence hprop hlam
  label := hasseLabel hlam

/-- **Proposition 23 (Inlined Hasse-Diagram Faithful Tree Representation,
`prop23_hasse_faithful_tree_rep`):** For every proper laminar family `𝒢` on `Fin n`,
`hasseTreeRep hprop hlam` is a faithful tree representation of `𝒢` in which each non-root edge
`e : NonRoot T` represents literally the set `e.val.val ∈ 𝒢`. -/
theorem prop23_hasse_faithful_tree_rep {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (hprop : IsProperOn Finset.univ 𝒢) (hlam : IsLaminar 𝒢) :
    let R := hasseTreeRep hprop hlam
    (∀ e : NonRoot R.T, R.edgeSet e = e.val.val) ∧
      R.family = 𝒢 ∧
      R.IsFaithful := by
  intro R
  have hedge : ∀ e : NonRoot R.T, R.edgeSet e = e.val.val := by
    intro e
    ext v
    simp only [TreeRep.edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, R, hasseTreeRep]
    rw [hasse_isAncestor_iff_subset hprop hlam, hasseLabel_subset_iff hlam v e.val.property]
  have hfam : R.family = 𝒢 := by
    ext X
    simp only [TreeRep.family, Finset.mem_image, Finset.mem_univ, true_and, hedge]
    constructor
    · rintro ⟨e, rfl⟩
      have hneU : e.val.val ≠ Finset.univ := fun h => e.property (Subtype.ext h)
      exact (Finset.mem_insert.mp e.val.property).resolve_left hneU
    · intro hXG
      have hneU : X ≠ Finset.univ := (hprop X hXG).2.2
      exact ⟨⟨⟨X, Finset.mem_insert_of_mem hXG⟩, fun h => hneU (congrArg Subtype.val h)⟩, rfl⟩
  have hfaith : R.IsFaithful := by
    unfold TreeRep.IsFaithful TreeRep.family
    rw [Finset.card_image_of_injective _ (fun e₁ e₂ heq => by
      rw [hedge e₁, hedge e₂] at heq
      exact Subtype.ext (Subtype.ext heq)), Finset.card_univ]
  exact ⟨hedge, hfam, hfaith⟩

/-- A beach `𝒢` on `Fin n` (`0 < n`) is a maximal cross-free beach iff it is proper, avoids `0`,
is laminar, and no proper `0`-avoiding set `X ∉ 𝒢` can be added while preserving laminarity. -/
def IsMaximalCrossFreeBeach {n : ℕ} (hn : 0 < n) (𝒢 : Finset (Finset (Fin n))) : Prop :=
  IsProperOn Finset.univ 𝒢 ∧
    (∀ X ∈ 𝒢, (⟨0, hn⟩ : Fin n) ∉ X) ∧
    IsLaminar 𝒢 ∧
    ∀ X : Finset (Fin n), IsNontrivialCut n X → (⟨0, hn⟩ : Fin n) ∉ X → X ∉ 𝒢 →
      (overlapSet 𝒢 X).Nonempty

/-- Every proper, `0`-avoiding laminar family `𝒢` on `Fin n` can be extended to a maximal
cross-free beach `𝒢' ⊇ 𝒢`. -/
theorem exists_maximalCrossFreeBeach_superset {n : ℕ} (hn : 0 < n)
    {𝒢 : Finset (Finset (Fin n))} (hprop : IsProperOn Finset.univ 𝒢)
    (h0 : ∀ X ∈ 𝒢, (⟨0, hn⟩ : Fin n) ∉ X) (hlam : IsLaminar 𝒢) :
    ∃ 𝒢' : Finset (Finset (Fin n)), 𝒢 ⊆ 𝒢' ∧ IsMaximalCrossFreeBeach hn 𝒢' := by
  let All := (nontrivialCuts n).filter fun X => (⟨0, hn⟩ : Fin n) ∉ X
  let Cands := All.powerset.filter fun ℋ => 𝒢 ⊆ ℋ ∧ IsLaminar ℋ
  have h𝒢All : 𝒢 ⊆ All := fun X hX =>
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ X, (hprop X hX).2⟩, h0 X hX⟩
  have hne : Cands.Nonempty :=
    ⟨𝒢, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h𝒢All, Finset.Subset.refl 𝒢, hlam⟩⟩
  obtain ⟨𝒢', h𝒢', hmax⟩ := Finset.exists_max_image Cands Finset.card hne
  have h𝒢'f := Finset.mem_filter.mp h𝒢'
  have h𝒢'All : 𝒢' ⊆ All := Finset.mem_powerset.mp h𝒢'f.1
  have hsub : 𝒢 ⊆ 𝒢' := h𝒢'f.2.1
  have hlam' : IsLaminar 𝒢' := h𝒢'f.2.2
  refine ⟨𝒢', hsub, ?_, ?_, hlam', ?_⟩
  · intro X hX
    have hXA := Finset.mem_filter.mp (h𝒢'All hX)
    have hnt := (Finset.mem_filter.mp hXA.1).2
    exact ⟨Finset.subset_univ X, hnt.1, hnt.2⟩
  · intro X hX; exact (Finset.mem_filter.mp (h𝒢'All hX)).2
  · intro X hnt h0X hnot
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hlam_ins : IsLaminar (insert X 𝒢') := by
      intro A hA B hB hov
      rcases Finset.mem_insert.mp hA with rfl | hAG <;>
        rcases Finset.mem_insert.mp hB with rfl | hBG
      · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl (Finset.Subset.refl _)))) hov
      · have hm : B ∈ overlapSet 𝒢' A := Finset.mem_filter.mpr ⟨hBG, hov⟩
        rw [hempty] at hm; simp at hm
      · have hm : A ∈ overlapSet 𝒢' B := Finset.mem_filter.mpr ⟨hAG, setsOverlap_comm.mp hov⟩
        rw [hempty] at hm; simp at hm
      · exact hlam' A hAG B hBG hov
    have hXAll : X ∈ All := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ X, hnt⟩, h0X⟩
    have hins : insert X 𝒢' ∈ Cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hXAll h𝒢'All),
        hsub.trans (Finset.subset_insert X 𝒢'), hlam_ins⟩
    have hle := hmax (insert X 𝒢') hins
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega

/-- **Lemma 24 (Tree Structure of Maximal Cross-Free Families,
`lemma24_maximal_crossFree_tree_structure`):** Let `𝒢` be a maximal cross-free beach on `Fin n`
(`n ≥ 2`) and `R = hasseTreeRep hprop hlam`. Then:
1. Every singleton `{i}` (`i ≠ 0`) and `Finset.univ.erase 0` belong to `𝒢`;
2. `R.label 0 = R.T.root`, and `R.T.root` has unique child `⟨Finset.univ.erase 0, _⟩`
   (`|children root| = 1`);
3. A node `v` is a leaf iff `v = R.label i` for some `i ≠ 0`, and `R.label` is injective on `Fin n`;
4. Every internal vertex `v` is unlabeled (`∀ i, R.label i ≠ v`) and has `|children v| = 2`. -/
theorem lemma24_maximal_crossFree_tree_structure {n : ℕ} (hn : 2 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hmax : IsMaximalCrossFreeBeach (by omega : 0 < n) 𝒢) :
    let hn0 : 0 < n := by omega
    let R := hasseTreeRep hmax.1 hmax.2.2.1
    (∀ i : Fin n, i ≠ ⟨0, hn0⟩ → ({i} : Finset (Fin n)) ∈ 𝒢) ∧
    Finset.univ.erase ⟨0, hn0⟩ ∈ 𝒢 ∧
    R.label ⟨0, hn0⟩ = R.T.root ∧
    (children R.T R.T.root).card = 1 ∧
    (∀ v : HasseNode 𝒢, IsLeaf R.T v ↔ ∃ i : Fin n, i ≠ ⟨0, hn0⟩ ∧ R.label i = v) ∧
    Function.Injective R.label ∧
    (∀ v : HasseNode 𝒢, IsInternal R.T v →
      (∀ i : Fin n, R.label i ≠ v) ∧ (children R.T v).card = 2) := by
  intro hn0 R
  have hprop := hmax.1
  have h0 := hmax.2.1
  have hlam := hmax.2.2.1
  have hmaxim := hmax.2.2.2
  have hsing : ∀ i : Fin n, i ≠ ⟨0, hn0⟩ → ({i} : Finset (Fin n)) ∈ 𝒢 := by
    intro i hi
    by_contra hnot
    have h0s : (⟨0, hn0⟩ : Fin n) ∉ ({i} : Finset (Fin n)) := by simp [hi.symm]
    obtain ⟨Y, hY⟩ := hmaxim {i} (isNontrivialCut_singleton hn i) h0s hnot
    have hov := (Finset.mem_filter.mp hY).2
    obtain ⟨a, ha⟩ := hov.1
    have hai : a = i := Finset.mem_singleton.mp (Finset.mem_inter.mp ha).1
    have hiY : i ∈ Y := hai ▸ (Finset.mem_inter.mp ha).2
    obtain ⟨b, hb⟩ := hov.2.1
    have hbi : b = i := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hb).1
    exact (Finset.mem_sdiff.mp hb).2 (hbi ▸ hiY)
  have hall0 : Finset.univ.erase ⟨0, hn0⟩ ∈ 𝒢 := by
    by_contra hnot
    have hnt : IsNontrivialCut n (Finset.univ.erase ⟨0, hn0⟩) := by
      refine ⟨⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; simp [Fin.ext_iff] at h,
        Finset.mem_univ _⟩⟩, fun heq => ?_⟩
      have hm : (⟨0, hn0⟩ : Fin n) ∈ Finset.univ.erase ⟨0, hn0⟩ := by rw [heq]; exact Finset.mem_univ _
      exact (Finset.mem_erase.mp hm).1 rfl
    obtain ⟨Y, hY⟩ := hmaxim _ hnt (Finset.notMem_erase _ _) hnot
    have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hY).1
    have hov := (Finset.mem_filter.mp hY).2
    obtain ⟨a, ha⟩ := hov.2.2
    have haY : a ∈ Y := (Finset.mem_sdiff.mp ha).1
    have ha0 : a = ⟨0, hn0⟩ := by
      have := (Finset.mem_sdiff.mp ha).2
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at this
      exact this
    exact h0 Y hYG (ha0 ▸ haY)
  have hlab0 : R.label ⟨0, hn0⟩ = R.T.root := by
    apply Subtype.ext
    have hmem : (R.label ⟨0, hn0⟩).val ∈ insert Finset.univ 𝒢 := (R.label ⟨0, hn0⟩).property
    rcases Finset.mem_insert.mp hmem with hU | hG
    · exact hU
    · exfalso
      have h0in : (⟨0, hn0⟩ : Fin n) ∈ (R.label ⟨0, hn0⟩).val :=
        (hasseLabel_subset_iff hlam ⟨0, hn0⟩ hmem).mp (Finset.Subset.refl _)
      exact h0 _ hG h0in
  have hlab_nz : ∀ i : Fin n, i ≠ ⟨0, hn0⟩ → (R.label i).val = {i} := by
    intro i hi
    apply Finset.Subset.antisymm
    · exact (hasseLabel_subset_iff hlam i (Finset.mem_insert_of_mem (hsing i hi))).mpr
        (Finset.mem_singleton_self i)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact (hasseLabel_subset_iff hlam i (R.label i).property).mp (Finset.Subset.refl _)
  have hroot_ch : children R.T R.T.root = {⟨Finset.univ.erase ⟨0, hn0⟩,
      Finset.mem_insert_of_mem hall0⟩} := by
    ext v
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hU0_ne : (⟨Finset.univ.erase ⟨0, hn0⟩, Finset.mem_insert_of_mem hall0⟩ : HasseNode 𝒢) ≠
        R.T.root := by
      intro h; have := congrArg Subtype.val h
      exact (hprop _ hall0).2.2 this
    constructor
    · rintro ⟨hvne, hpar⟩
      have hvU : v.val ≠ Finset.univ := fun h => hvne (Subtype.ext h)
      have hvG : v.val ∈ 𝒢 := (Finset.mem_insert.mp v.property).resolve_left hvU
      have hv_sub : v.val ⊆ Finset.univ.erase ⟨0, hn0⟩ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hx0 => h0 v.val hvG (hx0 ▸ hx), Finset.mem_univ x⟩
      by_contra hne
      have hv_ss : v.val ⊂ Finset.univ.erase ⟨0, hn0⟩ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hv_sub, fun h => hne (Subtype.ext h)⟩
      have hp_sub := (hasseParent_spec hprop hlam hvU).2 _ (Finset.mem_insert_of_mem hall0) hv_ss
      have hpU : (hasseParent hprop hlam v).val = Finset.univ := congrArg Subtype.val hpar
      rw [hpU] at hp_sub
      have h0in : (⟨0, hn0⟩ : Fin n) ∈ Finset.univ.erase ⟨0, hn0⟩ := hp_sub (Finset.mem_univ _)
      exact (Finset.mem_erase.mp h0in).1 rfl
    · rintro rfl
      refine ⟨hU0_ne, ?_⟩
      apply Subtype.ext
      have hspec := hasseParent_spec hprop hlam (fun h => hU0_ne (Subtype.ext h))
      rcases Finset.mem_insert.mp (hasseParent hprop hlam _).property with hU | hG
      · exact hU
      · exfalso
        let u0 : HasseNode 𝒢 := ⟨Finset.univ.erase ⟨0, hn0⟩, Finset.mem_insert_of_mem hall0⟩
        have hsub : (hasseParent hprop hlam u0).val ⊆ Finset.univ.erase ⟨0, hn0⟩ := by
          intro x hx
          refine Finset.mem_erase.mpr ⟨fun hx0 => ?_, Finset.mem_univ x⟩
          have h0in : (⟨0, hn0⟩ : Fin n) ∈ (hasseParent hprop hlam u0).val := hx0 ▸ hx
          exact h0 _ hG h0in
        exact not_lt.mpr (Finset.card_le_card hsub) (Finset.card_lt_card hspec.1)
  have hleaf_iff : ∀ v : HasseNode 𝒢, IsLeaf R.T v ↔ ∃ i : Fin n, i ≠ ⟨0, hn0⟩ ∧ R.label i = v := by
    intro v
    constructor
    · intro hl
      have hvne : v ≠ R.T.root := by
        intro h; rw [h] at hl; unfold IsLeaf at hl; rw [hroot_ch] at hl
        exact Finset.singleton_ne_empty _ hl
      have hvU : v.val ≠ Finset.univ := fun h => hvne (Subtype.ext h)
      have hvG : v.val ∈ 𝒢 := (Finset.mem_insert.mp v.property).resolve_left hvU
      obtain ⟨i, hi⟩ := (hprop v.val hvG).2.1
      have hi0 : i ≠ ⟨0, hn0⟩ := fun h => h0 v.val hvG (h ▸ hi)
      have hveq : v.val = {i} := by
        by_contra hne_s
        have hss : ({i} : Finset (Fin n)) ⊂ v.val :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, Ne.symm hne_s⟩
        let si : HasseNode 𝒢 := ⟨{i}, Finset.mem_insert_of_mem (hsing i hi0)⟩
        have hanc : isAncestor R.T v si :=
          (hasse_isAncestor_iff_subset hprop hlam v si).mpr hss.subset
        have hsi_ne : si ≠ v := fun h => hne_s (congrArg Subtype.val h).symm
        have hmem_st : si ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ si, hanc⟩
        rw [subtree_decomp_children R.T v, hl, Finset.biUnion_empty] at hmem_st
        exact hsi_ne (by simpa using hmem_st)
      exact ⟨i, hi0, Subtype.ext ((hlab_nz i hi0).trans hveq.symm)⟩
    · rintro ⟨i, hi0, rfl⟩
      unfold IsLeaf
      ext w
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hwne hpar
      have hwU : w.val ≠ Finset.univ := fun h => hwne (Subtype.ext h)
      have hwG : w.val ∈ 𝒢 := (Finset.mem_insert.mp w.property).resolve_left hwU
      have hss : w.val ⊂ (R.label i).val := by
        have h := (hasseParent_spec hprop hlam hwU).1
        rw [show (hasseParent hprop hlam w).val = (R.label i).val from congrArg Subtype.val hpar] at h
        exact h
      rw [hlab_nz i hi0] at hss
      have hc1 : 1 ≤ w.val.card := Finset.card_pos.mpr (hprop w.val hwG).2.1
      have hc2 : w.val.card < ({i} : Finset (Fin n)).card := Finset.card_lt_card hss
      rw [Finset.card_singleton] at hc2
      omega
  have hinj : Function.Injective R.label := by
    intro i j hij
    by_cases hi0 : i = ⟨0, hn0⟩ <;> by_cases hj0 : j = ⟨0, hn0⟩
    · exact hi0.trans hj0.symm
    · exfalso
      have h1 : (R.label i).val = Finset.univ := by rw [hi0, hlab0]; rfl
      have h2 : (R.label j).val = {j} := hlab_nz j hj0
      have h3 : (Finset.univ : Finset (Fin n)) = {j} := h1.symm.trans ((congrArg Subtype.val hij).trans h2)
      have hc := congrArg Finset.card h3
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
      omega
    · exfalso
      have h1 : (R.label j).val = Finset.univ := by rw [hj0, hlab0]; rfl
      have h2 : (R.label i).val = {i} := hlab_nz i hi0
      have h3 : (Finset.univ : Finset (Fin n)) = {i} :=
        h1.symm.trans ((congrArg Subtype.val hij.symm).trans h2)
      have hc := congrArg Finset.card h3
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
      omega
    · have h1 := hlab_nz i hi0
      have h2 := hlab_nz j hj0
      have h3 : ({i} : Finset (Fin n)) = {j} := h1.symm.trans ((congrArg Subtype.val hij).trans h2)
      exact Finset.singleton_injective h3
  have hint : ∀ v : HasseNode 𝒢, IsInternal R.T v →
      (∀ i : Fin n, R.label i ≠ v) ∧ (children R.T v).card = 2 := by
    intro v hv
    have hunlab : ∀ i : Fin n, R.label i ≠ v := by
      intro i hi
      by_cases hi0 : i = ⟨0, hn0⟩
      · exact hv.1 (hi.symm.trans (hi0 ▸ hlab0))
      · have hl : IsLeaf R.T v := (hleaf_iff v).mpr ⟨i, hi0, hi⟩
        unfold IsLeaf at hl
        exact hv.2.ne_empty hl
    refine ⟨hunlab, ?_⟩
    have hvU : v.val ≠ Finset.univ := fun h => hv.1 (Subtype.ext h)
    have hvG : v.val ∈ 𝒢 := (Finset.mem_insert.mp v.property).resolve_left hvU
    -- Every element of `v.val` belongs to some child of `v`.
    have hcover : v.val = (children R.T v).biUnion Subtype.val := by
      ext i
      simp only [Finset.mem_biUnion]
      constructor
      · intro hiv
        have hi0 : i ≠ ⟨0, hn0⟩ := fun h => h0 v.val hvG (h ▸ hiv)
        have hli_sub : (R.label i).val ⊆ v.val := by
          rw [hlab_nz i hi0]; exact Finset.singleton_subset_iff.mpr hiv
        have hanc : isAncestor R.T v (R.label i) :=
          (hasse_isAncestor_iff_subset hprop hlam v (R.label i)).mpr hli_sub
        have hmem_st : R.label i ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc⟩
        rw [subtree_decomp_children, Finset.mem_insert] at hmem_st
        rcases hmem_st with hli_v | hbi
        · exact False.elim (hunlab i hli_v)
        · obtain ⟨c, hc, hlic⟩ := Finset.mem_biUnion.mp hbi
          have hsub : (R.label i).val ⊆ c.val :=
            (hasse_isAncestor_iff_subset hprop hlam c (R.label i)).mp (Finset.mem_filter.mp hlic).2
          exact ⟨c, hc, hsub (by rw [hlab_nz i hi0]; exact Finset.mem_singleton_self i)⟩
      · rintro ⟨c, hc, hic⟩
        have hcf := Finset.mem_filter.mp hc
        have hcU : c.val ≠ Finset.univ := fun h => hcf.2.1 (Subtype.ext h)
        have hss := (hasseParent_spec hprop hlam hcU).1
        rw [show (hasseParent hprop hlam c).val = v.val from congrArg Subtype.val hcf.2.2] at hss
        exact hss.subset hic
    have hch_ge2 : 2 ≤ (children R.T v).card := by
      have hge1 : 1 ≤ (children R.T v).card := Finset.card_pos.mpr hv.2
      by_contra hlt2
      have hc1 : (children R.T v).card = 1 := by omega
      obtain ⟨c, hceq⟩ := Finset.card_eq_one.mp hc1
      rw [hceq, Finset.singleton_biUnion] at hcover
      have hc_mem : c ∈ children R.T v := by rw [hceq]; exact Finset.mem_singleton_self c
      have hcf := Finset.mem_filter.mp hc_mem
      have hcU : c.val ≠ Finset.univ := fun h => hcf.2.1 (Subtype.ext h)
      have hss := (hasseParent_spec hprop hlam hcU).1
      rw [show (hasseParent hprop hlam c).val = v.val from congrArg Subtype.val hcf.2.2] at hss
      exact hss.ne hcover.symm
    have hch_le2 : (children R.T v).card ≤ 2 := by
      by_contra hgt2
      have hge3 : 3 ≤ (children R.T v).card := by omega
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (children R.T v).card)
      obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hc₁]; omega : 0 < ((children R.T v).erase c₁).card)
      obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hc₂, Finset.card_erase_of_mem hc₁]; omega :
          0 < (((children R.T v).erase c₁).erase c₂).card)
      have hc₂' : c₂ ∈ children R.T v := Finset.mem_of_mem_erase hc₂
      have hc₃' : c₃ ∈ children R.T v := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₃)
      have h12 : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
      have h13 : c₁ ≠ c₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc₃)).1.symm
      have h23 : c₂ ≠ c₃ := (Finset.mem_erase.mp hc₃).1.symm
      have hch_prop : ∀ c ∈ children R.T v, c.val ∈ 𝒢 ∧ c.val ⊂ v.val := by
        intro c hc
        have hcf := Finset.mem_filter.mp hc
        have hcU : c.val ≠ Finset.univ := fun h => hcf.2.1 (Subtype.ext h)
        have hss := (hasseParent_spec hprop hlam hcU).1
        rw [show (hasseParent hprop hlam c).val = v.val from congrArg Subtype.val hcf.2.2] at hss
        exact ⟨(Finset.mem_insert.mp c.property).resolve_left hcU, hss⟩
      have hdisj_ch : ∀ {a b : HasseNode 𝒢}, a ∈ children R.T v → b ∈ children R.T v →
          a ≠ b → Disjoint a.val b.val := by
        intro a b ha hb hab
        rw [Finset.disjoint_left]
        intro x hxa hxb
        have hx0 : x ≠ ⟨0, hn0⟩ := fun h => h0 a.val (hch_prop a ha).1 (h ▸ hxa)
        have ha_anc : isAncestor R.T a (R.label x) :=
          (hasse_isAncestor_iff_subset hprop hlam a (R.label x)).mpr
            (by rw [hlab_nz x hx0]; exact Finset.singleton_subset_iff.mpr hxa)
        have hb_anc : isAncestor R.T b (R.label x) :=
          (hasse_isAncestor_iff_subset hprop hlam b (R.label x)).mpr
            (by rw [hlab_nz x hx0]; exact Finset.singleton_subset_iff.mpr hxb)
        exact Finset.disjoint_left.mp (subtree_disjoint_of_children R.T ha hb hab)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_anc⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_anc⟩)
      let X := c₁.val ∪ c₂.val
      have hX_sub_v : X ⊆ v.val :=
        Finset.union_subset (hch_prop c₁ hc₁).2.subset (hch_prop c₂ hc₂').2.subset
      have hX_ss_v : X ⊂ v.val := by
        rw [Finset.ssubset_iff_of_subset hX_sub_v]
        obtain ⟨z, hz⟩ := (hprop c₃.val (hch_prop c₃ hc₃').1).2.1
        refine ⟨z, (hch_prop c₃ hc₃').2.subset hz, fun hzX => ?_⟩
        rcases Finset.mem_union.mp hzX with hz1 | hz2
        · exact Finset.disjoint_left.mp (hdisj_ch hc₁ hc₃' h13) hz1 hz
        · exact Finset.disjoint_left.mp (hdisj_ch hc₂' hc₃' h23) hz2 hz
      have hX_nt : IsNontrivialCut n X := by
        obtain ⟨x₁, hx₁⟩ := (hprop c₁.val (hch_prop c₁ hc₁).1).2.1
        exact ⟨⟨x₁, Finset.mem_union_left _ hx₁⟩, fun heq => (hprop v.val hvG).2.2
          (Finset.eq_univ_iff_forall.mpr fun z => hX_sub_v (heq ▸ Finset.mem_univ z))⟩
      have hX_0 : (⟨0, hn0⟩ : Fin n) ∉ X := fun h => h0 v.val hvG (hX_sub_v h)
      have hX_notG : X ∉ 𝒢 := by
        intro hXG
        let xNode : HasseNode 𝒢 := ⟨X, Finset.mem_insert_of_mem hXG⟩
        have hc₁U : c₁.val ≠ Finset.univ := fun h => (Finset.mem_filter.mp hc₁).2.1 (Subtype.ext h)
        have hc₁_ss_X : c₁.val ⊂ X := by
          rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
          obtain ⟨y, hy⟩ := (hprop c₂.val (hch_prop c₂ hc₂').1).2.1
          exact ⟨y, Finset.mem_union_right _ hy,
            fun hy1 => Finset.disjoint_left.mp (hdisj_ch hc₁ hc₂' h12) hy1 hy⟩
        have hp_le := (hasseParent_spec hprop hlam hc₁U).2 X xNode.property hc₁_ss_X
        have hp_eq : (hasseParent hprop hlam c₁).val = v.val :=
          congrArg Subtype.val (Finset.mem_filter.mp hc₁).2.2
        rw [hp_eq] at hp_le
        exact not_lt.mpr (Finset.card_le_card hp_le) (Finset.card_lt_card hX_ss_v)
      obtain ⟨Y, hYov⟩ := hmaxim X hX_nt hX_0 hX_notG
      have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hYov).1
      have hov : SetsOverlap X Y := (Finset.mem_filter.mp hYov).2
      -- Compare `Y` with `v.val` using laminarity.
      rcases not_setsOverlap_iff.mp (hlam Y hYG v.val hvG) with hYv_disj | hYsub_v | hvsub_Y
      · exact (not_setsOverlap_iff.mpr (Or.inl (Disjoint.mono_left hX_sub_v hYv_disj.symm))) hov
      · by_cases hYv_eq : Y = v.val
        · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl (hYv_eq ▸ hX_sub_v)))) hov
        · have hY_ss_v : Y ⊂ v.val := Finset.ssubset_iff_subset_ne.mpr ⟨hYsub_v, hYv_eq⟩
          -- `Y` lies inside some child `c ∈ children R.T v`.
          let yNode : HasseNode 𝒢 := ⟨Y, Finset.mem_insert_of_mem hYG⟩
          have hy_anc : isAncestor R.T v yNode :=
            (hasse_isAncestor_iff_subset hprop hlam v yNode).mpr hYsub_v
          have hy_st : yNode ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_anc⟩
          rw [subtree_decomp_children, Finset.mem_insert] at hy_st
          have hy_ne : yNode ≠ v := fun h => hYv_eq (congrArg Subtype.val h)
          obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp (hy_st.resolve_left hy_ne)
          have hYsub_c : Y ⊆ c.val :=
            (hasse_isAncestor_iff_subset hprop hlam c yNode).mp (Finset.mem_filter.mp hyc).2
          by_cases hcc1 : c = c₁
          · exact (not_setsOverlap_iff.mpr
              (Or.inr (Or.inr ((hcc1 ▸ hYsub_c).trans Finset.subset_union_left)))) hov
          · by_cases hcc2 : c = c₂
            · exact (not_setsOverlap_iff.mpr
                (Or.inr (Or.inr ((hcc2 ▸ hYsub_c).trans Finset.subset_union_right)))) hov
            · have hdisj_XY : Disjoint X Y :=
                Finset.disjoint_union_left.mpr
                  ⟨Disjoint.mono_right hYsub_c (hdisj_ch hc₁ hc (Ne.symm hcc1)),
                   Disjoint.mono_right hYsub_c (hdisj_ch hc₂' hc (Ne.symm hcc2))⟩
              exact (not_setsOverlap_iff.mpr (Or.inl hdisj_XY)) hov
      · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl (hX_sub_v.trans hvsub_Y)))) hov
    omega
  exact ⟨hsing, hall0, hlab0, by rw [hroot_ch, Finset.card_singleton], hleaf_iff, hinj, hint⟩

/-- **Corollary 25 (`corollary25_maximal_crossFree_card_eq`):** Every maximal cross-free beach `𝒢`
on `Fin n` (`n ≥ 2`) has exact cardinality `|𝒢| = 2 * n - 3`. -/
theorem corollary25_maximal_crossFree_card_eq {n : ℕ} (hn : 2 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hmax : IsMaximalCrossFreeBeach (by omega : 0 < n) 𝒢) :
    𝒢.card = 2 * n - 3 := by
  have hn0 : 0 < n := by omega
  let R := hasseTreeRep hmax.1 hmax.2.2.1
  have h23 := prop23_hasse_faithful_tree_rep hmax.1 hmax.2.2.1
  have h24 := lemma24_maximal_crossFree_tree_structure hn hmax
  -- Partition `V = HasseNode 𝒢` into `{root}`, leaves (`n - 1`), and internal nodes.
  let leaves : Finset (HasseNode 𝒢) := Finset.univ.filter (IsLeaf R.T)
  let internals : Finset (HasseNode 𝒢) := Finset.univ.filter (IsInternal R.T)
  have hroot_not_leaf : ¬IsLeaf R.T R.T.root := by
    intro hl; unfold IsLeaf at hl
    have hc := h24.2.2.2.1
    rw [hl, Finset.card_empty] at hc; omega
  have hleaves_card : leaves.card = n - 1 := by
    have heq : leaves = (Finset.univ.erase ⟨0, hn0⟩).image R.label := by
      ext v
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, and_true]
      exact h24.2.2.2.2.1 v
    rw [heq, Finset.card_image_of_injective _ h24.2.2.2.2.2.1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hpart : (Finset.univ : Finset (HasseNode 𝒢)) =
      insert R.T.root (leaves ∪ internals) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, leaves, internals,
      Finset.mem_filter, true_and, true_iff]
    by_cases hr : v = R.T.root
    · exact Or.inl hr
    · right
      by_cases hl : IsLeaf R.T v
      · exact Or.inl hl
      · exact Or.inr ⟨hr, Finset.nonempty_iff_ne_empty.mpr hl⟩
  have hdisj_li : Disjoint leaves internals := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hl : IsLeaf R.T v := (Finset.mem_filter.mp h1).2
    have hi : IsInternal R.T v := (Finset.mem_filter.mp h2).2
    exact hi.2.ne_empty hl
  have hroot_not_li : R.T.root ∉ leaves ∪ internals := by
    simp only [Finset.mem_union, leaves, internals, Finset.mem_filter, Finset.mem_univ, true_and,
      IsInternal, not_or, not_and]
    exact ⟨hroot_not_leaf, fun h => False.elim (h rfl)⟩
  have hV_card : Fintype.card (HasseNode 𝒢) = 1 + (n - 1) + internals.card := by
    rw [← Finset.card_univ, hpart, Finset.card_insert_of_notMem hroot_not_li,
      Finset.card_union_of_disjoint hdisj_li, hleaves_card]
    omega
  -- Sum of outdegrees `∑ u, (children u).card` equals `|NonRoot R.T| = |V| - 1`.
  have hsum_ch : (∑ u : HasseNode 𝒢, (children R.T u).card) = Fintype.card (NonRoot R.T) := by
    have hbi : (Finset.univ.filter fun v : HasseNode 𝒢 => v ≠ R.T.root) =
        (Finset.univ : Finset (HasseNode 𝒢)).biUnion (children R.T) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, children]
      constructor
      · intro hne; exact ⟨R.T.parent v, hne, rfl⟩
      · rintro ⟨_, hne, _⟩; exact hne
    have hdisj : ((Finset.univ : Finset (HasseNode 𝒢)) : Set (HasseNode 𝒢)).PairwiseDisjoint
        (children R.T) := by
      intro u₁ _ u₂ _ hne
      change Disjoint (children R.T u₁) (children R.T u₂)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.2.symm.trans (Finset.mem_filter.mp hv2).2.2)
    rw [← Finset.card_biUnion hdisj, ← hbi, Fintype.card_subtype]
  have hsum_eval : (∑ u : HasseNode 𝒢, (children R.T u).card) = 1 + 2 * internals.card := by
    rw [hpart, Finset.sum_insert hroot_not_li, Finset.sum_union hdisj_li, h24.2.2.2.1]
    have hleaf_sum : (∑ u ∈ leaves, (children R.T u).card) = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have hl : IsLeaf R.T u := (Finset.mem_filter.mp hu).2
        unfold IsLeaf at hl; rw [hl, Finset.card_empty]
    have hint_sum : (∑ u ∈ internals, (children R.T u).card) = 2 * internals.card := by
      calc (∑ u ∈ internals, (children R.T u).card)
          = ∑ _u ∈ internals, 2 :=
            Finset.sum_congr rfl fun u hu => (h24.2.2.2.2.2.2 u (Finset.mem_filter.mp hu).2).2
        _ = 2 * internals.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hleaf_sum, hint_sum, zero_add]
  have hnr_card : Fintype.card (NonRoot R.T) + 1 = Fintype.card (HasseNode 𝒢) := by
    rw [Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun v : HasseNode 𝒢 => v ≠ R.T.root) =
        Finset.univ.erase R.T.root := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [h1, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
  have hG_eq : 𝒢.card = Fintype.card (NonRoot R.T) :=
    (congrArg Finset.card h23.2.1).symm.trans h23.2.2
  omega

/-! ## Section 2: Repaired Path-Sum Linear Independence (`Lemmas 26–27`) -/

/-- Inductive core of `Lemma 26`: for any binary subtree rooted at `w` (`|children w| = 2`,
every strict internal descendant has outdegree `2`, every leaf descendant is labeled, and all
labeled-pair path sums of `ψ` vanish), the two child edges of `w` sum to `0` and `ψ` vanishes on
every edge strictly below those two children. -/
theorem lemma26_binary_subtree_aux {n : ℕ} {V F : Type} [Fintype V] [DecidableEq V]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (R : TreeRep n V) (ψ : NonRoot R.T → F)
    (hint : ∀ v : V, IsInternal R.T v → (children R.T v).card = 2)
    (hleaf : ∀ v : V, IsLeaf R.T v → ∃ i : Fin n, R.label i = v)
    (hpath : ∀ s t : Fin n, (∑ e ∈ pathEdges R.T (R.label s) (R.label t), ψ e) = 0) :
    ∀ (k : ℕ) (w : V), (subtree R.T w).card = k → (children R.T w).card = 2 →
      ∃ u v : V, ∃ hu : u ∈ children R.T w, ∃ hv : v ∈ children R.T w,
        u ≠ v ∧ children R.T w = {u, v} ∧
        ψ ⟨u, (Finset.mem_filter.mp hu).2.1⟩ + ψ ⟨v, (Finset.mem_filter.mp hv).2.1⟩ = 0 ∧
        ∀ e : NonRoot R.T, isAncestor R.T w e.val → e.val ≠ w → e.val ≠ u → e.val ≠ v →
          ψ e = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro w hcard hch2
      obtain ⟨u, v, huv, hch_eq⟩ := Finset.card_eq_two.mp hch2
      have hu : u ∈ children R.T w := by rw [hch_eq]; simp
      have hv : v ∈ children R.T w := by rw [hch_eq]; simp
      have hu_ne : u ≠ R.T.root := (Finset.mem_filter.mp hu).2.1
      have hv_ne : v ≠ R.T.root := (Finset.mem_filter.mp hv).2.1
      have hsub_lt : ∀ c ∈ children R.T w, (subtree R.T c).card < k := by
        intro c hc
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, isAncestor_refl R.T w⟩, ?_⟩
          intro hmem
          have hcf := Finset.mem_filter.mp hc
          have h1 := (isAncestor_depth_le R.T (Finset.mem_filter.mp hmem).2).1
          have h2 := R.T.depth_parent c hcf.2.1
          rw [hcf.2.2] at h2; omega
        · intro x hx
          rw [subtree_decomp_children]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)
      -- Helper: any non-root edge `e` strictly below `w` (`e ≠ w, u, v`) lies strictly below `u` or `v`.
      have hstrict_below : ∀ e : NonRoot R.T, isAncestor R.T w e.val →
          e.val ≠ w → e.val ≠ u → e.val ≠ v →
          (isAncestor R.T u e.val ∧ e.val ≠ u) ∨ (isAncestor R.T v e.val ∧ e.val ≠ v) := by
        intro e haw hnw hnu hnv
        have hm : e.val ∈ subtree R.T w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩
        rw [subtree_decomp_children, hch_eq, Finset.mem_insert] at hm
        rcases Finset.mem_biUnion.mp (hm.resolve_left hnw) with ⟨c, hc, hec⟩
        rcases Finset.mem_insert.mp hc with rfl | hc2
        · exact Or.inl ⟨(Finset.mem_filter.mp hec).2, hnu⟩
        · rw [Finset.mem_singleton.mp hc2] at hec
          exact Or.inr ⟨(Finset.mem_filter.mp hec).2, hnv⟩
      -- Helper: if `c` has `ψ = 0` strictly below its children `c₁, c₂`, then for any leaf `x` under `c₁`,
      -- `∑_{e ∈ pathEdges c x} ψ e = ψ c₁`.
      have hsum_child_leaf : ∀ {c c₁ c₂ x : V}
          (hc₁ : c₁ ∈ children R.T c) (hc₂ : c₂ ∈ children R.T c)
          (hchc : children R.T c = {c₁, c₂})
          (hzero : ∀ e : NonRoot R.T, isAncestor R.T c e.val → e.val ≠ c → e.val ≠ c₁ → e.val ≠ c₂ →
            ψ e = 0)
          (hx : isAncestor R.T c₁ x),
          (∑ e ∈ pathEdges R.T c x, ψ e) = ψ ⟨c₁, (Finset.mem_filter.mp hc₁).2.1⟩ := by
        intro c c₁ c₂ x hc₁ hc₂ hchc hzero hx
        have hc₁f := Finset.mem_filter.mp hc₁
        have hpc₁ : isAncestor R.T c c₁ :=
          (isAncestor_iff_eq_or_parent R.T hc₁f.2.1).mpr (Or.inr (hc₁f.2.2 ▸ isAncestor_refl R.T c))
        have hcx : isAncestor R.T c x := isAncestor_trans R.T hpc₁ hx
        have hmem_c₁ : (⟨c₁, hc₁f.2.1⟩ : NonRoot R.T) ∈ pathEdges R.T c x := by
          rw [pathEdges_of_ancestor R.T hcx]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, ?_⟩
          intro h
          have h1 := (isAncestor_depth_le R.T h).1; dsimp only at h1
          have h2 := R.T.depth_parent c₁ hc₁f.2.1
          rw [hc₁f.2.2] at h2; omega
        rw [← Finset.add_sum_erase _ _ hmem_c₁]
        suffices hrest : (∑ e ∈ (pathEdges R.T c x).erase ⟨c₁, hc₁f.2.1⟩, ψ e) = 0 by linarith
        refine Finset.sum_eq_zero fun e he => ?_
        have he_ne1 : e.val ≠ c₁ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
        rw [pathEdges_of_ancestor R.T hcx] at he
        have he' := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
        have hce : isAncestor R.T c e.val := by
          rcases isAncestor_total_of_common_desc R.T hcx he'.1 with h | h
          · exact h
          · exact False.elim (he'.2 h)
        have he_nec : e.val ≠ c := fun h => he'.2 (h ▸ isAncestor_refl R.T c)
        have he_ne2 : e.val ≠ c₂ := by
          intro h
          have hdisj := subtree_disjoint_of_children R.T hc₁ hc₂ (by
            intro heq; exact he_ne1 (h.trans heq.symm))
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h ▸ he'.1⟩)
        exact hzero e hce he_nec he_ne1 he_ne2
      -- Helper: for any leaf `x` under `u` and leaf `y` under `v`, evaluate `hpath` on `(x, y)`.
      have hpair_eq : ∀ {x y : V} (hx : isAncestor R.T u x) (hy : isAncestor R.T v y),
          IsLeaf R.T x → IsLeaf R.T y →
          ψ ⟨u, hu_ne⟩ + ψ ⟨v, hv_ne⟩ +
            (∑ e ∈ pathEdges R.T u x, ψ e) + (∑ e ∈ pathEdges R.T v y, ψ e) = 0 := by
        intro x y hx hy hlx hly
        obtain ⟨s, hs⟩ := hleaf x hlx
        obtain ⟨t, ht⟩ := hleaf y hly
        have hp := hpath s t
        rw [hs, ht] at hp
        have hsp := pathEdges_split_siblings R.T hu hv huv hx hy
        rw [hsp.1, Finset.sum_insert, Finset.sum_insert, Finset.sum_union hsp.2.2.2.2.2.2] at hp
        · linarith
        · simp [hsp.2.2.2.2.1, hsp.2.2.2.2.2.1]
        · simp [hsp.2.1, hsp.2.2.1, hsp.2.2.2.1]
      refine ⟨u, v, hu, hv, huv, hch_eq, ?_⟩
      by_cases hlu : IsLeaf R.T u <;> by_cases hlv : IsLeaf R.T v
      · -- Base case: both `u` and `v` are leaves.
        have heq := hpair_eq (isAncestor_refl R.T u) (isAncestor_refl R.T v) hlu hlv
        simp only [pathEdges_self, Finset.sum_empty, add_zero] at heq
        refine ⟨heq, fun e haw hnw hnu hnv => ?_⟩
        exfalso
        rcases hstrict_below e haw hnw hnu hnv with ⟨hae, hne⟩ | ⟨hae, hne⟩
        · have hm : e.val ∈ subtree R.T u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae⟩
          rw [subtree_decomp_children, hlu, Finset.biUnion_empty] at hm
          exact hne (by simpa using hm)
        · have hm : e.val ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae⟩
          rw [subtree_decomp_children, hlv, Finset.biUnion_empty] at hm
          exact hne (by simpa using hm)
      · -- Case 1a: `u` is a leaf, `v` is internal.
        have hv_int : IsInternal R.T v := ⟨hv_ne, Finset.nonempty_iff_ne_empty.mpr hlv⟩
        obtain ⟨v₁, v₂, hv₁, hv₂, hv12, hvch, hvsum, hvzero⟩ :=
          ih _ (hsub_lt v hv) v rfl (hint v hv_int)
        obtain ⟨y₁, hy₁_st, hy₁_l⟩ := exists_leaf_in_subtree R.T _ v₁ rfl
        obtain ⟨y₂, hy₂_st, hy₂_l⟩ := exists_leaf_in_subtree R.T _ v₂ rfl
        have hy₁_anc : isAncestor R.T v₁ y₁ := (Finset.mem_filter.mp hy₁_st).2
        have hy₂_anc : isAncestor R.T v₂ y₂ := (Finset.mem_filter.mp hy₂_st).2
        have hvv₁ : isAncestor R.T v v₁ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hv₁).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hv₁).2.2 ▸ isAncestor_refl R.T v))
        have hvv₂ : isAncestor R.T v v₂ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hv₂).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hv₂).2.2 ▸ isAncestor_refl R.T v))
        have heq1 := hpair_eq (isAncestor_refl R.T u) (isAncestor_trans R.T hvv₁ hy₁_anc) hlu hy₁_l
        have heq2 := hpair_eq (isAncestor_refl R.T u) (isAncestor_trans R.T hvv₂ hy₂_anc) hlu hy₂_l
        rw [pathEdges_self, Finset.sum_empty, add_zero,
          hsum_child_leaf hv₁ hv₂ hvch hvzero hy₁_anc] at heq1
        have hvch_sym : children R.T v = {v₂, v₁} := by rw [hvch, Finset.pair_comm]
        have hvzero_sym : ∀ e : NonRoot R.T, isAncestor R.T v e.val → e.val ≠ v →
            e.val ≠ v₂ → e.val ≠ v₁ → ψ e = 0 := fun e h1 h2 h3 h4 => hvzero e h1 h2 h4 h3
        rw [pathEdges_self, Finset.sum_empty, add_zero,
          hsum_child_leaf hv₂ hv₁ hvch_sym hvzero_sym hy₂_anc] at heq2
        have huv0 : ψ ⟨u, hu_ne⟩ + ψ ⟨v, hv_ne⟩ = 0 := by linarith
        have hv1_0 : ψ ⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩ = 0 := by linarith
        have hv2_0 : ψ ⟨v₂, (Finset.mem_filter.mp hv₂).2.1⟩ = 0 := by linarith
        refine ⟨huv0, fun e haw hnw hnu hnv => ?_⟩
        rcases hstrict_below e haw hnw hnu hnv with ⟨hae, hne⟩ | ⟨hae, hne⟩
        · exfalso
          have hm : e.val ∈ subtree R.T u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae⟩
          rw [subtree_decomp_children, hlu, Finset.biUnion_empty] at hm
          exact hne (by simpa using hm)
        · by_cases he1 : e.val = v₁
          · have : e = ⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩ := Subtype.ext he1
            rw [this]; exact hv1_0
          · by_cases he2 : e.val = v₂
            · have : e = ⟨v₂, (Finset.mem_filter.mp hv₂).2.1⟩ := Subtype.ext he2
              rw [this]; exact hv2_0
            · exact hvzero e hae hne he1 he2
      · -- Case 1b: `u` is internal, `v` is a leaf.
        have hu_int : IsInternal R.T u := ⟨hu_ne, Finset.nonempty_iff_ne_empty.mpr hlu⟩
        obtain ⟨u₁, u₂, hu₁, hu₂, hu12, huch, husum, huzero⟩ :=
          ih _ (hsub_lt u hu) u rfl (hint u hu_int)
        obtain ⟨x₁, hx₁_st, hx₁_l⟩ := exists_leaf_in_subtree R.T _ u₁ rfl
        obtain ⟨x₂, hx₂_st, hx₂_l⟩ := exists_leaf_in_subtree R.T _ u₂ rfl
        have hx₁_anc : isAncestor R.T u₁ x₁ := (Finset.mem_filter.mp hx₁_st).2
        have hx₂_anc : isAncestor R.T u₂ x₂ := (Finset.mem_filter.mp hx₂_st).2
        have huu₁ : isAncestor R.T u u₁ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hu₁).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hu₁).2.2 ▸ isAncestor_refl R.T u))
        have huu₂ : isAncestor R.T u u₂ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hu₂).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hu₂).2.2 ▸ isAncestor_refl R.T u))
        have heq1 := hpair_eq (isAncestor_trans R.T huu₁ hx₁_anc) (isAncestor_refl R.T v) hx₁_l hlv
        have heq2 := hpair_eq (isAncestor_trans R.T huu₂ hx₂_anc) (isAncestor_refl R.T v) hx₂_l hlv
        rw [pathEdges_self, Finset.sum_empty, add_zero,
          hsum_child_leaf hu₁ hu₂ huch huzero hx₁_anc] at heq1
        have huch_sym : children R.T u = {u₂, u₁} := by rw [huch, Finset.pair_comm]
        have huzero_sym : ∀ e : NonRoot R.T, isAncestor R.T u e.val → e.val ≠ u →
            e.val ≠ u₂ → e.val ≠ u₁ → ψ e = 0 := fun e h1 h2 h3 h4 => huzero e h1 h2 h4 h3
        rw [pathEdges_self, Finset.sum_empty, add_zero,
          hsum_child_leaf hu₂ hu₁ huch_sym huzero_sym hx₂_anc] at heq2
        have huv0 : ψ ⟨u, hu_ne⟩ + ψ ⟨v, hv_ne⟩ = 0 := by linarith
        have hu1_0 : ψ ⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩ = 0 := by linarith
        have hu2_0 : ψ ⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩ = 0 := by linarith
        refine ⟨huv0, fun e haw hnw hnu hnv => ?_⟩
        rcases hstrict_below e haw hnw hnu hnv with ⟨hae, hne⟩ | ⟨hae, hne⟩
        · by_cases he1 : e.val = u₁
          · have : e = ⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩ := Subtype.ext he1
            rw [this]; exact hu1_0
          · by_cases he2 : e.val = u₂
            · have : e = ⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩ := Subtype.ext he2
              rw [this]; exact hu2_0
            · exact huzero e hae hne he1 he2
        · exfalso
          have hm : e.val ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae⟩
          rw [subtree_decomp_children, hlv, Finset.biUnion_empty] at hm
          exact hne (by simpa using hm)
      · -- Case 2: both `u` and `v` are internal nodes.
        have hu_int : IsInternal R.T u := ⟨hu_ne, Finset.nonempty_iff_ne_empty.mpr hlu⟩
        have hv_int : IsInternal R.T v := ⟨hv_ne, Finset.nonempty_iff_ne_empty.mpr hlv⟩
        obtain ⟨u₁, u₂, hu₁, hu₂, _, huch, husum, huzero⟩ :=
          ih _ (hsub_lt u hu) u rfl (hint u hu_int)
        obtain ⟨v₁, v₂, hv₁, hv₂, _, hvch, hvsum, hvzero⟩ :=
          ih _ (hsub_lt v hv) v rfl (hint v hv_int)
        obtain ⟨x₁, hx₁_st, hx₁_l⟩ := exists_leaf_in_subtree R.T _ u₁ rfl
        obtain ⟨x₂, hx₂_st, hx₂_l⟩ := exists_leaf_in_subtree R.T _ u₂ rfl
        obtain ⟨y₁, hy₁_st, hy₁_l⟩ := exists_leaf_in_subtree R.T _ v₁ rfl
        obtain ⟨y₂, hy₂_st, hy₂_l⟩ := exists_leaf_in_subtree R.T _ v₂ rfl
        have hx₁_anc : isAncestor R.T u₁ x₁ := (Finset.mem_filter.mp hx₁_st).2
        have hx₂_anc : isAncestor R.T u₂ x₂ := (Finset.mem_filter.mp hx₂_st).2
        have hy₁_anc : isAncestor R.T v₁ y₁ := (Finset.mem_filter.mp hy₁_st).2
        have hy₂_anc : isAncestor R.T v₂ y₂ := (Finset.mem_filter.mp hy₂_st).2
        have huu₁ : isAncestor R.T u u₁ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hu₁).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hu₁).2.2 ▸ isAncestor_refl R.T u))
        have huu₂ : isAncestor R.T u u₂ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hu₂).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hu₂).2.2 ▸ isAncestor_refl R.T u))
        have hvv₁ : isAncestor R.T v v₁ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hv₁).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hv₁).2.2 ▸ isAncestor_refl R.T v))
        have hvv₂ : isAncestor R.T v v₂ :=
          (isAncestor_iff_eq_or_parent R.T (Finset.mem_filter.mp hv₂).2.1).mpr
            (Or.inr ((Finset.mem_filter.mp hv₂).2.2 ▸ isAncestor_refl R.T v))
        have huch_sym : children R.T u = {u₂, u₁} := by rw [huch, Finset.pair_comm]
        have hvch_sym : children R.T v = {v₂, v₁} := by rw [hvch, Finset.pair_comm]
        have huzero_sym : ∀ e : NonRoot R.T, isAncestor R.T u e.val → e.val ≠ u →
            e.val ≠ u₂ → e.val ≠ u₁ → ψ e = 0 := fun e h1 h2 h3 h4 => huzero e h1 h2 h4 h3
        have hvzero_sym : ∀ e : NonRoot R.T, isAncestor R.T v e.val → e.val ≠ v →
            e.val ≠ v₂ → e.val ≠ v₁ → ψ e = 0 := fun e h1 h2 h3 h4 => hvzero e h1 h2 h4 h3
        have h11 := hpair_eq (isAncestor_trans R.T huu₁ hx₁_anc)
          (isAncestor_trans R.T hvv₁ hy₁_anc) hx₁_l hy₁_l
        have h12 := hpair_eq (isAncestor_trans R.T huu₁ hx₁_anc)
          (isAncestor_trans R.T hvv₂ hy₂_anc) hx₁_l hy₂_l
        have h21 := hpair_eq (isAncestor_trans R.T huu₂ hx₂_anc)
          (isAncestor_trans R.T hvv₁ hy₁_anc) hx₂_l hy₁_l
        have h22 := hpair_eq (isAncestor_trans R.T huu₂ hx₂_anc)
          (isAncestor_trans R.T hvv₂ hy₂_anc) hx₂_l hy₂_l
        rw [hsum_child_leaf hu₁ hu₂ huch huzero hx₁_anc,
          hsum_child_leaf hv₁ hv₂ hvch hvzero hy₁_anc] at h11
        rw [hsum_child_leaf hu₁ hu₂ huch huzero hx₁_anc,
          hsum_child_leaf hv₂ hv₁ hvch_sym hvzero_sym hy₂_anc] at h12
        rw [hsum_child_leaf hu₂ hu₁ huch_sym huzero_sym hx₂_anc,
          hsum_child_leaf hv₁ hv₂ hvch hvzero hy₁_anc] at h21
        rw [hsum_child_leaf hu₂ hu₁ huch_sym huzero_sym hx₂_anc,
          hsum_child_leaf hv₂ hv₁ hvch_sym hvzero_sym hy₂_anc] at h22
        have huv0 : ψ ⟨u, hu_ne⟩ + ψ ⟨v, hv_ne⟩ = 0 := by linarith
        have hu1_0 : ψ ⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩ = 0 := by linarith
        have hu2_0 : ψ ⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩ = 0 := by linarith
        have hv1_0 : ψ ⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩ = 0 := by linarith
        have hv2_0 : ψ ⟨v₂, (Finset.mem_filter.mp hv₂).2.1⟩ = 0 := by linarith
        refine ⟨huv0, fun e haw hnw hnu hnv => ?_⟩
        rcases hstrict_below e haw hnw hnu hnv with ⟨hae, hne⟩ | ⟨hae, hne⟩
        · by_cases he1 : e.val = u₁
          · rw [show e = ⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩ from Subtype.ext he1]; exact hu1_0
          · by_cases he2 : e.val = u₂
            · rw [show e = ⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩ from Subtype.ext he2]; exact hu2_0
            · exact huzero e hae hne he1 he2
        · by_cases he1 : e.val = v₁
          · rw [show e = ⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩ from Subtype.ext he1]; exact hv1_0
          · by_cases he2 : e.val = v₂
            · rw [show e = ⟨v₂, (Finset.mem_filter.mp hv₂).2.1⟩ from Subtype.ext he2]; exact hv2_0
            · exact hvzero e hae hne he1 he2

/-- **Lemma 26 (Repaired with `n = 2` Leaf-Child Guard, `lemma26_repaired_arborescence_path_sum_zero`):**
Let `R = (T, ϕ)` be a labeled arborescence where:
1. `T.root` is labeled and has `|children root| = 1`,
2. Every internal vertex has `|children v| = 2`,
3. Every leaf is labeled,
4. For every pair `s, t : Fin n`, `∑_{e ∈ pathEdges T (ϕ s) (ϕ t)} ψ e = 0`.
Then `ψ` is identically zero on all edges of `T` (explicitly handling the `n = 2` case where the
unique child `u` of `T.root` is a leaf). -/
theorem lemma26_repaired_arborescence_path_sum_zero {n : ℕ} {V F : Type} [Fintype V] [DecidableEq V]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (R : TreeRep n V) (ψ : NonRoot R.T → F)
    (hroot_lab : ∃ r₀ : Fin n, R.label r₀ = R.T.root)
    (hroot_ch : (children R.T R.T.root).card = 1)
    (hint : ∀ v : V, IsInternal R.T v → (children R.T v).card = 2)
    (hleaf : ∀ v : V, IsLeaf R.T v → ∃ i : Fin n, R.label i = v)
    (hpath : ∀ s t : Fin n, (∑ e ∈ pathEdges R.T (R.label s) (R.label t), ψ e) = 0) :
    ∀ e : NonRoot R.T, ψ e = 0 := by
  obtain ⟨r₀, hr₀⟩ := hroot_lab
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hroot_ch
  have hu_mem : u ∈ children R.T R.T.root := by rw [hu_eq]; exact Finset.mem_singleton_self u
  have hu_ne : u ≠ R.T.root := (Finset.mem_filter.mp hu_mem).2.1
  have hu_par : R.T.parent u = R.T.root := (Finset.mem_filter.mp hu_mem).2.2
  -- Every non-root vertex lies in `subtree R.T u`.
  have hall_u : ∀ e : NonRoot R.T, isAncestor R.T u e.val := by
    intro e
    have hm : e.val ∈ subtree R.T R.T.root :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAncestor_root R.T e.val⟩
    rw [subtree_decomp_children, hu_eq, Finset.singleton_biUnion, Finset.mem_insert] at hm
    exact (Finset.mem_filter.mp (hm.resolve_left e.property)).2
  by_cases hlu : IsLeaf R.T u
  · -- Explicit `n = 2` leaf-child branch: `u` is the unique non-root node and is labeled.
    obtain ⟨t, ht⟩ := hleaf u hlu
    have hp := hpath r₀ t
    rw [hr₀, ht] at hp
    have hpe : pathEdges R.T R.T.root u = {⟨u, hu_ne⟩} := by
      ext e
      rw [pathEdges_of_ancestor R.T (isAncestor_root R.T u)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨heu, _⟩
        exact Subtype.ext (isAncestor_antisymm R.T heu (hall_u e))
      · rintro rfl
        refine ⟨isAncestor_refl R.T u, ?_⟩
        intro h
        have h1 := (isAncestor_depth_le R.T h).1; dsimp only at h1
        rw [R.T.depth_root] at h1
        have h2 := R.T.depth_parent u hu_ne; omega
    rw [hpe, Finset.sum_singleton] at hp
    intro e
    have heu : e.val = u := by
      have hm : e.val ∈ subtree R.T u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_u e⟩
      rw [subtree_decomp_children, hlu, Finset.biUnion_empty] at hm
      simpa using hm
    rw [show e = ⟨u, hu_ne⟩ from Subtype.ext heu]
    exact hp
  · -- General `n ≥ 3` branch: `u` is internal with two children `u₁, u₂`.
    have hu_int : IsInternal R.T u := ⟨hu_ne, Finset.nonempty_iff_ne_empty.mpr hlu⟩
    obtain ⟨u₁, u₂, hu₁, hu₂, hu12, huch, husum, huzero⟩ :=
      lemma26_binary_subtree_aux R ψ hint hleaf hpath _ u rfl (hint u hu_int)
    obtain ⟨x₁, hx₁_st, hx₁_l⟩ := exists_leaf_in_subtree R.T _ u₁ rfl
    obtain ⟨x₂, hx₂_st, hx₂_l⟩ := exists_leaf_in_subtree R.T _ u₂ rfl
    obtain ⟨t₁, ht₁⟩ := hleaf x₁ hx₁_l
    obtain ⟨t₂, ht₂⟩ := hleaf x₂ hx₂_l
    have hx₁_anc : isAncestor R.T u₁ x₁ := (Finset.mem_filter.mp hx₁_st).2
    have hx₂_anc : isAncestor R.T u₂ x₂ := (Finset.mem_filter.mp hx₂_st).2
    have hroot_sum : ∀ {c c' x : V} (hc : c ∈ children R.T u) (hc' : c' ∈ children R.T u)
        (hch' : children R.T u = {c, c'})
        (hz : ∀ e : NonRoot R.T, isAncestor R.T u e.val → e.val ≠ u → e.val ≠ c → e.val ≠ c' → ψ e = 0)
        (hx : isAncestor R.T c x) (t : Fin n), R.label t = x →
        ψ ⟨u, hu_ne⟩ + ψ ⟨c, (Finset.mem_filter.mp hc).2.1⟩ = 0 := by
      intro c c' x hc hc' hch' hz hx t ht
      have hcf := Finset.mem_filter.mp hc
      have huc : isAncestor R.T u c :=
        (isAncestor_iff_eq_or_parent R.T hcf.2.1).mpr (Or.inr (hcf.2.2 ▸ isAncestor_refl R.T u))
      have hux : isAncestor R.T u x := isAncestor_trans R.T huc hx
      have hnot_ur : ¬isAncestor R.T u R.T.root := by
        intro h; have := (isAncestor_depth_le R.T h).1; rw [R.T.depth_root] at this
        have := R.T.depth_parent u hu_ne; omega
      have hsp := pathEdges_split_edge R.T hu_ne hux hnot_ur
      rw [hu_par, pathEdges_self, Finset.union_empty] at hsp
      have hp := hpath r₀ t
      rw [hr₀, ht, pathEdges_comm, hsp.1, Finset.sum_insert hsp.2.1] at hp
      have hmem_c : (⟨c, hcf.2.1⟩ : NonRoot R.T) ∈ pathEdges R.T u x := by
        rw [pathEdges_of_ancestor R.T hux]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, ?_⟩
        intro h
        have h1 := (isAncestor_depth_le R.T h).1; dsimp only at h1
        have h2 := R.T.depth_parent c hcf.2.1
        rw [hcf.2.2] at h2; omega
      rw [← Finset.add_sum_erase _ _ hmem_c] at hp
      have hrest : (∑ e ∈ (pathEdges R.T u x).erase ⟨c, hcf.2.1⟩, ψ e) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have he_nec : e.val ≠ c := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
        rw [pathEdges_of_ancestor R.T hux] at he
        have he' := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
        have hue : isAncestor R.T u e.val := hall_u e
        have he_neu : e.val ≠ u := fun h => he'.2 (h ▸ isAncestor_refl R.T u)
        have he_nec' : e.val ≠ c' := by
          intro h
          have hdisj := subtree_disjoint_of_children R.T hc hc' (fun heq => he_nec (h.trans heq.symm))
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h ▸ he'.1⟩)
        exact hz e hue he_neu he_nec he_nec'
      linarith
    have h1 := hroot_sum hu₁ hu₂ huch huzero hx₁_anc t₁ ht₁
    have huch_sym : children R.T u = {u₂, u₁} := by rw [huch, Finset.pair_comm]
    have huzero_sym : ∀ e : NonRoot R.T, isAncestor R.T u e.val → e.val ≠ u →
        e.val ≠ u₂ → e.val ≠ u₁ → ψ e = 0 := fun e a b c d => huzero e a b d c
    have h2 := hroot_sum hu₂ hu₁ huch_sym huzero_sym hx₂_anc t₂ ht₂
    have hu0 : ψ ⟨u, hu_ne⟩ = 0 := by linarith
    have hu1_0 : ψ ⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩ = 0 := by linarith
    have hu2_0 : ψ ⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩ = 0 := by linarith
    intro e
    by_cases heu : e.val = u
    · rw [show e = ⟨u, hu_ne⟩ from Subtype.ext heu]; exact hu0
    · by_cases he1 : e.val = u₁
      · rw [show e = ⟨u₁, (Finset.mem_filter.mp hu₁).2.1⟩ from Subtype.ext he1]; exact hu1_0
      · by_cases he2 : e.val = u₂
        · rw [show e = ⟨u₂, (Finset.mem_filter.mp hu₂).2.1⟩ from Subtype.ext he2]; exact hu2_0
        · exact huzero e (hall_u e) heu he1 he2

/-- **Lemma 27 (`lemma27_complete_crossFree_linearIndependent`):** On any complete weighted graph
`G` (`n ≥ 2`), the characteristic vectors `{ cutEdgeVec G X | X ∈ 𝒢 }` of any proper, `0`-avoiding,
laminar family `𝒢` (the beach of any cross-free cut family) are linearly independent over `F`. -/
theorem lemma27_complete_crossFree_linearIndependent {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hcomp : IsCompleteWeighted G) (hn : 2 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hprop : IsProperOn Finset.univ 𝒢)
    (h0 : ∀ X ∈ 𝒢, (⟨0, by omega⟩ : Fin n) ∉ X) (hlam : IsLaminar 𝒢) :
    LinearIndependent F (fun X : 𝒢 => cutEdgeVec G X.val) := by
  have hn0 : 0 < n := by omega
  obtain ⟨𝒢', hsub, hmax⟩ := exists_maximalCrossFreeBeach_superset hn0 hprop h0 hlam
  -- Prove linear independence on the maximal superset `𝒢'`, then restrict to `𝒢`.
  have hli_max : LinearIndependent F (fun X : 𝒢' => cutEdgeVec G X.val) := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    let R := hasseTreeRep hmax.1 hmax.2.2.1
    have h23 := prop23_hasse_faithful_tree_rep hmax.1 hmax.2.2.1
    have h24 := lemma24_maximal_crossFree_tree_structure hn hmax
    let ψ : NonRoot R.T → F := fun e =>
      α ⟨e.val.val, (Finset.mem_insert.mp e.val.property).resolve_left
        (fun h => e.property (Subtype.ext h))⟩
    have hpath : ∀ s t : Fin n, (∑ e ∈ pathEdges R.T (R.label s) (R.label t), ψ e) = 0 := by
      intro s t
      by_cases hst : s = t
      · subst hst; simp
      · let eslot := mkEdge s t hst
        have hcoord := congrFun hsum eslot
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        have hbi :
            (∑ e ∈ pathEdges R.T (R.label s) (R.label t), ψ e) =
            ∑ X : 𝒢', α X * cutEdgeVec G X.val eslot := by
          unfold pathEdges
          rw [Finset.sum_filter]
          refine Finset.sum_bij (fun (e : NonRoot R.T) _ =>
            (⟨e.val.val, (Finset.mem_insert.mp e.val.property).resolve_left
              (fun h => e.property (Subtype.ext h))⟩ : 𝒢')) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro e₁ _ e₂ _ heq
            have hval : e₁.val.val = e₂.val.val := congrArg (fun x : 𝒢' => x.val) heq
            exact Subtype.ext (Subtype.ext hval)
          · intro X _
            have hXU : X.val ≠ Finset.univ := (hmax.1 X.val X.property).2.2
            exact ⟨⟨⟨X.val, Finset.mem_insert_of_mem X.property⟩,
              fun h => hXU (congrArg Subtype.val h)⟩, Finset.mem_univ _, rfl⟩
          · intro e _
            rw [cutEdgeVec_eq_cutSlotVec_of_complete hcomp]
            dsimp only [cutSlotVec, eslot]
            have hms : isAncestor R.T e.val (R.label s) ↔ s ∈ e.val.val := by
              dsimp only [R, hasseTreeRep]
              rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1,
                hasseLabel_subset_iff hmax.2.2.1 s e.val.property]
            have hmt : isAncestor R.T e.val (R.label t) ↔ t ∈ e.val.val := by
              dsimp only [R, hasseTreeRep]
              rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1,
                hasseLabel_subset_iff hmax.2.2.1 t e.val.property]
            have hiff : (isAncestor R.T e.val (R.label s) ≠ isAncestor R.T e.val (R.label t)) ↔
                edgeCrosses e.val.val (mkEdge s t hst) := by
              rw [edgeCrosses_mkEdge, hms, hmt]
            by_cases hcr : edgeCrosses e.val.val (mkEdge s t hst)
            · have hcr' := hiff.mpr hcr
              simp [ψ, hcr, hcr']
            · have hcr' : ¬(isAncestor R.T e.val (R.label s) ≠
                  isAncestor R.T e.val (R.label t)) := fun h => hcr (hiff.mp h)
              simp [ψ, hcr, hcr']
        rw [hbi, hcoord]
    have hψ0 := lemma26_repaired_arborescence_path_sum_zero R ψ
      ⟨⟨0, hn0⟩, h24.2.2.1⟩ h24.2.2.2.1
      (fun v hv => (h24.2.2.2.2.2.2 v hv).2)
      (fun v hl => by obtain ⟨i, _, hi⟩ := (h24.2.2.2.2.1 v).mp hl; exact ⟨i, hi⟩)
      hpath
    intro X
    have hXU : X.val ≠ Finset.univ := (hmax.1 X.val X.property).2.2
    let e : NonRoot R.T :=
      ⟨⟨X.val, Finset.mem_insert_of_mem X.property⟩, fun h => hXU (congrArg Subtype.val h)⟩
    exact hψ0 e
  exact hli_max.comp (fun X : 𝒢 => (⟨X.val, hsub X.property⟩ : 𝒢'))
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

/-! ## Section 3: Cross-Free Mincut Optimality, Complete Cross-Freeness, & Tree Flow (`Thms 30–31, 2`) -/

/-- **Lemma 29 (`lemma29_maximal_crossFree_uniform_weight_is_minCut`):** If `𝒢` is a maximal
cross-free beach on `Fin n` (`n ≥ 2`) and every cut in `𝒢` has the same weight `c`, then
`minCutWeight G hn = c`. -/
theorem lemma29_maximal_crossFree_uniform_weight_is_minCut {n : ℕ} {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hmax : IsMaximalCrossFreeBeach (by omega : 0 < n) 𝒢)
    {c : F} (huni : ∀ X ∈ 𝒢, cutWeight G X = c) :
    minCutWeight G hn = c := by
  have hn0 : 0 < n := by omega
  have hall0 : Finset.univ.erase ⟨0, hn0⟩ ∈ 𝒢 :=
    (lemma24_maximal_crossFree_tree_structure hn hmax).2.1
  apply le_antisymm
  · rw [← huni _ hall0]
    exact minCutWeight_le G hn (hmax.1 _ hall0).2
  · by_contra hlt
    push Not at hlt
    let 𝒯 := (nontrivialCuts n).filter fun Z =>
      (⟨0, hn0⟩ : Fin n) ∉ Z ∧ Z ∉ 𝒢 ∧ cutWeight G Z < c
    have h𝒯ne : 𝒯.Nonempty := by
      obtain ⟨A, hA, hAw⟩ := exists_minCut G hn
      let Z := beachShore hn0 A
      have hZnt : IsNontrivialCut n Z := isNontrivialCut_beachShore hn0 hA
      have hZ0 : (⟨0, hn0⟩ : Fin n) ∉ Z := zero_not_mem_beachShore hn0 A
      have hZw : cutWeight G Z < c := by rw [cutWeight_beachShore, hAw]; exact hlt
      have hZnotG : Z ∉ 𝒢 := fun hZG => (ne_of_lt hZw) (huni Z hZG)
      exact ⟨Z, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZnt⟩, hZ0, hZnotG, hZw⟩⟩
    obtain ⟨X, hX𝒯, hXmin⟩ :=
      Finset.exists_min_image 𝒯 (fun Z => (overlapSet 𝒢 Z).card) h𝒯ne
    have hXf := Finset.mem_filter.mp hX𝒯
    have hXnt : IsNontrivialCut n X := (Finset.mem_filter.mp hXf.1).2
    have hX0 : (⟨0, hn0⟩ : Fin n) ∉ X := hXf.2.1
    have hXnotG : X ∉ 𝒢 := hXf.2.2.1
    have hXw : cutWeight G X < c := hXf.2.2.2
    obtain ⟨Y, hYov⟩ := hmax.2.2.2 X hXnt hX0 hXnotG
    have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hYov).1
    have hov : SetsOverlap X Y := (Finset.mem_filter.mp hYov).2
    have hY0 : (⟨0, hn0⟩ : Fin n) ∉ Y := hmax.2.1 Y hYG
    have hcr : SetsCross X Y := (setsCross_iff_setsOverlap_of_not_mem_zero hn0 hX0 hY0).mpr hov
    obtain ⟨hInt, hUnt⟩ := isNontrivialCut_inter_union_of_cross hcr
    obtain ⟨hIsub, hUsub⟩ := lemma46_jain_overlap_strict_subset hmax.2.2.1 hYov
    have hI0 : (⟨0, hn0⟩ : Fin n) ∉ X ∩ Y := fun h => hX0 (Finset.mem_inter.mp h).1
    have hU0 : (⟨0, hn0⟩ : Fin n) ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim hX0 hY0
    have hIw : c ≤ cutWeight G (X ∩ Y) := by
      by_cases hIG : X ∩ Y ∈ 𝒢
      · rw [huni _ hIG]
      · by_contra hIlt
        push Not at hIlt
        have hI𝒯 : X ∩ Y ∈ 𝒯 := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInt⟩, hI0, hIG, hIlt⟩
        have hle := hXmin (X ∩ Y) hI𝒯
        have hlt_c := Finset.card_lt_card hIsub
        omega
    have hUw : c ≤ cutWeight G (X ∪ Y) := by
      by_cases hUG : X ∪ Y ∈ 𝒢
      · rw [huni _ hUG]
      · by_contra hUlt
        push Not at hUlt
        have hU𝒯 : X ∪ Y ∈ 𝒯 := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUnt⟩, hU0, hUG, hUlt⟩
        have hle := hXmin (X ∪ Y) hU𝒯
        have hlt_c := Finset.card_lt_card hUsub
        omega
    have hsubm := cutWeight_submodular G X Y
    rw [huni Y hYG] at hsubm
    linarith

/-- **Theorem 30 (Inlined Complete-Graph Cross-Freeness, `theorem30_complete_minCuts_crossFree`):**
In any complete weighted graph `G` (`∀ e, 0 < G.w e`), the family of minimum cuts `minCuts G hn`
is cross-free (proved in 5 lines directly from `Proposition 45`, with zero external citation). -/
theorem theorem30_complete_minCuts_crossFree {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hcomp : IsCompleteWeighted G) (hn : 2 ≤ n) :
    IsCrossFree (minCuts G hn) := by
  intro X hX Y hY hcr
  have hXmc := (Finset.mem_filter.mp hX).2
  have hYmc := (Finset.mem_filter.mp hY).2
  obtain ⟨x, hx⟩ := hcr.1.2.1
  obtain ⟨y, hy⟩ := hcr.1.2.2
  have hxy : x ≠ y := fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ (Finset.mem_sdiff.mp hy).1)
  have h0 := (prop45_dkl_quadrangle_identity G hn hXmc hYmc hcr).1 (mkEdge x y hxy)
    ((edgeBetween_mkEdge (X \ Y) (Y \ X) hxy).mpr (Or.inl ⟨hx, hy⟩))
  exact ne_of_gt (hcomp (mkEdge x y hxy)) h0

/-- Explicit tree-flow weight assignment `w(e) = 2^{1 - z(e)}` for a maximal cross-free beach `𝒢`
(`Theorem 31`), where `z(e) = |{X ∈ 𝒢 : edgeCrosses X e}|`. -/
def treeFlowGraph {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (𝒢 : Finset (Finset (Fin n))) : WeightedGraph n F where
  w e := (2 : F) ^ (1 - ((𝒢.filter fun X => edgeCrosses X e).card : ℤ))
  w_nonneg _ := le_of_lt (zpow_pos (by norm_num) _)

/-- `treeFlowGraph 𝒢` is a complete weighted graph (`∀ e, 0 < w(e)`). -/
theorem treeFlowGraph_complete {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (𝒢 : Finset (Finset (Fin n))) :
    IsCompleteWeighted (treeFlowGraph (F := F) 𝒢) :=
  fun _ => zpow_pos (by norm_num) _

/-- **Theorem 31 (Explicit Tree-Flow Realizability of Every Maximal Cross-Free Family,
`theorem31_tree_flow_realizes_maximal_crossFree`):** For every `n ≥ 2` and every maximal
cross-free beach `𝒢` on `Fin n`, `G = treeFlowGraph 𝒢` (`w(e) = 2^{1 - z(e)}`) is a complete
weighted graph satisfying `minCutWeight G hn = 1`, `beach (minCuts G hn) = 𝒢`, and
`cutDim G hn = 2 * n - 3`. -/
theorem theorem31_tree_flow_realizes_maximal_crossFree {n : ℕ} {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] (hn : 2 ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (hmax : IsMaximalCrossFreeBeach (by omega : 0 < n) 𝒢) :
    let G : WeightedGraph n F := treeFlowGraph 𝒢
    IsCompleteWeighted G ∧
      minCutWeight G hn = 1 ∧
      beach (by omega : 0 < n) (minCuts G hn) = 𝒢 ∧
      cutDim G hn = 2 * n - 3 := by
  intro G
  have hn0 : 0 < n := by omega
  have hcomp : IsCompleteWeighted G := treeFlowGraph_complete 𝒢
  let R := hasseTreeRep hmax.1 hmax.2.2.1
  have h23 := prop23_hasse_faithful_tree_rep hmax.1 hmax.2.2.1
  have h24 := lemma24_maximal_crossFree_tree_structure hn hmax
  -- Step 1: Identify `z(mkEdge i j) = (pathEdges R.T (R.label i) (R.label j)).card`.
  have hz_eq : ∀ {i j : Fin n} (hij : i ≠ j),
      (𝒢.filter fun X => edgeCrosses X (mkEdge i j hij)).card =
        (pathEdges R.T (R.label i) (R.label j)).card := by
    intro i j hij
    refine Finset.card_bij
      (fun (e : NonRoot R.T) _ => e.val.val) ?_ ?_ ?_ |>.symm
    · intro e he
      have hneU : e.val.val ≠ Finset.univ := fun h => e.property (Subtype.ext h)
      have hG : e.val.val ∈ 𝒢 := (Finset.mem_insert.mp e.val.property).resolve_left hneU
      refine Finset.mem_filter.mpr ⟨hG, ?_⟩
      rw [edgeCrosses_mkEdge]
      have hmi : isAncestor R.T e.val (R.label i) ↔ i ∈ e.val.val := by
        dsimp only [R, hasseTreeRep]
        rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1,
          hasseLabel_subset_iff hmax.2.2.1 i e.val.property]
      have hmj : isAncestor R.T e.val (R.label j) ↔ j ∈ e.val.val := by
        dsimp only [R, hasseTreeRep]
        rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1,
          hasseLabel_subset_iff hmax.2.2.1 j e.val.property]
      have hne := (Finset.mem_filter.mp he).2
      rwa [hmi, hmj] at hne
    · intro e₁ _ e₂ _ heq
      exact Subtype.ext (Subtype.ext heq)
    · intro X hX
      have hXf := Finset.mem_filter.mp hX
      have hXU : X ≠ Finset.univ := (hmax.1 X hXf.1).2.2
      let e : NonRoot R.T :=
        ⟨⟨X, Finset.mem_insert_of_mem hXf.1⟩, fun h => hXU (congrArg Subtype.val h)⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, rfl⟩
      have hmi : isAncestor R.T e.val (R.label i) ↔ i ∈ X := by
        dsimp only [R, hasseTreeRep]
        rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1,
          hasseLabel_subset_iff hmax.2.2.1 i e.val.property]
      have hmj : isAncestor R.T e.val (R.label j) ↔ j ∈ X := by
        dsimp only [R, hasseTreeRep]
        rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1,
          hasseLabel_subset_iff hmax.2.2.1 j e.val.property]
      rw [hmi, hmj]
      exact (edgeCrosses_mkEdge X hij).mp hXf.2
  -- Step 2 (Factor 1): Downward binary flow `∑_{i ∈ subtree v} 2^{-d(v, label i)} = 1`.
  have hflow_down : ∀ (k : ℕ) (v : HasseNode 𝒢), (subtree R.T v).card = k → v ≠ R.T.root →
      (∑ i ∈ Finset.univ.filter fun i : Fin n => isAncestor R.T v (R.label i),
        (2 : F) ^ (-((pathEdges R.T v (R.label i)).card : ℤ))) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro v hcard hv_ne
        by_cases hlv : IsLeaf R.T v
        · obtain ⟨i₀, _, hi₀⟩ := (h24.2.2.2.2.1 v).mp hlv
          have hfilt : (Finset.univ.filter fun i : Fin n => isAncestor R.T v (R.label i)) = {i₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hanc
              have hm : R.label i ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc⟩
              rw [subtree_decomp_children, hlv, Finset.biUnion_empty] at hm
              exact h24.2.2.2.2.2.1 ((by simpa using hm : R.label i = v).trans hi₀.symm)
            · rintro rfl; rw [hi₀]; exact isAncestor_refl R.T v
          rw [hfilt, Finset.sum_singleton, hi₀, pathEdges_self, Finset.card_empty]
          norm_num
        · have hv_int : IsInternal R.T v := ⟨hv_ne, Finset.nonempty_iff_ne_empty.mpr hlv⟩
          obtain ⟨hunlab, hch2⟩ := h24.2.2.2.2.2.2 v hv_int
          obtain ⟨c₁, c₂, hc12, hcheq⟩ := Finset.card_eq_two.mp hch2
          have hc₁ : c₁ ∈ children R.T v := by rw [hcheq]; simp
          have hc₂ : c₂ ∈ children R.T v := by rw [hcheq]; simp
          have hc₁_ne : c₁ ≠ R.T.root := (Finset.mem_filter.mp hc₁).2.1
          have hc₂_ne : c₂ ≠ R.T.root := (Finset.mem_filter.mp hc₂).2.1
          have hsub_lt : ∀ c ∈ children R.T v, (subtree R.T c).card < k := by
            intro c hc
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, isAncestor_refl R.T v⟩, ?_⟩
              intro hm; have hcf := Finset.mem_filter.mp hc
              have := (isAncestor_depth_le R.T (Finset.mem_filter.mp hm).2).1
              have := R.T.depth_parent c hcf.2.1; rw [hcf.2.2] at this; omega
            · intro x hx
              rw [subtree_decomp_children]
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)
          let A₁ := Finset.univ.filter fun i : Fin n => isAncestor R.T c₁ (R.label i)
          let A₂ := Finset.univ.filter fun i : Fin n => isAncestor R.T c₂ (R.label i)
          have hsplit : (Finset.univ.filter fun i : Fin n => isAncestor R.T v (R.label i)) =
              A₁ ∪ A₂ := by
            ext i
            simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hanc
              have hm : R.label i ∈ subtree R.T v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanc⟩
              rw [subtree_decomp_children, hcheq, Finset.mem_insert] at hm
              rcases Finset.mem_biUnion.mp (hm.resolve_left (hunlab i)) with ⟨c, hc, hic⟩
              rcases Finset.mem_insert.mp hc with rfl | hc2
              · exact Or.inl (Finset.mem_filter.mp hic).2
              · rw [Finset.mem_singleton.mp hc2] at hic
                exact Or.inr (Finset.mem_filter.mp hic).2
            · rintro (h | h)
              · exact isAncestor_trans R.T
                  ((isAncestor_iff_eq_or_parent R.T hc₁_ne).mpr
                    (Or.inr ((Finset.mem_filter.mp hc₁).2.2 ▸ isAncestor_refl R.T v))) h
              · exact isAncestor_trans R.T
                  ((isAncestor_iff_eq_or_parent R.T hc₂_ne).mpr
                    (Or.inr ((Finset.mem_filter.mp hc₂).2.2 ▸ isAncestor_refl R.T v))) h
          have hdisj : Disjoint A₁ A₂ := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            exact Finset.disjoint_left.mp (subtree_disjoint_of_children R.T hc₁ hc₂ hc12)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩)
          have hstep_dist : ∀ {c : HasseNode 𝒢} (hc : c ∈ children R.T v) {i : Fin n}
              (hic : isAncestor R.T c (R.label i)),
              (pathEdges R.T v (R.label i)).card = (pathEdges R.T c (R.label i)).card + 1 := by
            intro c hc i hic
            have hc_ne : c ≠ R.T.root := (Finset.mem_filter.mp hc).2.1
            have hpc : R.T.parent c = v := (Finset.mem_filter.mp hc).2.2
            have hnot_cv : ¬isAncestor R.T c v := by
              intro h; have h1 := (isAncestor_depth_le R.T h).1
              have h2 := R.T.depth_parent c hc_ne
              rw [hpc] at h2; omega
            have hsp := pathEdges_split_edge R.T hc_ne hic hnot_cv
            have hsp1 := hsp.1
            rw [hpc, pathEdges_self, Finset.union_empty] at hsp1
            rw [pathEdges_comm, hsp1, Finset.card_insert_of_notMem hsp.2.1]
          have h2ne : (2 : F) ≠ 0 := by norm_num
          have hsum_c : ∀ {c : HasseNode 𝒢} (hc : c ∈ children R.T v),
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => isAncestor R.T c (R.label i)),
                (2 : F) ^ (-((pathEdges R.T v (R.label i)).card : ℤ))) = (2 : F)⁻¹ := by
            intro c hc
            have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => isAncestor R.T c (R.label i)),
                (2 : F) ^ (-((pathEdges R.T v (R.label i)).card : ℤ)) =
                  (2 : F)⁻¹ * (2 : F) ^ (-((pathEdges R.T c (R.label i)).card : ℤ)) := by
              intro i hi
              rw [hstep_dist hc (Finset.mem_filter.mp hi).2, Nat.cast_add, Nat.cast_one]
              rw [show -(((pathEdges R.T c (R.label i)).card : ℤ) + 1) =
                (-1 : ℤ) + -((pathEdges R.T c (R.label i)).card : ℤ) by ring,
                zpow_add₀ h2ne, zpow_neg_one]
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
              ih _ (hsub_lt c hc) c rfl (Finset.mem_filter.mp hc).2.1, mul_one]
          rw [hsplit, Finset.sum_union hdisj, hsum_c hc₁, hsum_c hc₂]
          norm_num
  -- Step 3 (Factor 2): Upward binary flow `∑_{j ∉ subtree v} 2^{-d(parent v, label j)} = 1`.
  have hflow_up : ∀ (d : ℕ) (v : HasseNode 𝒢) (hv_ne : v ≠ R.T.root),
      R.T.depth (R.T.parent v) = d →
      (∑ j ∈ Finset.univ.filter fun j : Fin n => ¬isAncestor R.T v (R.label j),
        (2 : F) ^ (-((pathEdges R.T (R.T.parent v) (R.label j)).card : ℤ))) = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro v hv_ne hd
        let u := R.T.parent v
        by_cases hu_root : u = R.T.root
        · have hv_ch : v ∈ children R.T R.T.root :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne, hu_root⟩
          obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp h24.2.2.2.1
          have hv_eq : v = u₀ := by
            rw [hu₀_eq, Finset.mem_singleton] at hv_ch; exact hv_ch
          have hfilt : (Finset.univ.filter fun j : Fin n => ¬isAncestor R.T v (R.label j)) =
              {⟨0, hn0⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hnot
              by_contra hj0
              have hm : R.label j ∈ subtree R.T R.T.root :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAncestor_root R.T _⟩
              rw [subtree_decomp_children, hu₀_eq, Finset.singleton_biUnion, Finset.mem_insert] at hm
              rcases hm with hlab_r | hsub_u0
              · exact hj0 (h24.2.2.2.2.2.1 (hlab_r.trans h24.2.2.1.symm))
              · exact hnot (hv_eq ▸ (Finset.mem_filter.mp hsub_u0).2)
            · rintro rfl
              rw [h24.2.2.1]
              intro h; have := (isAncestor_depth_le R.T h).1; rw [R.T.depth_root] at this
              have := R.T.depth_parent v hv_ne; omega
          rw [hfilt, Finset.sum_singleton, show R.T.parent v = R.T.root from hu_root,
            h24.2.2.1, pathEdges_self, Finset.card_empty]
          norm_num
        · have hv_ch : v ∈ children R.T u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ne, rfl⟩
          have hu_int : IsInternal R.T u := ⟨hu_root, ⟨v, hv_ch⟩⟩
          obtain ⟨hunlab, hch2⟩ := h24.2.2.2.2.2.2 u hu_int
          obtain ⟨c₁, c₂, hc12, hcheq⟩ := Finset.card_eq_two.mp hch2
          have hex_sib : ∃ w ∈ children R.T u, w ≠ v ∧ children R.T u = {v, w} := by
            rw [hcheq, Finset.mem_insert, Finset.mem_singleton] at hv_ch
            rcases hv_ch with rfl | rfl
            · exact ⟨c₂, by rw [hcheq]; simp, hc12.symm, hcheq⟩
            · exact ⟨c₁, by rw [hcheq]; simp, hc12, by rw [hcheq, Finset.pair_comm]⟩
          obtain ⟨w, hw_ch, hw_ne_v, hu_ch_eq⟩ := hex_sib
          have hw_ne_root : w ≠ R.T.root := (Finset.mem_filter.mp hw_ch).2.1
          let B₁ := Finset.univ.filter fun j : Fin n => isAncestor R.T w (R.label j)
          let B₂ := Finset.univ.filter fun j : Fin n => ¬isAncestor R.T u (R.label j)
          have hsplit : (Finset.univ.filter fun j : Fin n => ¬isAncestor R.T v (R.label j)) =
              B₁ ∪ B₂ := by
            ext j
            simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hnot_v
              by_cases hu_anc : isAncestor R.T u (R.label j)
              · left
                have hm : R.label j ∈ subtree R.T u :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_anc⟩
                rw [subtree_decomp_children, hu_ch_eq, Finset.mem_insert] at hm
                rcases Finset.mem_biUnion.mp (hm.resolve_left (hunlab j)) with ⟨c, hc, hjc⟩
                rcases Finset.mem_insert.mp hc with rfl | hcw
                · exact False.elim (hnot_v (Finset.mem_filter.mp hjc).2)
                · rw [Finset.mem_singleton.mp hcw] at hjc
                  exact (Finset.mem_filter.mp hjc).2
              · exact Or.inr hu_anc
            · rintro (hwj | hnot_u)
              · intro hvj
                exact Finset.disjoint_left.mp (subtree_disjoint_of_children R.T hv_ch hw_ch hw_ne_v.symm)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩)
              · intro hvj
                have huv : isAncestor R.T u v :=
                  (isAncestor_iff_eq_or_parent R.T hv_ne).mpr (Or.inr (isAncestor_refl R.T u))
                exact hnot_u (isAncestor_trans R.T huv hvj)
          have hdisj : Disjoint B₁ B₂ := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            have huw : isAncestor R.T u w :=
              (isAncestor_iff_eq_or_parent R.T hw_ne_root).mpr
                (Or.inr ((Finset.mem_filter.mp hw_ch).2.2 ▸ isAncestor_refl R.T u))
            exact (Finset.mem_filter.mp h2).2 (isAncestor_trans R.T huw (Finset.mem_filter.mp h1).2)
          have h2ne : (2 : F) ≠ 0 := by norm_num
          have hsum_B₁ : (∑ j ∈ B₁, (2 : F) ^ (-((pathEdges R.T u (R.label j)).card : ℤ))) =
              (2 : F)⁻¹ := by
            have hstep : ∀ j ∈ B₁,
                (2 : F) ^ (-((pathEdges R.T u (R.label j)).card : ℤ)) =
                  (2 : F)⁻¹ * (2 : F) ^ (-((pathEdges R.T w (R.label j)).card : ℤ)) := by
              intro j hj
              have hnot_wu : ¬isAncestor R.T w u := by
                intro h; have := (isAncestor_depth_le R.T h).1
                have := R.T.depth_parent w hw_ne_root; rw [(Finset.mem_filter.mp hw_ch).2.2] at this
                omega
              have hsp := pathEdges_split_edge R.T hw_ne_root (Finset.mem_filter.mp hj).2 hnot_wu
              rw [(Finset.mem_filter.mp hw_ch).2.2, pathEdges_self, Finset.union_empty] at hsp
              have hc : (pathEdges R.T u (R.label j)).card =
                  (pathEdges R.T w (R.label j)).card + 1 := by
                rw [pathEdges_comm, hsp.1, Finset.card_insert_of_notMem hsp.2.1]
              rw [hc, Nat.cast_add, Nat.cast_one,
                show -(((pathEdges R.T w (R.label j)).card : ℤ) + 1) =
                  (-1 : ℤ) + -((pathEdges R.T w (R.label j)).card : ℤ) by ring,
                zpow_add₀ h2ne, zpow_neg_one]
            rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
              hflow_down _ w rfl hw_ne_root, mul_one]
          have hsum_B₂ : (∑ j ∈ B₂, (2 : F) ^ (-((pathEdges R.T u (R.label j)).card : ℤ))) =
              (2 : F)⁻¹ := by
            have hstep : ∀ j ∈ B₂,
                (2 : F) ^ (-((pathEdges R.T u (R.label j)).card : ℤ)) =
                  (2 : F)⁻¹ * (2 : F) ^ (-((pathEdges R.T (R.T.parent u) (R.label j)).card : ℤ)) := by
              intro j hj
              have hsp := pathEdges_split_edge R.T hu_root (isAncestor_refl R.T u)
                (Finset.mem_filter.mp hj).2
              rw [pathEdges_self, Finset.empty_union] at hsp
              have hc : (pathEdges R.T u (R.label j)).card =
                  (pathEdges R.T (R.T.parent u) (R.label j)).card + 1 := by
                rw [hsp.1, Finset.card_insert_of_notMem hsp.2.2.1]
              rw [hc, Nat.cast_add, Nat.cast_one,
                show -(((pathEdges R.T (R.T.parent u) (R.label j)).card : ℤ) + 1) =
                  (-1 : ℤ) + -((pathEdges R.T (R.T.parent u) (R.label j)).card : ℤ) by ring,
                zpow_add₀ h2ne, zpow_neg_one]
            have hd_lt : R.T.depth (R.T.parent u) < d := by
              have h1 := R.T.depth_parent u hu_root
              change R.T.depth u = d at hd
              omega
            rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
              ih _ hd_lt u hu_root rfl, mul_one]
          rw [hsplit, Finset.sum_union hdisj]
          change (∑ j ∈ B₁, (2 : F) ^ (-((pathEdges R.T u (R.label j)).card : ℤ))) +
            (∑ j ∈ B₂, (2 : F) ^ (-((pathEdges R.T u (R.label j)).card : ℤ))) = 1
          rw [hsum_B₁, hsum_B₂]
          norm_num
  -- Step 4: Every cut `X ∈ 𝒢` has `cutWeight G X = 1`.
  have huni : ∀ X ∈ 𝒢, cutWeight G X = 1 := by
    intro X hXG
    have hXU : X ≠ Finset.univ := (hmax.1 X hXG).2.2
    let v : HasseNode 𝒢 := ⟨X, Finset.mem_insert_of_mem hXG⟩
    have hv_ne : v ≠ R.T.root := fun h => hXU (congrArg Subtype.val h)
    have hmem_X : ∀ i : Fin n, i ∈ X ↔ isAncestor R.T v (R.label i) := by
      intro i
      dsimp only [R, hasseTreeRep]
      rw [hasse_isAncestor_iff_subset hmax.1 hmax.2.2.1, hasseLabel_subset_iff hmax.2.2.1 i v.property]
    -- Rewrite `cutWeight G X` as double sum over `i ∈ X, j ∉ X`.
    have hsum_prod :
        cutWeight G X = ∑ p ∈ X ×ˢ (Finset.univ \ X),
          (2 : F) ^ (-((pathEdges R.T v (R.label p.1)).card : ℤ)) *
          (2 : F) ^ (-((pathEdges R.T (R.T.parent v) (R.label p.2)).card : ℤ)) := by
      unfold cutWeight
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (p : Fin n × Fin n) hp =>
        mkEdge p.1 p.2 (by
          intro heq
          have hm := Finset.mem_product.mp hp
          exact (Finset.mem_sdiff.mp hm.2).2 (heq ▸ hm.1))) ?_ ?_ ?_ ?_ |>.symm
      · intro p hp
        have hm := Finset.mem_product.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [edgeCrosses_mkEdge]
        simp [hm.1, (Finset.mem_sdiff.mp hm.2).2]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hm1 := Finset.mem_product.mp hp₁
        have hm2 := Finset.mem_product.mp hp₂
        rcases (mkEdge_eq_iff _ _).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact False.elim ((Finset.mem_sdiff.mp hm2.2).2 (h1 ▸ hm1.1))
      · intro e he
        have hcr := (Finset.mem_filter.mp he).2
        by_cases h1 : e.val.1 ∈ X
        · have h2 : e.val.2 ∉ X := fun h2 => hcr (by simp [h1, h2])
          refine ⟨(e.val.1, e.val.2), Finset.mem_product.mpr ⟨h1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, h2⟩⟩, mkEdge_eta e⟩
        · have h2 : e.val.2 ∈ X := by
            by_contra h2n; exact hcr (by simp [h1, h2n])
          refine ⟨(e.val.2, e.val.1), Finset.mem_product.mpr ⟨h2, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, h1⟩⟩, ?_⟩
          rw [mkEdge_symm]; exact mkEdge_eta e
      · intro p hp
        have hm := Finset.mem_product.mp hp
        have h1 : isAncestor R.T v (R.label p.1) := (hmem_X p.1).mp hm.1
        have h2 : ¬isAncestor R.T v (R.label p.2) :=
          fun h => (Finset.mem_sdiff.mp hm.2).2 ((hmem_X p.2).mpr h)
        have hsp := pathEdges_split_edge R.T hv_ne h1 h2
        have hdist : (pathEdges R.T (R.label p.1) (R.label p.2)).card =
            (pathEdges R.T v (R.label p.1)).card +
            (pathEdges R.T (R.T.parent v) (R.label p.2)).card + 1 := by
          rw [hsp.1, Finset.card_insert_of_notMem (by simp [hsp.2.1, hsp.2.2.1]),
            Finset.card_union_of_disjoint hsp.2.2.2]
        have h2ne : (2 : F) ≠ 0 := by norm_num
        dsimp only [G, treeFlowGraph]
        rw [hz_eq, hdist]
        push_cast
        rw [show (1 : ℤ) - (((pathEdges R.T v (R.label p.1)).card : ℤ) +
            ((pathEdges R.T (R.T.parent v) (R.label p.2)).card : ℤ) + 1) =
            -((pathEdges R.T v (R.label p.1)).card : ℤ) +
            -((pathEdges R.T (R.T.parent v) (R.label p.2)).card : ℤ) by ring,
          zpow_add₀ h2ne]
    rw [hsum_prod, Finset.sum_product,
      show (∑ i ∈ X, ∑ j ∈ Finset.univ \ X,
          (2 : F) ^ (-((pathEdges R.T v (R.label i)).card : ℤ)) *
          (2 : F) ^ (-((pathEdges R.T (R.T.parent v) (R.label j)).card : ℤ))) =
        (∑ i ∈ X, (2 : F) ^ (-((pathEdges R.T v (R.label i)).card : ℤ))) *
        (∑ j ∈ Finset.univ \ X,
          (2 : F) ^ (-((pathEdges R.T (R.T.parent v) (R.label j)).card : ℤ))) by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]]
    have hX_eq : X = Finset.univ.filter fun i : Fin n => isAncestor R.T v (R.label i) := by
      ext i; simp [hmem_X]
    have hXc_eq : Finset.univ \ X =
        Finset.univ.filter fun j : Fin n => ¬isAncestor R.T v (R.label j) := by
      ext j; simp [hmem_X]
    rw [hXc_eq, hX_eq, hflow_down _ v rfl hv_ne, hflow_up _ v hv_ne rfl, mul_one]
  -- Step 5: Assemble `minCutWeight = 1`, `beach (minCuts G hn) = 𝒢`, and `cutDim G hn = 2n - 3`.
  have hmc1 : minCutWeight G hn = 1 :=
    lemma29_maximal_crossFree_uniform_weight_is_minCut G hn hmax huni
  have hbeach_eq : beach hn0 (minCuts G hn) = 𝒢 := by
    apply Finset.Subset.antisymm
    · intro X hX
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
      have hAmc := (Finset.mem_filter.mp hA).2
      have hBnt : IsNontrivialCut n (beachShore hn0 A) := isNontrivialCut_beachShore hn0 hAmc.1
      have hB0 : (⟨0, hn0⟩ : Fin n) ∉ beachShore hn0 A := zero_not_mem_beachShore hn0 A
      by_contra hnot
      obtain ⟨Y, hYov⟩ := hmax.2.2.2 (beachShore hn0 A) hBnt hB0 hnot
      have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hYov).1
      have hYmc : Y ∈ minCuts G hn := Finset.mem_filter.mpr
        ⟨Finset.mem_univ Y, (hmax.1 Y hYG).2, by rw [hmc1]; exact huni Y hYG⟩
      have hBmc : beachShore hn0 A ∈ minCuts G hn := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hBnt, by rw [cutWeight_beachShore, hAmc.2]⟩
      have hcr : SetsCross (beachShore hn0 A) Y :=
        (setsCross_iff_setsOverlap_of_not_mem_zero hn0 hB0 (hmax.2.1 Y hYG)).mpr
          (Finset.mem_filter.mp hYov).2
      exact theorem30_complete_minCuts_crossFree hcomp hn _ hBmc Y hYmc hcr
    · intro X hXG
      have hXmc : X ∈ minCuts G hn := Finset.mem_filter.mpr
        ⟨Finset.mem_univ X, (hmax.1 X hXG).2, by rw [hmc1]; exact huni X hXG⟩
      refine Finset.mem_image.mpr ⟨X, hXmc, ?_⟩
      exact ite_eq_right_iff.mpr fun h => False.elim (hmax.2.1 X hXG h)
  have hdim_ge : 2 * n - 3 ≤ cutDim G hn := by
    have hli := lemma27_complete_crossFree_linearIndependent hcomp hn hmax.1 hmax.2.1 hmax.2.2.1
    have hspan_le : Submodule.span F (Set.range fun X : 𝒢 => cutEdgeVec G X.val) ≤ minCutSpan G hn := by
      rw [Submodule.span_le]
      rintro _ ⟨X, rfl⟩
      have hXmc : X.val ∈ minCuts G hn := Finset.mem_filter.mpr
        ⟨Finset.mem_univ X.val, (hmax.1 X.val X.property).2, by rw [hmc1]; exact huni X.val X.property⟩
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨X.val, hXmc, rfl⟩)
    have hfr := finrank_span_eq_card hli
    rw [Fintype.card_coe, corollary25_maximal_crossFree_card_eq hn hmax] at hfr
    exact hfr ▸ Submodule.finrank_mono hspan_le
  have hdim_eq : cutDim G hn = 2 * n - 3 :=
    le_antisymm (theorem1_cutDim_le G hn) hdim_ge
  exact ⟨hcomp, hmc1, hbeach_eq, hdim_eq⟩

/-- Canonical caterpillar maximal cross-free beach on `Fin n` (`n ≥ 2`): all non-zero singletons
`{i}` (`1 ≤ i < n`) together with nested prefixes `{1, ..., k}` (`2 ≤ k < n`). -/
def caterpillarBeach (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).filter fun i => i.val ≠ 0).image (fun i => {i}) ∪
    ((Finset.range n).filter fun k => 2 ≤ k).image
      (fun k => Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ k)

/-- `caterpillarBeach n` is a maximal cross-free beach on `Fin n` for every `n ≥ 2`. -/
theorem caterpillarBeach_isMaximal (n : ℕ) (hn : 2 ≤ n) :
    IsMaximalCrossFreeBeach (by omega : 0 < n) (caterpillarBeach n) := by
  have hn0 : 0 < n := by omega
  have hmem_iff : ∀ X : Finset (Fin n), X ∈ caterpillarBeach n ↔
      (∃ i : Fin n, i.val ≠ 0 ∧ X = {i}) ∨
      (∃ k : ℕ, 2 ≤ k ∧ k < n ∧ X = Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ k) := by
    intro X
    simp only [caterpillarBeach, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨k, ⟨hkn, hk2⟩, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨k, hk2, hkn, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨k, hk2, hkn, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨k, ⟨hkn, hk2⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases (hmem_iff X).mp hX with ⟨i, hi, rfl⟩ | ⟨k, hk2, hkn, rfl⟩
    · exact ⟨Finset.subset_univ _, (isNontrivialCut_singleton hn i).1,
        (isNontrivialCut_singleton hn i).2⟩
    · refine ⟨Finset.subset_univ _,
        ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩,
        fun heq => ?_⟩
      have hm : (⟨0, hn0⟩ : Fin n) ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ k) := by
        rw [heq]; exact Finset.mem_univ _
      have hge1 : 1 ≤ (⟨0, hn0⟩ : Fin n).val := (Finset.mem_filter.mp hm).2.1
      dsimp at hge1; omega
  · intro X hX h0in
    rcases (hmem_iff X).mp hX with ⟨i, hi, rfl⟩ | ⟨k, _, _, rfl⟩
    · exact hi (congrArg Fin.val (Finset.mem_singleton.mp h0in).symm)
    · exact (by omega : ¬(1 ≤ (0 : ℕ))) (Finset.mem_filter.mp h0in).2.1
  · intro A hA B hB hov
    rcases (hmem_iff A).mp hA with ⟨i, _, rfl⟩ | ⟨k₁, _, _, rfl⟩
    · obtain ⟨x, hx⟩ := hov.1
      have hxi : x = i := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      obtain ⟨y, hy⟩ := hov.2.1
      have hyi : y = i := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hy).1
      exact (Finset.mem_sdiff.mp hy).2 (hyi ▸ hxi ▸ (Finset.mem_inter.mp hx).2)
    · rcases (hmem_iff B).mp hB with ⟨j, _, rfl⟩ | ⟨k₂, _, _, rfl⟩
      · obtain ⟨x, hx⟩ := hov.1
        have hxj : x = j := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
        obtain ⟨y, hy⟩ := hov.2.2
        have hyj : y = j := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hy).1
        exact (Finset.mem_sdiff.mp hy).2 (hyj ▸ hxj ▸ (Finset.mem_inter.mp hx).1)
      · rcases le_total k₁ k₂ with hle | hle
        · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              (Finset.mem_filter.mp hx).2.1, le_trans (Finset.mem_filter.mp hx).2.2 hle⟩))) hov
        · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inr fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              (Finset.mem_filter.mp hx).2.1, le_trans (Finset.mem_filter.mp hx).2.2 hle⟩))) hov
  · intro X hnt h0X hnot
    -- Let `m = max {i.val | i ∈ X}`. Since `X ∉ caterpillarBeach`, `|X| ≥ 2` (so `m ≥ 2`), and
    -- some `j ∈ {1..m}` is missing from `X`; let `j` be the smallest such missing vertex.
    -- Then `X` overlaps the prefix `{1..m-1}` (or `{1..j}` if `j ≥ 2`!).
    have hX_ge2 : 2 ≤ X.card := by
      have h1 : 1 ≤ X.card := Finset.card_pos.mpr hnt.1
      by_contra hlt2
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
      have hi0 : i.val ≠ 0 := fun h => h0X (Finset.mem_singleton.mpr (Fin.ext h.symm))
      exact hnot ((hmem_iff {i}).mpr (Or.inl ⟨i, hi0, rfl⟩))
    obtain ⟨m, hmX, hm_max⟩ := Finset.exists_max_image X Fin.val hnt.1
    have hm_pos : 1 ≤ m.val := by
      by_contra h0
      have hm0 : (⟨0, hn0⟩ : Fin n) = m := Fin.ext (by dsimp; omega)
      exact h0X (hm0 ▸ hmX)
    have hm_ge2 : 2 ≤ m.val := by
      by_contra hlt2
      have hm1 : m.val = 1 := by omega
      have hsub1 : X ⊆ {m} := by
        intro x hx
        have hle := hm_max x hx
        have hx0 : x.val ≠ 0 := fun h => h0X ((Fin.ext h.symm : (⟨0, hn0⟩ : Fin n) = x) ▸ hx)
        exact Finset.mem_singleton.mpr (Fin.ext (by omega))
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_singleton] at hc; omega
    let Pm : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ m.val
    have hPmG : Pm ∈ caterpillarBeach n :=
      (hmem_iff Pm).mpr (Or.inr ⟨m.val, hm_ge2, m.isLt, rfl⟩)
    have hX_sub_Pm : X ⊆ Pm := by
      intro x hx
      have hx0 : x.val ≠ 0 := fun h => h0X ((Fin.ext h.symm : (⟨0, hn0⟩ : Fin n) = x) ▸ hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega, hm_max x hx⟩
    have hX_ne_Pm : X ≠ Pm := fun heq => hnot (heq ▸ hPmG)
    obtain ⟨miss, hmiss_Pm, hmiss_nX⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hX_sub_Pm, hX_ne_Pm⟩)
    have hmiss_lt : miss.val < m.val := by
      have hle := (Finset.mem_filter.mp hmiss_Pm).2.2
      have hne : miss ≠ m := fun h => hmiss_nX (h ▸ hmX)
      omega
    -- Check if `X` overlaps `P_{m-1}` (when `m ≥ 3`), or else `miss = 1, m = 2`, impossible since `|X| ≥ 2`!
    have hm_ge3 : 3 ≤ m.val := by
      by_contra hlt3
      have hm2 : m.val = 2 := by omega
      have hPm_card : Pm.card ≤ 2 := by
        have hsub2 : Pm ⊆ {⟨1, by omega⟩, ⟨2, by omega⟩} := by
          intro x hx
          have hf := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
      have hltc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hX_sub_Pm, hX_ne_Pm⟩)
      omega
    let Pprev : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val ≤ m.val - 1
    have hPprevG : Pprev ∈ caterpillarBeach n :=
      (hmem_iff Pprev).mpr (Or.inr ⟨m.val - 1, by omega, by have := m.isLt; omega, rfl⟩)
    obtain ⟨other, hother_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hmX]; omega : 0 < (X.erase m).card)
    have hother_ne : other ≠ m := (Finset.mem_erase.mp hother_er).1
    have hotherX : other ∈ X := (Finset.mem_erase.mp hother_er).2
    have hother_in : other ∈ Pprev := by
      have hle := hm_max other hotherX
      have ho0 : other.val ≠ 0 :=
        fun h => h0X ((Fin.ext h.symm : (⟨0, hn0⟩ : Fin n) = other) ▸ hotherX)
      have hne_v : other.val ≠ m.val := fun h => hother_ne (Fin.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ other, by omega, by omega⟩
    have hmiss_in : miss ∈ Pprev :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ miss, (Finset.mem_filter.mp hmiss_Pm).2.1, by omega⟩
    have hm_not : m ∉ Pprev := by
      simp only [Pprev, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]
      intro _; omega
    refine ⟨Pprev, Finset.mem_filter.mpr ⟨hPprevG,
      ⟨other, Finset.mem_inter.mpr ⟨hotherX, hother_in⟩⟩,
      ⟨m, Finset.mem_sdiff.mpr ⟨hmX, hm_not⟩⟩,
      ⟨miss, Finset.mem_sdiff.mpr ⟨hmiss_in, hmiss_nX⟩⟩⟩⟩

/-- **Theorem 2 (`theorem2_extremal_cutDim_tight`):** For every `n ≥ 2` and every linearly ordered
field `F`, there exists a complete weighted graph `G` on `Fin n` with `cutDim G hn = 2 * n - 3`. -/
theorem theorem2_extremal_cutDim_tight {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 2 ≤ n) :
    ∃ G : WeightedGraph n F, IsCompleteWeighted G ∧ minCutWeight G hn = 1 ∧ cutDim G hn = 2 * n - 3 := by
  have h := theorem31_tree_flow_realizes_maximal_crossFree (F := F) hn (caterpillarBeach_isMaximal n hn)
  exact ⟨treeFlowGraph (caterpillarBeach n), h.1, h.2.1, h.2.2.2⟩

end PNP.LLSZ21TreeFlowAndMergeTightnessCore
