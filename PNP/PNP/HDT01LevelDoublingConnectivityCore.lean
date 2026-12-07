/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-Doubling Spanning-Forest Hierarchy (Holm–de Lichtenberg–Thorup 2001)

This module formalizes the invariant and the amortized analysis of the deterministic fully
dynamic connectivity structure of Jacob Holm, Kristian de Lichtenberg, and Mikkel Thorup
(*Poly-Logarithmic Deterministic Fully-Dynamic Algorithms for Connectivity, Minimum Spanning
Tree, 2-Edge, and Biconnectivity*, *J. ACM* 48(4):723–760, 2001, `doi:10.1145/502090.502095`),
which supports updates in `O(log² n)` amortized time.

## Contents

1. **Connectivity (Section 1).** Undirected connectivity over finite edge sets, connected
   components, and the closure lemma `comp_subset_of_closed`.
2. **The invariant (Section 2).** `HDTInvariant n G`: the forest `F` is a subgraph, there are no
   self-loops, every forest slice `F_i` (forest edges of level `≥ i`) spans the graph slice
   `G_i`, and every component of `F_i` has at most `⌊n / 2 ^ i⌋` vertices. Consequences: queries
   are answered on the forest (`hdt01_query_correct`), every edge has
   `2 ^ (level + 1) ≤ n`, hence at most `⌊log₂ n⌋` levels (`hdt01_level_bound`), and the smaller
   side of a split level-`i` tree fits level `i + 1` (`smaller_half_bound`).
3. **Promotion (Section 3).** Raising the level-`i` forest edges of the smaller side, and then
   level-`i` non-tree edges inside it, preserves the invariant
   (`hdt01_promote_tree_preserves`, `hdt01_promote_nontree_preserves`), by the structural lemma
   `compSize_le_after_adding_inside`.
4. **Updates (Section 4).** Replacement edges for a deleted level-`ℓ` forest edge have level at
   most `ℓ` (`hdt01_replacement_level_le`); a replacement edge restores spanning
   (`replacement_restores_conn`); insertion, non-tree deletion, and tree deletion with a
   replacement preserve the invariant (`hdt01_insert_preserves`,
   `hdt01_delete_nontree_preserves`, `hdt01_delete_tree_with_replacement_preserves`).
5. **Amortization (Section 5).** With potential `Φ = ∑ e, (L - level e)`, every valid trace from
   the empty graph performs at most `L · #inserts` promotions (`hdt01_promotions_le`) and costs
   at most `(L + 1) · c` Euler-tour-tree operations per update (`hdt01_amortized_cost`): with
   `L ≤ ⌊log₂ n⌋` and `c = O(log n)` this is the `O(log² n)` amortized bound.
6. **Witnesses (Section 6).** The level table for `n = 32`, the large-side promotion violation
   `13 > 8`, and tightness of the charging bound.

## Honest Scope Notes

- **Abstraction level.** The module verifies the level structure, its invariant, and the
  charging argument at the level of edge sets and spanning forests. Euler-tour trees (the
  `O(log n)` data structure realizing each forest operation) are abstracted into the unit cost
  `c`; plain-list Euler tours are available in `facebookresearch/atlas-lean`
  (`CSLibExt/Algorithms/Lean/DataStructures/EulerTourTree.lean`), which this module credits and
  does not duplicate.
- **Replacement search.** The search itself (scanning non-tree edges incident to the smaller
  side) is represented by its postconditions: `hdt01_delete_tree_with_replacement_preserves`
  assumes that the replacement joins the two sides and that the higher levels were exhausted.
  The no-replacement case and the forest (acyclicity) property are not needed for the
  statements proved here and are not mechanized.
- **Later improvements** to the update time (Henzinger and King, *J. ACM* 46(4), 1999,
  `doi:10.1145/320211.320215`, randomized; Thorup, *STOC 2000*, `doi:10.1145/335305.335345`;
  Wulff-Nilsen, *SODA 2013*, `doi:10.1137/1.9781611973105.126`; Huang, Huang, Kopelowitz,
  Pettie, and Thorup, *TheoretiCS* 2, 2023, `doi:10.46298/theoretics.23.6`) are cited for
  context only.
-/

set_option autoImplicit false

namespace PNP.HDT01LevelDoublingConnectivityCore

open scoped BigOperators

/-! ## Section 1: Undirected Connectivity over Finite Edge Sets -/

/-- Adjacency in the undirected graph whose edges are the ordered pairs of `E`, read in either
orientation. -/
def Adj {V : Type} (E : Finset (V × V)) (u v : V) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- Connectivity: the reflexive–transitive closure of adjacency. -/
def Conn {V : Type} (E : Finset (V × V)) (u v : V) : Prop := Relation.ReflTransGen (Adj E) u v

/-- Adjacency is symmetric. -/
theorem adj_symm {V : Type} {E : Finset (V × V)} {u v : V} (h : Adj E u v) : Adj E v u :=
  Or.symm h

/-- Connectivity is reflexive. -/
theorem conn_refl {V : Type} (E : Finset (V × V)) (u : V) : Conn E u u :=
  Relation.ReflTransGen.refl

/-- Connectivity is transitive. -/
theorem conn_trans {V : Type} {E : Finset (V × V)} {u v w : V} (h₁ : Conn E u v)
    (h₂ : Conn E v w) : Conn E u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- An edge connects its endpoints. -/
theorem conn_of_adj {V : Type} {E : Finset (V × V)} {u v : V} (h : Adj E u v) : Conn E u v :=
  Relation.ReflTransGen.single h

/-- Connectivity is symmetric. -/
theorem conn_symm {V : Type} {E : Finset (V × V)} {u v : V} (h : Conn E u v) : Conn E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

/-- Connectivity is monotone under any adjacency-preserving change of the edge set. -/
theorem conn_of_adj_imp {V : Type} {E E' : Finset (V × V)}
    (h : ∀ x y, Adj E x y → Conn E' x y) {u v : V} (huv : Conn E u v) : Conn E' u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact conn_trans ih (h _ _ hbc)

/-- Connectivity is monotone in the edge set. -/
theorem conn_mono {V : Type} {E E' : Finset (V × V)} (hEE : E ⊆ E') {u v : V}
    (h : Conn E u v) : Conn E' u v :=
  conn_of_adj_imp (fun _ _ hxy => conn_of_adj (hxy.imp (fun hm => hEE hm) (fun hm => hEE hm))) h

open Classical in
/-- Connected component of `u` in the graph `E`, as a finite vertex set. -/
noncomputable def comp {V : Type} [Fintype V] (E : Finset (V × V)) (u : V) : Finset V :=
  Finset.univ.filter fun v => Conn E u v

/-- Number of vertices of the connected component of `u`. -/
noncomputable def compSize {V : Type} [Fintype V] (E : Finset (V × V)) (u : V) : ℕ :=
  (comp E u).card

/-- Membership in a connected component. -/
theorem mem_comp {V : Type} [Fintype V] {E : Finset (V × V)} {u v : V} :
    v ∈ comp E u ↔ Conn E u v := by
  classical
  simp [comp]

/-- A vertex set closed under adjacency contains the component of each of its members. -/
theorem comp_subset_of_closed {V : Type} [Fintype V] {E : Finset (V × V)} (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y, Adj E x y → y ∈ S) {u : V} (hu : u ∈ S) : comp E u ⊆ S := by
  intro v hv
  have hconn := mem_comp.mp hv
  clear hv
  induction hconn with
  | refl => exact hu
  | tail _ hbc ih => exact hS _ ih _ hbc

/-- A component never exceeds the vertex count. -/
theorem compSize_le_card {V : Type} [Fintype V] (E : Finset (V × V)) (u : V) :
    compSize E u ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- Two distinct connected vertices force a component of size at least two. -/
theorem two_le_compSize_of_conn {V : Type} [Fintype V] {E : Finset (V × V)} {u v : V}
    (h : Conn E u v) (hne : u ≠ v) : 2 ≤ compSize E u := by
  classical
  have hsub : ({u, v} : Finset V) ⊆ comp E u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact mem_comp.mpr (conn_refl E _)
    · rw [Finset.mem_singleton] at hx'
      rw [hx']
      exact mem_comp.mpr h
  calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ compSize E u := Finset.card_le_card hsub

/-- Component sizes are monotone under inclusion of components. -/
theorem compSize_le_of_conn_imp {V : Type} [Fintype V] {E E' : Finset (V × V)} {u : V}
    (h : ∀ v, Conn E u v → Conn E' u v) : compSize E u ≤ compSize E' u :=
  Finset.card_le_card fun v hv => mem_comp.mpr (h v (mem_comp.mp hv))

/-! ## Section 2: Level Graphs and the Level-Doubling Invariant -/

/-- A level graph: the current edge set, a designated spanning forest, and a level per edge. -/
structure LevelGraph (V : Type) : Type where
  -- Current edges of the dynamic graph.
  edges : Finset (V × V)
  -- Edges of the maintained spanning forest.
  tree : Finset (V × V)
  -- Level of each edge.
  level : V × V → ℕ

/-- Edges of `E` whose level is at least `i`. -/
def atLevel {V : Type} (E : Finset (V × V)) (level : V × V → ℕ) (i : ℕ) : Finset (V × V) :=
  E.filter fun e => i ≤ level e

/-- The level-`i` subgraph `G_i`: all edges of level at least `i`. -/
def LevelGraph.graphAt {V : Type} (G : LevelGraph V) (i : ℕ) : Finset (V × V) :=
  atLevel G.edges G.level i

/-- The level-`i` forest `F_i`: all forest edges of level at least `i`. -/
def LevelGraph.forestAt {V : Type} (G : LevelGraph V) (i : ℕ) : Finset (V × V) :=
  atLevel G.tree G.level i

/-- Membership in a level slice. -/
theorem mem_atLevel {V : Type} {E : Finset (V × V)} {level : V × V → ℕ} {i : ℕ} {e : V × V} :
    e ∈ atLevel E level i ↔ e ∈ E ∧ i ≤ level e :=
  Finset.mem_filter

/-- The level-`0` slice is the whole edge set. -/
theorem atLevel_zero {V : Type} (E : Finset (V × V)) (level : V × V → ℕ) :
    atLevel E level 0 = E :=
  Finset.filter_true_of_mem fun _ _ => Nat.zero_le _

/-- Level slices are nested: `G_j ⊆ G_i` for `i ≤ j`. -/
theorem atLevel_anti {V : Type} (E : Finset (V × V)) (level : V × V → ℕ) {i j : ℕ}
    (hij : i ≤ j) : atLevel E level j ⊆ atLevel E level i := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_atLevel.mp he
  exact mem_atLevel.mpr ⟨h1, le_trans hij h2⟩

/-- **The Holm–de Lichtenberg–Thorup invariant.** (1) The forest is a subgraph; (2) there are no
self-loops; (3) at every level `i` the forest slice `F_i` spans the graph slice `G_i` (so `F` is
a maximum spanning forest with respect to levels); (4) every component of `F_i` has at most
`⌊n / 2 ^ i⌋` vertices, stated as `|C| · 2 ^ i ≤ n`. -/
structure HDTInvariant {V : Type} [Fintype V] (n : ℕ) (G : LevelGraph V) : Prop where
  -- The forest is a subgraph.
  tree_sub : G.tree ⊆ G.edges
  -- No self-loops.
  loopless : ∀ e ∈ G.edges, e.1 ≠ e.2
  -- `F_i` spans `G_i` at every level.
  span : ∀ (i : ℕ) (u v : V), Conn (G.graphAt i) u v → Conn (G.forestAt i) u v
  -- Level-doubling size bound.
  size : ∀ (i : ℕ) (u : V), compSize (G.forestAt i) u * 2 ^ i ≤ n

/-- The multiplicative size bound is the floor bound `|C| ≤ ⌊n / 2 ^ i⌋`. -/
theorem size_bound_iff_floor (s i n : ℕ) : s * 2 ^ i ≤ n ↔ s ≤ n / 2 ^ i :=
  (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).symm

/-- **Query correctness.** Under the invariant, connectivity in the graph coincides with
connectivity in the level-`0` forest, so queries can be answered on the forest alone. -/
theorem hdt01_query_correct {V : Type} [Fintype V] {n : ℕ} {G : LevelGraph V}
    (hG : HDTInvariant n G) (u v : V) : Conn G.edges u v ↔ Conn G.tree u v := by
  constructor
  · intro h
    have h0 := hG.span 0 u v (by unfold LevelGraph.graphAt; rwa [atLevel_zero])
    unfold LevelGraph.forestAt at h0
    rwa [atLevel_zero] at h0
  · exact conn_mono hG.tree_sub

/-- **Level cap `L ≤ ⌊log₂ n⌋`.** Under the invariant every edge `e` satisfies
`2 ^ (level e + 1) ≤ n`: both endpoints lie in one component of `F_{level e}`, which has at least
two and at most `⌊n / 2 ^ (level e)⌋` vertices. Hence `level e < ⌊log₂ n⌋`, and at most
`⌊log₂ n⌋` levels are ever populated. -/
theorem hdt01_level_bound {V : Type} [Fintype V] {n : ℕ} {G : LevelGraph V}
    (hG : HDTInvariant n G) {e : V × V} (he : e ∈ G.edges) :
    2 ^ (G.level e + 1) ≤ n ∧ G.level e + 1 ≤ Nat.log 2 n := by
  have hne := hG.loopless e he
  have hmem : (e.1, e.2) ∈ G.graphAt (G.level e) := mem_atLevel.mpr ⟨he, le_refl _⟩
  have hconn := hG.span _ _ _ (conn_of_adj (Or.inl hmem))
  have h2 := two_le_compSize_of_conn hconn hne
  have hsz := hG.size (G.level e) e.1
  have hpow : 2 ^ (G.level e + 1) ≤ n := by
    calc 2 ^ (G.level e + 1) = 2 * 2 ^ G.level e := by ring
      _ ≤ compSize (G.forestAt (G.level e)) e.1 * 2 ^ G.level e := Nat.mul_le_mul_right _ h2
      _ ≤ n := hsz
  exact ⟨hpow, Nat.le_log_of_pow_le (by norm_num) hpow⟩

/-- **Smaller-half arithmetic.** Splitting a level-`i` tree of at most `⌊n / 2 ^ i⌋` vertices
into two sides, the smaller side has at most `⌊n / 2 ^ (i + 1)⌋` vertices. -/
theorem smaller_half_bound {s₁ s₂ i n : ℕ} (hle : s₁ ≤ s₂) (hsum : (s₁ + s₂) * 2 ^ i ≤ n) :
    s₁ * 2 ^ (i + 1) ≤ n := by
  calc s₁ * 2 ^ (i + 1) = (s₁ + s₁) * 2 ^ i := by ring
    _ ≤ (s₁ + s₂) * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n := hsum

/-- Floor form of the smaller-half bound. -/
theorem smaller_half_floor {s₁ s₂ i n : ℕ} (hle : s₁ ≤ s₂) (hsum : s₁ + s₂ ≤ n / 2 ^ i) :
    s₁ ≤ n / 2 ^ (i + 1) :=
  (size_bound_iff_floor _ _ _).mp
    (smaller_half_bound hle ((size_bound_iff_floor _ _ _).mpr hsum))

/-! ## Section 3: Promotion Preserves the Invariant -/

/-- **Structural promotion lemma.** Let `E₁` arise from `E₀` by adding edges whose endpoints lie
in a vertex set `S` that is closed under `E₀`-adjacency. If `|S| ≤ m` and every `E₀`-component
has at most `m` vertices, then every `E₁`-component has at most `m` vertices: components meeting
`S` stay inside `S`, and all others are unchanged. -/
theorem compSize_le_after_adding_inside {V : Type} [Fintype V] {E₀ E₁ : Finset (V × V)}
    (S : Finset V) (m : ℕ)
    (hnew : ∀ x y, Adj E₁ x y → Adj E₀ x y ∨ (x ∈ S ∧ y ∈ S))
    (hclosed : ∀ x ∈ S, ∀ y, Adj E₀ x y → y ∈ S)
    (hS : S.card ≤ m) (hold : ∀ u, compSize E₀ u ≤ m) (u : V) : compSize E₁ u ≤ m := by
  by_cases hu : u ∈ S
  · have hclosed₁ : ∀ x ∈ S, ∀ y, Adj E₁ x y → y ∈ S := by
      intro x hx y hxy
      rcases hnew x y hxy with h0 | ⟨_, hy⟩
      · exact hclosed x hx y h0
      · exact hy
    exact le_trans (Finset.card_le_card (comp_subset_of_closed S hclosed₁ hu)) hS
  · have hkey : ∀ v, Conn E₁ u v → v ∉ S ∧ Conn E₀ u v := by
      intro v hv
      induction hv with
      | refl => exact ⟨hu, conn_refl E₀ u⟩
      | tail _ hbc ih =>
        obtain ⟨hb, hub⟩ := ih
        rcases hnew _ _ hbc with h0 | ⟨hbS, _⟩
        · refine ⟨fun hc => hb (hclosed _ hc _ (adj_symm h0)), conn_trans hub (conn_of_adj h0)⟩
        · exact absurd hbS hb
    exact le_trans (compSize_le_of_conn_imp fun v hv => (hkey v hv).2) (hold u)

/-- Raise the level of every edge in `P` by one. -/
def LevelGraph.promote {V : Type} [DecidableEq V] (G : LevelGraph V) (P : Finset (V × V)) :
    LevelGraph V :=
  { edges := G.edges
    tree := G.tree
    level := fun e => if e ∈ P then G.level e + 1 else G.level e }

/-- Promoting level-`i` edges leaves every slice other than level `i + 1` unchanged. -/
theorem atLevel_promote_of_ne {V : Type} [DecidableEq V] (E : Finset (V × V))
    (level : V × V → ℕ) (P : Finset (V × V)) {i j : ℕ} (hP : ∀ e ∈ P, level e = i)
    (hj : j ≠ i + 1) :
    atLevel E (fun e => if e ∈ P then level e + 1 else level e) j = atLevel E level j := by
  ext e
  rw [mem_atLevel, mem_atLevel]
  by_cases he : e ∈ P
  · have hl := hP e he
    simp only [he, ↓reduceIte]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  · simp only [he, ↓reduceIte]

/-- Promoting level-`i` edges adds exactly the promoted edges of `E` to the level-`(i + 1)`
slice. -/
theorem mem_atLevel_promote_succ {V : Type} [DecidableEq V] (E : Finset (V × V))
    (level : V × V → ℕ) (P : Finset (V × V)) {i : ℕ} (hP : ∀ e ∈ P, level e = i) (e : V × V) :
    e ∈ atLevel E (fun e => if e ∈ P then level e + 1 else level e) (i + 1) ↔
      e ∈ atLevel E level (i + 1) ∨ (e ∈ E ∧ e ∈ P) := by
  rw [mem_atLevel, mem_atLevel]
  by_cases he : e ∈ P
  · have hl := hP e he
    simp only [he, ↓reduceIte]
    constructor
    · rintro ⟨h1, _⟩
      exact Or.inr ⟨h1, trivial⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  · simp only [he, ↓reduceIte]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact h.elim

/-- **Tree-edge promotion preserves the invariant.** Let `P` be a set of level-`i` forest edges
with both endpoints in a vertex set `S` that is closed under `F_{i+1}`-adjacency and satisfies
`|S| · 2 ^ (i + 1) ≤ n` (the smaller side of a split level-`i` tree). Raising `P` to level
`i + 1` preserves all four parts of the Holm–de Lichtenberg–Thorup invariant. -/
theorem hdt01_promote_tree_preserves {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : LevelGraph V} (hG : HDTInvariant n G) (P : Finset (V × V)) (S : Finset V) (i : ℕ)
    (hP : ∀ e ∈ P, e ∈ G.tree ∧ G.level e = i ∧ e.1 ∈ S ∧ e.2 ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y, Adj (G.forestAt (i + 1)) x y → y ∈ S)
    (hS : S.card * 2 ^ (i + 1) ≤ n) : HDTInvariant n (G.promote P) := by
  have hlev : ∀ e ∈ P, G.level e = i := fun e he => (hP e he).2.1
  refine ⟨hG.tree_sub, hG.loopless, ?_, ?_⟩
  · intro j u v huv
    by_cases hj : j = i + 1
    · subst hj
      refine conn_of_adj_imp ?_ huv
      intro x y hxy
      have hstep : ∀ a b : V, (a, b) ∈ (G.promote P).graphAt (i + 1) →
          Conn ((G.promote P).forestAt (i + 1)) a b := by
        intro a b hab
        rcases (mem_atLevel_promote_succ G.edges G.level P hlev (a, b)).mp hab with h0 | ⟨_, hp⟩
        · have hc := hG.span (i + 1) a b (conn_of_adj (Or.inl h0))
          refine conn_of_adj_imp ?_ hc
          intro p q hpq
          refine conn_of_adj (hpq.imp ?_ ?_)
          · intro hm
            exact (mem_atLevel_promote_succ G.tree G.level P hlev (p, q)).mpr (Or.inl hm)
          · intro hm
            exact (mem_atLevel_promote_succ G.tree G.level P hlev (q, p)).mpr (Or.inl hm)
        · exact conn_of_adj (Or.inl
            ((mem_atLevel_promote_succ G.tree G.level P hlev (a, b)).mpr
              (Or.inr ⟨(hP _ hp).1, hp⟩)))
      rcases hxy with h | h
      · exact hstep x y h
      · exact conn_symm (hstep y x h)
    · have e1 : (G.promote P).graphAt j = G.graphAt j :=
        atLevel_promote_of_ne G.edges G.level P hlev hj
      have e2 : (G.promote P).forestAt j = G.forestAt j :=
        atLevel_promote_of_ne G.tree G.level P hlev hj
      rw [e1] at huv
      rw [e2]
      exact hG.span j u v huv
  · intro j u
    by_cases hj : j = i + 1
    · subst hj
      have hbound : compSize ((G.promote P).forestAt (i + 1)) u ≤ n / 2 ^ (i + 1) := by
        refine compSize_le_after_adding_inside (E₀ := G.forestAt (i + 1)) S (n / 2 ^ (i + 1))
          ?_ hclosed ((size_bound_iff_floor _ _ _).mp hS)
          (fun u' => (size_bound_iff_floor _ _ _).mp (hG.size (i + 1) u')) u
        intro x y hxy
        rcases hxy with h | h
        · rcases (mem_atLevel_promote_succ G.tree G.level P hlev (x, y)).mp h with h0 | ⟨_, hp⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inr ⟨(hP _ hp).2.2.1, (hP _ hp).2.2.2⟩
        · rcases (mem_atLevel_promote_succ G.tree G.level P hlev (y, x)).mp h with h0 | ⟨_, hp⟩
          · exact Or.inl (Or.inr h0)
          · exact Or.inr ⟨(hP _ hp).2.2.2, (hP _ hp).2.2.1⟩
      exact (size_bound_iff_floor _ _ _).mpr hbound
    · have e2 : (G.promote P).forestAt j = G.forestAt j :=
        atLevel_promote_of_ne G.tree G.level P hlev hj
      rw [e2]
      exact hG.size j u

/-- **Non-tree-edge promotion preserves the invariant.** Let `P` be a set of level-`i` non-tree
edges whose endpoints are already connected in `F_{i+1}` (the replacement search only promotes
non-tree edges with both endpoints in the smaller side, after that side's level-`i` tree edges
were promoted). Raising `P` to level `i + 1` preserves the invariant. -/
theorem hdt01_promote_nontree_preserves {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : LevelGraph V} (hG : HDTInvariant n G) (P : Finset (V × V)) (i : ℕ)
    (hP : ∀ e ∈ P, e ∉ G.tree ∧ G.level e = i ∧ Conn (G.forestAt (i + 1)) e.1 e.2) :
    HDTInvariant n (G.promote P) := by
  have hlev : ∀ e ∈ P, G.level e = i := fun e he => (hP e he).2.1
  have hforest : ∀ j, (G.promote P).forestAt j = G.forestAt j := by
    intro j
    by_cases hj : j = i + 1
    · subst hj
      ext e
      rw [LevelGraph.forestAt, LevelGraph.forestAt]
      change e ∈ atLevel G.tree (fun e => if e ∈ P then G.level e + 1 else G.level e) (i + 1) ↔ _
      rw [mem_atLevel_promote_succ G.tree G.level P hlev e]
      constructor
      · rintro (h | ⟨ht, hp⟩)
        · exact h
        · exact absurd ht (hP e hp).1
      · exact Or.inl
    · exact atLevel_promote_of_ne G.tree G.level P hlev hj
  refine ⟨hG.tree_sub, hG.loopless, ?_, ?_⟩
  · intro j u v huv
    rw [hforest]
    by_cases hj : j = i + 1
    · subst hj
      refine conn_of_adj_imp ?_ huv
      intro x y hxy
      have hstep : ∀ a b : V, (a, b) ∈ (G.promote P).graphAt (i + 1) →
          Conn (G.forestAt (i + 1)) a b := by
        intro a b hab
        rcases (mem_atLevel_promote_succ G.edges G.level P hlev (a, b)).mp hab with h0 | ⟨_, hp⟩
        · exact hG.span (i + 1) a b (conn_of_adj (Or.inl h0))
        · exact (hP _ hp).2.2
      rcases hxy with h | h
      · exact hstep x y h
      · exact conn_symm (hstep y x h)
    · have e1 : (G.promote P).graphAt j = G.graphAt j :=
        atLevel_promote_of_ne G.edges G.level P hlev hj
      rw [e1] at huv
      exact hG.span j u v huv
  · intro j u
    rw [hforest]
    exact hG.size j u

/-! ## Section 4: Replacement Edges, Deletions, and Insertions -/

/-- **Replacement edges live at or below the deleted level.** Let `e` be a forest edge of level
`ℓ` whose removal disconnects its endpoints in the forest. Under the invariant, every graph edge
`f` joining the side of `e.1` to the side of `e.2` has level at most `ℓ`; so the replacement
search may start at level `ℓ` and proceed downwards. -/
theorem hdt01_replacement_level_le {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : LevelGraph V} (hG : HDTInvariant n G) {e f : V × V}
    (hcut : ¬ Conn (G.tree.erase e) e.1 e.2) (hf : f ∈ G.edges)
    (hf1 : Conn (G.tree.erase e) e.1 f.1) (hf2 : Conn (G.tree.erase e) f.2 e.2) :
    G.level f ≤ G.level e := by
  by_contra hlt
  have hmem : (f.1, f.2) ∈ G.graphAt (G.level f) := mem_atLevel.mpr ⟨hf, le_refl _⟩
  have hconn := hG.span _ _ _ (conn_of_adj (Or.inl hmem))
  have hsub : G.forestAt (G.level f) ⊆ G.tree.erase e := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := mem_atLevel.mp hg
    refine Finset.mem_erase.mpr ⟨?_, hg1⟩
    rintro rfl
    omega
  exact hcut (conn_trans hf1 (conn_trans (conn_mono hsub hconn) hf2))

/-- **A replacement edge restores spanning.** If `f` joins the two sides of the removed edge
`e`, then swapping `e` for `f` preserves all connectivity of the edge set. -/
theorem replacement_restores_conn {V : Type} [DecidableEq V] {E : Finset (V × V)}
    {e f : V × V} (hf1 : Conn (E.erase e) e.1 f.1) (hf2 : Conn (E.erase e) f.2 e.2)
    {u v : V} (huv : Conn E u v) : Conn (insert f (E.erase e)) u v := by
  have hsub : E.erase e ⊆ insert f (E.erase e) := Finset.subset_insert _ _
  have hdetour : Conn (insert f (E.erase e)) e.1 e.2 :=
    conn_trans (conn_mono hsub hf1)
      (conn_trans (conn_of_adj (Or.inl (Finset.mem_insert_self _ _))) (conn_mono hsub hf2))
  have hstep : ∀ a b : V, (a, b) ∈ E → Conn (insert f (E.erase e)) a b := by
    intro a b hab
    by_cases h1 : (a, b) = e
    · have ha : a = e.1 := congrArg Prod.fst h1
      have hb : b = e.2 := congrArg Prod.snd h1
      rw [ha, hb]
      exact hdetour
    · exact conn_of_adj (Or.inl (hsub (Finset.mem_erase.mpr ⟨h1, hab⟩)))
  refine conn_of_adj_imp ?_ huv
  intro x y hxy
  rcases hxy with h | h
  · exact hstep x y h
  · exact conn_symm (hstep y x h)

/-- Delete a non-tree edge (one stored orientation). -/
def LevelGraph.deleteNonTree {V : Type} [DecidableEq V] (G : LevelGraph V) (e : V × V) :
    LevelGraph V :=
  { edges := G.edges.erase e, tree := G.tree, level := G.level }

/-- **Deleting a non-tree edge preserves the invariant** (no structural work is needed). -/
theorem hdt01_delete_nontree_preserves {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : LevelGraph V} (hG : HDTInvariant n G) {e : V × V} (he : e ∉ G.tree) :
    HDTInvariant n (G.deleteNonTree e) := by
  refine ⟨?_, ?_, ?_, hG.size⟩
  · intro f hf
    exact Finset.mem_erase.mpr ⟨fun hfe => he (hfe ▸ hf), hG.tree_sub hf⟩
  · intro f hf
    exact hG.loopless f (Finset.mem_of_mem_erase hf)
  · intro i u v huv
    refine hG.span i u v (conn_mono ?_ huv)
    intro f hf
    obtain ⟨h1, h2⟩ := mem_atLevel.mp hf
    exact mem_atLevel.mpr ⟨Finset.mem_of_mem_erase h1, h2⟩

/-- Insert a new edge at level `0`, as a forest edge when `asTree` holds. -/
def LevelGraph.insertEdge {V : Type} [DecidableEq V] (G : LevelGraph V) (e : V × V)
    (asTree : Bool) : LevelGraph V :=
  { edges := insert e G.edges
    tree := if asTree then insert e G.tree else G.tree
    level := Function.update G.level e 0 }

/-- **Insertion preserves the invariant.** A new non-loop edge enters at level `0`; it joins
the forest exactly when its endpoints were disconnected. Only the level-`0` slices change, and
the level-`0` size bound is the trivial bound `|C| ≤ n`. -/
theorem hdt01_insert_preserves {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : LevelGraph V} (hG : HDTInvariant n G) (hn : Fintype.card V ≤ n) {e : V × V}
    (he : e ∉ G.edges) (hloop : e.1 ≠ e.2) (asTree : Bool)
    (hT : asTree = false → Conn G.tree e.1 e.2) : HDTInvariant n (G.insertEdge e asTree) := by
  have heT : e ∉ G.tree := fun h => he (hG.tree_sub h)
  have hlevel : ∀ f, f ≠ e → Function.update G.level e 0 f = G.level f :=
    fun f hf => Function.update_of_ne hf _ _
  have hslice : ∀ (E : Finset (V × V)) (j : ℕ), 1 ≤ j → e ∉ E →
      atLevel (insert e E) (Function.update G.level e 0) j = atLevel E G.level j := by
    intro E j hj heE
    ext f
    rw [mem_atLevel, mem_atLevel]
    by_cases hfe : f = e
    · subst hfe
      simp only [Function.update_self, Finset.mem_insert, true_or, true_and]
      constructor
      · intro h
        omega
      · rintro ⟨h, _⟩
        exact absurd h heE
    · rw [hlevel f hfe, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h2⟩
        · exact absurd h hfe
        · exact ⟨h, h2⟩
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
  have hsliceT : ∀ (j : ℕ), 1 ≤ j →
      (G.insertEdge e asTree).forestAt j = G.forestAt j := by
    intro j hj
    cases asTree with
    | true => exact hslice G.tree j hj heT
    | false =>
      change atLevel G.tree (Function.update G.level e 0) j = atLevel G.tree G.level j
      ext f
      rw [mem_atLevel, mem_atLevel]
      constructor
      · rintro ⟨h1, h2⟩
        have hfe : f ≠ e := fun hfe => heT (hfe ▸ h1)
        rw [hlevel f hfe] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hfe : f ≠ e := fun hfe => heT (hfe ▸ h1)
        rw [hlevel f hfe]
        exact ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases asTree with
    | true => exact Finset.insert_subset_insert _ hG.tree_sub
    | false => exact fun f hf => Finset.mem_insert_of_mem (hG.tree_sub hf)
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact hloop
    · exact hG.loopless f hf'
  · intro j u v huv
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hg0 : (G.insertEdge e asTree).graphAt 0 = insert e G.edges := atLevel_zero _ _
      have hf0 : (G.insertEdge e asTree).forestAt 0 = (G.insertEdge e asTree).tree :=
        atLevel_zero _ _
      rw [hg0] at huv
      rw [hf0]
      have htree : G.tree ⊆ (G.insertEdge e asTree).tree := by
        cases asTree with
        | true => exact Finset.subset_insert _ _
        | false => exact fun f hf => hf
      have hedge : Conn (G.insertEdge e asTree).tree e.1 e.2 := by
        cases hasTree : asTree with
        | true =>
          exact conn_of_adj (Or.inl (by
            change (e.1, e.2) ∈ insert e G.tree
            exact Finset.mem_insert_self _ _))
        | false =>
          have h1 := hT hasTree
          subst hasTree
          exact conn_mono htree h1
      have hstep : ∀ a b : V, (a, b) ∈ insert e G.edges →
          Conn (G.insertEdge e asTree).tree a b := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h | h
        · have ha : a = e.1 := congrArg Prod.fst h
          have hb : b = e.2 := congrArg Prod.snd h
          rw [ha, hb]
          exact hedge
        · have h0 := (hdt01_query_correct hG a b).mp (conn_of_adj (Or.inl h))
          exact conn_mono htree h0
      refine conn_of_adj_imp ?_ huv
      intro x y hxy
      rcases hxy with h | h
      · exact hstep x y h
      · exact conn_symm (hstep y x h)
    · have hg : (G.insertEdge e asTree).graphAt j = G.graphAt j := hslice G.edges j hj he
      rw [hg] at huv
      rw [hsliceT j hj]
      exact hG.span j u v huv
  · intro j u
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [pow_zero, Nat.mul_one]
      exact le_trans (compSize_le_card _ _) hn
    · rw [hsliceT j hj]
      exact hG.size j u

/-- Level slices commute with erasing an edge. -/
theorem atLevel_erase {V : Type} [DecidableEq V] (E : Finset (V × V)) (level : V × V → ℕ)
    (e : V × V) (j : ℕ) : atLevel (E.erase e) level j = (atLevel E level j).erase e := by
  ext g
  simp only [mem_atLevel, Finset.mem_erase]
  tauto

/-- Delete the forest edge `e` and install the replacement edge `f` as a forest edge. -/
def LevelGraph.replaceTreeEdge {V : Type} [DecidableEq V] (G : LevelGraph V) (e f : V × V) :
    LevelGraph V :=
  { edges := G.edges.erase e, tree := insert f (G.tree.erase e), level := G.level }

/-- **Deleting a forest edge with a replacement preserves the invariant.** Let `e` be a forest
edge and `f ≠ e` a graph edge of level at most `level e` that joins the two sides of `e` inside
every forest slice `F_j`, `j ≤ level f`, while at every level `j > level f` the replacement
search was exhausted (each remaining edge of `G_j` has its endpoints connected in `F_j` minus
`e`). Then removing `e` and adding `f` to the forest preserves the invariant. -/
theorem hdt01_delete_tree_with_replacement_preserves {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} {G : LevelGraph V} (hG : HDTInvariant n G) {e f : V × V} (he : e ∈ G.tree)
    (hf : f ∈ G.edges) (hfe : f ≠ e) (hlev : G.level f ≤ G.level e)
    (hjoin : ∀ j, j ≤ G.level f →
      Conn ((G.forestAt j).erase e) e.1 f.1 ∧ Conn ((G.forestAt j).erase e) f.2 e.2)
    (hexh : ∀ j, G.level f < j → ∀ g ∈ (G.graphAt j).erase e,
      Conn ((G.forestAt j).erase e) g.1 g.2) :
    HDTInvariant n (G.replaceTreeEdge e f) := by
  have hGr : ∀ j, (G.replaceTreeEdge e f).graphAt j = (G.graphAt j).erase e :=
    fun j => atLevel_erase G.edges G.level e j
  have hFlo : ∀ j, j ≤ G.level f →
      (G.replaceTreeEdge e f).forestAt j = insert f ((G.forestAt j).erase e) := by
    intro j hj
    ext g
    change g ∈ atLevel (insert f (G.tree.erase e)) G.level j ↔
      g ∈ insert f ((atLevel G.tree G.level j).erase e)
    simp only [mem_atLevel, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h | ⟨h1, h2⟩, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl h, by rw [h]; exact hj⟩
      · exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
  have hFhi : ∀ j, G.level f < j →
      (G.replaceTreeEdge e f).forestAt j = (G.forestAt j).erase e := by
    intro j hj
    ext g
    change g ∈ atLevel (insert f (G.tree.erase e)) G.level j ↔
      g ∈ (atLevel G.tree G.level j).erase e
    simp only [mem_atLevel, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨h | ⟨h1, h2⟩, h3⟩
      · rw [h] at h3
        omega
      · exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · rw [h]
      exact Finset.mem_erase.mpr ⟨hfe, hf⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h
      exact Finset.mem_erase.mpr ⟨h1, hG.tree_sub h2⟩
  · intro g hg
    exact hG.loopless g (Finset.mem_of_mem_erase hg)
  · intro j u v huv
    rw [hGr] at huv
    rcases Nat.lt_or_ge (G.level f) j with hj | hj
    · rw [hFhi j hj]
      refine conn_of_adj_imp ?_ huv
      intro x y hxy
      rcases hxy with h | h
      · exact hexh j hj (x, y) h
      · exact conn_symm (hexh j hj (y, x) h)
    · rw [hFlo j hj]
      have h0 := hG.span j u v (conn_mono (Finset.erase_subset _ _) huv)
      exact replacement_restores_conn (hjoin j hj).1 (hjoin j hj).2 h0
  · intro j u
    refine le_trans (Nat.mul_le_mul_right _ ?_) (hG.size j u)
    refine compSize_le_of_conn_imp fun v hv => ?_
    rcases Nat.lt_or_ge (G.level f) j with hj | hj
    · rw [hFhi j hj] at hv
      exact conn_mono (Finset.erase_subset _ _) hv
    · rw [hFlo j hj] at hv
      have heF : (e.1, e.2) ∈ G.forestAt j := mem_atLevel.mpr ⟨he, le_trans hj hlev⟩
      have hsub : (G.forestAt j).erase e ⊆ G.forestAt j := Finset.erase_subset _ _
      have hfconn : Conn (G.forestAt j) f.1 f.2 :=
        conn_trans (conn_symm (conn_mono hsub (hjoin j hj).1))
          (conn_trans (conn_of_adj (Or.inl heF)) (conn_symm (conn_mono hsub (hjoin j hj).2)))
      have hstep : ∀ a b : V, (a, b) ∈ insert f ((G.forestAt j).erase e) →
          Conn (G.forestAt j) a b := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h | h
        · have ha : a = f.1 := congrArg Prod.fst h
          have hb : b = f.2 := congrArg Prod.snd h
          rw [ha, hb]
          exact hfconn
        · exact conn_of_adj (Or.inl (hsub h))
      refine conn_of_adj_imp ?_ hv
      intro x y hxy
      rcases hxy with h | h
      · exact hstep x y h
      · exact conn_symm (hstep y x h)

/-! ## Section 5: Charge-to-Level-Increment Amortization -/

/-- A step of the level-structure update trace over edge identifiers `α`. -/
inductive LevelStep (α : Type) : Type where
  | insert (e : α)
  | delete (e : α)
  | promote (e : α)

/-- State of the amortization ledger: the present edges and their levels. -/
structure LevelState (α : Type) : Type where
  -- Edges currently present.
  present : Finset α
  -- Level of each edge.
  level : α → ℕ

/-- One valid step under level cap `L`: an absent edge is inserted at level `0`, a present edge
is deleted, or a present edge of level below `L` is promoted by one level. -/
inductive ValidStep {α : Type} [DecidableEq α] (L : ℕ) :
    LevelState α → LevelStep α → LevelState α → Prop where
  | insert (s : LevelState α) (e : α) (he : e ∉ s.present) :
      ValidStep L s (.insert e) ⟨insert e s.present, Function.update s.level e 0⟩
  | delete (s : LevelState α) (e : α) (he : e ∈ s.present) :
      ValidStep L s (.delete e) ⟨s.present.erase e, s.level⟩
  | promote (s : LevelState α) (e : α) (he : e ∈ s.present) (hlt : s.level e < L) :
      ValidStep L s (.promote e) ⟨s.present, Function.update s.level e (s.level e + 1)⟩

/-- A valid run: a chain of valid steps. -/
inductive ValidRun {α : Type} [DecidableEq α] (L : ℕ) :
    LevelState α → List (LevelStep α) → LevelState α → Prop where
  | nil (s : LevelState α) : ValidRun L s [] s
  | cons {s s' s'' : LevelState α} {st : LevelStep α} {rest : List (LevelStep α)}
      (hstep : ValidStep L s st s') (hrest : ValidRun L s' rest s'') :
      ValidRun L s (st :: rest) s''

/-- Insertion indicator of a step. -/
def stepInsert {α : Type} : LevelStep α → ℕ
  | .insert _ => 1
  | .delete _ => 0
  | .promote _ => 0

/-- Deletion indicator of a step. -/
def stepDelete {α : Type} : LevelStep α → ℕ
  | .insert _ => 0
  | .delete _ => 1
  | .promote _ => 0

/-- Promotion indicator of a step. -/
def stepPromote {α : Type} : LevelStep α → ℕ
  | .insert _ => 0
  | .delete _ => 0
  | .promote _ => 1

/-- Number of insertions in a trace. -/
def numInserts {α : Type} (l : List (LevelStep α)) : ℕ := (l.map stepInsert).sum

/-- Number of deletions in a trace. -/
def numDeletes {α : Type} (l : List (LevelStep α)) : ℕ := (l.map stepDelete).sum

/-- Number of level promotions in a trace. -/
def numPromotes {α : Type} (l : List (LevelStep α)) : ℕ := (l.map stepPromote).sum

/-- **The potential `Φ = ∑ e, (L - level e)`**: the number of promotions the present edges can
still absorb. -/
def potential {α : Type} (L : ℕ) (s : LevelState α) : ℕ := ∑ e ∈ s.present, (L - s.level e)

/-- Single-step potential accounting: an insertion adds `L` units, a deletion adds none, and
every promotion consumes exactly one unit. -/
theorem potential_step {α : Type} [DecidableEq α] {L : ℕ} {s s' : LevelState α}
    {st : LevelStep α} (h : ValidStep L s st s') :
    potential L s' + stepPromote st ≤ potential L s + L * stepInsert st := by
  cases h with
  | insert e he =>
    have hsum : potential L ⟨insert e s.present, Function.update s.level e 0⟩ =
        L + potential L s := by
      unfold potential
      dsimp only
      rw [Finset.sum_insert he, Function.update_self, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxe : x ≠ e := fun hxe => he (hxe ▸ hx)
      rw [Function.update_of_ne hxe]
    rw [hsum]
    simp only [stepPromote, stepInsert]
    omega
  | delete e he =>
    have hle : potential L ⟨s.present.erase e, s.level⟩ ≤ potential L s :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    simp only [stepPromote, stepInsert]
    omega
  | promote e he hlt =>
    have hsum : potential L ⟨s.present, Function.update s.level e (s.level e + 1)⟩ + 1 =
        potential L s := by
      unfold potential
      dsimp only
      have hrest : ∑ x ∈ s.present.erase e,
          (L - Function.update s.level e (s.level e + 1) x) =
          ∑ x ∈ s.present.erase e, (L - s.level x) :=
        Finset.sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [← Finset.add_sum_erase s.present
          (fun x => L - Function.update s.level e (s.level e + 1) x) he,
        ← Finset.add_sum_erase s.present (fun x => L - s.level x) he, hrest,
        Function.update_self]
      omega
    simp only [stepPromote, stepInsert]
    omega

/-- **Potential accounting along a run:** `Φ(final) + #promotions ≤ Φ(initial) + L · #inserts`. -/
theorem potential_run {α : Type} [DecidableEq α] {L : ℕ} {s s' : LevelState α}
    {l : List (LevelStep α)} (h : ValidRun L s l s') :
    potential L s' + numPromotes l ≤ potential L s + L * numInserts l := by
  induction h with
  | nil s => simp [numPromotes, numInserts]
  | cons hstep _ ih =>
    have h1 := potential_step hstep
    simp only [numPromotes, numInserts, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.mul_add]
    omega

/-- **Charge-to-level-increment bound.** Starting from the empty graph, the total number of
level promotions is at most `L` times the number of insertions: every edge pays for at most `L`
promotions with the potential deposited at its insertion. -/
theorem hdt01_promotions_le {α : Type} [DecidableEq α] {L : ℕ} (lev : α → ℕ)
    {s' : LevelState α} {l : List (LevelStep α)} (h : ValidRun L ⟨∅, lev⟩ l s') :
    numPromotes l ≤ L * numInserts l := by
  have h1 := potential_run h
  have h0 : potential L (⟨∅, lev⟩ : LevelState α) = 0 := Finset.sum_empty
  omega

/-- Level cap along a run: if all present edges start at level at most `L`, they stay so. -/
theorem level_le_cap_run {α : Type} [DecidableEq α] {L : ℕ} {s s' : LevelState α}
    {l : List (LevelStep α)} (h : ValidRun L s l s')
    (hs : ∀ e ∈ s.present, s.level e ≤ L) : ∀ e ∈ s'.present, s'.level e ≤ L := by
  induction h with
  | nil s => exact hs
  | cons hstep _ ih =>
    apply ih
    cases hstep with
    | insert e he =>
      intro x hx
      dsimp only at hx ⊢
      by_cases hxe : x = e
      · rw [hxe, Function.update_self]
        exact Nat.zero_le _
      · rw [Function.update_of_ne hxe]
        exact hs x ((Finset.mem_insert.mp hx).resolve_left hxe)
    | delete e he =>
      intro x hx
      exact hs x (Finset.mem_of_mem_erase hx)
    | promote e he hlt =>
      intro x hx
      dsimp only at hx ⊢
      by_cases hxe : x = e
      · rw [hxe, Function.update_self]
        omega
      · rw [Function.update_of_ne hxe]
        exact hs x hx

/-- Cost model of a trace: one Euler-tour-tree operation of cost `c` per insertion and per
promotion, and `L + 1` such operations per deletion (one cut and one replacement search per
level; the promotions performed by the search are charged separately). -/
def runCost {α : Type} (c L : ℕ) (l : List (LevelStep α)) : ℕ :=
  c * numInserts l + c * numPromotes l + (L + 1) * c * numDeletes l

/-- **Amortized `O(log² n)` bound.** Starting from the empty graph, the total cost of a valid
trace is at most `(L + 1) · c` per insertion or deletion. With `L ≤ ⌊log₂ n⌋` levels and
`c = O(log n)` per Euler-tour-tree operation this is `O(log² n)` amortized per update. -/
theorem hdt01_amortized_cost {α : Type} [DecidableEq α] {L : ℕ} (c : ℕ) (lev : α → ℕ)
    {s' : LevelState α} {l : List (LevelStep α)} (h : ValidRun L ⟨∅, lev⟩ l s') :
    runCost c L l ≤ (L + 1) * c * (numInserts l + numDeletes l) := by
  have hp := hdt01_promotions_le lev h
  have h1 : c * numPromotes l ≤ c * (L * numInserts l) := Nat.mul_le_mul_left _ hp
  unfold runCost
  calc c * numInserts l + c * numPromotes l + (L + 1) * c * numDeletes l
      ≤ c * numInserts l + c * (L * numInserts l) + (L + 1) * c * numDeletes l := by omega
    _ = (L + 1) * c * (numInserts l + numDeletes l) := by ring

/-! ## Section 6: Concrete Witnesses -/

/-- Concrete witness (`n = 32`): `L = ⌊log₂ 32⌋ = 5` and the per-level component bounds
`⌊32 / 2 ^ i⌋` are `32, 16, 8, 4, 2, 1`. -/
theorem witness_level_table_n32 :
    Nat.log 2 32 = 5 ∧ 32 / 2 ^ 0 = 32 ∧ 32 / 2 ^ 1 = 16 ∧ 32 / 2 ^ 2 = 8 ∧ 32 / 2 ^ 3 = 4 ∧
    32 / 2 ^ 4 = 2 ∧ 32 / 2 ^ 5 = 1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have e32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [e32, Nat.log_pow (by norm_num)]

/-- Concrete witness: promoting the *larger* side breaks the invariant. A level-`1` tree of
`16 = ⌊32 / 2⌋` vertices split into sides of `13` and `3` vertices: the small side satisfies the
level-`2` bound (`3 ≤ 8`), the large side does not (`13 > 8`). -/
theorem witness_large_side_violation :
    13 + 3 ≤ 32 / 2 ^ 1 ∧ 3 * 2 ^ 2 ≤ 32 ∧ ¬ (13 * 2 ^ 2 ≤ 32) ∧ 32 / 2 ^ 2 < 13 := by
  decide

/-- Concrete witness of tightness of the charging bound: a single edge inserted at level `0`
under cap `L = 2` absorbs exactly `2 = L · 1` promotions before it is deleted. -/
theorem witness_tight_charging :
    ∃ s' : LevelState (Fin 2),
      ValidRun 2 ⟨∅, fun _ => 0⟩ [.insert 0, .promote 0, .promote 0, .delete 0] s' ∧
      numPromotes ([.insert 0, .promote 0, .promote 0, .delete 0] : List (LevelStep (Fin 2))) =
        2 * numInserts ([.insert 0, .promote 0, .promote 0, .delete 0] :
          List (LevelStep (Fin 2))) := by
  refine ⟨_, ValidRun.cons (ValidStep.insert _ 0 (by simp))
    (ValidRun.cons (ValidStep.promote _ 0 (by simp) (by simp))
      (ValidRun.cons (ValidStep.promote _ 0 (by simp) (by simp))
        (ValidRun.cons (ValidStep.delete _ 0 (by simp)) (ValidRun.nil _)))), ?_⟩
  decide

/-- Concrete witness (`n = 32`, `100` updates): at most `5 · 100 = 500` promotions and total
cost at most `6 · c · 100` Euler-tour-tree operations, i.e. `6 · c` amortized. -/
theorem witness_budget_n32 (c : ℕ) : 5 * 100 = 500 ∧ (5 + 1) * c * 100 = 600 * c := by
  constructor
  · decide
  · ring

end PNP.HDT01LevelDoublingConnectivityCore
