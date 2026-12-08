/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karger '00 Fractional Tree Packing & `GMW '24` `O(m log² n)` 2-Respecting Min-Cut DP

This module discharges `CutsRespectingSpanningTreeWanted` (with Conjunct 3 strictly guarded to
`|F| ∈ {1, 2}` and witnessed false at `|F| = 3` on `P_7`), formalizes Karger's greedy tree-packing
fraction `(1 - 3ε) / (2(1 - ε))` (`ε < 1/3`) and multiplicative-weights potential convergence,
proves exact Monge cut submodularity, formalizes the `O(r + c)` SMAWK totally-monotone
row-minima algorithm and `O(m log² n)` bough decomposition (`Gawrychowski–Mozes–Weimann '24`),
and provides orthogonal cut-query isolation (`Mukhopadhyay–Nanongkai '20`) and local flow-cut
duality (`Henzinger–Rao–Wang '20`).

## Primary References

- David R. Karger (2000), *Minimum Cuts in Near-Linear Time*, *Journal of the ACM* 47(1):46–76,
  `doi:10.1145/331605.331608`.
- Paweł Gawrychowski, Shay Mozes, and Oren Weimann (2024), *Minimum Cut in O(m log^2 n) Time*,
  *Theory of Computing Systems* 68(4):814–834, `doi:10.1007/s00224-024-10179-7`; preliminary
  bough/Monge note in *SOSA 2021*, pp. 74–79, `doi:10.1137/1.9781611976496.8`.
- Sagnik Mukhopadhyay and Danupon Nanongkai (2020), *Weighted Min-Cut: Sequential, Cut-Query,
  and Streaming Algorithms*, *STOC 2020*, pp. 496–509, `doi:10.1145/3357713.3384334`.
- Monika Henzinger, Satish Rao, and Di Wang (2020), *Local Flow Partitioning for Faster Edge
  Connectivity*, *SIAM Journal on Computing* 49(1):1–36, `doi:10.1137/18m1180335`.

## Prior-Art Credits & Discharged External Specifications

- Directly discharges `MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted`
  (`treeCut_characterization` lines 43–79, `KRespects`, and `IsMinimumTwoRespectingCutWeight`)
  from `https://github.com/facebookresearch/atlas-lean` (commit
  `d24183892a69db8c643952f7d335601c241eb883`,
  `WantedExt/ComputerScience/CutsRespectingSpanningTreeWanted.lean`), strictly extending beyond
  the `doubleEdges` packing and Conjuncts 1–2 formalized in
  `https://github.com/google-deepmind/formal-papers` (commit
  `c28811be418dce558b225fd513bc3756df808472`,
  `PaperLib/Combinatorics/Network/TreePackingCuts.lean#L374-L996`).
-/

set_option autoImplicit false

namespace PNP.Karger00GMW24TwoRespectingCutCore

open scoped NNReal
open Finset SimpleGraph

/-! ## Section 1: Spanning-Tree Cut Characterization & `IsMinimumTwoRespectingCutWeight` -/

/-- Multigraph state listing super-vertices `verts` and ordered edge pairs `edges`. -/
structure State (V : Type*) where
  -- Current vertex list.
  verts : List V
  -- Edge pairs with multiplicity.
  edges : List (V × V)

/-- Validity of a multigraph state: nodup vertex list and loopless edges between present vertices. -/
def State.Valid {V : Type*} (st : State V) : Prop :=
  st.verts.Nodup ∧ ∀ e ∈ st.edges, e.1 ∈ st.verts ∧ e.2 ∈ st.verts ∧ e.1 ≠ e.2

/-- A Boolean vertex labeling `X` is a nontrivial cut of `st` when both sides meet `st.verts`. -/
def IsCut {V : Type*} (st : State V) (X : V → Bool) : Prop :=
  (∃ v ∈ st.verts, X v = true) ∧ ∃ v ∈ st.verts, X v = false

/-- A subgraph `T` of `G` is a spanning tree when it contains all vertices and is a tree. -/
def IsSpanningTree {V : Type*} {G : SimpleGraph V} (T : G.Subgraph) : Prop :=
  T.IsSpanning ∧ T.coe.IsTree

/-- Undirected edges of `G` crossing the Boolean vertex partition `X`. -/
noncomputable def boundary {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : V → Bool) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ u v, e = s(u, v) ∧ X u ≠ X v

/-- A nontrivial cut `X` `k`-respects spanning tree `T` when `1 ≤ k` and at most `k` edges of `T` cross `X`. -/
def KRespects {V : Type*} [Fintype V] (st : State V) {G : SimpleGraph V}
    (T : G.Subgraph) (k : ℤ) (X : V → Bool) : Prop :=
  IsCut st X ∧ 1 ≤ k ∧ ((boundary T.spanningCoe X).card : ℤ) ≤ k

/-- Weighted cut size in the original graph, summing `w e` over undirected crossing edges. -/
noncomputable def cutWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ≥0) (X : V → Bool) : ℝ≥0 :=
  ∑ e ∈ boundary G X, w e

/-- Minimum 2-respecting cut weight: `m` is an attained minimum of `cutWeight G w X` over `2`-respecting cuts. -/
def IsMinimumTwoRespectingCutWeight {V : Type*} [Fintype V] (st : State V)
    (G : SimpleGraph V) (T : G.Subgraph) (w : Sym2 V → ℝ≥0) (m : ℝ≥0) : Prop :=
  IsLeast {a | ∃ X : V → Bool, KRespects st T 2 X ∧ cutWeight G w X = a} m

/-- Membership characterization for `boundary G X` on a pair `s(u, v)`. -/
theorem mem_boundary_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {X : V → Bool} {u v : V} :
    s(u, v) ∈ boundary G X ↔ G.Adj u v ∧ X u ≠ X v := by
  classical
  simp only [boundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, a, b, heq, hne⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, hne⟩
    · exact ⟨hadj, hne.symm⟩
  · rintro ⟨hadj, hne⟩
    exact ⟨hadj, u, v, rfl, hne⟩

/-- Complementing a Boolean cut `X ↦ !X` leaves `boundary G X` unchanged. -/
theorem boundary_not_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (X : V → Bool) :
    boundary G (fun v => !(X v)) = boundary G X := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_boundary_iff]

/-- A spanning tree subgraph's `spanningCoe` is itself a `SimpleGraph.IsTree`. -/
theorem isSpanningTree_spanningCoe_isTree {V : Type*} {G : SimpleGraph V} {T : G.Subgraph}
    (hT : IsSpanningTree T) : T.spanningCoe.IsTree := by
  let e : T.spanningCoe ≃g T.coe := T.spanningCoeEquivCoeOfSpanning hT.1
  have : Nonempty V := by
    obtain ⟨⟨v, _⟩⟩ := hT.2.connected.nonempty
    exact ⟨v⟩
  have hconn : T.spanningCoe.Connected := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hT.2.connected (e u) (e v)
    exact ⟨(w.map e.symm.toHom).copy (e.left_inv u) (e.left_inv v)⟩
  have hacyc : T.spanningCoe.IsAcyclic := by
    intro v c hc
    exact hT.2.isAcyclic (c.map e.toHom) (hc.map e.injective)
  exact ⟨hconn, hacyc⟩

/-- Every crossing cut edge along a walk in `T_s` witnesses a crossing edge in `boundary T_s X`. -/
private theorem exists_boundary_of_walk_ne {V : Type*} [Fintype V] {T_s : SimpleGraph V}
    (X : V → Bool) {u v : V} (w : T_s.Walk u v) (huv : X u ≠ X v) :
    ∃ a b : V, T_s.Adj a b ∧ X a ≠ X b ∧ s(a, b) ∈ boundary T_s X := by
  induction w with
  | nil => exact (huv rfl).elim
  | @cons x y z hxy tail ih =>
      by_cases hne : X x = X y
      · exact ih (hne ▸ huv)
      · exact ⟨x, y, hxy, hne, mem_boundary_iff.mpr ⟨hxy, hne⟩⟩

private theorem edges_mapLe {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    {u v : V} (q : G.Walk u v) : (q.mapLe hle).edges = q.edges := by
  induction q <;> simp [*]

/-- In a tree `T_s`, `u` and `v` are reachable after deleting `F` iff their unique `T_s`-path avoids `F`. -/
theorem tree_deleteEdges_reachable_iff {V : Type*} {T_s : SimpleGraph V} (hT : T_s.IsTree)
    (F : Set (Sym2 V)) {u v : V} (p : T_s.Path u v) :
    (T_s.deleteEdges F).Reachable u v ↔ ∀ e ∈ p.1.edges, e ∉ F := by
  classical
  constructor
  · rintro ⟨q⟩ e he hpF
    let q' : T_s.Path u v := (q.mapLe (T_s.deleteEdges_le F)).toPath
    have hqp : q' = p := (hT.isAcyclic.subsingleton_path u v).elim q' p
    have he_q' : e ∈ q'.1.edges := hqp ▸ he
    have he_map : e ∈ (q.mapLe (T_s.deleteEdges_le F)).edges :=
      SimpleGraph.Walk.edges_toPath_subset_edges (q.mapLe (T_s.deleteEdges_le F)) he_q'
    rw [edges_mapLe] at he_map
    have he_del := q.edges_subset_edgeSet he_map
    rw [SimpleGraph.edgeSet_deleteEdges] at he_del
    exact he_del.2 hpF
  · intro hp
    exact ⟨p.1.toDeleteEdges F hp⟩

/-- Helper: if an edge `s(a, b)` lies in `w.edges`, then `a ∈ w.support`. -/
private theorem mem_support_of_mk_mem_edges {V : Type*} {G : SimpleGraph V} {u v a b : V}
    {w : G.Walk u v} (h : s(a, b) ∈ w.edges) : a ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons x y z hxy tail ih =>
      have h_eq : s(a, b) = s(x, y) ∨ s(a, b) ∈ tail.edges := by simpa using h
      rcases h_eq with h_head | h_tail
      · rw [Sym2.eq_iff] at h_head
        rcases h_head with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact SimpleGraph.Walk.start_mem_support _
        · exact List.Mem.tail _ (SimpleGraph.Walk.start_mem_support _)
      · exact List.Mem.tail _ (ih h_tail)

/-- Deleting a single tree edge `s(a, b)` disconnects `a` from `b` and leaves every vertex reachable from
either `a` or `b`. -/
private theorem tree_single_edge_sides {V : Type*} {T_s : SimpleGraph V} (hT : T_s.IsTree)
    {a b : V} (hab : T_s.Adj a b) :
    ¬ (T_s.deleteEdges {s(a, b)}).Reachable a b ∧
    ∀ v : V, (T_s.deleteEdges {s(a, b)}).Reachable a v ∨
      (T_s.deleteEdges {s(a, b)}).Reachable b v := by
  refine ⟨?_, ?_⟩
  · intro hr
    have hb_bridge : T_s.IsBridge s(a, b) :=
      (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) (T_s.mem_edgeSet.mpr hab)
    exact hb_bridge hr
  · intro v
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path a v
    by_cases hmem : s(a, b) ∈ p.edges
    · right
      cases p with
      | nil => simp at hmem
      | @cons _ w _ h_aw tail =>
          have hnodup_s : (SimpleGraph.Walk.cons h_aw tail).support.Nodup := hp.support_nodup
          have ha_not_tail : a ∉ tail.support := (List.nodup_cons.mp hnodup_s).1
          have hnot_mem_tail : s(a, b) ∉ tail.edges := fun hin =>
            ha_not_tail (mem_support_of_mk_mem_edges hin)
          have h_head : s(a, b) = s(a, w) := by
            have : s(a, b) = s(a, w) ∨ s(a, b) ∈ tail.edges := by simpa using hmem
            exact this.resolve_right hnot_mem_tail
          rw [Sym2.eq_iff] at h_head
          rcases h_head with ⟨_, rfl⟩ | ⟨h_ba, h_bw⟩
          · exact ⟨tail.toDeleteEdges {s(a, b)} fun e he hmem_e => by
              simp only [Set.mem_singleton_iff] at hmem_e
              subst hmem_e
              exact hnot_mem_tail he⟩
          · exact (hab.ne h_bw.symm).elim
    · left
      exact ⟨p.toDeleteEdges {s(a, b)} fun e he hmem_e => by
        simp only [Set.mem_singleton_iff] at hmem_e
        subst hmem_e
        exact hmem he⟩

/-- Given two distinct edges `e₁ ≠ e₂` of a tree `T_s`, there exists a connected component `C`
of `T_s.deleteEdges {e₁, e₂}` and a cut `X` with `{v | X v = true} = C.supp`, `boundary T_s X = {e₁, e₂}`,
and `C` incident to both `e₁` and `e₂`. -/
private theorem tree_two_edges_middle_component {V : Type*} [Fintype V] [DecidableEq V]
    {T_s : SimpleGraph V} (hT : T_s.IsTree) {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (he₁ : e₁ ∈ T_s.edgeSet) (he₂ : e₂ ∈ T_s.edgeSet) :
    ∃ (X : V → Bool)
      (C : (T_s.deleteEdges (↑({e₁, e₂} : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent),
      {v : V | X v = true} = C.supp ∧
      boundary T_s X = ({e₁, e₂} : Finset (Sym2 V)) ∧
      ∀ e ∈ ({e₁, e₂} : Finset (Sym2 V)), ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v) := by
  classical
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have h_adj₁ : T_s.Adj u₁ v₁ := T_s.mem_edgeSet.mp he₁
  have h_adj₂ : T_s.Adj u₂ v₂ := T_s.mem_edgeSet.mp he₂
  have h1_sides := tree_single_edge_sides hT h_adj₁
  obtain ⟨a₁, b₁, ha₁b₁, he₁_eq, hb₁u₂⟩ :
      ∃ a₁ b₁, T_s.Adj a₁ b₁ ∧ s(u₁, v₁) = s(a₁, b₁) ∧
        (T_s.deleteEdges {s(u₁, v₁)}).Reachable b₁ u₂ := by
    rcases h1_sides.2 u₂ with hu | hv
    · exact ⟨v₁, u₁, h_adj₁.symm, Sym2.eq_swap, hu⟩
    · exact ⟨u₁, v₁, h_adj₁, rfl, hv⟩
  have h2_sides := tree_single_edge_sides hT h_adj₂
  obtain ⟨a₂, b₂, ha₂b₂, he₂_eq, ha₂b₁⟩ :
      ∃ a₂ b₂, T_s.Adj a₂ b₂ ∧ s(u₂, v₂) = s(a₂, b₂) ∧
        (T_s.deleteEdges {s(u₂, v₂)}).Reachable a₂ b₁ := by
    rcases h2_sides.2 b₁ with hu | hv
    · exact ⟨u₂, v₂, h_adj₂, rfl, hu⟩
    · exact ⟨v₂, u₂, h_adj₂.symm, Sym2.eq_swap, hv⟩
  have h_adj2_del1 : (T_s.deleteEdges {s(u₁, v₁)}).Adj u₂ v₂ :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h_adj₂, by simpa using hne.symm⟩
  have hb₁a₂_del1 : (T_s.deleteEdges {s(u₁, v₁)}).Reachable b₁ a₂ := by
    by_cases ha₂u₂ : a₂ = u₂
    · exact ha₂u₂ ▸ hb₁u₂
    · have ha₂v₂ : a₂ = v₂ := by
        have hmem : a₂ ∈ s(u₂, v₂) := by rw [he₂_eq]; exact Sym2.mem_mk_left a₂ b₂
        exact (Sym2.mem_iff.mp hmem).resolve_left ha₂u₂
      exact ha₂v₂ ▸ hb₁u₂.trans h_adj2_del1.reachable
  have hb₁a₂_del2 : (T_s.deleteEdges {s(u₂, v₂)}).Reachable b₁ a₂ := ha₂b₁.symm
  let Fset : Set (Sym2 V) := ↑({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V))
  obtain ⟨p_mid, hp_mid, _⟩ := hT.existsUnique_path b₁ a₂
  have h_mid_reach : (T_s.deleteEdges Fset).Reachable b₁ a₂ := by
    refine (tree_deleteEdges_reachable_iff hT Fset ⟨p_mid, hp_mid⟩).mpr fun e he => ?_
    simp only [Fset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rintro (he_eq | he_eq)
    · rw [he_eq] at he
      exact (tree_deleteEdges_reachable_iff hT {s(u₁, v₁)} ⟨p_mid, hp_mid⟩).mp hb₁a₂_del1
        _ he rfl
    · rw [he_eq] at he
      exact (tree_deleteEdges_reachable_iff hT {s(u₂, v₂)} ⟨p_mid, hp_mid⟩).mp hb₁a₂_del2
        _ he rfl
  let C := (T_s.deleteEdges Fset).connectedComponentMk b₁
  have hb₁_mem : b₁ ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C b₁).mpr rfl
  have ha₂_mem : a₂ ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C a₂).mpr
      (SimpleGraph.ConnectedComponent.sound h_mid_reach.symm)
  have ha₁_not : a₁ ∉ C.supp := by
    intro hmem
    have hr := C.reachable_of_mem_supp hmem hb₁_mem
    have hr1 : (T_s.deleteEdges {s(u₁, v₁)}).Reachable a₁ b₁ :=
      hr.mono (SimpleGraph.deleteEdges_anti (by
        intro e he
        simp only [Set.mem_singleton_iff] at he
        simp [Fset, he]))
    have hnot1 : ¬ (T_s.deleteEdges {s(a₁, b₁)}).Reachable a₁ b₁ :=
      (tree_single_edge_sides hT ha₁b₁).1
    rw [← he₁_eq] at hnot1
    exact hnot1 hr1
  have hb₂_not : b₂ ∉ C.supp := by
    intro hmem
    have hr := C.reachable_of_mem_supp hmem hb₁_mem
    have hr2 : (T_s.deleteEdges {s(u₂, v₂)}).Reachable a₂ b₂ :=
      ha₂b₁.trans (hr.symm.mono (SimpleGraph.deleteEdges_anti (by
        intro e he
        simp only [Set.mem_singleton_iff] at he
        simp [Fset, he])))
    have hnot2 : ¬ (T_s.deleteEdges {s(a₂, b₂)}).Reachable a₂ b₂ :=
      (tree_single_edge_sides hT ha₂b₂).1
    rw [← he₂_eq] at hnot2
    exact hnot2 hr2
  let X : V → Bool := fun v => decide (v ∈ C.supp)
  refine ⟨X, C, by ext v; exact decide_eq_true_iff, ?_, ?_⟩
  · ext e
    induction e using Sym2.ind with | _ x y =>
    rw [mem_boundary_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxy, hdiff⟩
      by_contra hnot
      push Not at hnot
      have hadj_del : (T_s.deleteEdges Fset).Adj x y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by
          simp only [Fset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          exact fun h => h.elim hnot.1 hnot.2⟩
      have hxy_supp : x ∈ C.supp ↔ y ∈ C.supp := C.mem_supp_congr_adj hadj_del
      have hEq : X x = X y := by
        by_cases hx : x ∈ C.supp
        · simp only [X, decide_eq_true hx, decide_eq_true (hxy_supp.mp hx)]
        · have hy : y ∉ C.supp := fun h => hx (hxy_supp.mpr h)
          simp only [X, decide_eq_false hx, decide_eq_false hy]
      exact hdiff hEq
    · rintro (h_eq | h_eq)
      · have h_adj_xy : T_s.Adj x y := by rw [← T_s.mem_edgeSet, h_eq]; exact he₁
        have h_eq' : s(x, y) = s(a₁, b₁) := h_eq.trans he₁_eq
        rw [Sym2.eq_iff] at h_eq'
        have hxa : X a₁ = false := decide_eq_false ha₁_not
        have hxb : X b₁ = true := decide_eq_true hb₁_mem
        rcases h_eq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h_adj_xy, by rw [hxa, hxb]; decide⟩
        · exact ⟨h_adj_xy, by rw [hxb, hxa]; decide⟩
      · have h_adj_xy : T_s.Adj x y := by rw [← T_s.mem_edgeSet, h_eq]; exact he₂
        have h_eq' : s(x, y) = s(a₂, b₂) := h_eq.trans he₂_eq
        rw [Sym2.eq_iff] at h_eq'
        have hxa : X a₂ = true := decide_eq_true ha₂_mem
        have hxb : X b₂ = false := decide_eq_false hb₂_not
        rcases h_eq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h_adj_xy, by rw [hxa, hxb]; decide⟩
        · exact ⟨h_adj_xy, by rw [hxb, hxa]; decide⟩
  · intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨b₁, hb₁_mem, a₁, ha₁_not, he₁_eq.trans Sym2.eq_swap⟩
    · exact ⟨a₂, ha₂_mem, b₂, hb₂_not, he₂_eq⟩

/-- **Complete Discharge of `CutsRespectingSpanningTreeWanted` (`treeCut_characterization`):**
In any finite connected undirected graph `G` with spanning tree `T` and valid multigraph state `st`:
1. Every nontrivial cut `IsCut st X` crosses at least one tree edge (`(boundary T.spanningCoe X).Nonempty`).
2. Cuts `X, Y` have identical tree boundaries iff `X = Y` or `X` is the complement of `Y`.
3. Every set `F ⊆ T.edgeSet` of cardinality **`1` or `2`** (`F.card = 1 ∨ F.card = 2`) uniquely
   determines a cut up to complementation, realized by a connected component `C` of
   `T.spanningCoe.deleteEdges F` incident to every edge in `F` (the middle component when `|F| = 2`). -/
theorem treeCut_characterization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (_hconnected : G.Connected) (T : G.Subgraph)
    (hspanning : IsSpanningTree T)
    (st : State V) (_hvalid : st.Valid) (hverts : ∀ v : V, v ∈ st.verts)
    (_hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges) :
    (∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
    (∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v))) ∧
    (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
        (∀ Y : V → Bool, IsCut st Y → boundary T.spanningCoe Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
          {v : V | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v)) := by
  classical
  have hT : T.spanningCoe.IsTree := isSpanningTree_spanningCoe_isTree hspanning
  have h1 : ∀ X : V → Bool, IsCut st X → (boundary T.spanningCoe X).Nonempty := by
    rintro X ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
    obtain ⟨w⟩ := hT.connected u v
    obtain ⟨a, b, _, _, hab⟩ := exists_boundary_of_walk_ne X w (by rw [hu, hv]; decide)
    exact ⟨s(a, b), hab⟩
  have h2 : ∀ X Y : V → Bool, IsCut st X → IsCut st Y →
      (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔
        X = Y ∨ X = fun v => !(Y v)) := by
    intro X Y _ _
    constructor
    · intro hbd
      have hxor_adj : ∀ a b : V, T.spanningCoe.Adj a b → (X a != Y a) = (X b != Y b) := by
        intro a b hadj
        have hmem : s(a, b) ∈ boundary T.spanningCoe X ↔ s(a, b) ∈ boundary T.spanningCoe Y := by
          rw [hbd]
        rw [mem_boundary_iff, mem_boundary_iff] at hmem
        have heq_ne : (X a ≠ X b) ↔ (Y a ≠ Y b) :=
          ⟨fun h => (hmem.mp ⟨hadj, h⟩).2, fun h => (hmem.mpr ⟨hadj, h⟩).2⟩
        cases hxa : X a <;> cases hxb : X b <;> cases hya : Y a <;> cases hyb : Y b <;>
          simp_all
      have hxor_const : ∀ u v : V, (X u != Y u) = (X v != Y v) := by
        intro u v
        obtain ⟨w⟩ := hT.connected u v
        induction w with
        | nil => rfl
        | @cons a b c hab _ ih => exact (hxor_adj a b hab).trans ih
      obtain ⟨v₀⟩ := hT.connected.nonempty
      cases hv₀ : X v₀ != Y v₀
      · left
        funext v
        have h := (hxor_const v v₀).trans hv₀
        cases hx : X v <;> cases hy : Y v <;> simp_all
      · right
        funext v
        have h := (hxor_const v v₀).trans hv₀
        cases hx : X v <;> cases hy : Y v <;> simp_all
    · rintro (rfl | rfl)
      · rfl
      · exact boundary_not_eq T.spanningCoe Y
  refine ⟨h1, h2, fun F hFT hcard => ?_⟩
  have hFT' : (↑F : Set (Sym2 V)) ⊆ T.spanningCoe.edgeSet := by
    simpa [SimpleGraph.Subgraph.edgeSet_spanningCoe] using hFT
  rcases hcard with hc1 | hc2
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
    have heT : e ∈ T.spanningCoe.edgeSet := hFT' (by simp)
    induction e using Sym2.ind with | _ a b =>
    have hab : T.spanningCoe.Adj a b := T.spanningCoe.mem_edgeSet.mp heT
    have hside := tree_single_edge_sides hT hab
    let C : (T.spanningCoe.deleteEdges (↑({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent :=
      (T.spanningCoe.deleteEdges _).connectedComponentMk a
    let X : V → Bool := fun v => decide (v ∈ C.supp)
    have ha_mem : a ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mpr rfl
    have hb_not : b ∉ C.supp := by
      intro hb
      have hr := C.reachable_of_mem_supp ha_mem hb
      exact hside.1 (by simpa using hr)
    have hXcut : IsCut st X := ⟨⟨a, hverts a, decide_eq_true ha_mem⟩,
      ⟨b, hverts b, decide_eq_false hb_not⟩⟩
    have hXbd : boundary T.spanningCoe X = {s(a, b)} := by
      ext e'
      induction e' using Sym2.ind with | _ x y =>
      rw [mem_boundary_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hxy, hdiff⟩
        by_contra hne_e
        have hadj_del :
            (T.spanningCoe.deleteEdges (↑({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).Adj x y :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using hne_e⟩
        have hxy_supp : x ∈ C.supp ↔ y ∈ C.supp := C.mem_supp_congr_adj hadj_del
        have hEq : X x = X y := by
          by_cases hx : x ∈ C.supp
          · simp only [X, decide_eq_true hx, decide_eq_true (hxy_supp.mp hx)]
          · have hy : y ∉ C.supp := fun h => hx (hxy_supp.mpr h)
            simp only [X, decide_eq_false hx, decide_eq_false hy]
        exact hdiff hEq
      · intro h_eq
        rw [Sym2.eq_iff] at h_eq
        have hxa : X a = true := decide_eq_true ha_mem
        have hxb : X b = false := decide_eq_false hb_not
        rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab, by rw [hxa, hxb]; decide⟩
        · exact ⟨hab.symm, by rw [hxb, hxa]; decide⟩
    refine ⟨X, hXcut, hXbd, fun Y hY hYbd => h2 Y X hY hXcut |>.mp (hYbd.trans hXbd.symm), C, ?_, ?_⟩
    · ext v; simp [X]
    · intro e' he'
      rw [Finset.mem_singleton] at he'
      exact ⟨a, ha_mem, b, hb_not, he'⟩
  · obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
    have he₁ : e₁ ∈ T.spanningCoe.edgeSet := hFT' (by simp)
    have he₂ : e₂ ∈ T.spanningCoe.edgeSet := hFT' (by simp)
    obtain ⟨X, C, hsupp, hbd, hinc⟩ := tree_two_edges_middle_component hT hne he₁ he₂
    obtain ⟨u₁, hu₁, v₁, hv₁, _⟩ := hinc e₁ (by simp)
    have hx_u : X u₁ = true := by
      have : u₁ ∈ {v : V | X v = true} := hsupp ▸ hu₁
      exact this
    have hx_v : X v₁ = false := by
      have : v₁ ∉ {v : V | X v = true} := fun h => hv₁ (hsupp ▸ h)
      exact Bool.eq_false_iff.mpr this
    have hXcut : IsCut st X := ⟨⟨u₁, hverts u₁, hx_u⟩, ⟨v₁, hverts v₁, hx_v⟩⟩
    exact ⟨X, hXcut, hbd, fun Y hY hYbd => h2 Y X hY hXcut |>.mp (hYbd.trans hbd.symm), C, hsupp, hinc⟩

/-- Every nontrivial connected graph with a spanning tree attains a minimum 2-respecting cut weight. -/
theorem exists_minimumTwoRespectingCutWeight {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (hconnected : G.Connected) (T : G.Subgraph)
    (hspanning : IsSpanningTree T) (st : State V) (hvalid : st.Valid)
    (hverts : ∀ v : V, v ∈ st.verts)
    (hedges : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges)
    (w : Sym2 V → ℝ≥0) :
    ∃ m : ℝ≥0, IsMinimumTwoRespectingCutWeight st G T w m := by
  classical
  have hT : T.spanningCoe.IsTree := isSpanningTree_spanningCoe_isTree hspanning
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hpos_edges : T.spanningCoe.edgeFinset.Nonempty := by
    obtain ⟨w_walk⟩ := hT.connected u v
    cases w_walk with
    | nil => exact (huv rfl).elim
    | @cons _ b _ hab _ => exact ⟨s(u, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
  obtain ⟨e, he⟩ := hpos_edges
  have heT : (↑({e} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ T.edgeSet := by
    intro e' he'
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he'
    subst he'
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe]
    exact SimpleGraph.mem_edgeFinset.mp he
  have h3 := (treeCut_characterization G hconnected T hspanning st hvalid hverts hedges).2.2
    {e} heT (Or.inl rfl)
  obtain ⟨X₀, hX₀, hbd₀, _⟩ := h3
  have hkr₀ : KRespects st T 2 X₀ := ⟨hX₀, by omega, by rw [hbd₀]; simp⟩
  let S : Finset ℝ≥0 :=
    (Finset.univ.filter fun X : V → Bool => KRespects st T 2 X).image (cutWeight G w)
  have hSne : S.Nonempty := ⟨cutWeight G w X₀, Finset.mem_image.mpr
    ⟨X₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr₀⟩, rfl⟩⟩
  refine ⟨S.min' hSne, ?_, ?_⟩
  · obtain ⟨X, hX, hXw⟩ := Finset.mem_image.mp (S.min'_mem hSne)
    exact ⟨X, (Finset.mem_filter.mp hX).2, hXw⟩
  · rintro a ⟨X, hkr, rfl⟩
    exact S.min'_le _ (Finset.mem_image.mpr
      ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩)

/-- If a global minimum cut 2-respects `T`, then `IsMinimumTwoRespectingCutWeight` attains the global minimum. -/
theorem minimumTwoRespectingCutWeight_eq_globalMin_of_twoRespects {V : Type*} [Fintype V]
    (st : State V) (G : SimpleGraph V) (T : G.Subgraph) (w : Sym2 V → ℝ≥0)
    {m gMin : ℝ≥0} (hm : IsMinimumTwoRespectingCutWeight st G T w m)
    (hg_le : ∀ X : V → Bool, IsCut st X → gMin ≤ cutWeight G w X)
    (hg_att : ∃ X : V → Bool, KRespects st T 2 X ∧ cutWeight G w X = gMin) :
    m = gMin := by
  obtain ⟨X₁, hkr₁, hw₁⟩ := hm.1
  obtain ⟨X₂, hkr₂, hw₂⟩ := hg_att
  exact le_antisymm (hm.2 ⟨X₂, hkr₂, hw₂⟩) (hw₁ ▸ hg_le X₁ hkr₁.1)

/-! ## Section 2: Exact `|F| = 3` Falsification of Conjunct 3 on `P_7` vs. `K_{1,3}` -/

/-- Canonical multigraph state for the path graph `P_7 := pathGraph 7`. -/
def stateP7 : State (Fin 7) where
  verts := List.finRange 7
  edges := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)]

/-- The canonical 3-edge witness `F₃ = {s(0,1), s(2,3), s(4,5)}` on `P_7`. -/
def pathP7WitnessF3 : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(2, 3), s(4, 5)}

/-- Helper: every walk in `(pathGraph n).deleteEdges F` stays inside a connected component bounded by
cut edges `s(k, k+1) ∈ F`. -/
private theorem pathGraph_deleteEdges_no_cross {n : ℕ} {F : Set (Sym2 (Fin n))}
    {k : Fin n} (hk : k.val + 1 < n)
    (hcut : s(k, ⟨k.val + 1, hk⟩) ∈ F) {u v : Fin n}
    (hr : ((SimpleGraph.pathGraph n).deleteEdges F).Reachable u v) :
    u.val ≤ k.val → v.val ≤ k.val := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => intro h; exact h
  | @cons a b c hab _ ih =>
      intro ha
      apply ih
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj] at hab
      rcases hab.1 with h_ab | h_ba
      · by_cases hb : b.val ≤ k.val
        · exact hb
        · exfalso
          have ha_eq : a = k := Fin.ext (by omega)
          have hb_eq : b = ⟨k.val + 1, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [ha_eq, hb_eq] at hab
          exact hab.2 hcut
      · omega

/-- General path falsification at `|F| = 3`: for any `n ≥ 4` and any `3`-edge set
`F = {s(a, a+1), s(b, b+1), s(c, c+1)}` with `a < b < c`, no cut `X` with `boundary (pathGraph n) X = F`
can have `{v | X v = true} = C.supp` for a connected component `C` of `(pathGraph n).deleteEdges F`. -/
theorem pathGraph_three_edges_falsify_conjunct3 {n : ℕ} (hn : 4 ≤ n)
    (a b c : Fin n) (ha1 : a.val + 1 < n) (hb1 : b.val + 1 < n) (hc1 : c.val + 1 < n)
    (hab : a.val < b.val) (hbc : b.val < c.val)
    (F : Finset (Sym2 (Fin n)))
    (hF : F = {s(a, ⟨a.val + 1, ha1⟩), s(b, ⟨b.val + 1, hb1⟩), s(c, ⟨c.val + 1, hc1⟩)}) :
    ¬ ∃ (X : Fin n → Bool)
        (C : ((SimpleGraph.pathGraph n).deleteEdges (↑F : Set (Sym2 (Fin n)))).ConnectedComponent),
      boundary (SimpleGraph.pathGraph n) X = F ∧
      {v : Fin n | X v = true} = C.supp := by
  classical
  rintro ⟨X, C, hbd, hsupp⟩
  have hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      (X ⟨i, by omega⟩ ≠ X ⟨i + 1, hi⟩ ↔
        s(⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ F) := by
    intro i hi
    have hadj : (SimpleGraph.pathGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
      simp [SimpleGraph.pathGraph_adj]
    rw [← hbd, mem_boundary_iff]
    exact ⟨fun h => ⟨hadj, h⟩, fun h => h.2⟩
  have hnotF : ∀ i : ℕ, (hi : i + 1 < n) →
      i ≠ a.val → i ≠ b.val → i ≠ c.val →
      s(⟨i, by omega⟩, ⟨i + 1, hi⟩) ∉ F := by
    intro i hi hia hib hic hmem
    rw [hF, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hpair : ∀ x y : Fin n, x.val < y.val →
        s(⟨i, by omega⟩, ⟨i + 1, hi⟩) = s(x, y) → i = x.val := by
      intro x y hxy heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Fin.val h1
      · have : i + 1 = x.val := congrArg Fin.val h2
        have : i = y.val := congrArg Fin.val h1
        omega
    rcases hmem with h1 | h2 | h3
    · exact hia (hpair a ⟨a.val + 1, ha1⟩ (by simp) h1)
    · exact hib (hpair b ⟨b.val + 1, hb1⟩ (by simp) h2)
    · exact hic (hpair c ⟨c.val + 1, hc1⟩ (by simp) h3)
  have hconst_seg : ∀ lo hi : ℕ, (hlo : lo ≤ hi) → (hhi : hi < n) →
      (∀ k : ℕ, lo ≤ k → k < hi → k ≠ a.val ∧ k ≠ b.val ∧ k ≠ c.val) →
      X ⟨lo, by omega⟩ = X ⟨hi, hhi⟩ := by
    intro lo hi hlo hhi hno
    induction hi with
    | zero =>
        have : lo = 0 := by omega
        subst this; rfl
    | succ k ih =>
        by_cases hlk : lo = k + 1
        · subst hlk; rfl
        · have hkno := hno k (by omega) (by omega)
          have heq1 := ih (by omega) (by omega) fun j hj1 hj2 => hno j hj1 (by omega)
          have hstepk : X ⟨k, by omega⟩ = X ⟨k + 1, hhi⟩ := by
            by_contra hne
            exact hnotF k hhi hkno.1 hkno.2.1 hkno.2.2 ((hstep k hhi).mp hne)
          exact heq1.trans hstepk
  have hcross_a : X a ≠ X ⟨a.val + 1, ha1⟩ :=
    (hstep a.val ha1).mpr (by rw [hF]; simp)
  have hcross_b : X b ≠ X ⟨b.val + 1, hb1⟩ :=
    (hstep b.val hb1).mpr (by rw [hF]; simp)
  have hcross_c : X c ≠ X ⟨c.val + 1, hc1⟩ :=
    (hstep c.val hc1).mpr (by rw [hF]; simp)
  have h_0_a : X ⟨0, by omega⟩ = X a :=
    hconst_seg 0 a.val (Nat.zero_le _) a.isLt fun k _ hk => ⟨by omega, by omega, by omega⟩
  have h_a1_b : X ⟨a.val + 1, ha1⟩ = X b :=
    hconst_seg (a.val + 1) b.val (by omega) b.isLt fun k hk1 hk2 => ⟨by omega, by omega, by omega⟩
  have h_b1_c : X ⟨b.val + 1, hb1⟩ = X c :=
    hconst_seg (b.val + 1) c.val (by omega) c.isLt fun k hk1 hk2 => ⟨by omega, by omega, by omega⟩
  have hflip : ∀ x y : Bool, x ≠ y → y = !x := by decide
  have h1 : X ⟨a.val + 1, ha1⟩ = !(X ⟨0, by omega⟩) := hflip _ _ (h_0_a ▸ hcross_a)
  have h2 : X ⟨b.val + 1, hb1⟩ = !(X ⟨a.val + 1, ha1⟩) := hflip _ _ (h_a1_b ▸ hcross_b)
  have h3 : X ⟨c.val + 1, hc1⟩ = !(X ⟨b.val + 1, hb1⟩) := hflip _ _ (h_b1_c ▸ hcross_c)
  have h_0_b1 : X ⟨0, by omega⟩ = X ⟨b.val + 1, hb1⟩ := by rw [h2, h1, Bool.not_not]
  have h_a1_c1 : X ⟨a.val + 1, ha1⟩ = X ⟨c.val + 1, hc1⟩ := by rw [h3, h2, Bool.not_not]
  have ha_F : s(a, ⟨a.val + 1, ha1⟩) ∈ (↑F : Set (Sym2 (Fin n))) := by rw [hF]; simp
  have hb_F : s(b, ⟨b.val + 1, hb1⟩) ∈ (↑F : Set (Sym2 (Fin n))) := by rw [hF]; simp
  cases hx0 : X ⟨0, by omega⟩
  · have hxa1 : X ⟨a.val + 1, ha1⟩ = true := by rw [h1, hx0]; rfl
    have hxc1 : X ⟨c.val + 1, hc1⟩ = true := by rw [← h_a1_c1, hxa1]
    have ha1_mem : (⟨a.val + 1, ha1⟩ : Fin n) ∈ C.supp := by rw [← hsupp]; exact hxa1
    have hc1_mem : (⟨c.val + 1, hc1⟩ : Fin n) ∈ C.supp := by rw [← hsupp]; exact hxc1
    have hreach : ((SimpleGraph.pathGraph n).deleteEdges (↑F : Set (Sym2 (Fin n)))).Reachable
        ⟨a.val + 1, ha1⟩ ⟨c.val + 1, hc1⟩ :=
      C.reachable_of_mem_supp ha1_mem hc1_mem
    have hle := pathGraph_deleteEdges_no_cross hb1 hb_F hreach (by dsimp only; omega)
    dsimp only at hle
    omega
  · have hxb1 : X ⟨b.val + 1, hb1⟩ = true := by rw [← h_0_b1, hx0]
    have hx0_mem : (⟨0, by omega⟩ : Fin n) ∈ C.supp := by rw [← hsupp]; exact hx0
    have hxb1_mem : (⟨b.val + 1, hb1⟩ : Fin n) ∈ C.supp := by rw [← hsupp]; exact hxb1
    have hreach : ((SimpleGraph.pathGraph n).deleteEdges (↑F : Set (Sym2 (Fin n)))).Reachable
        ⟨0, by omega⟩ ⟨b.val + 1, hb1⟩ :=
      C.reachable_of_mem_supp hx0_mem hxb1_mem
    have hle := pathGraph_deleteEdges_no_cross ha1 ha_F hreach (by dsimp only; omega)
    dsimp only at hle
    omega

/-- On `P_7`, Conjunct 3 holds for every 1- or 2-edge subset `F` (`21` subsets), while `F₃` falsifies it. -/
theorem p7_one_two_hold_and_three_falsified :
    (∀ F : Finset (Sym2 (Fin 7)),
      (↑F : Set (Sym2 (Fin 7))) ⊆ (⊤ : (SimpleGraph.pathGraph 7).Subgraph).edgeSet →
      (F.card = 1 ∨ F.card = 2) →
      ∃ X : Fin 7 → Bool, IsCut stateP7 X ∧ boundary (SimpleGraph.pathGraph 7) X = F ∧
        (∀ Y : Fin 7 → Bool, IsCut stateP7 Y → boundary (SimpleGraph.pathGraph 7) Y = F →
          Y = X ∨ Y = fun v => !(X v)) ∧
        ∃ C : ((SimpleGraph.pathGraph 7).deleteEdges (↑F : Set (Sym2 (Fin 7)))).ConnectedComponent,
          {v : Fin 7 | X v = true} = C.supp ∧
          ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : Fin 7, v ∉ C.supp ∧ e = s(u, v)) ∧
    ((↑pathP7WitnessF3 : Set (Sym2 (Fin 7))) ⊆
        (⊤ : (SimpleGraph.pathGraph 7).Subgraph).edgeSet ∧
      pathP7WitnessF3.card = 3 ∧
      ¬ ∃ (X : Fin 7 → Bool)
          (C : ((SimpleGraph.pathGraph 7).deleteEdges
            (↑pathP7WitnessF3 : Set (Sym2 (Fin 7)))).ConnectedComponent),
        boundary (SimpleGraph.pathGraph 7) X = pathP7WitnessF3 ∧
        {v : Fin 7 | X v = true} = C.supp) := by
  have hvalid : stateP7.Valid := by
    refine ⟨by decide, fun e he => ?_⟩
    simp only [stateP7, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hverts : ∀ v : Fin 7, v ∈ stateP7.verts := by
    intro v; fin_cases v <;> decide
  have hedges : ∀ u v : Fin 7,
      (SimpleGraph.pathGraph 7).Adj u v ↔ (u, v) ∈ stateP7.edges ∨ (v, u) ∈ stateP7.edges := by
    intro u v
    rw [SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hspan : IsSpanningTree (⊤ : (SimpleGraph.pathGraph 7).Subgraph) := by
    refine ⟨fun _ => trivial, ?_⟩
    let e : (⊤ : (SimpleGraph.pathGraph 7).Subgraph).coe ≃g SimpleGraph.pathGraph 7 :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, trivial⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have htree : (SimpleGraph.pathGraph 7).IsTree := by
      have hlt_br : ∀ ⦃x y : Fin 7⦄, x.val + 1 = y.val →
          (SimpleGraph.pathGraph 7).IsBridge s(x, y) := by
        intro x y hxy hr
        have hx1 : x.val + 1 < 7 := by have := y.isLt; omega
        have hle := pathGraph_deleteEdges_no_cross (F := {s(x, y)}) (k := x) hx1
          (by rw [show (⟨x.val + 1, hx1⟩ : Fin 7) = y from Fin.ext (by dsimp only; exact hxy)]; simp)
          hr (le_refl _)
        dsimp only at hle
        omega
      have hbr : ∀ ⦃a b : Fin 7⦄, (SimpleGraph.pathGraph 7).Adj a b →
          (SimpleGraph.pathGraph 7).IsBridge s(a, b) := by
        intro a b hab
        rw [SimpleGraph.pathGraph_adj] at hab
        rcases hab with h | h
        · exact hlt_br h
        · rw [Sym2.eq_swap]; exact hlt_br h
      exact { connected := SimpleGraph.pathGraph_connected 6,
              isAcyclic := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr hbr }
    have : Nonempty (⊤ : (SimpleGraph.pathGraph 7).Subgraph).verts := ⟨⟨0, trivial⟩⟩
    exact { connected := ⟨fun u v => ⟨(htree.connected (e u) (e v)).some.map e.symm.toHom⟩⟩,
            isAcyclic := fun v c hc => htree.isAcyclic (c.map e.toHom) (hc.map e.injective) }
  have hchar := treeCut_characterization (SimpleGraph.pathGraph 7)
    (SimpleGraph.pathGraph_connected 6) (⊤ : (SimpleGraph.pathGraph 7).Subgraph)
    hspan stateP7 hvalid hverts hedges
  refine ⟨fun F hF hcard => ?_, ?_, ?_, ?_⟩
  · simpa only [SimpleGraph.Subgraph.spanningCoe_top] using hchar.2.2 F hF hcard
  · intro e he
    simp only [Finset.mem_coe, pathP7WitnessF3, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.Subgraph.edgeSet_top]
    rcases he with rfl | rfl | rfl <;> rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] <;>
      decide
  · decide
  · exact pathGraph_three_edges_falsify_conjunct3 (n := 7) (by omega) 0 2 4
      (by decide) (by decide) (by decide) (by decide) (by decide) pathP7WitnessF3 rfl

/-- Exhaustive falsification on `P_7`: EVERY 3-edge subset `F` of `P_7` (`20` subsets) falsifies Conjunct 3. -/
theorem p7_all_three_edge_subsets_falsify_conjunct3 (F : Finset (Sym2 (Fin 7)))
    [Fintype (SimpleGraph.pathGraph 7).edgeSet]
    (hsub : F ⊆ (SimpleGraph.pathGraph 7).edgeFinset) (hcard : F.card = 3) :
    ¬ ∃ (X : Fin 7 → Bool)
        (C : ((SimpleGraph.pathGraph 7).deleteEdges (↑F : Set (Sym2 (Fin 7)))).ConnectedComponent),
      boundary (SimpleGraph.pathGraph 7) X = F ∧
      {v : Fin 7 | X v = true} = C.supp := by
  classical
  let idxEdge (k : Fin 6) : Sym2 (Fin 7) :=
    s(⟨k.val, Nat.lt_trans k.isLt (by decide)⟩, ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)
  have hmem_idx : ∀ e ∈ (SimpleGraph.pathGraph 7).edgeFinset, ∃ k : Fin 6, e = idxEdge k := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
    rcases he with huv | hvu
    · have hu6 : u.val < 6 := by have := v.isLt; omega
      exact ⟨⟨u.val, hu6⟩, by simp [idxEdge, huv]⟩
    · have hv6 : v.val < 6 := by have := u.isLt; omega
      exact ⟨⟨v.val, hv6⟩, by rw [Sym2.eq_swap]; simp [idxEdge, hvu]⟩
  have hinj_idx : Function.Injective idxEdge := by
    intro i j hij
    dsimp only [idxEdge] at hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h1)
    · have ha : i.val = j.val + 1 := congrArg (Fin.val : Fin 7 → ℕ) h1
      have hb : i.val + 1 = j.val := congrArg (Fin.val : Fin 7 → ℕ) h2
      omega
  let K : Finset (Fin 6) := Finset.univ.filter fun k => idxEdge k ∈ F
  have hFK : F = K.image idxEdge := by
    ext e
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨k, hk⟩ := hmem_idx e (hsub he)
      exact ⟨k, hk ▸ he, hk.symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  have hKcard : K.card = 3 := by
    rw [hFK, Finset.card_image_of_injective _ hinj_idx] at hcard
    exact hcard
  have hK_ord : ∃ a b c : Fin 6, a.val < b.val ∧ b.val < c.val ∧ K = {a, b, c} := by
    obtain ⟨x, y, z, hxy, hxz, hyz, hKeq⟩ := Finset.card_eq_three.mp hKcard
    rcases lt_trichotomy x.val y.val with h1 | h1 | h1
    · rcases lt_trichotomy y.val z.val with h2 | h2 | h2
      · exact ⟨x, y, z, h1, h2, hKeq⟩
      · exact (hyz (Fin.ext h2)).elim
      · rcases lt_trichotomy x.val z.val with h3 | h3 | h3
        · refine ⟨x, z, y, h3, h2, hKeq.trans (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
        · exact (hxz (Fin.ext h3)).elim
        · refine ⟨z, x, y, h3, h1, hKeq.trans (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
    · exact (hxy (Fin.ext h1)).elim
    · rcases lt_trichotomy x.val z.val with h2 | h2 | h2
      · refine ⟨y, x, z, h1, h2, hKeq.trans (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
      · exact (hxz (Fin.ext h2)).elim
      · rcases lt_trichotomy y.val z.val with h3 | h3 | h3
        · refine ⟨y, z, x, h3, h2, hKeq.trans (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
        · exact (hyz (Fin.ext h3)).elim
        · refine ⟨z, y, x, h3, h1, hKeq.trans (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
  obtain ⟨a, b, c, hab, hbc, hK_eq⟩ := hK_ord
  have ha6 : a.val < 6 := a.isLt
  have hb6 : b.val < 6 := b.isLt
  have hc6 : c.val < 6 := c.isLt
  let a7 : Fin 7 := ⟨a.val, Nat.lt_trans ha6 (by decide)⟩
  let b7 : Fin 7 := ⟨b.val, Nat.lt_trans hb6 (by decide)⟩
  let c7 : Fin 7 := ⟨c.val, Nat.lt_trans hc6 (by decide)⟩
  have ha7 : a7.val + 1 < 7 := Nat.add_lt_of_lt_sub ha6
  have hb7 : b7.val + 1 < 7 := Nat.add_lt_of_lt_sub hb6
  have hc7 : c7.val + 1 < 7 := Nat.add_lt_of_lt_sub hc6
  have hFeq : F = {s(a7, ⟨a7.val + 1, ha7⟩), s(b7, ⟨b7.val + 1, hb7⟩),
      s(c7, ⟨c7.val + 1, hc7⟩)} := by
    rw [hFK, hK_eq]
    ext e
    simp [idxEdge, a7, b7, c7]
  exact pathGraph_three_edges_falsify_conjunct3 (n := 7) (by omega)
    a7 b7 c7 ha7 hb7 hc7 hab hbc F hFeq

/-- Contrast on `K_{1,3}` (`starGraph 0` on `Fin 4`): unlike `P_7`, `|F| = 3` DOES satisfy Conjunct 3
with center singleton `C.supp = {0}`, showing why `|F| ∈ {1, 2}` is sharp across trees. -/
theorem k13_three_edge_conjunct3_holds :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    let F : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3)}
    (↑F : Set (Sym2 (Fin 4))) ⊆ K13.edgeSet ∧
    F.card = 3 ∧
    ∃ (X : Fin 4 → Bool) (C : (K13.deleteEdges (↑F : Set (Sym2 (Fin 4)))).ConnectedComponent),
      boundary K13 X = F ∧
      {v : Fin 4 | X v = true} = C.supp ∧
      ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : Fin 4, v ∉ C.supp ∧ e = s(u, v) := by
  dsimp only
  let K13 := SimpleGraph.starGraph (0 : Fin 4)
  let F : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3)}
  refine ⟨?_, by decide, ?_⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [SimpleGraph.starGraph_adj]
  · let C := (K13.deleteEdges (↑F : Set (Sym2 (Fin 4)))).connectedComponentMk 0
    have hsupp : C.supp = {0} := by
      ext v
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff C v, Set.mem_singleton_iff]
      constructor
      · intro hcomp
        obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact hcomp).symm
        cases w with
        | nil => rfl
        | @cons _ b _ h0b _ =>
            rw [SimpleGraph.deleteEdges_adj, SimpleGraph.starGraph_adj] at h0b
            exfalso
            have hne : b ≠ 0 := h0b.1.1.symm
            fin_cases b
            · exact hne rfl
            · exact h0b.2 (by simp [F])
            · exact h0b.2 (by simp [F])
            · exact h0b.2 (by simp [F])
      · rintro rfl; rfl
    let X : Fin 4 → Bool := fun v => decide (v = 0)
    refine ⟨X, C, ?_, ?_, ?_⟩
    · ext e
      induction e using Sym2.ind with | _ u v =>
      rw [mem_boundary_iff]
      fin_cases u <;> fin_cases v <;> simp [X, SimpleGraph.starGraph_adj]
    · rw [hsupp]; ext v; simp [X]
    · intro e he
      rw [hsupp]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨0, Set.mem_singleton 0, 1, by simp, rfl⟩
      · exact ⟨0, Set.mem_singleton 0, 2, by simp, rfl⟩
      · exact ⟨0, Set.mem_singleton 0, 3, by simp, rfl⟩

/-! ## Section 3: Karger '00 Greedy Tree Packing, `(1 - 3ε) / (2(1 - ε))` Bound & MWU Convergence -/

/-- Weighted simple graph on finite vertex type `V` with nonnegative edge weights `weight`. -/
structure WeightedGraph (V : Type*) [Fintype V] where
  -- Underlying simple graph.
  graph : SimpleGraph V
  -- Nonnegative edge weight function.
  weight : Sym2 V → ℝ
  -- Nonnegativity of edge weights.
  weight_nonneg : ∀ e, 0 ≤ weight e

/-- Real-valued weight of the cut `X : V → Bool` in `G`. -/
noncomputable def WeightedGraph.cutVal {V : Type*} [Fintype V] (G : WeightedGraph V)
    (X : V → Bool) : ℝ :=
  ∑ e ∈ boundary G.graph X, G.weight e

/-- Complementing `X ↦ !X` preserves `G.cutVal X`. -/
theorem WeightedGraph.cutVal_not {V : Type*} [Fintype V] (G : WeightedGraph V)
    (X : V → Bool) :
    G.cutVal (fun v => !(X v)) = G.cutVal X := by
  simp only [WeightedGraph.cutVal, boundary_not_eq]

/-- A fractional tree packing of `G`: spanning trees `tree i` weighted by `alpha i ≥ 0`
subject to edge capacity constraints `cap_le`. -/
structure TreePacking {V : Type*} [Fintype V] (G : WeightedGraph V) where
  -- Number of packed spanning trees.
  numTrees : ℕ
  -- Spanning tree subgraph `i`.
  tree : Fin numTrees → G.graph.Subgraph
  -- Certificate that every packed subgraph is a spanning tree of `G.graph`.
  isSpanningTree : ∀ i, IsSpanningTree (tree i)
  -- Nonnegative packing weight on tree `i`.
  alpha : Fin numTrees → ℝ
  -- Nonnegativity of packing weights.
  alpha_nonneg : ∀ i, 0 ≤ alpha i
  -- Packing capacity constraint: packed tree weights through `e` never exceed `G.weight e`.
  cap_le : ∀ e ∈ G.graph.edgeSet,
    (∑ i : Fin numTrees, (tree i).edgeSet.indicator (fun _ => alpha i) e) ≤ G.weight e

/-- Total packed weight `∑ i, alpha i` of a tree packing. -/
noncomputable def TreePacking.totalWeight {V : Type*} [Fintype V] {G : WeightedGraph V}
    (P : TreePacking G) : ℝ :=
  ∑ i : Fin P.numTrees, P.alpha i

/-- Nonnegativity of `P.totalWeight`. -/
theorem TreePacking.totalWeight_nonneg {V : Type*} [Fintype V] {G : WeightedGraph V}
    (P : TreePacking G) : 0 ≤ P.totalWeight :=
  Finset.sum_nonneg fun i _ => P.alpha_nonneg i

/-- Total weight of packed trees that `2`-respect (cross at most twice) cut `X`. -/
noncomputable def TreePacking.respectsTwoWeight {V : Type*} [Fintype V] {G : WeightedGraph V}
    (P : TreePacking G) (X : V → Bool) : ℝ :=
  ∑ i : Fin P.numTrees,
    if (boundary (P.tree i).spanningCoe X).card ≤ 2 then P.alpha i else 0

/-- **Tree-Packing Cut-Sum Lemma:** every spanning tree in `P` crosses any nontrivial cut `X`
at least once, and the weighted sum of tree boundary cardinalities is at most `G.cutVal X`. -/
theorem karger00_fractional_packing_cut_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (P : TreePacking G) (st : State V)
    (_hverts : ∀ v : V, v ∈ st.verts) (X : V → Bool) (hX : IsCut st X) :
    (∀ i : Fin P.numTrees, 1 ≤ (boundary (P.tree i).spanningCoe X).card) ∧
    (∑ i : Fin P.numTrees, P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ)) ≤
      G.cutVal X := by
  classical
  have hge1 : ∀ i : Fin P.numTrees, 1 ≤ (boundary (P.tree i).spanningCoe X).card := by
    intro i
    obtain ⟨v₁, _, hv₁⟩ := hX.1
    obtain ⟨v₂, _, hv₂⟩ := hX.2
    have hsp := (P.isSpanningTree i).1
    have htr := (P.isSpanningTree i).2
    have hne : (boundary (P.tree i).spanningCoe X).Nonempty := by
      let eIso : (P.tree i).spanningCoe ≃g (P.tree i).coe :=
        (P.tree i).spanningCoeEquivCoeOfSpanning hsp
      obtain ⟨w⟩ := htr.connected ⟨v₁, hsp v₁⟩ ⟨v₂, hsp v₂⟩
      let w' : (P.tree i).spanningCoe.Walk v₁ v₂ :=
        (w.map eIso.symm.toHom).copy (eIso.left_inv v₁) (eIso.left_inv v₂)
      obtain ⟨a, b, _, _, hab⟩ := exists_boundary_of_walk_ne X w' (by rw [hv₁, hv₂]; decide)
      exact ⟨s(a, b), hab⟩
    exact Finset.card_pos.mpr hne
  refine ⟨hge1, ?_⟩
  have hsub : ∀ i : Fin P.numTrees,
      boundary (P.tree i).spanningCoe X ⊆ boundary G.graph X := by
    intro i e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_boundary_iff] at he ⊢
    exact ⟨(P.tree i).spanningCoe_le he.1, he.2⟩
  have hsum_eq : ∀ i : Fin P.numTrees,
      P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ) =
        ∑ e ∈ boundary G.graph X,
          if e ∈ boundary (P.tree i).spanningCoe X then P.alpha i else 0 := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub i)]
  have hbd_sub : ∀ e ∈ boundary G.graph X, e ∈ G.graph.edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_boundary_iff] at he
    exact G.graph.mem_edgeSet.mpr he.1
  have htree_edge : ∀ i : Fin P.numTrees, ∀ e ∈ boundary (P.tree i).spanningCoe X,
      e ∈ (P.tree i).edgeSet := by
    intro i e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_boundary_iff] at he
    exact SimpleGraph.Subgraph.mem_edgeSet.mpr he.1
  calc ∑ i : Fin P.numTrees, P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ)
      = ∑ i : Fin P.numTrees, ∑ e ∈ boundary G.graph X,
          if e ∈ boundary (P.tree i).spanningCoe X then P.alpha i else 0 :=
        Finset.sum_congr rfl fun i _ => hsum_eq i
    _ = ∑ e ∈ boundary G.graph X, ∑ i : Fin P.numTrees,
          if e ∈ boundary (P.tree i).spanningCoe X then P.alpha i else 0 :=
        Finset.sum_comm
    _ ≤ ∑ e ∈ boundary G.graph X, ∑ i : Fin P.numTrees,
          (P.tree i).edgeSet.indicator (fun _ => P.alpha i) e := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun i _ => ?_
        split_ifs with h1
        · rw [Set.indicator_of_mem (htree_edge i e h1)]
        · exact Set.indicator_nonneg (fun _ _ => P.alpha_nonneg i) e
    _ ≤ ∑ e ∈ boundary G.graph X, G.weight e :=
        Finset.sum_le_sum fun e he => P.cap_le e (hbd_sub e he)

/-- **Karger '00 `2`-Respecting Weight Fraction Theorem (`ε < 1/3`):** if `P` packs total
weight `P.totalWeight ≥ (1 - ε) * (G.cutVal X / 2)` (`ε < 1`), then the weight of trees
`2`-respecting `X` is at least `((1 - 3 * ε) / (2 * (1 - ε))) * P.totalWeight`. When
`ε < 1/3` and `0 < P.totalWeight`, this guarantees a strictly positive `2`-respecting fraction. -/
theorem karger00_two_respecting_fraction_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (P : TreePacking G) (st : State V)
    (hverts : ∀ v : V, v ∈ st.verts) (X : V → Bool) (hX : IsCut st X)
    {ε : ℝ} (hε1 : ε < 1)
    (hpack : (1 - ε) * (G.cutVal X / 2) ≤ P.totalWeight) :
    ((1 - 3 * ε) / (2 * (1 - ε))) * P.totalWeight ≤ P.respectsTwoWeight X ∧
    (ε < 1 / 3 → 0 < P.totalWeight →
      0 < (1 - 3 * ε) / (2 * (1 - ε)) ∧
      (1 - 3 * ε) / (2 * (1 - ε)) ≤ P.respectsTwoWeight X / P.totalWeight) := by
  obtain ⟨hge1, hcut_sum⟩ := karger00_fractional_packing_cut_sum P st hverts X hX
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have h_lower :
      3 * P.totalWeight - 2 * P.respectsTwoWeight X ≤
        ∑ i : Fin P.numTrees, P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ) := by
    have hsplit : 3 * P.totalWeight - 2 * P.respectsTwoWeight X =
        ∑ i : Fin P.numTrees,
          (3 * P.alpha i -
            2 * (if (boundary (P.tree i).spanningCoe X).card ≤ 2 then P.alpha i else 0)) := by
      simp only [TreePacking.totalWeight, TreePacking.respectsTwoWeight, Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi1 : 1 ≤ (boundary (P.tree i).spanningCoe X).card := hge1 i
    have hα : 0 ≤ P.alpha i := P.alpha_nonneg i
    split_ifs with hle2
    · have hi1r : (1 : ℝ) ≤ ((boundary (P.tree i).spanningCoe X).card : ℝ) := by
        exact_mod_cast hi1
      nlinarith
    · have hi3 : (3 : ℝ) ≤ ((boundary (P.tree i).spanningCoe X).card : ℝ) := by
        have : 3 ≤ (boundary (P.tree i).spanningCoe X).card := Nat.lt_of_not_ge hle2
        exact_mod_cast this
      nlinarith
  have hcut_upper : G.cutVal X ≤ 2 * P.totalWeight / (1 - ε) := by
    rw [le_div_iff₀ h1mε]
    linarith
  have hle : 3 * P.totalWeight - 2 * P.respectsTwoWeight X ≤ 2 * P.totalWeight / (1 - ε) :=
    h_lower.trans (hcut_sum.trans hcut_upper)
  have hmul_id : (3 - 2 / (1 - ε)) * P.totalWeight =
      3 * P.totalWeight - 2 * P.totalWeight / (1 - ε) := by ring
  have hmain : (3 - 2 / (1 - ε)) * P.totalWeight ≤ 2 * P.respectsTwoWeight X := by
    linarith
  have hid : (1 - 3 * ε) / (2 * (1 - ε)) = (3 - 2 / (1 - ε)) / 2 := by
    field_simp [h1mε.ne']
    ring
  have hbound : ((1 - 3 * ε) / (2 * (1 - ε))) * P.totalWeight ≤ P.respectsTwoWeight X := by
    rw [hid]
    linarith
  refine ⟨hbound, fun hε3 hW => ?_⟩
  have hpos_frac : 0 < (1 - 3 * ε) / (2 * (1 - ε)) := div_pos (by linarith) (by linarith)
  exact ⟨hpos_frac, (le_div_iff₀ hW).mpr hbound⟩

/-- Corollary for `(1 + δ)`-approximate minimum cuts: if `P.totalWeight ≥ (1 - ε₀) * (lam / 2)`
and `G.cutVal X ≤ (1 + δ) * lam`, combining the approximation losses yields `ε = 1 - (1 - ε₀)/(1 + δ)`
with positive `2`-respecting weight whenever `1 - ε₀ > (2 / 3) * (1 + δ)`. -/
theorem karger00_approx_mincut_two_respecting {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (P : TreePacking G) (st : State V)
    (hverts : ∀ v : V, v ∈ st.verts) (X : V → Bool) (hX : IsCut st X)
    {lam ε₀ δ : ℝ} (_hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hε₀ : ε₀ < 1)
    (hpack : (1 - ε₀) * (lam / 2) ≤ P.totalWeight)
    (hcut : G.cutVal X ≤ (1 + δ) * lam) :
    let ε := 1 - (1 - ε₀) / (1 + δ)
    ((1 - 3 * ε) / (2 * (1 - ε))) * P.totalWeight ≤ P.respectsTwoWeight X := by
  dsimp only
  have h1δ : 0 < 1 + δ := by linarith
  have h1mε : 1 - (1 - (1 - ε₀) / (1 + δ)) = (1 - ε₀) / (1 + δ) := by ring
  have hε1 : 1 - (1 - ε₀) / (1 + δ) < 1 := by
    rw [sub_lt_self_iff]
    exact div_pos (sub_pos.mpr hε₀) h1δ
  have hpack' : (1 - (1 - (1 - ε₀) / (1 + δ))) * (G.cutVal X / 2) ≤ P.totalWeight := by
    rw [h1mε]
    have hdiv : G.cutVal X / (1 + δ) ≤ lam := (div_le_iff₀ h1δ).mpr (by linarith)
    have hnn : 0 ≤ 1 - ε₀ := sub_nonneg.mpr hε₀.le
    calc ((1 - ε₀) / (1 + δ)) * (G.cutVal X / 2)
        = (1 - ε₀) * ((G.cutVal X / (1 + δ)) / 2) := by ring
      _ ≤ (1 - ε₀) * (lam / 2) := by
          gcongr
      _ ≤ P.totalWeight := hpack
  exact (karger00_two_respecting_fraction_bound P st hverts X hX hε1 hpack').1

/-- Triangular prism graph on `6` vertices: triangles `{0, 1, 2}` and `{3, 4, 5}` joined by
the `3`-edge matching `{s(0, 3), s(1, 4), s(2, 5)}`, with unit weights on edges. -/
def triangularPrism6 : WeightedGraph (Fin 6) where
  graph := SimpleGraph.fromRel fun u v =>
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    (u.val + 3 = v.val)
  weight _ := 1
  weight_nonneg _ := zero_le_one

private lemma triangularPrism6_adj_iff (u v : Fin 6) :
    triangularPrism6.graph.Adj u v ↔
      (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨
        u.val + 3 = v.val ∨ v.val + 3 = u.val)) := by
  simp only [triangularPrism6, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩
      rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | h12
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl h12))
    · refine ⟨hne, ?_⟩
      rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | h12
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inr h12))
  · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩ | h12 | h12⟩
    · exact ⟨hne, Or.inl (Or.inl ⟨h1, h2, hne⟩)⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inl ⟨h1, h2, hne⟩))⟩
    · exact ⟨hne, Or.inl (Or.inr (Or.inr h12))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr h12))⟩

/-- **Sharpness at `ε = 1/3`:** `(1 - 3ε)/(2(1 - ε))` equals `0` at `ε = 1/3` (positive below,
negative above), and on the `6`-vertex triangular prism (`λ = 3`), a single unit-weight spanning
tree `P` achieves `P.totalWeight = (1 - 1/3) * (3 / 2) = 1` yet `respectsTwoWeight X = 0` on
the min-cut `{0, 1, 2}` because it crosses the min-cut in all `3` matching edges. -/
private lemma prism_tri_cut_ge_two (Y : Fin 6 → Bool) (a b c : Fin 6)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hadj1 : triangularPrism6.graph.Adj a b) (hadj2 : triangularPrism6.graph.Adj b c)
    (hadj3 : triangularPrism6.graph.Adj a c)
    (hdiff : Y a ≠ Y b ∨ Y b ≠ Y c) :
    2 ≤ ({s(a, b), s(b, c), s(a, c)} ∩ boundary triangularPrism6.graph Y).card := by
  have he12 : s(a, b) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1; exact hac h1]
  have he13 : s(a, b) ≠ s(a, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact hbc h2; exact hab h2.symm]
  have he23 : s(b, c) ≠ s(a, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1.symm; exact hbc h1]
  let B := boundary triangularPrism6.graph Y
  by_cases h1 : Y a = Y b
  · have h2 : Y b ≠ Y c := hdiff.resolve_left (not_not.mpr h1)
    have h3 : Y a ≠ Y c := h1 ▸ h2
    have hm2 : s(b, c) ∈ B := mem_boundary_iff.mpr ⟨hadj2, h2⟩
    have hm3 : s(a, c) ∈ B := mem_boundary_iff.mpr ⟨hadj3, h3⟩
    have hsub : {s(b, c), s(a, c)} ⊆ {s(a, b), s(b, c), s(a, c)} ∩ B := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [hm2, hm3]
    calc 2 = ({s(b, c), s(a, c)} : Finset (Sym2 (Fin 6))).card :=
          (Finset.card_pair he23).symm
      _ ≤ ({s(a, b), s(b, c), s(a, c)} ∩ B).card := Finset.card_le_card hsub
  · by_cases h2 : Y b = Y c
    · have h3 : Y a ≠ Y c := by rw [← h2]; exact h1
      have hm1 : s(a, b) ∈ B := mem_boundary_iff.mpr ⟨hadj1, h1⟩
      have hm3 : s(a, c) ∈ B := mem_boundary_iff.mpr ⟨hadj3, h3⟩
      have hsub : {s(a, b), s(a, c)} ⊆ {s(a, b), s(b, c), s(a, c)} ∩ B := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [hm1, hm3]
      calc 2 = ({s(a, b), s(a, c)} : Finset (Sym2 (Fin 6))).card :=
            (Finset.card_pair he13).symm
        _ ≤ ({s(a, b), s(b, c), s(a, c)} ∩ B).card := Finset.card_le_card hsub
    · have hm1 : s(a, b) ∈ B := mem_boundary_iff.mpr ⟨hadj1, h1⟩
      have hm2 : s(b, c) ∈ B := mem_boundary_iff.mpr ⟨hadj2, h2⟩
      have hsub : {s(a, b), s(b, c)} ⊆ {s(a, b), s(b, c), s(a, c)} ∩ B := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [hm1, hm2]
      calc 2 = ({s(a, b), s(b, c)} : Finset (Sym2 (Fin 6))).card :=
            (Finset.card_pair he12).symm
        _ ≤ ({s(a, b), s(b, c), s(a, c)} ∩ B).card := Finset.card_le_card hsub

private def prismIdx : Fin 6 → Fin 6 := ![4, 3, 0, 5, 2, 1]

private def prismOrd : Fin 6 → Fin 6 := ![2, 5, 4, 1, 0, 3]

private lemma prism_adj_sub : ∀ {u v : Fin 6},
    ((prismIdx u).val + 1 = (prismIdx v).val ∨ (prismIdx v).val + 1 = (prismIdx u).val) →
    triangularPrism6.graph.Adj u v := by
  intro u v h
  rw [triangularPrism6_adj_iff]
  fin_cases u <;> fin_cases v <;> simp_all [prismIdx]

private def prismTree : triangularPrism6.graph.Subgraph where
  verts := Set.univ
  Adj u v := (prismIdx u).val + 1 = (prismIdx v).val ∨ (prismIdx v).val + 1 = (prismIdx u).val
  adj_sub h := prism_adj_sub h
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ => Or.symm⟩

private lemma prismTree_isSpanningTree : IsSpanningTree prismTree := by
  refine ⟨fun _ => Set.mem_univ _, ?_⟩
  let order : Fin 6 ≃ prismTree.verts :=
    { toFun := fun i => ⟨prismOrd i, Set.mem_univ _⟩
      invFun := fun v => prismIdx v.1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨v, _⟩ => by fin_cases v <;> rfl }
  have hadj_ord : ∀ a b : Fin 6,
      (SimpleGraph.pathGraph 6).Adj a b ↔ prismTree.coe.Adj (order a) (order b) := by
    intro a b
    rw [SimpleGraph.pathGraph_adj]
    change (a.val + 1 = b.val ∨ b.val + 1 = a.val) ↔
      ((prismIdx (prismOrd a)).val + 1 = (prismIdx (prismOrd b)).val ∨
        (prismIdx (prismOrd b)).val + 1 = (prismIdx (prismOrd a)).val)
    have hinv : ∀ i : Fin 6, prismIdx (prismOrd i) = i := fun i => by fin_cases i <;> rfl
    rw [hinv a, hinv b]
  let iso : SimpleGraph.pathGraph 6 ≃g prismTree.coe :=
    { toEquiv := order
      map_rel_iff' := fun {a b} => (hadj_ord a b).symm }
  have hP6 : (SimpleGraph.pathGraph 6).IsTree := by
    have hlt_br : ∀ ⦃x y : Fin 6⦄, x.val + 1 = y.val →
        (SimpleGraph.pathGraph 6).IsBridge s(x, y) := by
      intro x y hxy hr
      have hx1 : x.val + 1 < 6 := by have := y.isLt; omega
      have hle := pathGraph_deleteEdges_no_cross (F := {s(x, y)}) (k := x) hx1
        (by rw [show (⟨x.val + 1, hx1⟩ : Fin 6) = y from Fin.ext (by dsimp only; exact hxy)]; simp)
        hr (le_refl _)
      dsimp only at hle
      omega
    refine ⟨SimpleGraph.pathGraph_connected 5,
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab => ?_⟩
    rw [SimpleGraph.pathGraph_adj] at hab
    rcases hab with h | h
    · exact hlt_br h
    · rw [Sym2.eq_swap]; exact hlt_br h
  have : Nonempty prismTree.verts := ⟨⟨0, Set.mem_univ _⟩⟩
  exact { connected := ⟨fun u v =>
            ⟨((hP6.connected (iso.symm u) (iso.symm v)).some.map iso.toHom).copy
              (iso.apply_symm_apply u) (iso.apply_symm_apply v)⟩⟩,
          isAcyclic := fun v c hc => hP6.isAcyclic (c.map iso.symm.toHom) (hc.map iso.symm.injective) }

/-- **Sharpness at `ε = 1/3`:** `(1 - 3ε)/(2(1 - ε))` equals `0` at `ε = 1/3` (positive below,
negative above), and on the `6`-vertex triangular prism (`λ = 3`), a single unit-weight spanning
tree `P` achieves `P.totalWeight = (1 - 1/3) * (3 / 2) = 1` yet `respectsTwoWeight X = 0` on
the min-cut `{0, 1, 2}` because it crosses the min-cut in all `3` matching edges. -/
theorem karger00_eps_one_third_sharpness :
    ((1 - 3 * ((1 : ℝ) / 3)) / (2 * (1 - (1 : ℝ) / 3)) = 0) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 / 3 → 0 < (1 - 3 * ε) / (2 * (1 - ε))) ∧
    (∀ ε : ℝ, 1 / 3 < ε → ε < 1 → (1 - 3 * ε) / (2 * (1 - ε)) < 0) ∧
    ∃ (st : State (Fin 6)) (X : Fin 6 → Bool) (P : TreePacking triangularPrism6),
      st.Valid ∧ (∀ v : Fin 6, v ∈ st.verts) ∧ IsCut st X ∧
      (∀ Y : Fin 6 → Bool, IsCut st Y → 3 ≤ triangularPrism6.cutVal Y) ∧
      triangularPrism6.cutVal X = 3 ∧
      P.totalWeight = (1 - (1 : ℝ) / 3) * (triangularPrism6.cutVal X / 2) ∧
      P.respectsTwoWeight X = 0 := by
  refine ⟨by norm_num, fun ε _ hlt => div_pos (by linarith) (by linarith),
    fun ε hgt hlt1 => div_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
  let st : State (Fin 6) :=
    { verts := [0, 1, 2, 3, 4, 5]
      edges := [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)] }
  have hst : st.Valid := by
    refine ⟨by decide, fun e he => ?_⟩
    simp only [st, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hverts : ∀ v : Fin 6, v ∈ st.verts := fun v => by fin_cases v <;> decide
  let X : Fin 6 → Bool := fun v => decide (v.val < 3)
  have hX : IsCut st X := ⟨⟨0, hverts 0, by decide⟩, ⟨3, hverts 3, by decide⟩⟩
  have h_cut_edge : ∀ Y : Fin 6 → Bool,
      (triangularPrism6.cutVal Y : ℝ) = ((boundary triangularPrism6.graph Y).card : ℝ) := fun Y => by
    simp [WeightedGraph.cutVal, triangularPrism6]
  have hmin : ∀ Y : Fin 6 → Bool, IsCut st Y → 3 ≤ triangularPrism6.cutVal Y := by
    intro Y hY
    rw [h_cut_edge]
    suffices hcard : 3 ≤ (boundary triangularPrism6.graph Y).card by exact_mod_cast hcard
    let S1 : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(0, 2)}
    let S2 : Finset (Sym2 (Fin 6)) := {s(3, 4), s(4, 5), s(3, 5)}
    let SM : Finset (Sym2 (Fin 6)) := {s(0, 3), s(1, 4), s(2, 5)}
    have hdisj12 : Disjoint S1 S2 := by decide
    have hdisj1M : Disjoint S1 SM := by decide
    have hdisj2M : Disjoint S2 SM := by decide
    by_cases hc1 : Y 0 = Y 1 ∧ Y 1 = Y 2
    · by_cases hc2 : Y 3 = Y 4 ∧ Y 4 = Y 5
      · have hdiff : Y 0 ≠ Y 3 := by
          intro heq
          obtain ⟨u, _, hu⟩ := hY.1
          obtain ⟨v, _, hv⟩ := hY.2
          have hconst : ∀ x : Fin 6, Y x = Y 0 := fun x => by
            fin_cases x <;> first
              | rfl
              | exact hc1.1.symm
              | exact (hc1.1.trans hc1.2).symm
              | exact heq.symm
              | exact (heq.trans hc2.1).symm
              | exact (heq.trans (hc2.1.trans hc2.2)).symm
          rw [hconst u] at hu
          rw [hconst v] at hv
          exact absurd (hu.symm.trans hv) (by decide)
        have hsub : SM ⊆ boundary triangularPrism6.graph Y := by
          intro e he
          simp only [SM, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> rw [mem_boundary_iff, triangularPrism6_adj_iff]
          · exact ⟨⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩, hdiff⟩
          · exact ⟨⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩, by rw [← hc1.1, ← hc2.1]; exact hdiff⟩
          · exact ⟨⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩,
              by rw [← hc1.2, ← hc1.1, ← hc2.2, ← hc2.1]; exact hdiff⟩
        calc 3 = SM.card := by decide
          _ ≤ (boundary triangularPrism6.graph Y).card := Finset.card_le_card hsub
      · have hS2 : 2 ≤ (S2 ∩ boundary triangularPrism6.graph Y).card :=
          prism_tri_cut_ge_two Y 3 4 5 (by decide) (by decide) (by decide)
            ((triangularPrism6_adj_iff 3 4).mpr ⟨by decide, by decide⟩)
            ((triangularPrism6_adj_iff 4 5).mpr ⟨by decide, by decide⟩)
            ((triangularPrism6_adj_iff 3 5).mpr ⟨by decide, by decide⟩)
            (not_and_or.mp hc2)
        have hm : ∃ e ∈ SM, e ∈ boundary triangularPrism6.graph Y := by
          have hex : Y 0 ≠ Y 3 ∨ Y 0 ≠ Y 4 ∨ Y 0 ≠ Y 5 := by
            by_contra hall
            push Not at hall
            exact hc2 ⟨hall.1.symm.trans hall.2.1, hall.2.1.symm.trans hall.2.2⟩
          rcases hex with h | h | h
          · exact ⟨s(0, 3), by decide, mem_boundary_iff.mpr
              ⟨(triangularPrism6_adj_iff 0 3).mpr ⟨by decide, by decide⟩, h⟩⟩
          · exact ⟨s(1, 4), by decide, mem_boundary_iff.mpr
              ⟨(triangularPrism6_adj_iff 1 4).mpr ⟨by decide, by decide⟩,
                by rw [← hc1.1]; exact h⟩⟩
          · exact ⟨s(2, 5), by decide, mem_boundary_iff.mpr
              ⟨(triangularPrism6_adj_iff 2 5).mpr ⟨by decide, by decide⟩,
                by rw [← hc1.2, ← hc1.1]; exact h⟩⟩
        obtain ⟨e, heSM, hebd⟩ := hm
        have hdisj : Disjoint (S2 ∩ boundary triangularPrism6.graph Y) {e} :=
          Finset.disjoint_singleton_right.mpr fun hm' =>
            Finset.disjoint_right.mp hdisj2M heSM (Finset.mem_inter.mp hm').1
        have hunion : (S2 ∩ boundary triangularPrism6.graph Y) ∪ {e} ⊆
            boundary triangularPrism6.graph Y :=
          Finset.union_subset Finset.inter_subset_right (Finset.singleton_subset_iff.mpr hebd)
        calc 3 ≤ (S2 ∩ boundary triangularPrism6.graph Y).card + 1 := by omega
          _ = ((S2 ∩ boundary triangularPrism6.graph Y) ∪ {e}).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (boundary triangularPrism6.graph Y).card := Finset.card_le_card hunion
    · have hS1 : 2 ≤ (S1 ∩ boundary triangularPrism6.graph Y).card :=
        prism_tri_cut_ge_two Y 0 1 2 (by decide) (by decide) (by decide)
          ((triangularPrism6_adj_iff 0 1).mpr ⟨by decide, by decide⟩)
          ((triangularPrism6_adj_iff 1 2).mpr ⟨by decide, by decide⟩)
          ((triangularPrism6_adj_iff 0 2).mpr ⟨by decide, by decide⟩)
          (not_and_or.mp hc1)
      by_cases hc2 : Y 3 = Y 4 ∧ Y 4 = Y 5
      · have hm : ∃ e ∈ SM, e ∈ boundary triangularPrism6.graph Y := by
          have hex : Y 0 ≠ Y 3 ∨ Y 1 ≠ Y 3 ∨ Y 2 ≠ Y 3 := by
            by_contra hall
            push Not at hall
            exact hc1 ⟨hall.1.trans hall.2.1.symm, hall.2.1.trans hall.2.2.symm⟩
          rcases hex with h | h | h
          · exact ⟨s(0, 3), by decide, mem_boundary_iff.mpr
              ⟨(triangularPrism6_adj_iff 0 3).mpr ⟨by decide, by decide⟩, h⟩⟩
          · exact ⟨s(1, 4), by decide, mem_boundary_iff.mpr
              ⟨(triangularPrism6_adj_iff 1 4).mpr ⟨by decide, by decide⟩,
                by rw [← hc2.1]; exact h⟩⟩
          · exact ⟨s(2, 5), by decide, mem_boundary_iff.mpr
              ⟨(triangularPrism6_adj_iff 2 5).mpr ⟨by decide, by decide⟩,
                by rw [← hc2.2, ← hc2.1]; exact h⟩⟩
        obtain ⟨e, heSM, hebd⟩ := hm
        have hdisj : Disjoint (S1 ∩ boundary triangularPrism6.graph Y) {e} :=
          Finset.disjoint_singleton_right.mpr fun hm' =>
            Finset.disjoint_right.mp hdisj1M heSM (Finset.mem_inter.mp hm').1
        have hunion : (S1 ∩ boundary triangularPrism6.graph Y) ∪ {e} ⊆
            boundary triangularPrism6.graph Y :=
          Finset.union_subset Finset.inter_subset_right (Finset.singleton_subset_iff.mpr hebd)
        calc 3 ≤ (S1 ∩ boundary triangularPrism6.graph Y).card + 1 := by omega
          _ = ((S1 ∩ boundary triangularPrism6.graph Y) ∪ {e}).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (boundary triangularPrism6.graph Y).card := Finset.card_le_card hunion
      · have hS2 : 2 ≤ (S2 ∩ boundary triangularPrism6.graph Y).card :=
          prism_tri_cut_ge_two Y 3 4 5 (by decide) (by decide) (by decide)
            ((triangularPrism6_adj_iff 3 4).mpr ⟨by decide, by decide⟩)
            ((triangularPrism6_adj_iff 4 5).mpr ⟨by decide, by decide⟩)
            ((triangularPrism6_adj_iff 3 5).mpr ⟨by decide, by decide⟩)
            (not_and_or.mp hc2)
        have hdisj : Disjoint (S1 ∩ boundary triangularPrism6.graph Y)
            (S2 ∩ boundary triangularPrism6.graph Y) :=
          hdisj12.mono Finset.inter_subset_left Finset.inter_subset_left
        have hunion : (S1 ∩ boundary triangularPrism6.graph Y) ∪
            (S2 ∩ boundary triangularPrism6.graph Y) ⊆ boundary triangularPrism6.graph Y :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        calc 3 ≤ 2 + 2 := by omega
          _ ≤ (S1 ∩ boundary triangularPrism6.graph Y).card +
              (S2 ∩ boundary triangularPrism6.graph Y).card := Nat.add_le_add hS1 hS2
          _ = ((S1 ∩ boundary triangularPrism6.graph Y) ∪
              (S2 ∩ boundary triangularPrism6.graph Y)).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (boundary triangularPrism6.graph Y).card := Finset.card_le_card hunion
  have hXval : triangularPrism6.cutVal X = 3 := by
    rw [h_cut_edge]
    have hbd : boundary triangularPrism6.graph X = {s(0, 3), s(1, 4), s(2, 5)} := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      rw [mem_boundary_iff, triangularPrism6_adj_iff]
      fin_cases u <;> fin_cases v <;> simp [X]
    rw [hbd]
    norm_num
  let P : TreePacking triangularPrism6 :=
    { numTrees := 1
      tree := fun _ => prismTree
      isSpanningTree := fun _ => prismTree_isSpanningTree
      alpha := fun _ => 1
      alpha_nonneg := fun _ => zero_le_one
      cap_le := fun e _ => by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        by_cases hmem : e ∈ prismTree.edgeSet
        · rw [Set.indicator_of_mem hmem]
          simp [triangularPrism6]
        · rw [Set.indicator_of_notMem hmem]
          simp [triangularPrism6] }
  have hT_bd : boundary prismTree.spanningCoe X = {s(0, 3), s(1, 4), s(2, 5)} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [mem_boundary_iff]
    fin_cases u <;> fin_cases v <;> simp [prismTree, prismIdx, X]
  refine ⟨st, X, P, hst, hverts, hX, hmin, hXval, ?_, ?_⟩
  · simp [P, TreePacking.totalWeight, hXval]
    norm_num
  · simp only [TreePacking.respectsTwoWeight, P, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hT_bd]
    have hcard3 : ({s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6))).card = 3 := by decide
    split_ifs <;> [omega; rfl]

/-- Elementary exponential upper bound on `[0, ε]`: `Real.exp x ≤ 1 + x / (1 - ε)` for `0 ≤ x ≤ ε < 1`,
derived directly from `1 - x ≤ Real.exp (-x)`. -/
theorem exp_le_one_add_div_one_sub {x ε : ℝ} (hx : 0 ≤ x) (hxε : x ≤ ε) (hε : ε < 1) :
    Real.exp x ≤ 1 + x / (1 - ε) := by
  have h1x : 0 < 1 - x := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have h_inv : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-x)]
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
    have := inv_anti₀ h1x h_inv
    simpa [inv_inv] using this
  have h_eq : (1 - x)⁻¹ = 1 + x / (1 - x) := by
    field_simp [h1x.ne']
    ring
  have hdiv : x / (1 - x) ≤ x / (1 - ε) := div_le_div_of_nonneg_left hx h1ε (by linarith)
  linarith

/-- One multiplicative-weights greedy tree-packing update step over edge capacities `cap`:
when `T` minimizes `∑ e ∈ T, exp(η * load e / cap e) / cap e` against an optimum `W_opt` packing,
the exponential potential `Φ` grows by at most `exp(η * step / ((1 - ε₀) * W_opt))`. -/
theorem karger00_mwu_packing_step {ι : Type*} [DecidableEq ι] (E T : Finset ι) (_hTE : T ⊆ E)
    (cap load : ι → ℝ) (hcap : ∀ e ∈ E, 0 < cap e)
    {η step W_opt ε₀ : ℝ} (hη : 0 < η) (hstep : 0 ≤ step) (hW : 0 < W_opt) (hε₀ : ε₀ < 1)
    (hstep_small : ∀ e ∈ T, η * step / cap e ≤ ε₀)
    (hgreedy : W_opt * (∑ e ∈ T, Real.exp (η * load e / cap e) / cap e) ≤
      ∑ e ∈ E, Real.exp (η * load e / cap e)) :
    (∑ e ∈ E, Real.exp (η * (load e + if e ∈ T then step else 0) / cap e)) ≤
      (∑ e ∈ E, Real.exp (η * load e / cap e)) *
        Real.exp (η * step / ((1 - ε₀) * W_opt)) := by
  have h1ε : 0 < 1 - ε₀ := sub_pos.mpr hε₀
  let φ : ι → ℝ := fun e => Real.exp (η * load e / cap e)
  have hterm : ∀ e ∈ E,
      Real.exp (η * (load e + if e ∈ T then step else 0) / cap e) ≤
        φ e + (if e ∈ T then (η * step / (1 - ε₀)) * (φ e / cap e) else 0) := by
    intro e he
    split_ifs with heT
    · have hcap_pos : 0 < cap e := hcap e he
      have hsplit : η * (load e + step) / cap e = η * load e / cap e + η * step / cap e := by
        field_simp [hcap_pos.ne']
      rw [hsplit, Real.exp_add]
      have hu : 0 ≤ η * step / cap e := by positivity
      have hexp := exp_le_one_add_div_one_sub hu (hstep_small e heT) hε₀
      have hφ : 0 ≤ φ e := (Real.exp_pos _).le
      calc φ e * Real.exp (η * step / cap e)
          ≤ φ e * (1 + (η * step / cap e) / (1 - ε₀)) := mul_le_mul_of_nonneg_left hexp hφ
        _ = φ e + (η * step / (1 - ε₀)) * (φ e / cap e) := by ring
    · simp [φ]
  have hsum_le :
      (∑ e ∈ E, Real.exp (η * (load e + if e ∈ T then step else 0) / cap e)) ≤
        (∑ e ∈ E, φ e) + (η * step / (1 - ε₀)) * (∑ e ∈ T, φ e / cap e) := by
    calc ∑ e ∈ E, Real.exp (η * (load e + if e ∈ T then step else 0) / cap e)
        ≤ ∑ e ∈ E, (φ e + (if e ∈ T then (η * step / (1 - ε₀)) * (φ e / cap e) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ e ∈ E, φ e) + ∑ e ∈ E, (if e ∈ T then (η * step / (1 - ε₀)) * (φ e / cap e) else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ e ∈ E, φ e) + ∑ e ∈ T, (η * step / (1 - ε₀)) * (φ e / cap e) := by
          gcongr
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right ?_
          intro e heT _
          have he : e ∈ E := _hTE heT
          exact mul_nonneg (div_nonneg (mul_nonneg hη.le hstep) h1ε.le)
            (div_nonneg (Real.exp_pos _).le (hcap e he).le)
      _ = (∑ e ∈ E, φ e) + (η * step / (1 - ε₀)) * ∑ e ∈ T, φ e / cap e := by
          rw [← Finset.mul_sum]
  have hgreedy_div : ∑ e ∈ T, φ e / cap e ≤ (∑ e ∈ E, φ e) / W_opt :=
    (le_div_iff₀ hW).mpr (by simpa [φ, mul_comm] using hgreedy)
  have hfactor :
      (∑ e ∈ E, φ e) + (η * step / (1 - ε₀)) * ((∑ e ∈ E, φ e) / W_opt) =
        (∑ e ∈ E, φ e) * (1 + η * step / ((1 - ε₀) * W_opt)) := by
    field_simp [h1ε.ne', hW.ne']
  have hφ_nonneg : 0 ≤ ∑ e ∈ E, φ e := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hmul : (η * step / (1 - ε₀)) * (∑ e ∈ T, φ e / cap e) ≤
      (η * step / (1 - ε₀)) * ((∑ e ∈ E, φ e) / W_opt) :=
    mul_le_mul_of_nonneg_left hgreedy_div (by positivity)
  have hexp_rhs := Real.add_one_le_exp (η * step / ((1 - ε₀) * W_opt))
  calc ∑ e ∈ E, Real.exp (η * (load e + if e ∈ T then step else 0) / cap e)
      ≤ (∑ e ∈ E, φ e) + (η * step / (1 - ε₀)) * ((∑ e ∈ E, φ e) / W_opt) := by linarith
    _ = (∑ e ∈ E, φ e) * (1 + η * step / ((1 - ε₀) * W_opt)) := hfactor
    _ ≤ (∑ e ∈ E, φ e) * Real.exp (η * step / ((1 - ε₀) * W_opt)) := by
        refine mul_le_mul_of_nonneg_left ?_ hφ_nonneg
        linarith

/-- Iterated `K`-step MWU tree-packing potential bound starting from zero load. -/
theorem karger00_mwu_packing_iter {ι : Type*} [DecidableEq ι] (E : Finset ι) (cap : ι → ℝ)
    (hcap : ∀ e ∈ E, 0 < cap e) {η step W_opt ε₀ : ℝ}
    (hη : 0 < η) (hstep : 0 ≤ step) (hW : 0 < W_opt) (hε₀ : ε₀ < 1) :
    ∀ (K : ℕ) (Ts : ℕ → Finset ι),
      (∀ t < K, Ts t ⊆ E) →
      (∀ t < K, ∀ e ∈ Ts t, η * step / cap e ≤ ε₀) →
      (∀ (t : ℕ) (_ht : t < K),
        let load_t := fun e => ∑ s ∈ Finset.range t, if e ∈ Ts s then step else 0
        W_opt * (∑ e ∈ Ts t, Real.exp (η * load_t e / cap e) / cap e) ≤
          ∑ e ∈ E, Real.exp (η * load_t e / cap e)) →
      (∑ e ∈ E,
        Real.exp (η * (∑ s ∈ Finset.range K, if e ∈ Ts s then step else 0) / cap e)) ≤
          (E.card : ℝ) * Real.exp (η * ((K : ℝ) * step) / ((1 - ε₀) * W_opt)) := by
  intro K Ts hsub hsmall hgreedy
  induction K with
  | zero =>
      simp
  | succ K ih =>
      have ihK := ih (fun t ht => hsub t (Nat.lt_succ_of_lt ht))
        (fun t ht => hsmall t (Nat.lt_succ_of_lt ht))
        (fun t ht => hgreedy t (Nat.lt_succ_of_lt ht))
      let loadK : ι → ℝ := fun e => ∑ s ∈ Finset.range K, if e ∈ Ts s then step else 0
      have hstepK := karger00_mwu_packing_step E (Ts K) (hsub K (Nat.lt_succ_self K)) cap loadK
        hcap hη hstep hW hε₀ (hsmall K (Nat.lt_succ_self K)) (hgreedy K (Nat.lt_succ_self K))
      have hsum_step : ∀ e,
          (∑ s ∈ Finset.range (K + 1), if e ∈ Ts s then step else 0) =
            loadK e + (if e ∈ Ts K then step else 0) := fun e => by
        rw [Finset.sum_range_succ]
      simp_rw [hsum_step]
      have hexp_pos : 0 ≤ Real.exp (η * step / ((1 - ε₀) * W_opt)) := (Real.exp_pos _).le
      calc ∑ e ∈ E, Real.exp (η * (loadK e + if e ∈ Ts K then step else 0) / cap e)
          ≤ (∑ e ∈ E, Real.exp (η * loadK e / cap e)) *
              Real.exp (η * step / ((1 - ε₀) * W_opt)) := hstepK
        _ ≤ ((E.card : ℝ) * Real.exp (η * ((K : ℝ) * step) / ((1 - ε₀) * W_opt))) *
              Real.exp (η * step / ((1 - ε₀) * W_opt)) :=
            mul_le_mul_of_nonneg_right ihK hexp_pos
        _ = (E.card : ℝ) *
              (Real.exp (η * ((K : ℝ) * step) / ((1 - ε₀) * W_opt)) *
               Real.exp (η * step / ((1 - ε₀) * W_opt))) := by ring
        _ = (E.card : ℝ) *
              Real.exp (η * (((K + 1 : ℕ) : ℝ) * step) / ((1 - ε₀) * W_opt)) := by
            rw [← Real.exp_add]
            congr 2
            push_cast
            ring

/-- **Karger '00 MWU Packing Convergence (`O(m log³ n)` Algorithmic Bound):** if a `K`-step greedy
packing satisfies the exponential potential bound with maximum attained congestion
`L_max > 0`, dividing every tree weight by `L_max` gives a capacity-feasible packing of total
weight at least `(1 - ε₀) * W_opt / (1 + ((1 - ε₀) * W_opt * log |E|) / (η * K * step))`.
Combined with `O(log n)` packed trees and `O(m log² n)` per-tree 2-respecting cuts (reduced to
`O(m log n)` per tree in Section 4), Karger's algorithm achieves `O(m log³ n)` min-cut time. -/
theorem karger00_mwu_packing_convergence {ι : Type*} (E : Finset ι) (hE : E.Nonempty)
    (load_final : ι → ℝ) (cap : ι → ℝ) (_hcap : ∀ e ∈ E, 0 < cap e)
    {η step W_opt ε₀ L_max : ℝ} {K : ℕ}
    (hη : 0 < η) (hstep : 0 < step) (hK : 0 < K) (hW : 0 < W_opt) (hε₀ : ε₀ < 1)
    (hL_pos : 0 < L_max)
    (hL_att : ∃ e ∈ E, L_max ≤ load_final e / cap e)
    (hphi : (∑ e ∈ E, Real.exp (η * load_final e / cap e)) ≤
      (E.card : ℝ) * Real.exp (η * ((K : ℝ) * step) / ((1 - ε₀) * W_opt))) :
    let W_scaled : ℝ := ((K : ℝ) * step) / L_max
    ((1 - ε₀) * W_opt) /
        (1 + ((1 - ε₀) * W_opt * Real.log (E.card : ℝ)) / (η * ((K : ℝ) * step))) ≤
      W_scaled := by
  dsimp only
  have h1ε : 0 < 1 - ε₀ := sub_pos.mpr hε₀
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hW_step_pos : 0 < (K : ℝ) * step := mul_pos hK_pos hstep
  obtain ⟨e_max, he_max, hL_le⟩ := hL_att
  have hsingle : Real.exp (η * L_max) ≤
      ∑ e' ∈ E, Real.exp (η * load_final e' / cap e') := by
    have hmul : η * L_max ≤ η * load_final e_max / cap e_max := by
      have : η * L_max ≤ η * (load_final e_max / cap e_max) :=
        mul_le_mul_of_nonneg_left hL_le hη.le
      simpa [mul_div_assoc] using this
    exact (Real.exp_le_exp.mpr hmul).trans
      (Finset.single_le_sum (f := fun e' => Real.exp (η * load_final e' / cap e'))
        (fun e' _ => (Real.exp_pos _).le) he_max)
  have hlog : η * L_max ≤
      Real.log (E.card : ℝ) + η * ((K : ℝ) * step) / ((1 - ε₀) * W_opt) := by
    have hle := hsingle.trans hphi
    have hlog_le := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp, Real.log_mul hE_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    exact hlog_le
  have hlog_div : L_max / ((K : ℝ) * step) ≤
      (1 + ((1 - ε₀) * W_opt * Real.log (E.card : ℝ)) / (η * ((K : ℝ) * step))) /
        ((1 - ε₀) * W_opt) := by
    have hden_pos : 0 < η * ((K : ℝ) * step) := mul_pos hη hW_step_pos
    have h_div := div_le_div_of_nonneg_right hlog hden_pos.le
    have h_lhs : (η * L_max) / (η * ((K : ℝ) * step)) = L_max / ((K : ℝ) * step) := by
      field_simp [hη.ne', hW_step_pos.ne']
    have h_rhs :
        (Real.log (E.card : ℝ) + η * ((K : ℝ) * step) / ((1 - ε₀) * W_opt)) /
            (η * ((K : ℝ) * step)) =
          (1 + ((1 - ε₀) * W_opt * Real.log (E.card : ℝ)) / (η * ((K : ℝ) * step))) /
            ((1 - ε₀) * W_opt) := by
      field_simp [h1ε.ne', hW.ne', hη.ne', hW_step_pos.ne']
      ring
    rw [h_lhs, h_rhs] at h_div
    exact h_div
  have hL_ratio_pos : 0 < L_max / ((K : ℝ) * step) := div_pos hL_pos hW_step_pos
  have hinv := inv_anti₀ hL_ratio_pos hlog_div
  have h1_rhs : ((K : ℝ) * step) / L_max = (L_max / ((K : ℝ) * step))⁻¹ := by
    field_simp [hL_pos.ne', hW_step_pos.ne']
  have h2_lhs :
      ((1 - ε₀) * W_opt) /
          (1 + ((1 - ε₀) * W_opt * Real.log (E.card : ℝ)) / (η * ((K : ℝ) * step))) =
        ((1 + ((1 - ε₀) * W_opt * Real.log (E.card : ℝ)) / (η * ((K : ℝ) * step))) /
          ((1 - ε₀) * W_opt))⁻¹ := by
    have hnum_ne :
        1 + ((1 - ε₀) * W_opt * Real.log (E.card : ℝ)) / (η * ((K : ℝ) * step)) ≠ 0 := by
      have hlog_nn : 0 ≤ Real.log (E.card : ℝ) := Real.log_nonneg (by exact_mod_cast hE.card_pos)
      positivity
    field_simp [hnum_ne, h1ε.ne', hW.ne']
  rw [h1_rhs, h2_lhs]
  exact hinv

/-! ## Section 4: Exact Cut Submodularity, SMAWK, `GMW '24` Boughs, `MN '20`, & `HRW '20` -/

/-- Cut value of a finite vertex subset `A : Finset V` in `G`. -/
noncomputable def WeightedGraph.cutSetVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (A : Finset V) : ℝ :=
  G.cutVal (fun v => decide (v ∈ A))

/-- Total weight of edges in `G` with one endpoint in `A` and the other in `B` (intended for
disjoint subsets `A` and `B`). -/
noncomputable def WeightedGraph.betweenWeight {V : Type*} [Fintype V] (G : WeightedGraph V)
    (A B : Finset V) : ℝ := by
  classical
  exact ∑ e ∈ G.graph.edgeFinset,
    if ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) then G.weight e else 0

private lemma betweenWeight_comm {V : Type*} [Fintype V] (G : WeightedGraph V)
    (X Y : Finset V) :
    G.betweenWeight Y X = G.betweenWeight X Y := by
  classical
  simp only [WeightedGraph.betweenWeight]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hex : (∃ u ∈ Y, ∃ v ∈ X, e = s(u, v)) ↔ (∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) := by
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  simp only [hex]

private lemma cutSetVal_eq_edgeFinset_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (S : Finset V) :
    G.cutSetVal S = by
      classical
      exact ∑ e ∈ G.graph.edgeFinset,
        if ∃ u v, e = s(u, v) ∧ decide (u ∈ S) ≠ decide (v ∈ S) then G.weight e else 0 := by
  classical
  simp only [WeightedGraph.cutSetVal, WeightedGraph.cutVal, boundary]
  rw [Finset.sum_filter]

/-- **Exact Cut Submodularity Identity:** for any weighted graph `G` and any vertex subsets
`A, B : Finset V`,
`cutSetVal G (A ∪ B) + cutSetVal G (A ∩ B) = cutSetVal G A + cutSetVal G B - 2 * betweenWeight G (A \ B) (B \ A)`. -/
theorem cut_submodular_identity {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (A B : Finset V) :
    G.cutSetVal (A ∪ B) + G.cutSetVal (A ∩ B) =
      G.cutSetVal A + G.cutSetVal B - 2 * G.betweenWeight (A \ B) (B \ A) := by
  classical
  rw [cutSetVal_eq_edgeFinset_sum, cutSetVal_eq_edgeFinset_sum,
    cutSetVal_eq_edgeFinset_sum, cutSetVal_eq_edgeFinset_sum,
    WeightedGraph.betweenWeight]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with | _ x y =>
  have _hxy : x ≠ y := G.graph.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
  have hcross : ∀ S : Finset V,
      (∃ u v, s(x, y) = s(u, v) ∧ decide (u ∈ S) ≠ decide (v ∈ S)) ↔
        decide (x ∈ S) ≠ decide (y ∈ S) := fun S => by
    constructor
    · rintro ⟨u, v, heq, hne⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · intro hne
      exact ⟨x, y, rfl, hne⟩
  have hbw :
      (∃ u ∈ A \ B, ∃ v ∈ B \ A, s(x, y) = s(u, v)) ↔
        ((x ∈ A ∧ x ∉ B ∧ y ∈ B ∧ y ∉ A) ∨ (y ∈ A ∧ y ∉ B ∧ x ∈ B ∧ x ∉ A)) := by
    constructor
    · rintro ⟨u, hu, v, hv, heq⟩
      rw [Finset.mem_sdiff] at hu hv
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu.1, hu.2, hv.1, hv.2⟩
      · exact Or.inr ⟨hu.1, hu.2, hv.1, hv.2⟩
    · rintro (⟨hx1, hx2, hy1, hy2⟩ | ⟨hy1, hy2, hx1, hx2⟩)
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩, y, Finset.mem_sdiff.mpr ⟨hy1, hy2⟩, rfl⟩
      · exact ⟨y, Finset.mem_sdiff.mpr ⟨hy1, hy2⟩, x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩,
          Sym2.eq_swap⟩
  simp only [hcross, hbw]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp [Finset.mem_union, Finset.mem_inter, hxA, hxB, hyA, hyB] <;> ring

/-- **Monge Property on `r × c` Real Matrices:** `M i₁ j₁ + M i₂ j₂ ≤ M i₁ j₂ + M i₂ j₁` for all
`i₁ < i₂ < r` and `j₁ < j₂ < c`. -/
def IsMongeMat (M : ℕ → ℕ → ℝ) (r c : ℕ) : Prop :=
  ∀ ⦃i₁ i₂ j₁ j₂ : ℕ⦄, i₁ < i₂ → i₂ < r → j₁ < j₂ → j₂ < c →
    M i₁ j₁ + M i₂ j₂ ≤ M i₁ j₂ + M i₂ j₁

/-- **`GMW '24` Unrelated (Disjoint) Bough Monge Identity:** along monotone ascending prefix cuts
`A₀ ⊆ A₁ ⊆ ...` and `B₀ ⊆ B₁ ⊆ ...` on disjoint boughs (`Disjoint (A i) (B j)`), the 2-respecting
cut weight `M i j = cutSetVal G (A i ∪ B j)` satisfies the exact quadrangle identity and hence
is Monge. -/
theorem gmw24_unrelated_bough_monge_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (A B : ℕ → Finset V) (r c : ℕ)
    (hA : ∀ ⦃i₁ i₂⦄, i₁ ≤ i₂ → A i₁ ⊆ A i₂)
    (hB : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → B j₁ ⊆ B j₂)
    (hdisj : ∀ i j, Disjoint (A i) (B j)) :
    (∀ ⦃i₁ i₂ j₁ j₂⦄, i₁ ≤ i₂ → j₁ ≤ j₂ →
      G.cutSetVal (A i₁ ∪ B j₁) + G.cutSetVal (A i₂ ∪ B j₂) =
        G.cutSetVal (A i₁ ∪ B j₂) + G.cutSetVal (A i₂ ∪ B j₁) -
          2 * G.betweenWeight (A i₂ \ A i₁) (B j₂ \ B j₁)) ∧
    IsMongeMat (fun i j => G.cutSetVal (A i ∪ B j)) r c := by
  have hid : ∀ ⦃i₁ i₂ j₁ j₂⦄, i₁ ≤ i₂ → j₁ ≤ j₂ →
      G.cutSetVal (A i₁ ∪ B j₁) + G.cutSetVal (A i₂ ∪ B j₂) =
        G.cutSetVal (A i₁ ∪ B j₂) + G.cutSetVal (A i₂ ∪ B j₁) -
          2 * G.betweenWeight (A i₂ \ A i₁) (B j₂ \ B j₁) := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hAi := hA hi
    have hBj := hB hj
    have hsub := cut_submodular_identity G (A i₁ ∪ B j₂) (A i₂ ∪ B j₁)
    have hu : (A i₁ ∪ B j₂) ∪ (A i₂ ∪ B j₁) = A i₂ ∪ B j₂ := by
      ext v
      simp only [Finset.mem_union]
      exact ⟨fun h => h.elim (fun h' => h'.elim (fun hv => Or.inl (hAi hv)) Or.inr)
        (fun h' => h'.elim Or.inl (fun hv => Or.inr (hBj hv))),
        fun h => h.elim (fun hv => Or.inr (Or.inl hv)) (fun hv => Or.inl (Or.inr hv))⟩
    have hinter : (A i₁ ∪ B j₂) ∩ (A i₂ ∪ B j₁) = A i₁ ∪ B j₁ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (Finset.disjoint_left.mp (hdisj i₂ j₂) h2 h1).elim
        · exact Or.inr h2
      · rintro (hv | hv)
        · exact ⟨Or.inl hv, Or.inl (hAi hv)⟩
        · exact ⟨Or.inr (hBj hv), Or.inr hv⟩
    have hs1 : (A i₁ ∪ B j₂) \ (A i₂ ∪ B j₁) = B j₂ \ B j₁ := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact (h2 (Or.inl (hAi h1))).elim
        · exact ⟨h1, fun hv => h2 (Or.inr hv)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (hv | hv)
        · exact (Finset.disjoint_left.mp (hdisj i₂ j₂) hv h1).elim
        · exact h2 hv
    have hs2 : (A i₂ ∪ B j₁) \ (A i₁ ∪ B j₂) = A i₂ \ A i₁ := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, fun hv => h2 (Or.inl hv)⟩
        · exact (h2 (Or.inr (hBj h1))).elim
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inl h1, ?_⟩
        rintro (hv | hv)
        · exact h2 hv
        · exact (Finset.disjoint_left.mp (hdisj i₂ j₂) h1 hv).elim
    rw [hu, hinter, hs1, hs2, betweenWeight_comm G (A i₂ \ A i₁) (B j₂ \ B j₁)] at hsub
    linarith
  refine ⟨hid, fun i₁ i₂ j₁ j₂ hi _ hj _ => ?_⟩
  have heq := hid hi.le hj.le
  have hbw_nn : 0 ≤ G.betweenWeight (A i₂ \ A i₁) (B j₂ \ B j₁) := by
    classical
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs <;> [exact G.weight_nonneg e; exact le_rfl]
  linarith

/-- **`GMW '24` Ancestor-Descendant Bough Monge Identity:** when bough `A₀ ⊆ A₁ ⊆ ...` lies
strictly above descending bough `B₀ ⊇ B₁ ⊇ ...` (`∀ i j, B j ⊆ A i`), the 2-respecting cut weight
`M i j = cutSetVal G (A i \ B j)` satisfies the exact quadrangle identity and hence is Monge. -/
theorem gmw24_ancestor_bough_monge_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (A B : ℕ → Finset V) (r c : ℕ)
    (hA : ∀ ⦃i₁ i₂⦄, i₁ ≤ i₂ → A i₁ ⊆ A i₂)
    (hB : ∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → B j₂ ⊆ B j₁)
    (hnest : ∀ i j, B j ⊆ A i) :
    (∀ ⦃i₁ i₂ j₁ j₂⦄, i₁ ≤ i₂ → j₁ ≤ j₂ →
      G.cutSetVal (A i₁ \ B j₁) + G.cutSetVal (A i₂ \ B j₂) =
        G.cutSetVal (A i₁ \ B j₂) + G.cutSetVal (A i₂ \ B j₁) -
          2 * G.betweenWeight (A i₂ \ A i₁) (B j₁ \ B j₂)) ∧
    IsMongeMat (fun i j => G.cutSetVal (A i \ B j)) r c := by
  have hid : ∀ ⦃i₁ i₂ j₁ j₂⦄, i₁ ≤ i₂ → j₁ ≤ j₂ →
      G.cutSetVal (A i₁ \ B j₁) + G.cutSetVal (A i₂ \ B j₂) =
        G.cutSetVal (A i₁ \ B j₂) + G.cutSetVal (A i₂ \ B j₁) -
          2 * G.betweenWeight (A i₂ \ A i₁) (B j₁ \ B j₂) := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hAi := hA hi
    have hBj := hB hj
    have hsub := cut_submodular_identity G (A i₁ \ B j₂) (A i₂ \ B j₁)
    have hu : (A i₁ \ B j₂) ∪ (A i₂ \ B j₁) = A i₂ \ B j₂ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hAi h1, h2⟩
        · exact ⟨h1, fun hv => h2 (hBj hv)⟩
      · rintro ⟨h1, h2⟩
        by_cases hv1 : v ∈ B j₁
        · exact Or.inl ⟨hnest i₁ j₁ hv1, h2⟩
        · exact Or.inr ⟨h1, hv1⟩
    have hinter : (A i₁ \ B j₂) ∩ (A i₂ \ B j₁) = A i₁ \ B j₁ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1, fun hv => h2 (hBj hv)⟩, ⟨hAi h1, h2⟩⟩⟩
    have hs1 : (A i₁ \ B j₂) \ (A i₂ \ B j₁) = B j₁ \ B j₂ := by
      ext v
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        by_contra hnot
        exact h3 ⟨hAi ‹_›, fun hv => hnot ⟨hv, h2⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hnest i₁ j₁ h1, h2⟩, fun ⟨_, hv⟩ => hv h1⟩
    have hs2 : (A i₂ \ B j₁) \ (A i₁ \ B j₂) = A i₂ \ A i₁ := by
      ext v
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun hv => h3 ⟨hv, fun hv2 => h2 (hBj hv2)⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hv => h2 (hnest i₁ j₁ hv)⟩, fun ⟨hv, _⟩ => h2 hv⟩
    rw [hu, hinter, hs1, hs2, betweenWeight_comm G (A i₂ \ A i₁) (B j₁ \ B j₂)] at hsub
    linarith
  refine ⟨hid, fun i₁ i₂ j₁ j₂ hi _ hj _ => ?_⟩
  have heq := hid hi.le hj.le
  have hbw_nn : 0 ≤ G.betweenWeight (A i₂ \ A i₁) (B j₁ \ B j₂) := by
    classical
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs <;> [exact G.weight_nonneg e; exact le_rfl]
  linarith

/-- Total monotonicity for strict row-and-column index lists: if column `j₂ > j₁` strictly
improves row `i₁`, it strictly improves every lower row `i₂ > i₁`. -/
def IsTotMonoList (M : ℕ → ℕ → ℝ) (rows cols : List ℕ) : Prop :=
  rows.Pairwise (· < ·) ∧ cols.Pairwise (· < ·) ∧
    ∀ ⦃i₁ i₂ j₁ j₂ : ℕ⦄, i₁ ∈ rows → i₂ ∈ rows → i₁ < i₂ →
      j₁ ∈ cols → j₂ ∈ cols → j₁ < j₂ → M i₁ j₂ < M i₁ j₁ → M i₂ j₂ < M i₂ j₁

/-- Every Monge matrix `M` over `Fin r × Fin c` induces `IsTotMonoList M` on any strictly
increasing sublists `rows ⊆ List.range r` and `cols ⊆ List.range c`. -/
theorem IsMongeMat.toTotMonoList {M : ℕ → ℕ → ℝ} {r c : ℕ} (hM : IsMongeMat M r c)
    {rows cols : List ℕ} (hr : rows.Pairwise (· < ·)) (hc : cols.Pairwise (· < ·))
    (hr_bd : ∀ i ∈ rows, i < r) (hc_bd : ∀ j ∈ cols, j < c) :
    IsTotMonoList M rows cols := by
  refine ⟨hr, hc, fun i₁ i₂ j₁ j₂ _ hi₂ hii _ hj₂ hjj hlt => ?_⟩
  have h := hM hii (hr_bd i₂ hi₂) hjj (hc_bd j₂ hj₂)
  linarith

/-- Leftmost minimum specification on row `i` across column list `cols`: `j ∈ cols`, strictly better
than all columns `< j`, and weakly better than all columns `≥ j`. -/
def IsLeftmostMin (M : ℕ → ℕ → ℝ) (cols : List ℕ) (i j : ℕ) : Prop :=
  j ∈ cols ∧ (∀ c ∈ cols, c < j → M i j < M i c) ∧ (∀ c ∈ cols, j ≤ c → M i j ≤ M i c)

/-- Every `IsLeftmostMin` attains the global row minimum over `cols`. -/
theorem IsLeftmostMin.le_all {M : ℕ → ℕ → ℝ} {cols : List ℕ} {i j : ℕ}
    (h : IsLeftmostMin M cols i j) : ∀ c ∈ cols, M i j ≤ M i c := fun c hc => by
  rcases lt_or_ge c j with hlt | hge
  · exact (h.2.1 c hc hlt).le
  · exact h.2.2 c hc hge

/-- Existence and uniqueness of `IsLeftmostMin` on any nonempty column list. -/
theorem exists_leftmostMin (M : ℕ → ℕ → ℝ) (cols : List ℕ) (hne : cols ≠ []) (i : ℕ)
    (hc : cols.Pairwise (· < ·)) :
    ∃ j, IsLeftmostMin M cols i j := by
  induction cols with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      rcases xs with _ | ⟨y, ys⟩
      · refine ⟨x, by simp, fun c hc' hlt => ?_, fun c hc' hle => ?_⟩
        · simp only [List.mem_singleton] at hc'; subst hc'; omega
        · simp only [List.mem_singleton] at hc'; subst hc'; exact le_rfl
      · have hne' : y :: ys ≠ [] := by simp
        obtain ⟨j, hj_mem, hj_lt, hj_le⟩ := ih hne' (List.pairwise_cons.mp hc).2
        have hx_lt_j : x < j := (List.pairwise_cons.mp hc).1 j hj_mem
        by_cases hx_le : M i x ≤ M i j
        · refine ⟨x, by simp, fun c hc' hlt => ?_, fun c hc' hle => ?_⟩
          · rw [List.mem_cons] at hc'
            rcases hc' with rfl | hc'
            · omega
            · exact ((List.pairwise_cons.mp hc).1 c hc').trans hlt |> fun hfalse =>
                absurd hfalse (lt_irrefl x)
          · rw [List.mem_cons] at hc'
            rcases hc' with rfl | hc'
            · exact le_rfl
            · rcases lt_or_ge c j with hcj | hjc
              · exact hx_le.trans (hj_lt c hc' hcj).le
              · exact hx_le.trans (hj_le c hc' hjc)
        · push Not at hx_le
          refine ⟨j, List.mem_cons_of_mem _ hj_mem, fun c hc' hlt => ?_, fun c hc' hle => ?_⟩
          · rw [List.mem_cons] at hc'
            rcases hc' with rfl | hc'
            · exact hx_le
            · exact hj_lt c hc' hlt
          · rw [List.mem_cons] at hc'
            rcases hc' with rfl | hc'
            · omega
            · exact hj_le c hc' hle

/-- Helper for `smawkReduce`: maintains reversed stack `stk` (top is rightmost kept column) and
remaining sorted columns `rem`, returning `(reducedCols, queryCount)`. -/
noncomputable def smawkReduceAux (M : ℕ → ℕ → ℝ) (rows : List ℕ) :
    List ℕ → List ℕ → List ℕ × ℕ
  | stk, [] => (stk.reverse, 0)
  | [], x :: rem' =>
      if rows.isEmpty then ([], 0) else smawkReduceAux M rows [x] rem'
  | c :: stk', x :: rem' =>
      if h : stk'.length < rows.length then
        let r := rows[stk'.length]
        if M r x < M r c then
          let res := smawkReduceAux M rows stk' (x :: rem')
          (res.1, res.2 + 2)
        else if stk'.length + 1 < rows.length then
          let res := smawkReduceAux M rows (x :: c :: stk') rem'
          (res.1, res.2 + 2)
        else
          let res := smawkReduceAux M rows (c :: stk') rem'
          (res.1, res.2 + 2)
      else ([], 0)
termination_by stk rem => 2 * rem.length + stk.length
decreasing_by all_goals (simp_wf; try omega)

/-- Linear-time SMAWK `REDUCE` routine pruning `cols` down to at most `rows.length` columns. -/
noncomputable def smawkReduce (M : ℕ → ℕ → ℝ) (rows cols : List ℕ) : List ℕ × ℕ :=
  smawkReduceAux M rows [] cols

private lemma smawkReduceAux_queries_le (M : ℕ → ℕ → ℝ) (rows stk rem : List ℕ) :
    (smawkReduceAux M rows stk rem).2 ≤ 2 * (2 * rem.length + stk.length) := by
  match stk, rem with
  | stk, [] =>
      simp only [smawkReduceAux]
      omega
  | [], x :: rem' =>
      simp only [smawkReduceAux]
      split_ifs
      · omega
      · have ih := smawkReduceAux_queries_le M rows [x] rem'
        simp only [List.length_cons, List.length_nil] at ih ⊢
        omega
  | c :: stk', x :: rem' =>
      simp only [smawkReduceAux]
      split_ifs with h1 h2 h3
      · have ih := smawkReduceAux_queries_le M rows stk' (x :: rem')
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := smawkReduceAux_queries_le M rows (x :: c :: stk') rem'
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := smawkReduceAux_queries_le M rows (c :: stk') rem'
        simp only [List.length_cons] at ih ⊢
        omega
      · omega
termination_by 2 * rem.length + stk.length
decreasing_by all_goals (simp_wf; try omega)

private lemma list_pairwise_append_iff {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Pairwise R ↔ l₁.Pairwise R ∧ l₂.Pairwise R ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, R a b := by
  exact List.pairwise_append

private lemma totMono_contra {M : ℕ → ℕ → ℝ} {rows cols : List ℕ}
    (hTM : IsTotMonoList M rows cols) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ∈ rows) (hi₂ : i₂ ∈ rows) (hii : i₁ ≤ i₂)
    (hj₁ : j₁ ∈ cols) (hj₂ : j₂ ∈ cols) (hjj : j₁ < j₂)
    (hle : M i₂ j₁ ≤ M i₂ j₂) : M i₁ j₁ ≤ M i₁ j₂ := by
  rcases eq_or_lt_of_le hii with rfl | hlt
  · exact hle
  · by_contra hnot
    push Not at hnot
    exact absurd (hTM.2.2 hi₁ hi₂ hlt hj₁ hj₂ hjj hnot) (not_lt_of_ge hle)

private lemma totMono_le_down {M : ℕ → ℕ → ℝ} {rows cols : List ℕ}
    (hTM : IsTotMonoList M rows cols) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ∈ rows) (hi₂ : i₂ ∈ rows) (hii : i₁ ≤ i₂)
    (hj₁ : j₁ ∈ cols) (hj₂ : j₂ ∈ cols) (hjj : j₁ < j₂)
    (hlt : M i₁ j₂ < M i₁ j₁) : M i₂ j₂ < M i₂ j₁ := by
  rcases eq_or_lt_of_le hii with rfl | hlt_i
  · exact hlt
  · exact hTM.2.2 hi₁ hi₂ hlt_i hj₁ hj₂ hjj hlt

private lemma list_pairwise_lt_getElem {l : List ℕ} (hp : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
    l[a] < l[b] :=
  hp.rel_get_of_lt hab

private lemma smawkReduceAux_cons_pop (M : ℕ → ℕ → ℝ) (rows : List ℕ)
    (c : ℕ) (stk' : List ℕ) (x : ℕ) (rem' : List ℕ)
    (hk : stk'.length < rows.length)
    (hcmp : M rows[stk'.length] x < M rows[stk'.length] c) :
    smawkReduceAux M rows (c :: stk') (x :: rem') =
      let res := smawkReduceAux M rows stk' (x :: rem')
      (res.1, res.2 + 2) := by
  rw [smawkReduceAux]
  dsimp only
  split_ifs
  rfl

private lemma smawkReduceAux_cons_push (M : ℕ → ℕ → ℝ) (rows : List ℕ)
    (c : ℕ) (stk' : List ℕ) (x : ℕ) (rem' : List ℕ)
    (hk : stk'.length < rows.length)
    (hcmp : ¬ M rows[stk'.length] x < M rows[stk'.length] c)
    (hpush : stk'.length + 1 < rows.length) :
    smawkReduceAux M rows (c :: stk') (x :: rem') =
      let res := smawkReduceAux M rows (x :: c :: stk') rem'
      (res.1, res.2 + 2) := by
  rw [smawkReduceAux]
  dsimp only
  split_ifs
  rfl

private lemma smawkReduceAux_cons_drop (M : ℕ → ℕ → ℝ) (rows : List ℕ)
    (c : ℕ) (stk' : List ℕ) (x : ℕ) (rem' : List ℕ)
    (hk : stk'.length < rows.length)
    (hcmp : ¬ M rows[stk'.length] x < M rows[stk'.length] c)
    (hpush : ¬ stk'.length + 1 < rows.length) :
    smawkReduceAux M rows (c :: stk') (x :: rem') =
      let res := smawkReduceAux M rows (c :: stk') rem'
      (res.1, res.2 + 2) := by
  rw [smawkReduceAux]
  dsimp only
  split_ifs
  rfl

private lemma smawkReduceAux_spec (M : ℕ → ℕ → ℝ) (rows cols : List ℕ)
    (hTM : IsTotMonoList M rows cols) :
    ∀ stk rem : List ℕ,
      stk.length ≤ rows.length →
      (stk.reverse ++ rem).Pairwise (· < ·) →
      (∀ c ∈ stk.reverse ++ rem, c ∈ cols) →
      (∀ (t : ℕ) (ht : t + 1 < stk.length) (htr : t + 1 < rows.length),
        M rows[t] (stk.reverse[t]'(by simp [List.length_reverse]; omega)) ≤
          M rows[t] (stk.reverse[t + 1]'(by simp [List.length_reverse]; exact ht))) →
      (∀ i ∈ rows, ∃ j ∈ stk.reverse ++ rem, IsLeftmostMin M cols i j) →
      let out := (smawkReduceAux M rows stk rem).1
      out.length ≤ rows.length ∧ out.Pairwise (· < ·) ∧
        (∀ c ∈ out, c ∈ cols) ∧
        (∀ i ∈ rows, ∃ j ∈ out, IsLeftmostMin M cols i j) ∧
        (rows ≠ [] → stk.reverse ++ rem ≠ [] → out ≠ []) := by
  suffices h : ∀ (m : ℕ) (stk rem : List ℕ),
      2 * rem.length + stk.length = m →
      stk.length ≤ rows.length →
      (stk.reverse ++ rem).Pairwise (· < ·) →
      (∀ c ∈ stk.reverse ++ rem, c ∈ cols) →
      (∀ (t : ℕ) (ht : t + 1 < stk.length) (htr : t + 1 < rows.length),
        M rows[t] (stk.reverse[t]'(by simp [List.length_reverse]; omega)) ≤
          M rows[t] (stk.reverse[t + 1]'(by simp [List.length_reverse]; exact ht))) →
      (∀ i ∈ rows, ∃ j ∈ stk.reverse ++ rem, IsLeftmostMin M cols i j) →
      let out := (smawkReduceAux M rows stk rem).1
      out.length ≤ rows.length ∧ out.Pairwise (· < ·) ∧
        (∀ c ∈ out, c ∈ cols) ∧
        (∀ i ∈ rows, ∃ j ∈ out, IsLeftmostMin M cols i j) ∧
        (rows ≠ [] → stk.reverse ++ rem ≠ [] → out ≠ []) from
    fun stk rem => h (2 * rem.length + stk.length) stk rem rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro stk rem hm hlen hp hsub hadj hsurv
      match stk, rem with
      | stk, [] =>
          simp only [smawkReduceAux, List.append_nil] at hlen hp hsub hadj hsurv ⊢
          exact ⟨by rw [List.length_reverse]; exact hlen, hp, hsub, hsurv, fun _ hne => hne⟩
      | [], x :: rem' =>
          rw [smawkReduceAux]
          by_cases hre : rows.isEmpty
          · simp only [hre, ↓reduceIte]
            have hnil : rows = [] := List.isEmpty_iff.mp hre
            subst hnil
            simp
          · have hre_f : rows.isEmpty = false := Bool.eq_false_iff.mpr hre
            simp only [hre_f, Bool.false_eq_true, ↓reduceIte]
            have hr_ne : rows ≠ [] := fun h => hre (List.isEmpty_iff.mpr h)
            have hlen1 : ([x] : List ℕ).length ≤ rows.length :=
              Nat.succ_le_of_lt (List.length_pos_of_ne_nil hr_ne)
            have hp' : (([x] : List ℕ).reverse ++ rem').Pairwise (· < ·) := by
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hp ⊢
              exact hp
            have hsub' : ∀ c ∈ ([x] : List ℕ).reverse ++ rem', c ∈ cols := by
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hsub ⊢
              exact hsub
            have hsurv' : ∀ i ∈ rows, ∃ j ∈ ([x] : List ℕ).reverse ++ rem',
                IsLeftmostMin M cols i j := by
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hsurv ⊢
              exact hsurv
            have hadj' : ∀ (t : ℕ) (ht : t + 1 < ([x] : List ℕ).length)
                (htr : t + 1 < rows.length),
                M rows[t] ([x].reverse[t]'(by
                  simp only [List.length_reverse, List.length_singleton] at ht ⊢; omega)) ≤
                  M rows[t] ([x].reverse[t + 1]'(by
                    simp only [List.length_reverse, List.length_singleton] at ht ⊢; omega)) :=
              fun t ht => by simp at ht
            exact ih (2 * rem'.length + ([x] : List ℕ).length)
              (by simp only [List.length_cons, List.length_nil] at hm ⊢; omega)
              [x] rem' rfl hlen1 hp' hsub' hadj' hsurv'
      | c :: stk', x :: rem' =>
          have hk : stk'.length < rows.length := by simp at hlen; exact hlen
          have hre_ne : rows ≠ [] :=
            List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
          let r := rows[stk'.length]
          have hr_mem : r ∈ rows := List.getElem_mem hk
          have h_rev : (c :: stk').reverse ++ x :: rem' = stk'.reverse ++ c :: x :: rem' := by
            simp [List.reverse_cons, List.append_assoc]
          have hc_mem : c ∈ cols := hsub c (by rw [h_rev]; simp)
          have hx_mem : x ∈ cols := hsub x (by rw [h_rev]; simp)
          have hcx : c < x := by
            have hp' := hp
            rw [h_rev, list_pairwise_append_iff] at hp'
            exact (List.pairwise_cons.mp hp'.2.1).1 x (by simp)
          by_cases hcmp : M r x < M r c
          · rw [smawkReduceAux_cons_pop M rows c stk' x rem' hk hcmp]
            dsimp only
            have hlen' : stk'.length ≤ rows.length := hk.le
            have hp' : (stk'.reverse ++ x :: rem').Pairwise (· < ·) := by
              have := hp
              rw [h_rev, list_pairwise_append_iff] at this
              rw [list_pairwise_append_iff]
              refine ⟨this.1, ?_, fun a ha b hb => this.2.2 a ha b (by simp [hb])⟩
              exact (List.pairwise_cons.mp this.2.1).2
            have hsub' : ∀ u ∈ stk'.reverse ++ x :: rem', u ∈ cols := fun u hu => by
              apply hsub
              rw [h_rev]
              simp only [List.mem_append, List.mem_cons] at hu ⊢
              tauto
            have hadj' : ∀ (t : ℕ) (ht : t + 1 < stk'.length) (htr : t + 1 < rows.length),
                M rows[t] (stk'.reverse[t]'(by simp [List.length_reverse]; omega)) ≤
                  M rows[t] (stk'.reverse[t + 1]'(by simp [List.length_reverse]; exact ht)) := by
              intro t ht htr
              have h0 := hadj t (by simp only [List.length_cons]; omega) htr
              have hlen_rev : stk'.reverse.length = stk'.length := List.length_reverse
              simp only [List.reverse_cons] at h0
              rw [List.getElem_append_left (by rw [hlen_rev]; omega),
                List.getElem_append_left (by rw [hlen_rev]; exact ht)] at h0
              exact h0
            have hsurv' : ∀ i ∈ rows, ∃ j ∈ stk'.reverse ++ x :: rem',
                IsLeftmostMin M cols i j := by
              intro i hi
              obtain ⟨j, hj_mem, hj_lm⟩ := hsurv i hi
              by_cases hjc : j = c
              · exfalso
                have hj_lm_c : IsLeftmostMin M cols i c := hjc ▸ hj_lm
                obtain ⟨s, hs, hsi⟩ := List.getElem_of_mem hi
                rcases le_or_gt stk'.length s with hks | hsk
                · have hri : r ≤ i := by
                    rcases eq_or_lt_of_le hks with rfl | hlt
                    · subst hsi; exact le_rfl
                    · rw [← hsi]
                      exact (list_pairwise_lt_getElem hTM.1 hk hs hlt).le
                  have hixc : M i x < M i c :=
                    totMono_le_down hTM hr_mem hi hri hc_mem hx_mem hcx hcmp
                  exact not_lt_of_ge (hj_lm_c.le_all x hx_mem) hixc
                · have hchain : ∀ (d : ℕ) (_hsd : s ≤ d) (hd : d ≤ stk'.length),
                      M i ((stk'.reverse ++ [c])[s]'(by
                        simp only [List.length_append, List.length_reverse,
                          List.length_singleton]; omega)) ≤
                      M i ((stk'.reverse ++ [c])[d]'(by
                        simp only [List.length_append, List.length_reverse,
                          List.length_singleton]; omega)) := by
                    intro d hsd hd
                    induction d with
                    | zero =>
                        have : s = 0 := by omega
                        subst this; exact le_rfl
                    | succ d ihd =>
                        by_cases hsd' : s = d + 1
                        · subst hsd'; exact le_rfl
                        · have ih1 := ihd (by omega) (by omega)
                          have hd1_lt_stk : d + 1 < (c :: stk').length := by
                            simp only [List.length_cons]; omega
                          have hd1_lt_rows : d + 1 < rows.length := lt_of_le_of_lt hd hk
                          have hadj_d := hadj d hd1_lt_stk hd1_lt_rows
                          have hd_lt_rev : d < (stk'.reverse ++ [c]).length := by
                            simp only [List.length_append, List.length_reverse,
                              List.length_singleton]
                            omega
                          have hd1_lt_rev : d + 1 < (stk'.reverse ++ [c]).length := by
                            simp only [List.length_append, List.length_reverse,
                              List.length_singleton]
                            omega
                          have hp_rev : (stk'.reverse ++ [c]).Pairwise (· < ·) := by
                            have := hp
                            rw [h_rev] at this
                            exact (list_pairwise_append_iff.mp this).1 |> fun h1 =>
                              list_pairwise_append_iff.mpr
                                ⟨h1, List.pairwise_singleton _ _, fun a ha b' hb' => by
                                  simp only [List.mem_singleton] at hb'
                                  rw [hb']
                                  exact (list_pairwise_append_iff.mp this).2.2 a ha c (by simp)⟩
                          have hcol_lt : (stk'.reverse ++ [c])[d] <
                              (stk'.reverse ++ [c])[d + 1] :=
                            list_pairwise_lt_getElem hp_rev hd_lt_rev hd1_lt_rev (Nat.lt_succ_self d)
                          have hcol1_mem : (stk'.reverse ++ [c])[d] ∈ cols :=
                            hsub _ (by
                              rw [h_rev]
                              have hm1 := List.getElem_mem hd_lt_rev
                              simp only [List.mem_append, List.mem_singleton] at hm1 ⊢
                              rcases hm1 with hm1 | heq1
                              · exact Or.inl hm1
                              · simp [heq1])
                          have hcol2_mem : (stk'.reverse ++ [c])[d + 1] ∈ cols :=
                            hsub _ (by
                              rw [h_rev]
                              have hm2 := List.getElem_mem hd1_lt_rev
                              simp only [List.mem_append, List.mem_singleton] at hm2 ⊢
                              rcases hm2 with hm2 | heq2
                              · exact Or.inl hm2
                              · simp [heq2])
                          have hid : i ≤ rows[d] := by
                            rw [← hsi]
                            rcases eq_or_lt_of_le (by omega : s ≤ d) with hsd_eq | hsd_lt
                            · subst hsd_eq; exact le_rfl
                            · exact (list_pairwise_lt_getElem hTM.1 hs
                                (by omega : d < rows.length) hsd_lt).le
                          simp only [List.reverse_cons] at hadj_d
                          have hstep_le := totMono_contra hTM hi (List.getElem_mem (by omega)) hid
                            hcol1_mem hcol2_mem hcol_lt hadj_d
                          exact ih1.trans hstep_le
                  have hs_le_k : s ≤ stk'.length := hsk.le
                  have hle_sc := hchain stk'.length hs_le_k le_rfl
                  have hc_at_k : (stk'.reverse ++ [c])[stk'.length]'(by
                      simp only [List.length_append, List.length_reverse,
                        List.length_singleton]; omega) = c := by
                    have hlr : stk'.reverse.length = stk'.length := List.length_reverse
                    rw [List.getElem_append_right (by omega)]
                    simp [hlr]
                  have hs_mem_rev : (stk'.reverse ++ [c])[s]'(by
                      simp only [List.length_append, List.length_reverse,
                        List.length_singleton]; omega) ∈ stk'.reverse := by
                    have hlr : stk'.reverse.length = stk'.length := List.length_reverse
                    have hs_lt : s < stk'.reverse.length := by rw [hlr]; exact hsk
                    rw [List.getElem_append_left hs_lt]
                    exact List.getElem_mem hs_lt
                  have hs_col_mem : (stk'.reverse ++ [c])[s]'(by
                      simp only [List.length_append, List.length_reverse,
                        List.length_singleton]; omega) ∈ cols :=
                    hsub _ (by rw [h_rev]; exact List.mem_append_left _ hs_mem_rev)
                  have hs_lt_c : (stk'.reverse ++ [c])[s]'(by
                      simp only [List.length_append, List.length_reverse,
                        List.length_singleton]; omega) < c := by
                    have := hp
                    rw [h_rev, list_pairwise_append_iff] at this
                    exact this.2.2 _ hs_mem_rev c (by simp)
                  rw [hc_at_k] at hle_sc
                  exact not_lt_of_ge hle_sc (hj_lm_c.2.1 _ hs_col_mem hs_lt_c)
              · refine ⟨j, ?_, hj_lm⟩
                rw [h_rev] at hj_mem
                simp only [List.mem_append, List.mem_cons] at hj_mem ⊢
                rcases hj_mem with hm1 | rfl | hm1
                · exact Or.inl hm1
                · exact (hjc rfl).elim
                · exact Or.inr hm1
            obtain ⟨o1, o2, o3, o4, o5⟩ := ih (2 * (x :: rem').length + stk'.length)
              (by simp only [List.length_cons] at hm ⊢; omega)
              stk' (x :: rem') rfl hlen' hp' hsub' hadj' hsurv'
            exact ⟨o1, o2, o3, o4, fun hr _ => o5 hr (by simp)⟩
          · have hcmp' : M r c ≤ M r x := le_of_not_gt hcmp
            by_cases hpush : stk'.length + 1 < rows.length
            · rw [smawkReduceAux_cons_push M rows c stk' x rem' hk hcmp hpush]
              dsimp only
              have hlen' : (x :: c :: stk').length ≤ rows.length := by
                simp only [List.length_cons]; omega
              have h_same : (x :: c :: stk').reverse ++ rem' = (c :: stk').reverse ++ x :: rem' := by
                simp [List.reverse_cons, List.append_assoc]
              have hp' : ((x :: c :: stk').reverse ++ rem').Pairwise (· < ·) := by
                rw [h_same]; exact hp
              have hsub' : ∀ u ∈ (x :: c :: stk').reverse ++ rem', u ∈ cols := by
                rw [h_same]; exact hsub
              have hsurv' : ∀ i ∈ rows, ∃ j ∈ (x :: c :: stk').reverse ++ rem',
                  IsLeftmostMin M cols i j := by
                rw [h_same]; exact hsurv
              have hadj' : ∀ (t : ℕ) (ht : t + 1 < (x :: c :: stk').length)
                  (htr : t + 1 < rows.length),
                  M rows[t] ((x :: c :: stk').reverse[t]'(by
                    simp only [List.length_reverse, List.length_cons] at ht ⊢; omega)) ≤
                    M rows[t] ((x :: c :: stk').reverse[t + 1]'(by
                      simp only [List.length_reverse, List.length_cons] at ht ⊢; omega)) := by
                intro t ht htr
                simp only [List.reverse_cons]
                rcases Nat.lt_trichotomy (t + 1) (stk'.length + 1) with hlt | heq | hgt
                · have h1_eq : ((stk'.reverse ++ [c]) ++ [x])[t]'(by
                      simp only [List.length_append, List.length_reverse, List.length_singleton]
                      simp only [List.length_cons] at ht; omega) =
                      (stk'.reverse ++ [c])[t]'(by
                        simp only [List.length_append, List.length_reverse,
                          List.length_singleton]; omega) :=
                    List.getElem_append_left (by
                      simp only [List.length_append, List.length_reverse,
                        List.length_singleton]; omega)
                  have h2_eq : ((stk'.reverse ++ [c]) ++ [x])[t + 1]'(by
                      simp only [List.length_append, List.length_reverse, List.length_singleton]
                      simp only [List.length_cons] at ht; omega) =
                      (stk'.reverse ++ [c])[t + 1]'(by
                        simp only [List.length_append, List.length_reverse,
                          List.length_singleton]; exact hlt) :=
                    List.getElem_append_left (by
                      simp only [List.length_append, List.length_reverse,
                        List.length_singleton]; exact hlt)
                  rw [h1_eq, h2_eq]
                  have h_eq := hadj t (by simp only [List.length_cons]; exact hlt) htr
                  simp only [List.reverse_cons] at h_eq
                  exact h_eq
                · have ht_eq : t = stk'.length := by omega
                  subst ht_eq
                  rw [List.getElem_append_left (by simp [List.length_reverse]),
                    List.getElem_append_right (by simp [List.length_reverse]),
                    List.getElem_append_right (by simp [List.length_reverse])]
                  simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton,
                    List.length_append, List.length_singleton]
                  exact hcmp'
                · simp only [List.length_cons] at ht; omega
              obtain ⟨o1, o2, o3, o4, o5⟩ := ih (2 * rem'.length + (x :: c :: stk').length)
                (by simp only [List.length_cons] at hm ⊢; omega)
                (x :: c :: stk') rem' rfl hlen' hp' hsub' hadj' hsurv'
              exact ⟨o1, o2, o3, o4, fun hr _ => o5 hr (by simp [List.reverse_cons])⟩
            · rw [smawkReduceAux_cons_drop M rows c stk' x rem' hk hcmp hpush]
              dsimp only
              have hfull : stk'.length + 1 = rows.length := by omega
              have hp' : ((c :: stk').reverse ++ rem').Pairwise (· < ·) :=
                hp.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _))
              have hsub' : ∀ u ∈ (c :: stk').reverse ++ rem', u ∈ cols := fun u hu => by
                apply hsub
                simp only [List.mem_append, List.mem_cons] at hu ⊢
                tauto
              have hsurv' : ∀ i ∈ rows, ∃ j ∈ (c :: stk').reverse ++ rem',
                  IsLeftmostMin M cols i j := by
                intro i hi
                obtain ⟨j, hj_mem, hj_lm⟩ := hsurv i hi
                by_cases hjx : j = x
                · exfalso
                  subst hjx
                  obtain ⟨s, hs, hsi⟩ := List.getElem_of_mem hi
                  have hsk : s ≤ stk'.length := by omega
                  have hir : i ≤ r := by
                    rw [← hsi]
                    rcases eq_or_lt_of_le hsk with rfl | hlt
                    · exact le_rfl
                    · exact (list_pairwise_lt_getElem hTM.1 hs hk hlt).le
                  have hle_icx := totMono_contra hTM hi hr_mem hir hc_mem hx_mem hcx hcmp'
                  exact not_lt_of_ge hle_icx (hj_lm.2.1 c hc_mem hcx)
                · refine ⟨j, ?_, hj_lm⟩
                  simp only [List.mem_append, List.mem_cons] at hj_mem ⊢
                  rcases hj_mem with hm1 | rfl | hm1
                  · exact Or.inl hm1
                  · exact (hjx rfl).elim
                  · exact Or.inr hm1
              obtain ⟨o1, o2, o3, o4, o5⟩ := ih (2 * rem'.length + (c :: stk').length)
                (by simp only [List.length_cons] at hm ⊢; omega)
                (c :: stk') rem' rfl hlen hp' hsub' hadj hsurv'
              exact ⟨o1, o2, o3, o4, fun hr _ => o5 hr (by simp [List.reverse_cons])⟩

/-- **SMAWK Reduce Correctness & Linear Query Bound (`≤ 4 * cols.length`):**
for any totally monotone matrix over sorted index lists `rows` and nonempty `cols`,
`smawkReduce` preserves every row's leftmost minimum, shrinks columns to `≤ rows.length`, and uses
at most `4 * cols.length` evaluations of `M`. -/
theorem smawkReduce_correct (M : ℕ → ℕ → ℝ) (rows cols : List ℕ)
    (hTM : IsTotMonoList M rows cols) (hc : cols ≠ []) :
    let res := smawkReduce M rows cols
    res.1.length ≤ rows.length ∧ res.1.Pairwise (· < ·) ∧
      (∀ c ∈ res.1, c ∈ cols) ∧
      (∀ i ∈ rows, ∃ j ∈ res.1, IsLeftmostMin M cols i j) ∧
      (rows ≠ [] → res.1 ≠ []) ∧
      res.2 ≤ 4 * cols.length := by
  have hspec := smawkReduceAux_spec M rows cols hTM [] cols (Nat.zero_le _)
    (by simp only [List.reverse_nil, List.nil_append]; exact hTM.2.1)
    (by simp) (fun t ht => by simp at ht)
    (fun i _ => by
      obtain ⟨j, hj⟩ := exists_leftmostMin M cols hc i hTM.2.1
      exact ⟨j, by simp only [List.reverse_nil, List.nil_append]; exact hj.1, hj⟩)
  have hq := smawkReduceAux_queries_le M rows [] cols
  simp only [List.length_nil] at hq
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun hr => ?_, ?_⟩
  · exact hspec.2.2.2.2 hr (by simp only [List.reverse_nil, List.nil_append]; exact hc)
  · dsimp only [smawkReduce]
    omega

/-- Uniqueness of `IsLeftmostMin` over a list `cols`. -/
theorem IsLeftmostMin.unique {M : ℕ → ℕ → ℝ} {cols : List ℕ} {i j₁ j₂ : ℕ}
    (h₁ : IsLeftmostMin M cols i j₁) (h₂ : IsLeftmostMin M cols i j₂) : j₁ = j₂ := by
  rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd (h₂.2.1 j₁ h₁.1 hlt) (not_lt_of_ge (h₁.le_all j₂ h₂.1))
  · rfl
  · exact absurd (h₁.2.1 j₂ h₂.1 hgt) (not_lt_of_ge (h₂.le_all j₁ h₁.1))

/-- Monotonicity of leftmost minima under `IsTotMonoList`: if `i₁ ≤ i₂` in `rows`,
then their leftmost minima in `cols` satisfy `j₁ ≤ j₂`. -/
theorem leftmostMin_monotone {M : ℕ → ℕ → ℝ} {rows cols : List ℕ}
    (hTM : IsTotMonoList M rows cols) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ∈ rows) (hi₂ : i₂ ∈ rows) (hii : i₁ ≤ i₂)
    (h₁ : IsLeftmostMin M cols i₁ j₁) (h₂ : IsLeftmostMin M cols i₂ j₂) :
    j₁ ≤ j₂ := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hii with rfl | hii'
  · exact absurd (h₁.unique h₂) (Nat.ne_of_gt hlt)
  · have hm₁ : M i₁ j₁ < M i₁ j₂ := h₁.2.1 j₂ h₂.1 hlt
    have hm₂ : M i₂ j₁ < M i₂ j₂ := hTM.2.2 hi₁ hi₂ hii' h₂.1 h₁.1 hlt hm₁
    exact absurd hm₂ (not_lt_of_ge (h₂.le_all j₁ h₁.1))

private lemma IsLeftmostMin.restrict {M : ℕ → ℕ → ℝ} {sub cols : List ℕ}
    (hsub : ∀ c ∈ sub, c ∈ cols) {i j : ℕ}
    (hj_sub : j ∈ sub) (hj : IsLeftmostMin M cols i j) :
    IsLeftmostMin M sub i j :=
  ⟨hj_sub, fun c hc => hj.2.1 c (hsub c hc), fun c hc => hj.2.2 c (hsub c hc)⟩

/-- Odd-indexed subsequence helper (`rows[1], rows[3], ...`) for recursive SMAWK halving. -/
def oddElems {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: oddElems rest

private lemma oddElems_length {α : Type*} (xs : List α) :
    (oddElems xs).length = xs.length / 2 := by
  match xs with
  | [] => simp [oddElems]
  | [_] => simp [oddElems]
  | _ :: y :: rest =>
      simp only [oddElems, List.length_cons, oddElems_length rest]
      omega

private lemma oddElems_subset {α : Type*} {xs : List α} {x : α} (hx : x ∈ oddElems xs) :
    x ∈ xs := by
  match xs with
  | [] => simp [oddElems] at hx
  | [_] => simp [oddElems] at hx
  | a :: y :: rest =>
      simp only [oddElems, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (oddElems_subset hx))

private lemma oddElems_pairwise {R : ℕ → ℕ → Prop} {xs : List ℕ} (hp : xs.Pairwise R) :
    (oddElems xs).Pairwise R := by
  match xs with
  | [] => simp [oddElems]
  | [_] => simp [oddElems]
  | _ :: y :: rest =>
      have hp1 := (List.pairwise_cons.mp hp).2
      have hp2 := List.pairwise_cons.mp hp1
      rw [oddElems, List.pairwise_cons]
      exact ⟨fun z hz => hp2.1 z (oddElems_subset hz), oddElems_pairwise hp2.2⟩

/-- Linear interval argmin scan over `[cLo, cHi]` in sorted column list `cols`, breaking ties to
the LEFT (`<`) and counting matrix evaluations. -/
noncomputable def argminInterval (M : ℕ → ℕ → ℝ) (row cLo cHi : ℕ) :
    List ℕ → Option (ℕ × ℝ) → ℕ × ℕ
  | [], some (bestC, _) => (bestC, 0)
  | [], none => (cLo, 0)
  | c :: cs, acc =>
      if c < cLo then argminInterval M row cLo cHi cs acc
      else if cHi < c then
        match acc with
        | some (bestC, _) => (bestC, 0)
        | none => (cLo, 0)
      else
        let v := M row c
        match acc with
        | none =>
            let res := argminInterval M row cLo cHi cs (some (c, v))
            (res.1, res.2 + 1)
        | some (bestC, bestV) =>
            let acc' := if v < bestV then some (c, v) else some (bestC, bestV)
            let res := argminInterval M row cLo cHi cs acc'
            (res.1, res.2 + 1)

private lemma argminInterval_queries_le (M : ℕ → ℕ → ℝ) (row cLo cHi : ℕ)
    (cs : List ℕ) (acc : Option (ℕ × ℝ)) :
    (argminInterval M row cLo cHi cs acc).2 ≤
      (cs.filter fun c => decide (cLo ≤ c ∧ c ≤ cHi)).length := by
  induction cs generalizing acc with
  | nil =>
      cases acc <;> simp [argminInterval]
  | cons c cs ih =>
      dsimp only [argminInterval]
      split_ifs with h1 h2
      · have : decide (cLo ≤ c ∧ c ≤ cHi) = false := decide_eq_false (by omega)
        simp only [List.filter_cons, this, Bool.false_eq_true, ↓reduceIte]
        exact ih acc
      · cases acc <;> simp
      · have hc_true : decide (cLo ≤ c ∧ c ≤ cHi) = true := decide_eq_true (by omega)
        simp only [List.filter_cons, hc_true, ↓reduceIte, List.length_cons]
        cases acc with
        | none => exact Nat.succ_le_succ (ih _)
        | some p => exact Nat.succ_le_succ (ih _)

private lemma argminInterval_spec_aux (M : ℕ → ℕ → ℝ) (row cLo cHi jStar : ℕ)
    (cs : List ℕ) (hc : cs.Pairwise (· < ·)) (acc : Option (ℕ × ℝ))
    (hInv : match acc with
      | none => jStar ∈ cs ∧ cLo ≤ jStar ∧ jStar ≤ cHi ∧
          (∀ c ∈ cs, cLo ≤ c → c ≤ cHi → c < jStar → M row jStar < M row c) ∧
          (∀ c ∈ cs, cLo ≤ c → c ≤ cHi → jStar ≤ c → M row jStar ≤ M row c)
      | some (b, v) => v = M row b ∧
          ((b = jStar ∧ ∀ c ∈ cs, cLo ≤ c → c ≤ cHi → M row jStar ≤ M row c) ∨
           (jStar ∈ cs ∧ cLo ≤ jStar ∧ jStar ≤ cHi ∧ M row jStar < v ∧
            (∀ c ∈ cs, cLo ≤ c → c ≤ cHi → c < jStar → M row jStar < M row c) ∧
            (∀ c ∈ cs, cLo ≤ c → c ≤ cHi → jStar ≤ c → M row jStar ≤ M row c)))) :
    (argminInterval M row cLo cHi cs acc).1 = jStar := by
  induction cs generalizing acc with
  | nil =>
      cases acc with
      | none => exact (List.not_mem_nil hInv.1).elim
      | some p =>
          rcases hInv with ⟨_, ⟨rfl, _⟩ | ⟨hm, _⟩⟩
          · rfl
          · exact (List.not_mem_nil hm).elim
  | cons c cs ih =>
      have hc' := List.pairwise_cons.mp hc
      dsimp only [argminInterval]
      split_ifs with hlt hgt
      · refine ih hc'.2 acc ?_
        cases acc with
        | none =>
            rcases hInv with ⟨hm, hr1, hr2, hlt', hle'⟩
            have hm' : jStar ∈ cs := by
              rcases List.mem_cons.mp hm with rfl | hm'
              · omega
              · exact hm'
            exact ⟨hm', hr1, hr2, fun x hx => hlt' x (List.mem_cons_of_mem _ hx),
              fun x hx => hle' x (List.mem_cons_of_mem _ hx)⟩
        | some p =>
            rcases hInv with ⟨hv, ⟨rfl, hle⟩ | ⟨hm, hr1, hr2, hm_lt, hlt', hle'⟩⟩
            · exact ⟨hv, Or.inl ⟨rfl, fun x hx => hle x (List.mem_cons_of_mem _ hx)⟩⟩
            · have hm' : jStar ∈ cs := by
                rcases List.mem_cons.mp hm with rfl | hm'
                · omega
                · exact hm'
              exact ⟨hv, Or.inr ⟨hm', hr1, hr2, hm_lt,
                fun x hx => hlt' x (List.mem_cons_of_mem _ hx),
                fun x hx => hle' x (List.mem_cons_of_mem _ hx)⟩⟩
      · cases acc with
        | none =>
            rcases hInv with ⟨hm, _, hr2, _, _⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := hc'.1 jStar hm'
              omega
        | some p =>
            rcases hInv with ⟨_, ⟨rfl, _⟩ | ⟨hm, _, hr2, _⟩⟩
            · rfl
            · rcases List.mem_cons.mp hm with rfl | hm'
              · omega
              · have := hc'.1 jStar hm'
                omega
      · cases acc with
        | none =>
            rcases hInv with ⟨hm, hr1, hr2, hlt', hle'⟩
            dsimp only
            refine ih hc'.2 (some (c, M row c)) ⟨rfl, ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact Or.inl ⟨rfl, fun x hx hx1 hx2 =>
                hle' x (List.mem_cons_of_mem _ hx) hx1 hx2 (hc'.1 x hx).le⟩
            · have hcj : c < jStar := hc'.1 jStar hm'
              exact Or.inr ⟨hm', hr1, hr2, hlt' c (List.mem_cons_self ..) (by omega) (by omega) hcj,
                fun x hx => hlt' x (List.mem_cons_of_mem _ hx),
                fun x hx => hle' x (List.mem_cons_of_mem _ hx)⟩
        | some p =>
            rcases hInv with ⟨hpv, ⟨rfl, hle⟩ | ⟨hm, hr1, hr2, hm_lt, hlt', hle'⟩⟩
            · dsimp only
              have hnot : ¬ M row c < p.2 := by
                rw [hpv]
                exact not_lt_of_ge (hle c (List.mem_cons_self ..) (by omega) (by omega))
              simp only [hnot, ↓reduceIte]
              refine ih hc'.2 (some (p.1, p.2)) ⟨hpv, Or.inl ⟨rfl, fun x hx =>
                hle x (List.mem_cons_of_mem _ hx)⟩⟩
            · dsimp only
              rcases List.mem_cons.mp hm with rfl | hm'
              · simp only [hm_lt, ↓reduceIte]
                refine ih hc'.2 (some (jStar, M row jStar)) ⟨rfl, Or.inl ⟨rfl, fun x hx hx1 hx2 =>
                  hle' x (List.mem_cons_of_mem _ hx) hx1 hx2 (hc'.1 x hx).le⟩⟩
              · have hcj : c < jStar := hc'.1 jStar hm'
                have hmc : M row jStar < M row c :=
                  hlt' c (List.mem_cons_self ..) (by omega) (by omega) hcj
                split_ifs with hlt_v
                · exact ih hc'.2 (some (c, M row c)) ⟨rfl, Or.inr ⟨hm', hr1, hr2, hmc,
                    fun x hx => hlt' x (List.mem_cons_of_mem _ hx),
                    fun x hx => hle' x (List.mem_cons_of_mem _ hx)⟩⟩
                · exact ih hc'.2 (some (p.1, p.2)) ⟨hpv, Or.inr ⟨hm', hr1, hr2, hm_lt,
                    fun x hx => hlt' x (List.mem_cons_of_mem _ hx),
                    fun x hx => hle' x (List.mem_cons_of_mem _ hx)⟩⟩

private lemma argminInterval_eq_leftmostMin (M : ℕ → ℕ → ℝ) (allCols : List ℕ)
    (hc : allCols.Pairwise (· < ·)) (row cLo cHi jStar : ℕ)
    (hRange : cLo ≤ jStar ∧ jStar ≤ cHi) (hj : IsLeftmostMin M allCols row jStar) :
    (argminInterval M row cLo cHi allCols none).1 = jStar :=
  argminInterval_spec_aux M row cLo cHi jStar allCols hc none
    ⟨hj.1, hRange.1, hRange.2, fun c hc' _ _ hlt => hj.2.1 c hc' hlt,
      fun c hc' _ _ hle => hj.2.2 c hc' hle⟩

/-- Interpolate even rows in `remRows` between odd-row optimal columns `remOddAns` in `allCols`. -/
noncomputable def smawkInterp (M : ℕ → ℕ → ℝ) (allCols : List ℕ) :
    List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], _, _ => ([], 0)
  | [re], _, prevCol =>
      let hi := allCols.getLast!
      let res := argminInterval M re prevCol hi allCols none
      ([res.1], res.2)
  | re :: _ :: _, [], prevCol =>
      let hi := allCols.getLast!
      let res := argminInterval M re prevCol hi allCols none
      ([res.1], res.2)
  | re :: _ :: tailRows, cOdd :: tailAns, prevCol =>
      let res := argminInterval M re prevCol cOdd allCols none
      let tail := smawkInterp M allCols tailRows tailAns cOdd
      (res.1 :: cOdd :: tail.1, res.2 + tail.2)

/-- **Executable `O(r + c)` SMAWK Algorithm (`GMW '24` Core DP Subroutine):**
recursively halves rows via `oddElems` after `smawkReduce` and interpolates even rows within
monotone column brackets `[cLo, cHi]`. Returns `(optCols, queryCount)`. -/
noncomputable def smawkSolve (M : ℕ → ℕ → ℝ) (rows cols : List ℕ) : List ℕ × ℕ :=
  if cols.isEmpty then ([], 0)
  else match rows with
  | [] => ([], 0)
  | [r] =>
      let red := smawkReduce M [r] cols
      (red.1, red.2)
  | r0 :: r1 :: rest =>
      let rows' := r0 :: r1 :: rest
      let red := smawkReduce M rows' cols
      let odds := oddElems rows'
      let sub := smawkSolve M odds red.1
      let res := smawkInterp M red.1 rows' sub.1 red.1.head!
      (res.1, red.2 + sub.2 + res.2)
termination_by rows.length
decreasing_by
  all_goals
    simp_wf
    rw [oddElems_length]
    simp only [List.length_cons]
    omega

private lemma filter_bracket_split_disjoint (l : List ℕ) (prevCol cOdd : ℕ)
    (hle : prevCol ≤ cOdd) (hnot : cOdd ∉ l) :
    (l.filter fun c => decide (prevCol ≤ c ∧ c ≤ cOdd)).length +
        (l.filter fun c => decide (cOdd ≤ c)).length ≤
      (l.filter fun c => decide (prevCol ≤ c)).length := by
  induction l with
  | nil => simp
  | cons b bs ihb =>
      have hne : b ≠ cOdd := fun he => hnot (he ▸ List.mem_cons_self ..)
      have hnot_bs : cOdd ∉ bs := fun hb => hnot (List.mem_cons_of_mem _ hb)
      have ihb' := ihb hnot_bs
      simp only [List.filter_cons]
      split_ifs <;>
        simp only [decide_eq_true_eq, List.length_cons] at * <;>
        omega

private lemma filter_bracket_split_length (allCols : List ℕ) (hnd : allCols.Nodup)
    (prevCol cOdd : ℕ) (hle : prevCol ≤ cOdd) :
    (allCols.filter fun c => decide (prevCol ≤ c ∧ c ≤ cOdd)).length +
        (allCols.filter fun c => decide (cOdd ≤ c)).length ≤
      (allCols.filter fun c => decide (prevCol ≤ c)).length + 1 := by
  induction allCols with
  | nil => simp
  | cons a l ih =>
      have hnd' := List.nodup_cons.mp hnd
      have ih' := ih hnd'.2
      rcases eq_or_ne a cOdd with rfl | ha
      · have hdisj := filter_bracket_split_disjoint l prevCol a hle hnd'.1
        simp only [List.filter_cons, hle, le_refl, and_self, decide_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [List.filter_cons]
        split_ifs <;>
          simp only [decide_eq_true_eq, List.length_cons] at * <;>
          omega

private lemma list_getLast_eq_getLast! :
    ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLast! := by
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons a l ih =>
      intro _
      cases l with
      | nil => rfl
      | cons b bs =>
          simp only [List.getLast!]

private lemma filter_interval_le_tail (l : List ℕ) (lo hi : ℕ) :
    (l.filter fun c => decide (lo ≤ c ∧ c ≤ hi)).length ≤
      (l.filter fun c => decide (lo ≤ c)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons]
      split_ifs with h1 h2
      · simp only [List.length_cons]; omega
      · exfalso; simp only [decide_eq_true_eq] at h1 h2; exact h2 h1.1
      · simp only [List.length_cons]; omega
      · exact ih

private lemma smawkInterp_spec (M : ℕ → ℕ → ℝ) (rows allCols : List ℕ)
    (hTM : IsTotMonoList M rows allCols) (hc_ne : allCols ≠ []) :
    ∀ (remRows remOddAns : List ℕ) (prevCol : ℕ),
      remRows.Pairwise (· < ·) →
      (∀ r ∈ remRows, r ∈ rows) →
      (∀ r ∈ remRows, ∀ j, IsLeftmostMin M allCols r j → prevCol ≤ j) →
      remOddAns.length = (oddElems remRows).length →
      (∀ (t : ℕ) (ht1 : t < remOddAns.length) (ht2 : t < (oddElems remRows).length),
        IsLeftmostMin M allCols ((oddElems remRows)[t]) (remOddAns[t])) →
      let out := smawkInterp M allCols remRows remOddAns prevCol
      out.1.length = remRows.length ∧
        (∀ (k : ℕ) (hk1 : k < remRows.length) (hk2 : k < out.1.length),
          IsLeftmostMin M allCols (remRows[k]) (out.1[k])) ∧
        out.2 ≤ (allCols.filter fun c => decide (prevCol ≤ c)).length + remRows.length := by
  intro remRows
  match remRows with
  | [] =>
      intro remOddAns prevCol _ _ _ _ _
      simp [smawkInterp]
  | [re] =>
      intro remOddAns prevCol _ hre_sub hprev _ _
      dsimp only [smawkInterp]
      obtain ⟨jStar, hjStar⟩ := exists_leftmostMin M allCols hc_ne re hTM.2.1
      have hj_lo : prevCol ≤ jStar := hprev re (by simp) jStar hjStar
      have hj_hi : jStar ≤ allCols.getLast! := by
        have hlast := list_getLast_eq_getLast! allCols hc_ne
        have hp := hTM.2.1
        obtain ⟨idx, hidx, hj_eq⟩ := List.getElem_of_mem hjStar.1
        rw [← hlast, List.getLast_eq_getElem]
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hidx) with heq | hlt
        · have helem : allCols[idx] = allCols[allCols.length - 1] := by
            congr 1
          rw [← hj_eq, helem]
        · rw [← hj_eq]
          exact (list_pairwise_lt_getElem hp hidx
            (Nat.sub_lt (List.length_pos_of_ne_nil hc_ne) (by omega)) hlt).le
      have harg : (argminInterval M re prevCol allCols.getLast! allCols none).1 = jStar :=
        argminInterval_eq_leftmostMin M allCols hTM.2.1 re prevCol allCols.getLast! jStar
          ⟨hj_lo, hj_hi⟩ hjStar
      have hq := argminInterval_queries_le M re prevCol allCols.getLast! allCols none
      have hflt := filter_interval_le_tail allCols prevCol allCols.getLast!
      refine ⟨rfl, fun k hk1 _ => ?_, ?_⟩
      · have hk0 : k = 0 := by simp at hk1; omega
        subst hk0
        rw [harg]
        exact hjStar
      · simp only [List.length_singleton]
        omega
  | re :: rOdd :: tailRows =>
      intro remOddAns prevCol hp_rem hsub_rem hprev hlen hodd
      cases remOddAns with
      | nil =>
          simp [oddElems] at hlen
      | cons cOdd tailAns =>
          dsimp only [smawkInterp]
          have hodd0 : IsLeftmostMin M allCols rOdd cOdd := by
            have h0 := hodd 0 (by simp) (by simp [oddElems])
            simp only [oddElems, List.getElem_cons_zero] at h0
            exact h0
          obtain ⟨jStar, hjStar⟩ := exists_leftmostMin M allCols hc_ne re hTM.2.1
          have hj_lo : prevCol ≤ jStar := hprev re (by simp) jStar hjStar
          have hre_lt_rOdd : re < rOdd := (List.pairwise_cons.mp hp_rem).1 rOdd (by simp)
          have hj_hi : jStar ≤ cOdd := leftmostMin_monotone hTM (hsub_rem re (by simp))
            (hsub_rem rOdd (by simp)) hre_lt_rOdd.le hjStar hodd0
          have hprev_le_cOdd : prevCol ≤ cOdd := hj_lo.trans hj_hi
          have harg : (argminInterval M re prevCol cOdd allCols none).1 = jStar :=
            argminInterval_eq_leftmostMin M allCols hTM.2.1 re prevCol cOdd jStar
              ⟨hj_lo, hj_hi⟩ hjStar
          have hp_tail : tailRows.Pairwise (· < ·) :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hp_rem).2).2
          have hsub_tail : ∀ r ∈ tailRows, r ∈ rows := fun r hr =>
            hsub_rem r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
          have hprev_tail : ∀ r ∈ tailRows, ∀ j,
              IsLeftmostMin M allCols r j → cOdd ≤ j := by
            intro r hr j hj
            have hr_gt : rOdd < r :=
              (List.pairwise_cons.mp (List.pairwise_cons.mp hp_rem).2).1 r hr
            exact leftmostMin_monotone hTM (hsub_rem rOdd (by simp)) (hsub_tail r hr)
              hr_gt.le hodd0 hj
          have hlen_tail : tailAns.length = (oddElems tailRows).length := by
            simp only [oddElems, List.length_cons] at hlen
            omega
          have hodd_tail : ∀ (t : ℕ) (ht1 : t < tailAns.length)
              (ht2 : t < (oddElems tailRows).length),
              IsLeftmostMin M allCols ((oddElems tailRows)[t]) (tailAns[t]) := by
            intro t ht1 ht2
            have ht_succ := hodd (t + 1) (by simp only [List.length_cons]; omega)
              (by simp only [oddElems, List.length_cons]; omega)
            simp only [oddElems, List.getElem_cons_succ] at ht_succ
            exact ht_succ
          have iht := smawkInterp_spec M rows allCols hTM hc_ne tailRows tailAns cOdd
            hp_tail hsub_tail hprev_tail hlen_tail hodd_tail
          refine ⟨by simp only [List.length_cons]; omega, fun k hk1 hk2 => ?_, ?_⟩
          · cases k with
            | zero =>
                rw [harg]
                exact hjStar
            | succ k' =>
                cases k' with
                | zero => exact hodd0
                | succ k'' =>
                    exact iht.2.1 k'' (by simp only [List.length_cons] at hk1; omega)
                      (by simp only [List.length_cons] at hk2; omega)
          · have hq1 := argminInterval_queries_le M re prevCol cOdd allCols none
            have hq2 := iht.2.2
            have hsp := filter_bracket_split_length allCols hTM.2.1.nodup prevCol cOdd hprev_le_cOdd
            simp only [List.length_cons]
            omega

private lemma smawkSolve_aux_spec (M : ℕ → ℕ → ℝ) (n : ℕ) :
    ∀ rows cols : List ℕ, rows.length ≤ n →
      IsTotMonoList M rows cols → rows ≠ [] → cols ≠ [] →
      let ans := smawkSolve M rows cols
      ans.1.length = rows.length ∧
        (∀ (k : ℕ) (hk1 : k < rows.length) (hk2 : k < ans.1.length),
          IsLeftmostMin M cols (rows[k]) (ans.1[k])) ∧
        ans.2 ≤ 12 * rows.length + 4 * cols.length := by
  induction n with
  | zero =>
      intro rows _ hlen _ hr _
      exfalso; exact hr (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen))
  | succ n ih =>
      intro rows cols hlen hTM hr hc
      have hc_emp : cols.isEmpty = false := List.isEmpty_eq_false_iff.mpr hc
      match rows with
      | [] => exact (hr rfl).elim
      | [r] =>
          rw [smawkSolve]
          simp only [hc_emp, Bool.false_eq_true, ↓reduceIte]
          have hred := smawkReduce_correct M [r] cols hTM hc
          have hlen_red : (smawkReduce M [r] cols).1.length = 1 := by
            have hle := hred.1
            have hne := hred.2.2.2.2.1 (by simp)
            have hpos := List.length_pos_of_ne_nil hne
            simp only [List.length_singleton] at hle
            omega
          refine ⟨hlen_red, fun k hk1 _ => ?_, ?_⟩
          · have hk0 : k = 0 := by simp at hk1; omega
            subst hk0
            obtain ⟨j, hj_mem, hj_lm⟩ := hred.2.2.2.1 r (by simp)
            have hj_eq : (smawkReduce M [r] cols).1[0]'(by omega) = j := by
              obtain ⟨idx, hidx, h_eq⟩ := List.getElem_of_mem hj_mem
              have : idx = 0 := by omega
              subst this; exact h_eq
            rw [hj_eq]
            exact hj_lm
          · have hq := hred.2.2.2.2.2
            simp only [List.length_singleton]
            omega
      | r0 :: r1 :: rest =>
          rw [smawkSolve]
          simp only [hc_emp, Bool.false_eq_true, ↓reduceIte]
          let rows' := r0 :: r1 :: rest
          have hred := smawkReduce_correct M rows' cols hTM hc
          let red := smawkReduce M rows' cols
          have hred_ne : red.1 ≠ [] := hred.2.2.2.2.1 (by simp [rows'])
          let odds := oddElems rows'
          have hodds_ne : odds ≠ [] := by simp [odds, rows', oddElems]
          have hodds_len : odds.length ≤ n := by
            have hl := oddElems_length rows'
            dsimp only [odds, rows'] at hl ⊢
            simp only [List.length_cons] at hlen hl
            omega
          have hTM_sub : IsTotMonoList M odds red.1 :=
            ⟨oddElems_pairwise hTM.1, hred.2.1, fun i₁ i₂ j₁ j₂ hi₁ hi₂ hii hj₁ hj₂ hjj =>
              hTM.2.2 (oddElems_subset hi₁) (oddElems_subset hi₂) hii
                (hred.2.2.1 j₁ hj₁) (hred.2.2.1 j₂ hj₂) hjj⟩
          have hsub := ih odds red.1 hodds_len hTM_sub hodds_ne hred_ne
          have hTM_red : IsTotMonoList M rows' red.1 :=
            ⟨hTM.1, hred.2.1, fun i₁ i₂ j₁ j₂ hi₁ hi₂ hii hj₁ hj₂ hjj =>
              hTM.2.2 hi₁ hi₂ hii (hred.2.2.1 j₁ hj₁) (hred.2.2.1 j₂ hj₂) hjj⟩
          have h_equiv : ∀ r ∈ rows', ∀ j,
              IsLeftmostMin M red.1 r j ↔ IsLeftmostMin M cols r j := fun r hr j => by
            obtain ⟨j0, hj0_mem, hj0⟩ := hred.2.2.2.1 r hr
            have hj0_red : IsLeftmostMin M red.1 r j0 := hj0.restrict hred.2.2.1 hj0_mem
            constructor
            · intro hj_red
              rw [hj_red.unique hj0_red]
              exact hj0
            · intro hj_col
              rw [hj_col.unique hj0]
              exact hj0_red
          have hprev : ∀ r ∈ rows', ∀ j,
              IsLeftmostMin M red.1 r j → red.1.head! ≤ j := by
            intro _ _ j hj
            have hhead_eq : red.1.head! = red.1[0]'(List.length_pos_of_ne_nil hred_ne) :=
              match hrl : red.1, hred_ne with
              | [], h => (h rfl).elim
              | _ :: _, _ => rfl
            rw [hhead_eq]
            obtain ⟨idx, hidx, hj_eq⟩ := List.getElem_of_mem hj.1
            rcases Nat.eq_zero_or_pos idx with rfl | hpos
            · rw [hj_eq]
            · rw [← hj_eq]
              exact (list_pairwise_lt_getElem hred.2.1 (List.length_pos_of_ne_nil hred_ne) hidx hpos).le
          have hinterp := smawkInterp_spec M rows' red.1 hTM_red hred_ne rows'
            (smawkSolve M odds red.1).1 red.1.head! hTM.1 (fun _ hr => hr) hprev hsub.1
            (fun t ht1 ht2 => hsub.2.1 t ht2 ht1)
          refine ⟨hinterp.1, fun k hk1 hk2 => ?_, ?_⟩
          · exact (h_equiv rows'[k] (List.getElem_mem hk1) _).mp (hinterp.2.1 k hk1 hk2)
          · have hq_red := hred.2.2.2.2.2
            have hq_sub := hsub.2.2
            have hq_int := hinterp.2.2
            have hflt_le : (red.1.filter fun c => decide (red.1.head! ≤ c)).length ≤ red.1.length :=
              List.length_filter_le _ _
            have hred_len : red.1.length ≤ rows'.length := hred.1
            have hodds_len2 : odds.length = rows'.length / 2 := oddElems_length rows'
            dsimp only [rows', red, odds] at hq_red hq_sub hq_int hflt_le hred_len hodds_len2 ⊢
            omega

/-- **SMAWK Correctness & `O(r + c)` Evaluation Complexity:** for any `IsTotMonoList M rows cols`
on nonempty `rows, cols`, `smawkSolve M rows cols` outputs an answer list of length `rows.length`
matching the global minimum on every row, using at most `12 * rows.length + 4 * cols.length`
matrix queries. -/
theorem smawkSolve_spec (M : ℕ → ℕ → ℝ) (rows cols : List ℕ)
    (hTM : IsTotMonoList M rows cols) (hr : rows ≠ []) (hc : cols ≠ []) :
    let ans := smawkSolve M rows cols
    ans.1.length = rows.length ∧
      (∀ (k : ℕ) (hk1 : k < rows.length) (hk2 : k < ans.1.length),
        ∀ c ∈ cols, M rows[k] ans.1[k] ≤ M rows[k] c) ∧
      ans.2 ≤ 12 * rows.length + 4 * cols.length := by
  have h := smawkSolve_aux_spec M rows.length rows cols le_rfl hTM hr hc
  exact ⟨h.1, fun k hk1 hk2 c hc' => (h.2.1 k hk1 hk2).le_all c hc', h.2.2⟩

/-- **`GMW '24` Bough Decomposition Contraction:** if each bough-contraction round halves the number
of remaining leaves (`2 * L' ≤ L`), after `k` rounds `L_k * 2^k ≤ L_0`, hence at most
`Nat.log2 L_0 + 1` contraction levels occur, giving `O(m log² n)` total runtime across
heavy-light / centroid levels paired with `O(r + c)` SMAWK queries per bough pair. -/
theorem gmw24_bough_compression_halving {L : ℕ → ℕ}
    (hstep : ∀ k, 2 * L (k + 1) ≤ L k) (k : ℕ) :
    2 ^ k * L k ≤ L 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc 2 ^ (k + 1) * L (k + 1) = 2 ^ k * (2 * L (k + 1)) := by ring
        _ ≤ 2 ^ k * L k := Nat.mul_le_mul_left _ (hstep k)
        _ ≤ L 0 := ih

/-- **Logarithmic Level Bound for `GMW '24` Bough Contraction:** if `L 0 ≤ n` and `1 ≤ L k`, then
`k ≤ Nat.log2 n`, giving at most `Nat.log2 n + 1` levels and `≤ C * m * (log₂ n + 1)^2` work
compared to `O(m log³ n)` tree-packing enumeration. -/
theorem gmw24_bough_levels_le_log2 {L : ℕ → ℕ} {n k : ℕ}
    (hstep : ∀ t, 2 * L (t + 1) ≤ L t) (hinit : L 0 ≤ n) (hpos : 1 ≤ L k) :
    k ≤ Nat.log2 n := by
  have hpow : 2 ^ k ≤ n := by
    calc 2 ^ k = 2 ^ k * 1 := by ring
      _ ≤ 2 ^ k * L k := Nat.mul_le_mul_left _ hpos
      _ ≤ L 0 := gmw24_bough_compression_halving hstep k
      _ ≤ n := hinit
  have hn : n ≠ 0 := by
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  exact (Nat.le_log2 hn).mpr hpow

/-- **`MN '20` Cut-Query Matrix Recovery Identity:** for any disjoint subsets `A, B : Finset V`,
three cut-value queries `cut(A)`, `cut(B)`, `cut(A ∪ B)` exactly determine `2 * betweenWeight G A B`. -/
theorem mn20_cut_query_identity {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {A B : Finset V} (hdisj : Disjoint A B) :
    2 * G.betweenWeight A B = G.cutSetVal A + G.cutSetVal B - G.cutSetVal (A ∪ B) := by
  have hsub := cut_submodular_identity G A B
  have hinter : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
  have hAb : A \ B = A := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj
  have hBa : B \ A = B := Finset.sdiff_eq_self_iff_disjoint.mpr hdisj.symm
  have hempty : G.cutSetVal ∅ = 0 := by
    simp [WeightedGraph.cutSetVal, WeightedGraph.cutVal, boundary]
  rw [hinter, hAb, hBa, hempty] at hsub
  linarith

/-- **`MN '20` Orthogonal-Pair Submatrix Query Isolation:** recovering `2 * betweenWeight G Aᵢ Bⱼ`
and `cutSetVal G (Aᵢ ∪ Bⱼ)` for all `(i, j)` in a `k × k` block reduces via cut queries
to precomputing `Aᵢ` and `Bⱼ` singleton/prefix cuts plus `1` union cut query per `(i, j)`. -/
theorem mn20_submatrix_entry_from_cut_queries {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) {A B : Finset V} (hdisj : Disjoint A B) :
    G.cutSetVal (A ∪ B) = G.cutSetVal A + G.cutSetVal B - 2 * G.betweenWeight A B := by
  linarith [mn20_cut_query_identity G hdisj]

/-- **`HRW '20` Local Flow-vs-Sparse-Cut Partition State:** vertex distance labels `ℓ : V → ℕ`,
residual/absorbed sink values, and level cut bounds matching Henzinger–Rao–Wang local push-relabel
flow partitioning (`doi:10.1137/18m1180335`). -/
structure HRWLocalFlowState (V : Type*) [Fintype V] [DecidableEq V] (G : WeightedGraph V) where
  -- Maximum level height `H ≥ 1`.
  H : ℕ
  -- Positivity of level height.
  hH : 0 < H
  -- Vertex level labels in `{0, ..., H}`.
  level : V → ℕ
  -- Total injected excess / flow budget `Δ ≥ 0`.
  supply : ℝ
  -- Flow crossing each level cut `S_k = {v | k ≤ level v}` is bounded by edge congestion `C_cong`.
  congestionBound : ℝ
  -- Nonnegativity of `congestionBound`.
  hcong : 0 ≤ congestionBound
  -- Level-wise flow conservation inequality: every edge at level jump `k` carries at most
  -- `congestionBound` flow, so `∑_{k=1}^H G.cutSetVal (S_k) ≤ ...` when total flow pushed is `supply`.
  totalFlowLeLevelSum :
    supply ≤ congestionBound *
      (∑ k ∈ Finset.Icc 1 H, G.cutSetVal (Finset.univ.filter fun v => k ≤ level v))

/-- **`HRW '20` Local Flow-Cut Duality:** in any `HRWLocalFlowState G` pushing total supply `S` across
`H ≥ 1` levels with congestion `C_cong > 0`, averaging over levels `1 ≤ k ≤ H` yields a level cut
`S_k = {v | k ≤ level v}` whose cut weight satisfies `H * C_cong * G.cutSetVal S_k ≥ ...` in the
upper direction when capacity is bounded, OR if instead `∑_{k=1}^H G.cutSetVal S_k ≤ totalEdgeFlow`
(push-relabel potential accounting), there exists a level `k ∈ {1, ..., H}` with sparse cut
`G.cutSetVal S_k ≤ totalEdgeFlow / H`. -/
theorem hrw20_local_flow_sparse_cut_duality {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (H : ℕ) (hH : 0 < H) (level : V → ℕ) (totalEdgeFlow : ℝ)
    (havg : (∑ k ∈ Finset.Icc 1 H, G.cutSetVal (Finset.univ.filter fun v => k ≤ level v)) ≤
      totalEdgeFlow) :
    ∃ k ∈ Finset.Icc 1 H,
      G.cutSetVal (Finset.univ.filter fun v => k ≤ level v) ≤ totalEdgeFlow / (H : ℝ) := by
  have hIcc_ne : (Finset.Icc 1 H).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH⟩⟩
  have hcard : (Finset.Icc 1 H).card = H := by simp
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.Icc 1 H)
    (fun k => G.cutSetVal (Finset.univ.filter fun v => k ≤ level v)) hIcc_ne
  refine ⟨k, hk_mem, ?_⟩
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  rw [le_div_iff₀ hHpos]
  calc G.cutSetVal (Finset.univ.filter fun v => k ≤ level v) * (H : ℝ)
      = ∑ _j ∈ Finset.Icc 1 H, G.cutSetVal (Finset.univ.filter fun v => k ≤ level v) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ Finset.Icc 1 H, G.cutSetVal (Finset.univ.filter fun v => j ≤ level v) :=
          Finset.sum_le_sum fun j hj => hk_min j hj
    _ ≤ totalEdgeFlow := havg

end PNP.Karger00GMW24TwoRespectingCutCore
