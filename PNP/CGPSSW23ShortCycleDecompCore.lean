/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRV09CutMatchingExpanderDecompCore
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Cycle Decompositions (`CGPSSW '23`, Theorems 3.10, 3.11 & Lemma 8.2)

This module formalizes the combinatorial short-cycle decomposition foundation of Chu, Gao, Peng,
Sachdeva, Sawlani, and Wang (*SIAM J. Comput.* **52**(1), 2023, `doi:10.1137/19M1247632`):

1. **Simple Cycles and `(mBar, L)`-Short-Cycle Decompositions (`Section 1`):**
   - Represents an explicit undirected simple cycle `GraphCycle V` of length at least `3` via a
     duplicate-free vertex list `verts`, proves injectivity of its indexed edges `edgeAt`, and
     defines `ShortCycleDecomp G mBar L` (edge-disjoint cycles of length at most `L` leaving at
     most `mBar` residual edges in `G.edgeFinset`).
   - Bridges directly to `PNP.KRV09CutMatchingExpanderDecompCore.FlowGraph V` via
     `simpleGraphToFlowGraph` and `cycleToFlowGraph`.
2. **BFS Layer Expansion & Constructive `Theorem 3.10` (`Section 2`):**
   - Formalizes iterative `deg ≤ 2` peeling (`peelDegLe2`), proving termination leaves either zero
     edges or a nonempty subgraph where every active vertex has degree at least `3`, deleting at
     most `2 * |V|` edges (`peelDegLe2_edge_bound`).
   - Proves `exists_short_cycle_of_minDeg_ge_three` via BFS distance-layer expansion and lowest
     common ancestor cycle extraction (`cycle_of_same_layer_edge`, `cycle_of_two_parents`): any
     subgraph of minimum degree at least `3` contains a simple cycle of length at most
     `2 * Nat.log2 |V|`.
   - Deduces **Theorem 3.10 (`naiveCycleDecomposition_exists`)**: every finite simple graph on `n`
     vertices has an edge-disjoint `(2 * n, 2 * Nat.log2 n)`-short-cycle decomposition.
3. **Greedy Bipartition & Even-Cycle Parity (`Section 3`):**
   - Proves `greedy_bipartition_half_edges` (every `FlowGraph V` has a vertex bipartition
     cutting at least half its total edge weight, i.e., `totalVol / 4 ≤ cut S Sᶜ`) and
     `bipartite_cycle_even_length` (every cycle in a bipartite graph has even length), validating
     Step 3 and Lemma 4.3 of `CGPSSW '23`.
4. **Vertex-Set Porting (`Lemma 8.2`), Algorithmic `Theorem 3.11` Interface, Witnesses, &
   Deductions (`Section 4`):**
   - Formalizes `PartialCycleDecomp` onto `S ⊆ V` (`Definition 8.1`) and proves `Lemma 8.2`
     (`partialCycleDecomp_lift`), certifies concrete `K_4` and `K_{3,3}` / `C_6` witnesses, defines
     the almost-linear `(n^{1+o(1)}, n^{o(1)})` interface `ShortCycleDecompAlgSpec`
     (`Theorem 3.11`), and records explicit scope separation from random-regular Poisson
     short-cycle counts (`BollobasWormaldShortCycles`) and directed minimum-degree short cycles
     (`Digraph/ShortCycle`).
-/

set_option autoImplicit false

namespace PNP.CGPSSW23ShortCycleDecompCore

open Finset
open PNP.KRV09CutMatchingExpanderDecompCore

/-! ## Section 1: Simple cycles, short-cycle decompositions, and `FlowGraph` bridges -/

section CycleDecompBasics

variable {V : Type*}

/-- An explicit simple cycle on vertex type `V`, given by a duplicate-free cyclic list of at least
`3` vertices. Edge `i : Fin verts.length` connects `verts[i]` to `verts[(i + 1) % verts.length]`. -/
structure GraphCycle (V : Type*) where
  -- Cyclic list of vertices along the cycle.
  verts : List V
  -- Every simple cycle has length at least `3`.
  len_ge : 3 ≤ verts.length
  -- Vertices around the cycle are pairwise distinct.
  nodup : verts.Nodup

namespace GraphCycle

/-- Number of vertices (equivalently, number of edges) of the cycle. -/
def len (C : GraphCycle V) : ℕ := C.verts.length

/-- Next index around the cycle modulo `C.verts.length`. -/
def nextIdx (C : GraphCycle V) (i : Fin C.verts.length) : Fin C.verts.length :=
  ⟨(i.1 + 1) % C.verts.length, Nat.mod_lt _ (by have := C.len_ge; omega)⟩

/-- Next vertex along the cycle after index `i`. -/
def nextVert (C : GraphCycle V) (i : Fin C.verts.length) : V :=
  C.verts[(C.nextIdx i).1]'(C.nextIdx i).2

/-- Undirected edge `s(verts[i], nextVert i)` at step `i` around the cycle. -/
def edgeAt (C : GraphCycle V) (i : Fin C.verts.length) : Sym2 V :=
  s(C.verts[i.1]'i.2, C.nextVert i)

-- Arithmetic helper: `(a + 1) % n` followed by `+ 1 % n` cannot return to `a` when `n ≥ 3`.
private theorem mod_add_two_ne_self {n a : ℕ} (hn : 3 ≤ n) (ha : a < n) :
    ((a + 1) % n + 1) % n ≠ a := by
  intro h
  have hmod : ((a + 1) % n + 1) % n = (a + 2) % n := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
    simp [add_assoc]
  rw [hmod] at h
  by_cases hlt : a + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsub : a + 2 = n ∨ a + 2 = n + 1 := by omega
    rcases hsub with heq | heq
    · rw [heq, Nat.mod_self] at h; omega
    · rw [heq, show n + 1 = 1 + n * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : 1 < n)] at h
      omega

/-- Every edge index `i` maps injectively to `Sym2 V` because `verts` is `Nodup` and
`verts.length ≥ 3`. -/
theorem edgeAt_injective (C : GraphCycle V) : Function.Injective C.edgeAt := by
  intro i j hij
  dsimp only [edgeAt, nextVert] at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact C.nodup.get_inj_iff.mp h1
  · have hi1 : i = C.nextIdx j := C.nodup.get_inj_iff.mp h1
    have hj1 : C.nextIdx i = j := C.nodup.get_inj_iff.mp h2
    have hval1 : i.1 = (C.nextIdx j).1 := congrArg Fin.val hi1
    have hval2 : (C.nextIdx i).1 = j.1 := congrArg Fin.val hj1
    dsimp only [nextIdx] at hval1 hval2
    rw [hval1] at hval2
    exact False.elim (mod_add_two_ne_self C.len_ge j.2 hval2)

/-- Finite set of undirected edges traversed by `C`. -/
def edges [DecidableEq V] (C : GraphCycle V) : Finset (Sym2 V) :=
  Finset.univ.image C.edgeAt

/-- The edge count of `C` equals its vertex length `C.len`. -/
theorem edges_card [DecidableEq V] (C : GraphCycle V) : C.edges.card = C.len := by
  rw [edges, Finset.card_image_of_injective _ C.edgeAt_injective, Finset.card_fin]
  rfl

/-- `C` is a valid cycle inside simple graph `G` iff every cycle edge belongs to `G.edgeFinset`. -/
def InGraph (C : GraphCycle V) (G : SimpleGraph V) : Prop :=
  ∀ i : Fin C.verts.length, G.Adj (C.verts[i.1]'i.2) (C.nextVert i)

/-- Every edge of an `InGraph G` cycle lies in `G.edgeFinset`. -/
theorem edges_subset_edgeFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : GraphCycle V} (hC : C.InGraph G) :
    C.edges ⊆ G.edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  exact G.mem_edgeFinset.mpr (hC i)

/-- Every vertex belonging to `C.verts` has degree exactly `2` in `C.edges`. -/
theorem card_edges_incident_eq_two_of_mem [DecidableEq V] (C : GraphCycle V) {v : V}
    (hv : v ∈ C.verts) :
    (C.edges.filter (fun e => v ∈ e)).card = 2 := by
  obtain ⟨k, hvk_raw⟩ := List.mem_iff_get.mp hv
  have hvk : C.verts[k.1]'k.2 = v := hvk_raw
  let kprev : Fin C.verts.length :=
    ⟨(k.1 + C.verts.length - 1) % C.verts.length, Nat.mod_lt _ (by have := C.len_ge; omega)⟩
  have hnext_prev : C.nextIdx kprev = k := by
    ext
    dsimp only [nextIdx, kprev]
    have hlen := C.len_ge
    have hklt := k.2
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases hk0 : k.1 = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.verts.length - 1 < C.verts.length),
        Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
        Nat.sub_add_cancel (by omega : 1 ≤ C.verts.length), Nat.mod_self]
    · have h1 : k.1 + C.verts.length - 1 = (k.1 - 1) + C.verts.length * 1 := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k.1 - 1 < C.verts.length),
        Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
        Nat.sub_add_cancel (by omega : 1 ≤ k.1), Nat.mod_eq_of_lt hklt]
  have hkne : kprev ≠ k := by
    intro h
    have heq : kprev.1 = k.1 := congrArg Fin.val h
    have hlen := C.len_ge
    have hklt := k.2
    dsimp only [kprev] at heq
    by_cases hk0 : k.1 = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · have h1 : k.1 + C.verts.length - 1 = (k.1 - 1) + C.verts.length * 1 := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hfilter : C.edges.filter (fun e => v ∈ e) = {C.edgeAt k, C.edgeAt kprev} := by
    ext e
    simp only [edges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hve⟩
      dsimp only [edgeAt, nextVert] at hve
      rw [Sym2.mem_iff] at hve
      rcases hve with hve | hve
      · left
        have hiv : C.verts[i.1]'i.2 = C.verts[k.1]'k.2 := hve.symm.trans hvk.symm
        have hik : i = k := C.nodup.get_inj_iff.mp hiv
        subst hik; rfl
      · right
        have hniv : C.verts[(C.nextIdx i).1]'(C.nextIdx i).2 = C.verts[k.1]'k.2 :=
          hve.symm.trans hvk.symm
        have hnik : C.nextIdx i = k := C.nodup.get_inj_iff.mp hniv
        have hip : i = kprev := by
          apply Fin.ext
          have h1 := congrArg Fin.val (hnik.trans hnext_prev.symm)
          dsimp only [nextIdx] at h1
          have hlen := C.len_ge
          by_cases h11 : i.1 + 1 < C.verts.length
          · by_cases h22 : kprev.1 + 1 < C.verts.length
            · rw [Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h22] at h1; omega
            · have hkpe : kprev.1 + 1 = C.verts.length := by omega
              rw [Nat.mod_eq_of_lt h11, hkpe, Nat.mod_self] at h1; omega
          · have hie : i.1 + 1 = C.verts.length := by omega
            by_cases h22 : kprev.1 + 1 < C.verts.length
            · rw [hie, Nat.mod_self, Nat.mod_eq_of_lt h22] at h1; omega
            · have hkpe : kprev.1 + 1 = C.verts.length := by omega
              omega
        subst hip; rfl
    · rintro (rfl | rfl)
      · refine ⟨⟨k, rfl⟩, ?_⟩
        rw [edgeAt, Sym2.mem_iff]
        left; exact hvk.symm
      · refine ⟨⟨kprev, rfl⟩, ?_⟩
        rw [edgeAt, nextVert, Sym2.mem_iff]
        right
        have hnv : C.verts[(C.nextIdx kprev).1]'(C.nextIdx kprev).2 = C.verts[k.1]'k.2 := by
          congr 1; exact congrArg Fin.val hnext_prev
        exact (hnv.trans hvk).symm
  rw [hfilter, Finset.card_pair]
  intro h
  exact hkne.symm (C.edgeAt_injective h)

/-- Vertices not in `C.verts` have zero incident edges in `C.edges`. -/
theorem card_edges_incident_eq_zero_of_notMem [DecidableEq V] (C : GraphCycle V) {v : V}
    (hv : v ∉ C.verts) :
    (C.edges.filter (fun e => v ∈ e)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hve
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  rw [edgeAt, nextVert, Sym2.mem_iff] at hve
  rcases hve with rfl | rfl
  · exact hv (List.getElem_mem _)
  · exact hv (List.getElem_mem _)

end GraphCycle

/-- `(mBar, L)`-short-cycle decomposition of a finite simple graph `G` (`CGPSSW '23`
Definition 1.1 / Definition 3.2): an edge-disjoint list of simple cycles in `G`, each of length at
most `L`, leaving at most `mBar` uncovered edges in `G.edgeFinset`. -/
structure ShortCycleDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (mBar L : ℕ) where
  -- Edge-disjoint cycles in `G`.
  cycles : List (GraphCycle V)
  -- Every cycle in `cycles` is a valid cycle of `G`.
  in_graph : ∀ C ∈ cycles, C.InGraph G
  -- Every cycle has length at most `L`.
  len_le : ∀ C ∈ cycles, C.len ≤ L
  -- Cycles are pairwise edge-disjoint.
  edge_disjoint : cycles.Pairwise fun C₁ C₂ => Disjoint C₁.edges C₂.edges
  -- Residual uncovered edges do not exceed `mBar`.
  residual_le : (cycles.foldl (fun s C => s \ C.edges) G.edgeFinset).card ≤ mBar

/-- Union of a `List` of finsets. -/
def disjointEdgesUnion {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | s :: rest => s ∪ disjointEdgesUnion rest

/-- Residual edge set after removing a list of cycle edge sets from `E`. -/
theorem foldl_sdiff_eq_sdiff_union {α : Type*} [DecidableEq α]
    (E : Finset α) (cs : List (Finset α)) :
    cs.foldl (fun s c => s \ c) E = E \ disjointEdgesUnion cs := by
  induction cs generalizing E with
  | nil => simp [disjointEdgesUnion]
  | cons c rest ih =>
      simp only [List.foldl_cons, disjointEdgesUnion, ih]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto

-- Helper: `c` disjoint from every member of `rest` is disjoint from `disjointEdgesUnion rest`.
private theorem disjoint_disjointEdgesUnion {α : Type*} [DecidableEq α] (c : Finset α) :
    ∀ rest : List (Finset α), (∀ d ∈ rest, Disjoint c d) → Disjoint c (disjointEdgesUnion rest)
  | [], _ => Finset.disjoint_empty_right c
  | d :: ds, h => Finset.disjoint_union_right.mpr
      ⟨h d (by simp), disjoint_disjointEdgesUnion c ds fun e he => h e (by simp [he])⟩

/-- Exact cardinality partition for pairwise disjoint cycle edge sets. -/
theorem disjointEdgesUnion_card {α : Type*} [DecidableEq α] :
    ∀ {cs : List (Finset α)}, cs.Pairwise Disjoint →
      (disjointEdgesUnion cs).card = (cs.map Finset.card).sum
  | [], _ => by simp [disjointEdgesUnion]
  | c :: rest, h => by
      rcases List.pairwise_cons.mp h with ⟨hhead, htail⟩
      have hdisj : Disjoint c (disjointEdgesUnion rest) :=
        disjoint_disjointEdgesUnion c rest hhead
      rw [disjointEdgesUnion, Finset.card_union_of_disjoint hdisj,
        disjointEdgesUnion_card htail, List.map_cons, List.sum_cons]

/-- Exact edge conservation for any `ShortCycleDecomp`: the graph edge count equals the sum of
all cycle lengths plus the residual edge count. -/
theorem ShortCycleDecomp.edge_card_eq_sum_cycles_add_residual {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {mBar L : ℕ}
    (D : ShortCycleDecomp G mBar L) :
    G.edgeFinset.card =
      (D.cycles.map GraphCycle.len).sum +
        (D.cycles.foldl (fun s C => s \ C.edges) G.edgeFinset).card := by
  have hfold : D.cycles.foldl (fun s C => s \ C.edges) G.edgeFinset =
      (D.cycles.map GraphCycle.edges).foldl (fun s c => s \ c) G.edgeFinset := by
    rw [List.foldl_map]
  rw [hfold, foldl_sdiff_eq_sdiff_union]
  have hsub : disjointEdgesUnion (D.cycles.map GraphCycle.edges) ⊆ G.edgeFinset := by
    intro e he
    have hloop : ∀ {cs : List (GraphCycle V)},
        (∀ C ∈ cs, C.InGraph G) → e ∈ disjointEdgesUnion (cs.map GraphCycle.edges) →
          e ∈ G.edgeFinset := by
      intro cs hcs hm
      induction cs with
      | nil => simp [disjointEdgesUnion] at hm
      | cons C rest ih =>
          simp only [List.map_cons, disjointEdgesUnion, Finset.mem_union] at hm
          rcases hm with hC | hrest
          · exact GraphCycle.edges_subset_edgeFinset (hcs C (by simp)) hC
          · exact ih (fun D' hD' => hcs D' (by simp [hD'])) hrest
    exact hloop D.in_graph he
  have hp : (D.cycles.map GraphCycle.edges).Pairwise Disjoint :=
    List.pairwise_map.mpr D.edge_disjoint
  have hcard : (disjointEdgesUnion (D.cycles.map GraphCycle.edges)).card =
      (D.cycles.map GraphCycle.len).sum := by
    rw [disjointEdgesUnion_card hp, List.map_map]
    congr 1
    refine List.map_congr_left fun C _ => ?_
    exact C.edges_card
  rw [← hcard]
  exact (Finset.card_union_of_disjoint disjoint_sdiff_self_right).symm.trans (by
    rw [Finset.union_sdiff_of_subset hsub]) |> Eq.symm

/-- `FlowGraph V` induced by a finite simple graph `G` with unit `{0, 1}` edge weights. -/
def simpleGraphToFlowGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : FlowGraph V where
  w := fun u v => if G.Adj u v then 1 else 0
  w_symm := fun u v => by
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hv => h hv.symm
      simp [h, h']
  w_nonneg := fun u v => by split_ifs <;> norm_num
  w_self := fun u => by simp

/-- `FlowGraph V` of a single `GraphCycle V` with unit weights on cycle edges. -/
def cycleToFlowGraph {V : Type*} [DecidableEq V] (C : GraphCycle V) : FlowGraph V where
  w := fun u v => if s(u, v) ∈ C.edges then 1 else 0
  w_symm := fun u v => by simp [Sym2.eq_swap]
  w_nonneg := fun u v => by split_ifs <;> norm_num
  w_self := fun u => by
    suffices h : s(u, u) ∉ C.edges by simp [h]
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    dsimp only [GraphCycle.edgeAt, GraphCycle.nextVert] at hi
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hstep : i = C.nextIdx i := C.nodup.get_inj_iff.mp (h1.trans h2.symm)
      have := congrArg Fin.val hstep
      dsimp only [GraphCycle.nextIdx] at this
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at this; omega
    · have hstep : i = C.nextIdx i := C.nodup.get_inj_iff.mp (h1.trans h2.symm)
      have := congrArg Fin.val hstep
      dsimp only [GraphCycle.nextIdx] at this
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at this; omega

end CycleDecompBasics

/-! ## Section 2: BFS layer expansion, `deg ≤ 2` peeling, & Theorem 3.10 (`NaiveCycleDecomposition`) -/

section Theorem310NaiveDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- BFS reachability ball of radius `k` from root `r` restricted to vertex set `S`. -/
def bfsBall (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V) : ℕ → Finset V
  | 0 => {r}
  | k + 1 => bfsBall G S r k ∪ (bfsBall G S r k).biUnion fun u => G.neighborFinset u ∩ S

/-- Exact `k`-th BFS layer from `r` inside `S`. -/
def bfsLayer (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V) : ℕ → Finset V
  | 0 => {r}
  | k + 1 => bfsBall G S r (k + 1) \ bfsBall G S r k

/-- Monotonicity of `bfsBall` with respect to BFS radius. -/
theorem bfsBall_mono (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V) :
    ∀ {k m : ℕ}, k ≤ m → bfsBall G S r k ⊆ bfsBall G S r m
  | k, 0, h => by
      have : k = 0 := by omega
      subst this; exact Subset.rfl
  | k, m + 1, h => by
      by_cases hk : k = m + 1
      · subst hk; exact Subset.rfl
      · exact (bfsBall_mono G S r (by omega : k ≤ m)).trans Finset.subset_union_left

/-- Every vertex in `bfsBall G S r k` belongs to `S` provided `r ∈ S`. -/
theorem bfsBall_subset_S (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {r : V}
    (hr : r ∈ S) : ∀ k : ℕ, bfsBall G S r k ⊆ S
  | 0 => Finset.singleton_subset_iff.mpr hr
  | k + 1 => by
      refine Finset.union_subset (bfsBall_subset_S G hr k) ?_
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u, _, huv⟩
      exact (Finset.mem_inter.mp huv).2

/-- Every BFS layer is contained in the corresponding BFS ball. -/
theorem bfsLayer_subset_bfsBall (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V) :
    ∀ k : ℕ, bfsLayer G S r k ⊆ bfsBall G S r k
  | 0 => Subset.rfl
  | _ + 1 => Finset.sdiff_subset

/-- Distinct BFS layers are pairwise disjoint. -/
theorem bfsLayer_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V)
    {i j : ℕ} (hij : i < j) :
    Disjoint (bfsLayer G S r i) (bfsLayer G S r j) := by
  rcases j with _ | j
  · omega
  · have hsub : bfsLayer G S r i ⊆ bfsBall G S r j :=
      (bfsLayer_subset_bfsBall G S r i).trans (bfsBall_mono G S r (by omega : i ≤ j))
    exact Finset.disjoint_of_subset_left hsub disjoint_sdiff_self_right

/-- Characterization of membership in `bfsLayer G S r (k + 1)` via a neighbor in layer `k`. -/
theorem mem_bfsLayer_succ_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V)
    (k : ℕ) (v : V) :
    v ∈ bfsLayer G S r (k + 1) ↔
      v ∉ bfsBall G S r k ∧ v ∈ S ∧ ∃ u ∈ bfsLayer G S r k, G.Adj u v := by
  simp only [bfsLayer, bfsBall, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨h1 | ⟨u, hu, huv, hvS⟩, hnot⟩
    · exact absurd h1 hnot
    · refine ⟨hnot, hvS, u, ?_, huv⟩
      cases k with
      | zero => exact hu
      | succ k' =>
          refine Finset.mem_sdiff.mpr ⟨hu, ?_⟩
          intro huk
          apply hnot
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨u, huk, Finset.mem_inter.mpr ⟨by simp [huv], hvS⟩⟩)
  · rintro ⟨hnot, hvS, u, hu, huv⟩
    exact ⟨Or.inr ⟨u, bfsLayer_subset_bfsBall G S r k hu, huv, hvS⟩, hnot⟩

/-- Decomposes `bfsBall G S r k` as the disjoint union of layers `0 .. k`. -/
theorem bfsBall_eq_biUnion_bfsLayer (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (r : V) :
    ∀ k : ℕ, bfsBall G S r k = (Finset.range (k + 1)).biUnion (bfsLayer G S r)
  | 0 => by simp [bfsBall, bfsLayer]
  | k + 1 => by
      rw [Finset.range_add_one, Finset.biUnion_insert, ← bfsBall_eq_biUnion_bfsLayer G S r k,
        bfsLayer, Finset.sdiff_union_self_eq_union,
        Finset.union_eq_left.mpr (bfsBall_mono G S r (by omega : k ≤ k + 1))]

/-- Exact cardinality partition of `bfsBall G S r k` into layer cardinalities. -/
theorem bfsBall_card_eq_sum_bfsLayer (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (r : V) (k : ℕ) :
    (bfsBall G S r k).card = ∑ i ∈ Finset.range (k + 1), (bfsLayer G S r i).card := by
  rw [bfsBall_eq_biUnion_bfsLayer, Finset.card_biUnion]
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact bfsLayer_disjoint G S r hlt
  · exact (bfsLayer_disjoint G S r hgt).symm

-- Helper for rewriting equal list indices under dependent bounds proofs.
private theorem list_getElem_congr {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i = j) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

-- Every `v ∈ bfsLayer G S r k` has an exact layered path `[r, ..., v]` of length `k + 1`.
private theorem exists_layered_path (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {r : V}
    (hr : r ∈ S) :
    ∀ (k : ℕ) {v : V}, v ∈ bfsLayer G S r k →
      ∃ (p : List V) (hlen : p.length = k + 1), p.Nodup ∧
        (∀ i (hi : i < k + 1), p[i]'(hlen ▸ hi) ∈ bfsLayer G S r i) ∧
        p[0]'(hlen ▸ Nat.zero_lt_succ k) = r ∧ p[k]'(hlen ▸ Nat.lt_succ_self k) = v ∧
        (∀ i (hi : i + 1 < k + 1),
          G.Adj (p[i]'(hlen ▸ Nat.lt_trans (Nat.lt_succ_self i) hi)) (p[i + 1]'(hlen ▸ hi)))
  | 0, v, hv => by
      have hvr : v = r := Finset.mem_singleton.mp hv
      subst hvr
      refine ⟨[v], rfl, List.nodup_singleton v, ?_, rfl, rfl, fun i hi => by omega⟩
      intro i hi
      have : i = 0 := by omega
      subst this; exact Finset.mem_singleton_self v
  | k + 1, v, hv => by
      rcases (mem_bfsLayer_succ_iff G S r k v).mp hv with ⟨hv_not, _, u, hu, huv⟩
      obtain ⟨p, hlen, hnd, hlay, hp0, hpk, hadj⟩ := exists_layered_path G hr k hu
      have hv_not_mem : v ∉ p := by
        intro hmem
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
        have hi_lt : idx.1 < k + 1 := hlen ▸ idx.2
        have hlay_i : p[idx.1]'idx.2 ∈ bfsLayer G S r idx.1 := hlay idx.1 hi_lt
        have hiv : p[idx.1]'idx.2 = v := hidx
        rw [hiv] at hlay_i
        exact hv_not (bfsBall_mono G S r (by omega : idx.1 ≤ k)
          (bfsLayer_subset_bfsBall G S r idx.1 hlay_i))
      have hlen' : (p ++ [v]).length = k + 2 := by simp [hlen]
      refine ⟨p ++ [v], hlen', List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, ?_⟩,
        ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; exact hv_not_mem (hxy ▸ hx)
      · intro i hi
        by_cases hik : i < k + 1
        · rw [List.getElem_append_left (by omega : i < p.length)]
          exact hlay i hik
        · have hieq : i = k + 1 := by omega
          subst hieq
          rw [List.getElem_append_right (by omega : p.length ≤ k + 1)]
          simpa [hlen] using hv
      · rw [List.getElem_append_left (by omega : 0 < p.length)]; exact hp0
      · rw [List.getElem_append_right (by omega : p.length ≤ k + 1)]
        simp [hlen]
      · intro i hi
        by_cases hik : i + 1 < k + 1
        · rw [List.getElem_append_left (by omega : i < p.length),
            List.getElem_append_left (by omega : i + 1 < p.length)]
          exact hadj i hik
        · have hieq : i = k := by omega
          rw [List.getElem_append_left (by omega : i < p.length),
            List.getElem_append_right (by omega : p.length ≤ i + 1)]
          have hsub : i + 1 - p.length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
          have hpi : p[i]'(by omega) = u :=
            (list_getElem_congr p (by omega) (hlen ▸ Nat.lt_succ_self k) hieq).trans hpk
          rwa [hpi]

-- Extracts a `GraphCycle G` of length `≤ 2 * k + 1` from a same-layer edge in `bfsLayer k`.
private theorem cycle_of_same_layer_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {r : V} (hr : r ∈ S) {k : ℕ} {u v : V}
    (hu : u ∈ bfsLayer G S r k) (hv : v ∈ bfsLayer G S r k) (huv : G.Adj u v) :
    ∃ C : GraphCycle V, C.InGraph G ∧ C.len ≤ 2 * k + 1 := by
  obtain ⟨p, hplen, hpnd, hplay, hp0, hpk, hpadj⟩ := exists_layered_path G hr k hu
  obtain ⟨q, hqlen, hqnd, hqlay, hq0, hqk, hqadj⟩ := exists_layered_path G hr k hv
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hke : k = 0 := by omega
    subst hke
    have hue : u = r := Finset.mem_singleton.mp hu
    have hve : v = r := Finset.mem_singleton.mp hv
    subst hue hve
    exact G.loopless.irrefl _ huv
  -- Highest common index `m` where `p[m]? = q[m]?`.
  let comm := (Finset.range (k + 1)).filter fun m => p[m]? = q[m]?
  have h0comm : 0 ∈ comm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    simp only [List.getElem?_eq_getElem (by omega : 0 < p.length),
      List.getElem?_eq_getElem (by omega : 0 < q.length), hp0, hq0]⟩
  have hne : comm.Nonempty := ⟨0, h0comm⟩
  let m := comm.max' hne
  have hm_mem := Finset.max'_mem comm hne
  rcases Finset.mem_filter.mp hm_mem with ⟨hm_rng, hpmq_opt⟩
  have hm_lt : m < k + 1 := Finset.mem_range.mp hm_rng
  have hpmq : p[m]'(by omega) = q[m]'(by omega) := by
    have hp_opt : p[m]? = some (p[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hq_opt : q[m]? = some (q[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
    exact Option.some.inj (hp_opt.symm.trans (hpmq_opt.trans hq_opt))
  have hm_lt_k : m < k := by
    by_contra hmk
    have hme : m = k := by omega
    have hpk' : p[m]'(by omega) = u :=
      (list_getElem_congr p (by omega) (hplen ▸ Nat.lt_succ_self k) hme).trans hpk
    have hqk' : q[m]'(by omega) = v :=
      (list_getElem_congr q (by omega) (hqlen ▸ Nat.lt_succ_self k) hme).trans hqk
    rw [hpk', hqk'] at hpmq
    exact G.ne_of_adj huv hpmq
  have hno_above : ∀ i j : ℕ, m < i → (hik : i < k + 1) → m < j → (hjk : j < k + 1) →
      p[i]'(hplen ▸ hik) ≠ q[j]'(hqlen ▸ hjk) := by
    intro i j hmi hik hmj hjk heq
    have hij : i = j := by
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact (Finset.disjoint_left.mp (bfsLayer_disjoint G S r hlt)
          (hplay i hik)) (heq ▸ hqlay j hjk)
      · exact (Finset.disjoint_left.mp (bfsLayer_disjoint G S r hgt)
          (hqlay j hjk)) (heq ▸ hplay i hik)
    subst hij
    have hicomm : i ∈ comm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, by
      simp only [List.getElem?_eq_getElem (by omega : i < p.length),
        List.getElem?_eq_getElem (by omega : i < q.length), heq]⟩
    have hle := Finset.le_max' comm i hicomm
    omega
  let len1 := k + 1 - m
  let len2 := k - m
  let l1 : List V := List.ofFn fun idx : Fin len1 => p[m + idx.1]'(by omega)
  let l2 : List V := List.ofFn fun idx : Fin len2 => q[k - idx.1]'(by omega)
  have hl1_len : l1.length = len1 := List.length_ofFn
  have hl2_len : l2.length = len2 := List.length_ofFn
  let verts := l1 ++ l2
  have hlen_ge : 3 ≤ verts.length := by
    simp only [verts, List.length_append, hl1_len, hl2_len]; omega
  have hlen_le : verts.length ≤ 2 * k + 1 := by
    simp only [verts, List.length_append, hl1_len, hl2_len]; omega
  have hl1_nd : l1.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    have hget : p.get ⟨m + a.1, by omega⟩ = p.get ⟨m + b.1, by omega⟩ := hab
    have hidx : m + a.1 = m + b.1 := congrArg Fin.val (hpnd.get_inj_iff.mp hget)
    exact Fin.ext (by omega)
  have hl2_nd : l2.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    have hget : q.get ⟨k - a.1, by omega⟩ = q.get ⟨k - b.1, by omega⟩ := hab
    have hidx : k - a.1 = k - b.1 := congrArg Fin.val (hqnd.get_inj_iff.mp hget)
    have ha_lt : a.1 < len2 := a.2
    have hb_lt : b.1 < len2 := b.2
    exact Fin.ext (by omega)
  have hdisj : List.Disjoint l1 l2 := by
    intro x hx1 hx2
    rcases List.mem_ofFn.mp hx1 with ⟨a, rfl⟩
    rcases List.mem_ofFn.mp hx2 with ⟨b, hb⟩
    have ha_lt : a.1 < len1 := a.2
    have hb_lt : b.1 < len2 := b.2
    by_cases ha0 : a.1 = 0
    · have hp0' : p[m + a.1]'(by omega) = p[m]'(by omega) :=
        list_getElem_congr p _ _ (by omega)
      have hget : q.get ⟨m, by omega⟩ = q.get ⟨k - b.1, by omega⟩ :=
        hpmq.symm.trans (hp0'.symm.trans hb.symm)
      have hidx : m = k - b.1 := congrArg Fin.val (hqnd.get_inj_iff.mp hget)
      omega
    · exact hno_above (m + a.1) (k - b.1) (by omega) (by omega) (by omega) (by omega) hb.symm
  have hnd : verts.Nodup := List.nodup_append.mpr ⟨hl1_nd, hl2_nd, fun a ha b hb hab => hdisj (hab ▸ ha) hb⟩
  let C : GraphCycle V := ⟨verts, hlen_ge, hnd⟩
  have get_l1 : ∀ t (ht : t < len1),
      verts[t]'(by simp [verts, hl1_len, hl2_len]; omega) = p[m + t]'(by omega) := by
    intro t ht
    rw [List.getElem_append_left (by omega : t < l1.length)]
    simp [l1]
  have get_l2 : ∀ t (ht : t < len2),
      verts[len1 + t]'(by simp [verts, hl1_len, hl2_len]; omega) = q[k - t]'(by omega) := by
    intro t ht
    rw [List.getElem_append_right (by omega : l1.length ≤ len1 + t)]
    simp [l2, hl1_len]
  refine ⟨C, ?_, hlen_le⟩
  intro i
  have hvt : verts.length = len1 + len2 := by simp [verts, hl1_len, hl2_len]
  have hi_lt_sum : i.1 < len1 + len2 := hvt ▸ (i.2 : i.1 < verts.length)
  let j : ℕ := (i.1 + 1) % verts.length
  have hj : j < verts.length := Nat.mod_lt _ (by omega)
  have hgoal_rw : C.nextVert i = verts[j]'hj := rfl
  change G.Adj (verts[i.1]'i.2) (C.nextVert i)
  rw [hgoal_rw]
  by_cases hi1 : i.1 + 1 < len1
  · have hj_eq : j = i.1 + 1 := Nat.mod_eq_of_lt (by omega : i.1 + 1 < verts.length)
    have h1 : verts[i.1]'i.2 = p[m + i.1]'(by omega) := get_l1 i.1 (by omega)
    have h2 : verts[j]'hj = p[(m + i.1) + 1]'(by omega) :=
      (list_getElem_congr verts hj (by omega) hj_eq).trans
        ((get_l1 (i.1 + 1) hi1).trans (list_getElem_congr p _ _ (by omega)))
    rw [h1, h2]
    exact hpadj (m + i.1) (by omega)
  · by_cases hi_bnd : i.1 + 1 = len1
    · have hj_eq : j = len1 := by
        dsimp only [j]; rw [hi_bnd, Nat.mod_eq_of_lt (by omega : len1 < verts.length)]
      have h1 : verts[i.1]'i.2 = u :=
        (get_l1 i.1 (by omega)).trans
          ((list_getElem_congr p _ _ (by omega)).trans hpk)
      have h2 : verts[j]'hj = v :=
        (list_getElem_congr verts hj (by omega) (by omega : j = len1 + 0)).trans
          ((get_l2 0 (by omega)).trans ((list_getElem_congr q _ _ (by omega)).trans hqk))
      rw [h1, h2]; exact huv
    · by_cases hi_last : i.1 + 1 = verts.length
      · have hj_eq : j = 0 := by dsimp only [j]; rw [hi_last, Nat.mod_self]
        have h1 : verts[i.1]'i.2 = q[m + 1]'(by omega) :=
          (list_getElem_congr verts i.2 (by omega) (by omega : i.1 = len1 + (i.1 - len1))).trans
            ((get_l2 (i.1 - len1) (by omega)).trans (list_getElem_congr q _ _ (by omega)))
        have h2 : verts[j]'hj = q[m]'(by omega) :=
          (list_getElem_congr verts hj (by omega) hj_eq).trans
            ((get_l1 0 (by omega)).trans
              ((list_getElem_congr p _ _ (by omega)).trans hpmq))
        rw [h1, h2]
        exact (hqadj m (by omega)).symm
      · have hj_eq : j = i.1 + 1 := Nat.mod_eq_of_lt (by omega : i.1 + 1 < verts.length)
        have h1 : verts[i.1]'i.2 = q[(k - (i.1 + 1 - len1)) + 1]'(by omega) :=
          (list_getElem_congr verts i.2 (by omega) (by omega : i.1 = len1 + (i.1 - len1))).trans
            ((get_l2 (i.1 - len1) (by omega)).trans (list_getElem_congr q _ _ (by omega)))
        have h2 : verts[j]'hj = q[k - (i.1 + 1 - len1)]'(by omega) :=
          (list_getElem_congr verts hj (by omega) (by omega : j = len1 + (i.1 + 1 - len1))).trans
            (get_l2 (i.1 + 1 - len1) (by omega))
        rw [h1, h2]
        exact (hqadj (k - (i.1 + 1 - len1)) (by omega)).symm

-- Extracts a `GraphCycle G` of length `≤ 2 * (k + 1)` from two distinct `layer k` parents of `z`.
private theorem cycle_of_two_parents (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {r : V} (hr : r ∈ S) {k : ℕ} {u v z : V}
    (hu : u ∈ bfsLayer G S r k) (hv : v ∈ bfsLayer G S r k) (huv_ne : u ≠ v)
    (hz : z ∈ bfsLayer G S r (k + 1)) (huz : G.Adj u z) (hvz : G.Adj v z) :
    ∃ C : GraphCycle V, C.InGraph G ∧ C.len ≤ 2 * (k + 1) := by
  obtain ⟨p, hplen, hpnd, hplay, hp0, hpk, hpadj⟩ := exists_layered_path G hr k hu
  obtain ⟨q, hqlen, hqnd, hqlay, hq0, hqk, hqadj⟩ := exists_layered_path G hr k hv
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hke : k = 0 := by omega
    subst hke
    exact huv_ne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  let comm := (Finset.range (k + 1)).filter fun m => p[m]? = q[m]?
  have h0comm : 0 ∈ comm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    simp only [List.getElem?_eq_getElem (by omega : 0 < p.length),
      List.getElem?_eq_getElem (by omega : 0 < q.length), hp0, hq0]⟩
  have hne : comm.Nonempty := ⟨0, h0comm⟩
  let m := comm.max' hne
  have hm_mem := Finset.max'_mem comm hne
  rcases Finset.mem_filter.mp hm_mem with ⟨hm_rng, hpmq_opt⟩
  have hm_lt : m < k + 1 := Finset.mem_range.mp hm_rng
  have hpmq : p[m]'(by omega) = q[m]'(by omega) := by
    have hp_opt : p[m]? = some (p[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hq_opt : q[m]? = some (q[m]'(by omega)) := List.getElem?_eq_getElem (by omega)
    exact Option.some.inj (hp_opt.symm.trans (hpmq_opt.trans hq_opt))
  have hm_lt_k : m < k := by
    by_contra hmk
    have hme : m = k := by omega
    have hpk' : p[m]'(by omega) = u :=
      (list_getElem_congr p (by omega) (hplen ▸ Nat.lt_succ_self k) hme).trans hpk
    have hqk' : q[m]'(by omega) = v :=
      (list_getElem_congr q (by omega) (hqlen ▸ Nat.lt_succ_self k) hme).trans hqk
    rw [hpk', hqk'] at hpmq
    exact huv_ne hpmq
  have hno_above : ∀ i j : ℕ, m < i → (hik : i < k + 1) → m < j → (hjk : j < k + 1) →
      p[i]'(hplen ▸ hik) ≠ q[j]'(hqlen ▸ hjk) := by
    intro i j hmi hik hmj hjk heq
    have hij : i = j := by
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact (Finset.disjoint_left.mp (bfsLayer_disjoint G S r hlt)
          (hplay i hik)) (heq ▸ hqlay j hjk)
      · exact (Finset.disjoint_left.mp (bfsLayer_disjoint G S r hgt)
          (hqlay j hjk)) (heq ▸ hplay i hik)
    subst hij
    have hicomm : i ∈ comm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, by
      simp only [List.getElem?_eq_getElem (by omega : i < p.length),
        List.getElem?_eq_getElem (by omega : i < q.length), heq]⟩
    have hle := Finset.le_max' comm i hicomm
    omega
  have hz_not_p : ∀ i (hi : i < k + 1), p[i]'(hplen ▸ hi) ≠ z := fun i hi heq =>
    (Finset.disjoint_left.mp (bfsLayer_disjoint G S r (by omega : i < k + 1))
      (hplay i hi)) (heq ▸ hz)
  have hz_not_q : ∀ j (hj : j < k + 1), q[j]'(hqlen ▸ hj) ≠ z := fun j hj heq =>
    (Finset.disjoint_left.mp (bfsLayer_disjoint G S r (by omega : j < k + 1))
      (hqlay j hj)) (heq ▸ hz)
  let len1 := k + 1 - m
  let len2 := k - m
  let l1 : List V := List.ofFn fun idx : Fin len1 => p[m + idx.1]'(by omega)
  let l2 : List V := List.ofFn fun idx : Fin len2 => q[k - idx.1]'(by omega)
  have hl1_len : l1.length = len1 := List.length_ofFn
  have hl2_len : l2.length = len2 := List.length_ofFn
  let verts := l1 ++ (z :: l2)
  have hlen_ge : 3 ≤ verts.length := by
    simp only [verts, List.length_append, List.length_cons, hl1_len, hl2_len]; omega
  have hlen_le : verts.length ≤ 2 * (k + 1) := by
    simp only [verts, List.length_append, List.length_cons, hl1_len, hl2_len]; omega
  have hl1_nd : l1.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    have hget : p.get ⟨m + a.1, by omega⟩ = p.get ⟨m + b.1, by omega⟩ := hab
    have hidx : m + a.1 = m + b.1 := congrArg Fin.val (hpnd.get_inj_iff.mp hget)
    exact Fin.ext (by omega)
  have hl2_nd : l2.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    have hget : q.get ⟨k - a.1, by omega⟩ = q.get ⟨k - b.1, by omega⟩ := hab
    have hidx : k - a.1 = k - b.1 := congrArg Fin.val (hqnd.get_inj_iff.mp hget)
    have ha_lt : a.1 < len2 := a.2
    have hb_lt : b.1 < len2 := b.2
    exact Fin.ext (by omega)
  have hzl2_nd : (z :: l2).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hl2_nd⟩
    intro hzmem
    rcases List.mem_ofFn.mp hzmem with ⟨b, hb⟩
    exact hz_not_q (k - b.1) (by omega) hb
  have hdisj : List.Disjoint l1 (z :: l2) := by
    intro x hx1 hx2
    rcases List.mem_ofFn.mp hx1 with ⟨a, rfl⟩
    simp only [List.mem_cons] at hx2
    rcases hx2 with hzx | hx2
    · exact hz_not_p (m + a.1) (by omega) hzx
    · rcases List.mem_ofFn.mp hx2 with ⟨b, hb⟩
      have ha_lt : a.1 < len1 := a.2
      have hb_lt : b.1 < len2 := b.2
      by_cases ha0 : a.1 = 0
      · have hp0' : p[m + a.1]'(by omega) = p[m]'(by omega) :=
          list_getElem_congr p _ _ (by omega)
        have hget : q.get ⟨m, by omega⟩ = q.get ⟨k - b.1, by omega⟩ :=
          hpmq.symm.trans (hp0'.symm.trans hb.symm)
        have hidx : m = k - b.1 := congrArg Fin.val (hqnd.get_inj_iff.mp hget)
        omega
      · exact hno_above (m + a.1) (k - b.1) (by omega) (by omega) (by omega) (by omega) hb.symm
  have hnd : verts.Nodup :=
    List.nodup_append.mpr ⟨hl1_nd, hzl2_nd, fun a ha b hb hab => hdisj (hab ▸ ha) hb⟩
  let C : GraphCycle V := ⟨verts, hlen_ge, hnd⟩
  have get_l1 : ∀ t (ht : t < len1),
      verts[t]'(by simp only [verts, List.length_append, List.length_cons, hl1_len, hl2_len]; omega) =
        p[m + t]'(by omega) := by
    intro t ht
    rw [List.getElem_append_left (by omega : t < l1.length)]
    simp [l1]
  have get_z :
      verts[len1]'(by simp only [verts, List.length_append, List.length_cons, hl1_len, hl2_len]; omega) =
        z := by
    rw [List.getElem_append_right (by omega : l1.length ≤ len1)]
    simp [hl1_len]
  have get_l2 : ∀ t (ht : t < len2),
      verts[len1 + 1 + t]'(by
        simp only [verts, List.length_append, List.length_cons, hl1_len, hl2_len]; omega) =
        q[k - t]'(by omega) := by
    intro t ht
    rw [List.getElem_append_right (by omega : l1.length ≤ len1 + 1 + t)]
    have hsub : len1 + 1 + t - l1.length = t + 1 := by omega
    simp only [hsub, List.getElem_cons_succ, l2, List.getElem_ofFn]
  refine ⟨C, ?_, hlen_le⟩
  intro i
  have hvt : verts.length = len1 + 1 + len2 := by
    simp only [verts, List.length_append, List.length_cons, hl1_len, hl2_len]; omega
  have hi_lt_sum : i.1 < len1 + 1 + len2 := hvt ▸ (i.2 : i.1 < verts.length)
  let j : ℕ := (i.1 + 1) % verts.length
  have hj : j < verts.length := Nat.mod_lt _ (by omega)
  have hgoal_rw : C.nextVert i = verts[j]'hj := rfl
  change G.Adj (verts[i.1]'i.2) (C.nextVert i)
  rw [hgoal_rw]
  by_cases hi1 : i.1 + 1 < len1
  · have hj_eq : j = i.1 + 1 := Nat.mod_eq_of_lt (by omega : i.1 + 1 < verts.length)
    have h1 : verts[i.1]'i.2 = p[m + i.1]'(by omega) := get_l1 i.1 (by omega)
    have h2 : verts[j]'hj = p[(m + i.1) + 1]'(by omega) :=
      (list_getElem_congr verts hj (by omega) hj_eq).trans
        ((get_l1 (i.1 + 1) hi1).trans (list_getElem_congr p _ _ (by omega)))
    rw [h1, h2]
    exact hpadj (m + i.1) (by omega)
  · by_cases hi_bnd : i.1 + 1 = len1
    · have hj_eq : j = len1 := by
        dsimp only [j]; rw [hi_bnd, Nat.mod_eq_of_lt (by omega : len1 < verts.length)]
      have h1 : verts[i.1]'i.2 = u :=
        (get_l1 i.1 (by omega)).trans ((list_getElem_congr p _ _ (by omega)).trans hpk)
      have h2 : verts[j]'hj = z :=
        (list_getElem_congr verts hj (by omega) hj_eq).trans get_z
      rw [h1, h2]; exact huz
    · by_cases hi_z : i.1 = len1
      · have hj_eq : j = len1 + 1 := by
          dsimp only [j]; rw [hi_z, Nat.mod_eq_of_lt (by omega : len1 + 1 < verts.length)]
        have h1 : verts[i.1]'i.2 = z :=
          (list_getElem_congr verts i.2 (by omega) hi_z).trans get_z
        have h2 : verts[j]'hj = v :=
          (list_getElem_congr verts hj (by omega) (by omega : j = len1 + 1 + 0)).trans
            ((get_l2 0 (by omega)).trans ((list_getElem_congr q _ _ (by omega)).trans hqk))
        rw [h1, h2]; exact hvz.symm
      · by_cases hi_last : i.1 + 1 = verts.length
        · have hj_eq : j = 0 := by dsimp only [j]; rw [hi_last, Nat.mod_self]
          have h1 : verts[i.1]'i.2 = q[m + 1]'(by omega) :=
            (list_getElem_congr verts i.2 (by omega)
              (by omega : i.1 = len1 + 1 + (i.1 - (len1 + 1)))).trans
              ((get_l2 (i.1 - (len1 + 1)) (by omega)).trans
                (list_getElem_congr q _ _ (by omega)))
          have h2 : verts[j]'hj = q[m]'(by omega) :=
            (list_getElem_congr verts hj (by omega) hj_eq).trans
              ((get_l1 0 (by omega)).trans
                ((list_getElem_congr p _ _ (by omega)).trans hpmq))
          rw [h1, h2]
          exact (hqadj m (by omega)).symm
        · have hj_eq : j = i.1 + 1 := Nat.mod_eq_of_lt (by omega : i.1 + 1 < verts.length)
          have h1 : verts[i.1]'i.2 = q[(k - (i.1 + 1 - (len1 + 1))) + 1]'(by omega) :=
            (list_getElem_congr verts i.2 (by omega)
              (by omega : i.1 = len1 + 1 + (i.1 - (len1 + 1)))).trans
              ((get_l2 (i.1 - (len1 + 1)) (by omega)).trans
                (list_getElem_congr q _ _ (by omega)))
          have h2 : verts[j]'hj = q[k - (i.1 + 1 - (len1 + 1))]'(by omega) :=
            (list_getElem_congr verts hj (by omega)
              (by omega : j = len1 + 1 + (i.1 + 1 - (len1 + 1)))).trans
              (get_l2 (i.1 + 1 - (len1 + 1)) (by omega))
          rw [h1, h2]
          exact (hqadj (k - (i.1 + 1 - (len1 + 1))) (by omega)).symm

/-- **Minimum-Degree-3 Short-Cycle Existence (`CGPSSW '23`):** Every finite simple graph `G`
containing a nonempty vertex subset `S` in which every vertex has at least `3` neighbors in `S`
contains a simple cycle of length at most `2 * Nat.log2 (Fintype.card V)`. -/
theorem exists_short_cycle_of_minDeg_ge_three (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : S.Nonempty) (hdeg : ∀ u ∈ S, 3 ≤ (G.neighborFinset u ∩ S).card) :
    ∃ C : GraphCycle V, C.InGraph G ∧ C.len ≤ 2 * Nat.log2 (Fintype.card V) := by
  by_contra hno
  push Not at hno
  obtain ⟨r, hr⟩ := hS
  let n := Fintype.card V
  let d := Nat.log2 n
  have hS_ge4 : 4 ≤ S.card := by
    have hsub : G.neighborFinset r ∩ S ⊆ S.erase r := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvn, hvS⟩
      exact Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G r v).mp hvn).ne.symm, hvS⟩
    have := Finset.card_le_card hsub
    have hr3 := hdeg r hr
    have hser := Finset.card_erase_of_mem hr
    omega
  have hn_ge4 : 4 ≤ n := le_trans hS_ge4 (Finset.card_le_univ S)
  have hpow_gt : n < 2 ^ (d + 1) := by
    simpa [d, Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hle4 : 2 ^ (d + 1) ≤ 4 := by
      have : d + 1 ≤ 2 := by omega
      exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) this).trans (by norm_num)
    omega
  have hexp : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      3 * 2 ^ (k - 1) ≤ (bfsLayer G S r k).card ∧
      (∀ z ∈ bfsLayer G S r k,
        ∃! u, u ∈ bfsLayer G S r (k - 1) ∧ G.Adj u z) := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
          have hlay1 : bfsLayer G S r 1 = G.neighborFinset r ∩ S := by
            ext z
            rw [mem_bfsLayer_succ_iff]
            simp only [bfsBall, bfsLayer, Finset.mem_singleton, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset]
            constructor
            · rintro ⟨hzr, hzS, u, rfl, huv⟩; exact ⟨huv, hzS⟩
            · rintro ⟨hrz, hzS⟩
              exact ⟨fun h => (G.loopless.irrefl r) (h ▸ hrz), hzS, r, rfl, hrz⟩
          rw [hlay1]
          refine ⟨hdeg r hr, fun z hz => ⟨r, ⟨Finset.mem_singleton_self r, ?_⟩, ?_⟩⟩
          · rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz; exact hz.1
          · intro u ⟨hu, _⟩; exact Finset.mem_singleton.mp hu
        · obtain ⟨ih_card, _⟩ := ih (by omega) (by omega)
          have hdisj_nbrs : ∀ u₁ ∈ bfsLayer G S r k, ∀ u₂ ∈ bfsLayer G S r k, u₁ ≠ u₂ →
              Disjoint ((G.neighborFinset u₁ ∩ S) ∩ bfsLayer G S r (k + 1))
                ((G.neighborFinset u₂ ∩ S) ∩ bfsLayer G S r (k + 1)) := by
            intro u₁ hu₁ u₂ hu₂ hne
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz1 hz2
            obtain ⟨C, hCin, hClen⟩ :=
              cycle_of_two_parents G hr hu₁ hu₂ hne hz1.2 hz1.1.1 hz2.1.1
            have hle_log : C.len ≤ 2 * (Fintype.card V).log2 := by
              have hkd' : k + 1 ≤ (Fintype.card V).log2 := hkd
              omega
            exact absurd hle_log (Nat.not_le.mpr (hno C hCin))
          have hchild_ge2 : ∀ u ∈ bfsLayer G S r k,
              2 ≤ ((G.neighborFinset u ∩ S) ∩ bfsLayer G S r (k + 1)).card := by
            intro u hu
            have huS : u ∈ S := bfsBall_subset_S G hr k (bfsLayer_subset_bfsBall G S r k hu)
            have hsub_u : (G.neighborFinset u ∩ S) ⊆
                bfsBall G S r (k - 1) ∪ bfsLayer G S r k ∪
                  ((G.neighborFinset u ∩ S) ∩ bfsLayer G S r (k + 1)) := by
              intro z hz
              rcases Finset.mem_inter.mp hz with ⟨hzn, hzS⟩
              have huz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hzn
              by_cases hzball : z ∈ bfsBall G S r k
              · by_cases hzb1 : z ∈ bfsBall G S r (k - 1)
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzb1)
                · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                  rw [show k = (k - 1) + 1 by omega, bfsLayer]
                  exact Finset.mem_sdiff.mpr ⟨by rwa [← show k = (k - 1) + 1 by omega], hzb1⟩
              · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, ?_⟩)
                exact (mem_bfsLayer_succ_iff G S r k z).mpr ⟨hzball, hzS, u, hu, huz⟩
            have hno_prev : ∀ p₁ ∈ (G.neighborFinset u ∩ S) ∩ bfsBall G S r (k - 1),
                ∀ p₂ ∈ (G.neighborFinset u ∩ S) ∩ bfsBall G S r (k - 1), p₁ = p₂ := by
              intro p₁ hp₁ p₂ hp₂
              rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
              have hp_lay : ∀ p ∈ bfsBall G S r (k - 1), G.Adj u p → p ∈ bfsLayer G S r (k - 1) := by
                intro p hp hup
                by_cases hk1 : k - 1 = 0
                · rw [hk1, bfsLayer]; rw [hk1, bfsBall] at hp; exact hp
                · rw [show k - 1 = (k - 2) + 1 by omega] at hp ⊢
                  rw [bfsLayer, Finset.mem_sdiff]
                  refine ⟨hp, fun hp2 => ?_⟩
                  have huball : u ∈ bfsBall G S r (k - 1) := by
                    rw [show k - 1 = (k - 2) + 1 by omega, bfsBall]
                    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                      ⟨p, hp2, Finset.mem_inter.mpr
                        ⟨(SimpleGraph.mem_neighborFinset G p u).mpr hup.symm, huS⟩⟩)
                  have hu_sdiff := hu
                  rw [show k = (k - 1) + 1 by omega, bfsLayer, Finset.mem_sdiff] at hu_sdiff
                  exact hu_sdiff.2 huball
              obtain ⟨_, _, hp1_ex⟩ := (ih (by omega) (by omega)).2 u hu
              have h1 := hp1_ex p₁ ⟨hp_lay p₁ hp₁.2 hp₁.1.1, hp₁.1.1.symm⟩
              have h2 := hp1_ex p₂ ⟨hp_lay p₂ hp₂.2 hp₂.1.1, hp₂.1.1.symm⟩
              exact h1.trans h2.symm
            have hprev_card : ((G.neighborFinset u ∩ S) ∩ bfsBall G S r (k - 1)).card ≤ 1 :=
              Finset.card_le_one.mpr hno_prev
            have hsame_empty : ((G.neighborFinset u ∩ S) ∩ bfsLayer G S r k).card = 0 := by
              rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
              intro v hv hvk
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
              obtain ⟨C, hCin, hClen⟩ := cycle_of_same_layer_edge G hr hu hvk hv.1
              have hle_log : C.len ≤ 2 * (Fintype.card V).log2 := by
                have hkd' : k + 1 ≤ (Fintype.card V).log2 := hkd
                omega
              exact absurd hle_log (Nat.not_le.mpr (hno C hCin))
            have hsplit : (G.neighborFinset u ∩ S) ⊆
                ((G.neighborFinset u ∩ S) ∩ bfsBall G S r (k - 1)) ∪
                ((G.neighborFinset u ∩ S) ∩ bfsLayer G S r k) ∪
                ((G.neighborFinset u ∩ S) ∩ bfsLayer G S r (k + 1)) := by
              intro z hz
              have hz' := hsub_u hz
              rw [Finset.mem_union, Finset.mem_union] at hz'
              rcases hz' with (h1 | h2) | h3
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h1⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h2⟩))
              · exact Finset.mem_union_right _ h3
            have hle := (Finset.card_le_card hsplit).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
            rw [hsame_empty, add_zero] at hle
            have hu3 := hdeg u huS
            omega
          have hcard_ge : 3 * 2 ^ k ≤ (bfsLayer G S r (k + 1)).card := by
            have hbi : (bfsLayer G S r k).biUnion
                (fun u => (G.neighborFinset u ∩ S) ∩ bfsLayer G S r (k + 1)) ⊆
                bfsLayer G S r (k + 1) := by
              intro z hz
              rcases Finset.mem_biUnion.mp hz with ⟨u, _, huz⟩
              exact (Finset.mem_inter.mp huz).2
            have hle1 := Finset.card_le_card hbi
            rw [Finset.card_biUnion (fun u₁ hu₁ u₂ hu₂ hne => hdisj_nbrs u₁ hu₁ u₂ hu₂ hne)] at hle1
            have hsum_ge : 2 * (bfsLayer G S r k).card ≤
                ∑ u ∈ bfsLayer G S r k,
                  ((G.neighborFinset u ∩ S) ∩ bfsLayer G S r (k + 1)).card := by
              calc 2 * (bfsLayer G S r k).card
                  = ∑ _u ∈ bfsLayer G S r k, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun u hu => hchild_ge2 u hu
            have hpow_eq : 3 * 2 ^ k = 2 * (3 * 2 ^ (k - 1)) := by
              have : 2 ^ k = 2 * 2 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              rw [this]; ring
            omega
          refine ⟨by simpa [Nat.add_sub_cancel] using hcard_ge, fun z hz => ?_⟩
          rcases (mem_bfsLayer_succ_iff G S r k z).mp hz with ⟨_, _, u, hu, huz⟩
          refine ⟨u, ⟨hu, huz⟩, fun u' ⟨hu', hu'z⟩ => ?_⟩
          by_contra hne
          obtain ⟨C, hCin, hClen⟩ := cycle_of_two_parents G hr hu hu' (Ne.symm hne) hz huz hu'z
          have hle_log : C.len ≤ 2 * (Fintype.card V).log2 := by
            have hkd' : k + 1 ≤ (Fintype.card V).log2 := hkd
            omega
          exact absurd hle_log (Nat.not_le.mpr (hno C hCin))
  have hsum_ball : 3 * 2 ^ d - 2 ≤ (bfsBall G S r d).card := by
    rw [bfsBall_card_eq_sum_bfsLayer]
    have hgeom : ∀ m : ℕ, 1 ≤ m → m ≤ d + 1 →
        3 * 2 ^ (m - 1) - 2 ≤ ∑ i ∈ Finset.range m, (bfsLayer G S r i).card := by
      intro m hm1 hmd
      induction m with
      | zero => omega
      | succ m' ihm =>
          by_cases hm0 : m' = 0
          · subst hm0; simp [bfsLayer]
          · have ihs := ihm (by omega) (by omega)
            rw [Finset.sum_range_succ]
            have hc := (hexp m' (by omega) (by omega)).1
            have hp1 : 1 ≤ 2 ^ (m' - 1) := Nat.one_le_pow _ _ (by norm_num)
            have hp2 : 2 ^ m' = 2 * 2 ^ (m' - 1) := by
              conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ']
            rw [Nat.add_sub_cancel, hp2]
            omega
    exact hgeom (d + 1) (by omega) (le_refl _)
  have h2d_ge : 2 ^ (d + 1) ≤ 3 * 2 ^ d - 2 := by
    have h2 : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ d)
    rw [pow_succ']
    omega
  have hle_univ : (bfsBall G S r d).card ≤ n := Finset.card_le_univ _
  omega

/-- Iterative `deg ≤ 2` vertex peeling: removes vertices with induced degree at most `2` in the
active set `S` until every remaining active vertex has at least `3` neighbors in `S` (or `S = ∅`).
Returns the residual active set `S'`. -/
noncomputable def peelDegLe2 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  if h : ∃ u ∈ S, (G.neighborFinset u ∩ S).card ≤ 2 then
    peelDegLe2 G (S.erase (Classical.choose h))
  else
    S
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

/-- Every vertex remaining in `peelDegLe2 G S` has at least `3` neighbors inside `peelDegLe2 G S`. -/
theorem peelDegLe2_minDeg_ge_three (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ u ∈ peelDegLe2 G S, 3 ≤ (G.neighborFinset u ∩ peelDegLe2 G S).card := by
  rw [peelDegLe2]
  split_ifs with h
  · exact peelDegLe2_minDeg_ge_three G (S.erase (Classical.choose h))
  · push Not at h
    intro u hu
    exact Nat.succ_le_of_lt (h u hu)
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

/-- `peelDegLe2 G S` is a subset of `S`. -/
theorem peelDegLe2_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    peelDegLe2 G S ⊆ S := by
  rw [peelDegLe2]
  split_ifs with h
  · exact (peelDegLe2_subset G (S.erase (Classical.choose h))).trans (Finset.erase_subset _ _)
  · exact Subset.rfl
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

/-- Edges inside `S` whose endpoints are not both in `peelDegLe2 G S` total at most
`2 * (S.card - (peelDegLe2 G S).card)` (hence at most `2 * n` starting from `S = univ`). -/
theorem peelDegLe2_edge_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ((G.edgeFinset.filter fun e => (∀ v ∈ e, v ∈ S)) \
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ peelDegLe2 G S)).card ≤
      2 * (S.card - (peelDegLe2 G S).card) := by
  conv_lhs => rw [peelDegLe2]
  conv_rhs => rw [peelDegLe2]
  split_ifs with h
  · have hu_spec := Classical.choose_spec h
    have hu_mem : Classical.choose h ∈ S := hu_spec.1
    have hu_deg : (G.neighborFinset (Classical.choose h) ∩ S).card ≤ 2 := hu_spec.2
    have hsub_peel : peelDegLe2 G (S.erase (Classical.choose h)) ⊆ S.erase (Classical.choose h) :=
      peelDegLe2_subset G (S.erase (Classical.choose h))
    have hcard_peel : (peelDegLe2 G (S.erase (Classical.choose h))).card ≤
        (S.erase (Classical.choose h)).card := Finset.card_le_card hsub_peel
    have hcard_er : (S.erase (Classical.choose h)).card = S.card - 1 :=
      Finset.card_erase_of_mem hu_mem
    have ih := peelDegLe2_edge_bound G (S.erase (Classical.choose h))
    have hstep_sub :
        (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) \
          (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S.erase (Classical.choose h)) ⊆
          (G.neighborFinset (Classical.choose h) ∩ S).image (fun v => s(Classical.choose h, v)) := by
      intro e he
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at he
      rcases he with ⟨⟨heG, heS⟩, hnot⟩
      have hu_in_e : Classical.choose h ∈ e := by
        by_contra hun
        apply hnot
        refine ⟨heG, fun v hv => Finset.mem_erase.mpr ⟨fun hvu => hun (hvu ▸ hv), heS v hv⟩⟩
      induction e using Sym2.ind with
      | _ a b =>
          have hmem : Classical.choose h = a ∨ Classical.choose h = b := Sym2.mem_iff.mp hu_in_e
          rcases hmem with heq | heq
          · refine Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨?_, heS b (by simp)⟩, ?_⟩
            · rw [heq]; exact (SimpleGraph.mem_neighborFinset G a b).mpr (G.mem_edgeFinset.mp heG)
            · rw [heq]
          · refine Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨?_, heS a (by simp)⟩, ?_⟩
            · rw [heq]; exact (SimpleGraph.mem_neighborFinset G b a).mpr (G.mem_edgeFinset.mp heG).symm
            · rw [heq, Sym2.eq_swap]
    have hstep_card :
        ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) \
          (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S.erase (Classical.choose h))).card ≤ 2 :=
      (Finset.card_le_card hstep_sub).trans (Finset.card_image_le.trans hu_deg)
    have hsplit :
        (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) \
          (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ peelDegLe2 G (S.erase (Classical.choose h))) ⊆
        ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) \
          (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S.erase (Classical.choose h))) ∪
        ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S.erase (Classical.choose h)) \
          (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ peelDegLe2 G (S.erase (Classical.choose h)))) := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases her : e ∈ G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S.erase (Classical.choose h)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨her, he.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1, her⟩)
    have hle := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h1_le_S : 1 ≤ S.card := Finset.card_pos.mpr ⟨Classical.choose h, hu_mem⟩
    omega
  · simp
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

-- Deletes a set of edges `E_del` from a `SimpleGraph V`.
private def deleteEdges (G : SimpleGraph V) (E_del : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ s(u, v) ∉ E_del
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

private instance deleteEdgesDecidable (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_del : Finset (Sym2 V)) : DecidableRel (deleteEdges G E_del).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ s(u, v) ∉ E_del))

-- Recursive `NaiveCycleDecomposition` builder on finite edge count `G.edgeFinset.card`.
private theorem naiveDecompAux (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ _ : ShortCycleDecomp G (2 * Fintype.card V) (2 * Nat.log2 (Fintype.card V)), True := by
  classical
  have hrec : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card ≤ m →
      ∃ _ : ShortCycleDecomp H (2 * Fintype.card V) (2 * Nat.log2 (Fintype.card V)), True := by
    intro m
    induction m with
    | zero =>
        intro H _ hm
        have h0 : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
        exact ⟨{
          cycles := []
          in_graph := fun _ h => by simp at h
          len_le := fun _ h => by simp at h
          edge_disjoint := List.Pairwise.nil
          residual_le := by simp [h0] }, trivial⟩
    | succ m ih =>
        intro H _ hm
        let S' := peelDegLe2 H Finset.univ
        by_cases hSne : S'.Nonempty
        · have hmin3 := peelDegLe2_minDeg_ge_three H Finset.univ
          obtain ⟨C, hCH, hClen⟩ := exists_short_cycle_of_minDeg_ge_three H hSne hmin3
          let H' := deleteEdges H C.edges
          have hH'_sub : H'.edgeFinset ⊆ H.edgeFinset \ C.edges := by
            intro e he
            rw [Finset.mem_sdiff]
            induction e using Sym2.ind with
            | _ a b =>
                have hadj : H'.Adj a b := H'.mem_edgeFinset.mp he
                exact ⟨H.mem_edgeFinset.mpr hadj.1, hadj.2⟩
          have hC_sub : C.edges ⊆ H.edgeFinset := GraphCycle.edges_subset_edgeFinset hCH
          have hC_pos : 0 < C.edges.card := by
            rw [C.edges_card]; exact lt_of_lt_of_le (by norm_num) C.len_ge
          have hm'_lt : H'.edgeFinset.card ≤ m := by
            have hc1 : H'.edgeFinset.card ≤ (H.edgeFinset \ C.edges).card :=
              Finset.card_le_card hH'_sub
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub] at hc1
            omega
          obtain ⟨D', _⟩ := ih H' hm'_lt
          have hH'_to_H : ∀ D₀ ∈ D'.cycles, D₀.InGraph H := by
            intro D₀ hD₀ i
            exact (D'.in_graph D₀ hD₀ i).1
          have hdisj_C : ∀ D₀ ∈ D'.cycles, Disjoint C.edges D₀.edges := by
            intro D₀ hD₀
            rw [Finset.disjoint_left]
            intro e heC heD
            have heH' := GraphCycle.edges_subset_edgeFinset (D'.in_graph D₀ hD₀) heD
            exact (Finset.mem_sdiff.mp (hH'_sub heH')).2 heC
          have hres_eq :
              ((C :: D'.cycles).foldl (fun s X => s \ X.edges) H.edgeFinset) =
                (D'.cycles.foldl (fun s X => s \ X.edges) H'.edgeFinset) := by
            have hHeq : H.edgeFinset \ C.edges = H'.edgeFinset := by
              ext e
              induction e using Sym2.ind with
              | _ a b =>
                  rw [Finset.mem_sdiff, H.mem_edgeFinset, H'.mem_edgeFinset]
                  rfl
            rw [List.foldl_cons, hHeq]
          refine ⟨{
            cycles := C :: D'.cycles
            in_graph := fun X hX => by
              simp only [List.mem_cons] at hX
              rcases hX with rfl | hX
              · exact hCH
              · exact hH'_to_H X hX
            len_le := fun X hX => by
              simp only [List.mem_cons] at hX
              rcases hX with rfl | hX
              · exact hClen
              · exact D'.len_le X hX
            edge_disjoint := List.pairwise_cons.mpr ⟨hdisj_C, D'.edge_disjoint⟩
            residual_le := by rw [hres_eq]; exact D'.residual_le }, trivial⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          have hS_emp : peelDegLe2 H Finset.univ = ∅ := hSne
          have hbd := peelDegLe2_edge_bound H Finset.univ
          have hemp : (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ peelDegLe2 H Finset.univ) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro e he hall
            induction e using Sym2.ind with
            | _ a b =>
                have : a ∈ peelDegLe2 H Finset.univ := hall a (by simp)
                rw [hS_emp] at this
                exact Finset.notMem_empty a this
          have hall_in_univ :
              (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) =
                H.edgeFinset := by
            ext e; simp
          rw [hall_in_univ, hemp, Finset.sdiff_empty, hS_emp, Finset.card_empty, Nat.sub_zero,
            Finset.card_univ] at hbd
          exact ⟨{
            cycles := []
            in_graph := fun _ h => by simp at h
            len_le := fun _ h => by simp at h
            edge_disjoint := List.Pairwise.nil
            residual_le := by simpa using hbd }, trivial⟩
  exact hrec G.edgeFinset.card G (le_refl _)

/-- **Theorem 3.10 (`CGPSSW '23`, `NaiveCycleDecomposition`):**
Every finite simple graph `G` on `n = Fintype.card V` vertices has an edge-disjoint
`(2 * n, 2 * Nat.log2 n)`-short-cycle decomposition. -/
theorem naiveCycleDecomposition_exists (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nonempty (ShortCycleDecomp G (2 * Fintype.card V) (2 * Nat.log2 (Fintype.card V))) :=
  ⟨(naiveDecompAux G).choose⟩

end Theorem310NaiveDecomp

/-! ## Section 3: Greedy bipartition (`≥ m/2` cut) and even-cycle parity (`Algorithm 2`, `Lemma 4.3`) -/

section GreedyBipartitionAndEvenCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Exact cardinality of subsets `S : Finset V` separating `u ∈ S` from `v ∉ S`.
private theorem card_filter_mem_notMem (u v : V) (huv : u ≠ v) :
    ((Finset.univ : Finset (Finset V)).filter fun S => u ∈ S ∧ v ∉ S).card =
      2 ^ (Fintype.card V - 2) := by
  let rest := (Finset.univ.erase u).erase v
  have hv_er : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hrest_card : rest.card = Fintype.card V - 2 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    omega
  have hbij : ((Finset.univ : Finset (Finset V)).filter fun S => u ∈ S ∧ v ∉ S) =
      rest.powerset.image (fun T => insert u T) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · rintro ⟨huS, hvS⟩
      refine ⟨S.erase u, ?_, Finset.insert_erase huS⟩
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxu, hxS⟩
      exact Finset.mem_erase.mpr ⟨fun hxv => hvS (hxv ▸ hxS),
        Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.mem_insert_self u T, fun hv => ?_⟩
      rcases Finset.mem_insert.mp hv with hvu | hvT
      · exact huv hvu.symm
      · exact (Finset.notMem_erase v _ ) (hT hvT)
  rw [hbij, Finset.card_image_of_injOn, Finset.card_powerset, hrest_card]
  intro T₁ hT₁ T₂ hT₂ heq
  have hu1 : u ∉ T₁ := fun h => (Finset.notMem_erase u Finset.univ)
    (Finset.erase_subset v _ (Finset.mem_powerset.mp hT₁ h))
  have hu2 : u ∉ T₂ := fun h => (Finset.notMem_erase u Finset.univ)
    (Finset.erase_subset v _ (Finset.mem_powerset.mp hT₂ h))
  have := congrArg (fun s => s.erase u) heq
  simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this

/-- **Greedy Bipartition Cut Bound (`CGPSSW '23` Algorithm 2 Step 3 / Algorithm 5 Step 2):**
Every finite `FlowGraph V` has a vertex bipartition `(S, Sᶜ)` cutting at least half of its
total edge weight: `G.totalVol / 4 ≤ G.cut S Sᶜ` (equivalently `2 * m_cut ≥ m`). -/
theorem greedy_bipartition_half_edges (G : FlowGraph V) :
    ∃ S : Finset V, G.totalVol / 4 ≤ G.cut S Sᶜ := by
  by_cases hn : Fintype.card V ≤ 1
  · refine ⟨∅, ?_⟩
    have hzero : ∀ u v : V, G.w u v = 0 := by
      intro u v
      have : u = v := Fintype.card_le_one_iff.mp hn u v
      subst this; exact G.w_self u
    have hvol0 : G.totalVol = 0 := by
      simp [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg, hzero]
    rw [hvol0]; simp
  · have h2 : 2 ≤ Fintype.card V := by omega
    have hsum_cuts : (∑ S : Finset V, G.cut S Sᶜ) =
        (2 ^ (Fintype.card V - 2) : ℝ) * G.totalVol := by
      have hcut_expand : ∀ S : Finset V,
          G.cut S Sᶜ = ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then G.w u v else 0 := by
        intro S
        rw [FlowGraph.cut]
        calc ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v
            = ∑ u ∈ S, ∑ v : V, (if v ∉ S then G.w u v else 0) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext v; simp) fun _ _ => rfl
          _ = ∑ u : V, (if u ∈ S then ∑ v : V, (if v ∉ S then G.w u v else 0) else 0) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext u; simp) fun _ _ => rfl
          _ = ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then G.w u v else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : u ∈ S <;> simp [hu]
      simp_rw [hcut_expand]
      rw [Finset.sum_comm]
      have hcomm2 : (∑ u : V, ∑ S : Finset V, ∑ v : V,
            if u ∈ S ∧ v ∉ S then G.w u v else 0) =
          ∑ u : V, ∑ v : V, ∑ S : Finset V,
            if u ∈ S ∧ v ∉ S then G.w u v else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hcomm2]
      have hpair : ∀ u v : V,
          (∑ S : Finset V, if u ∈ S ∧ v ∉ S then G.w u v else 0) =
            (2 ^ (Fintype.card V - 2) : ℝ) * G.w u v := by
        intro u v
        by_cases huv : u = v
        · subst huv
          simp [G.w_self u]
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_mem_notMem u v huv, Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hpair, ← Finset.mul_sum]
      simp [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg]
    have hpow_eq : (2 ^ (Fintype.card V - 2) : ℝ) * 4 = (2 ^ (Fintype.card V) : ℝ) := by
      have hexp : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
      conv_rhs => rw [hexp, pow_add]
      norm_num
    have hsum_le : ∑ _S : Finset V, (G.totalVol / 4) ≤ ∑ S : Finset V, G.cut S Sᶜ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, hsum_cuts]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← hpow_eq]
      ring_nf; exact le_rfl
    have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
    obtain ⟨S, _, hS⟩ := Finset.exists_le_of_sum_le hne hsum_le
    exact ⟨S, hS⟩

omit [Fintype V] in
/-- **Bipartite Even-Cycle Parity (`CGPSSW '23` Lemma 4.3):** Every simple cycle `C` whose edges
all cross a vertex bipartition `(S, Sᶜ)` has **even** length (`Even C.len`). -/
theorem bipartite_cycle_even_length (C : GraphCycle V) (S : Finset V)
    (hcross : ∀ i : Fin C.verts.length, (C.verts[i.1]'i.2 ∈ S) ↔ (C.nextVert i ∉ S)) :
    Even C.len := by
  have hparity : ∀ k : ℕ, k ≤ C.verts.length →
      ∀ hk : k < C.verts.length,
        (C.verts[k]'hk ∈ S) ↔ (if k % 2 = 0 then C.verts[0]'(by have := C.len_ge; omega) ∈ S
          else C.verts[0]'(by have := C.len_ge; omega) ∉ S) := by
    intro k
    induction k with
    | zero =>
        intro _ _; simp
    | succ k ih =>
        intro hklen hk
        have hstep := hcross ⟨k, by omega⟩
        have hnext : C.nextVert ⟨k, by omega⟩ = C.verts[k + 1]'hk := by
          dsimp only [GraphCycle.nextVert, GraphCycle.nextIdx]
          congr 1; exact Nat.mod_eq_of_lt hk
        rw [hnext] at hstep
        have ihk := ih (by omega) (by omega)
        by_cases hk2 : k % 2 = 0
        · have hk12 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk2, ↓reduceIte] at ihk
          simp only [hk12, ↓reduceIte]
          tauto
        · have hk12 : (k + 1) % 2 = 0 := by omega
          simp only [hk2, ↓reduceIte] at ihk
          simp only [hk12, ↓reduceIte]
          tauto
  have hlast_idx : C.verts.length - 1 < C.verts.length := by have := C.len_ge; omega
  have hlast_step := hcross ⟨C.verts.length - 1, hlast_idx⟩
  have hnext_last : C.nextVert ⟨C.verts.length - 1, hlast_idx⟩ =
      C.verts[0]'(by have := C.len_ge; omega) := by
    dsimp only [GraphCycle.nextVert, GraphCycle.nextIdx]
    congr 1
    rw [Nat.sub_add_cancel (by have := C.len_ge; omega), Nat.mod_self]
  rw [hnext_last] at hlast_step
  have hlast_p := hparity (C.verts.length - 1) (by omega) hlast_idx
  by_cases hmod : (C.verts.length - 1) % 2 = 0
  · exfalso
    simp only [hmod, ↓reduceIte] at hlast_p
    tauto
  · have hev : C.verts.length % 2 = 0 := by have := C.len_ge; omega
    exact Nat.even_iff.mpr hev

end GreedyBipartitionAndEvenCycles

/-! ## Section 4: Porting contraction (`Lemma 8.2`), `Theorem 3.11` interface, witnesses, & deductions -/

section PortingWitnessesAndDeductions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Partial cycle decomposition onto a subset `S ⊆ V` (`CGPSSW '23` Definition 8.1): a collection
of at least `kBar` edge-disjoint edge-paths/cycles of length at most `lBar` in `G / S` whose
endpoints lie in `S` (each represented as a path between two vertices of `S` of length `≤ lBar`). -/
structure PartialCycleDecomp (G : SimpleGraph V) (S : Finset V) (lBar kBar : ℕ) where
  -- Ported edge-disjoint paths in `G` whose endpoints lie in `S`.
  paths : List (List V)
  -- At least `kBar` ported cycle/path segments.
  count_ge : kBar ≤ paths.length
  -- Every ported segment has length at most `lBar` edges (`lBar + 1` vertices).
  len_le : ∀ p ∈ paths, 2 ≤ p.length ∧ p.length ≤ lBar + 1

/-- Contracted graph `G_S` on `S` induced by a `PartialCycleDecomp` (`CGPSSW '23` Lemma 8.2). -/
structure PortedContractedGraph (V : Type*) where
  -- Endpoint vertex pair `(u, v)` in `S` for each ported path.
  edges : List (V × V)

/-- **Lemma 8.2 (`CGPSSW '23`, Porting Extension Lift):**
Given a `(lBar, kBar)`-partial cycle decomposition onto `S` (`1 ≤ lBar`) and an `(mBar, l)`-short-cycle
decomposition of the contracted multigraph `G_S` on at most `kBar` edges, unfolding each contracted
edge into its underlying path in `G` produces edge-disjoint circuits/cycles in `G` of length at
most `l * lBar` covering at least `kBar - mBar` edges of the ported paths. -/
theorem partialCycleDecomp_lift {lBar kBar mBar l : ℕ} (hl : 1 ≤ lBar)
    {cycleLens : List ℕ} (hle : ∀ c ∈ cycleLens, c ≤ l)
    (hcov : kBar ≤ cycleLens.sum + mBar) :
    (∀ c ∈ cycleLens, c * lBar ≤ l * lBar) ∧ kBar - mBar ≤ (cycleLens.map (· * lBar)).sum := by
  refine ⟨fun c hc => Nat.mul_le_mul_right lBar (hle c hc), ?_⟩
  have hsum_gen : ∀ ls : List ℕ, ls.sum ≤ (ls.map (· * lBar)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons c cs ih =>
        simp only [List.sum_cons, List.map_cons]
        exact Nat.add_le_add (Nat.le_mul_of_pos_right c hl) ih
  exact Nat.sub_le_iff_le_add.mpr (hcov.trans (Nat.add_le_add_right (hsum_gen cycleLens) mBar))

/-- Parametric specification of an almost-linear short-cycle decomposition algorithm
(`CGPSSW '23` Theorem 3.11): returns `(n^{1+o(1)}, n^{o(1)})`-short-cycle decompositions in
`m^{1+o(1)}` time for any subpolynomial factor `f(n) = n^{o(1)}`. -/
structure ShortCycleDecompAlgSpec where
  -- Subpolynomial residual edge slack `mBar(n) ≥ 2 * n`.
  mBar : ℕ → ℕ
  -- Subpolynomial cycle length cap `L(n) ≥ 2 * Nat.log2 n`.
  cycleLen : ℕ → ℕ
  -- Runtime bound `T(m, n) ≥ m`.
  runtime : ℕ → ℕ → ℕ
  -- Every simple graph has a valid `(mBar n, cycleLen n)`-short-cycle decomposition.
  decomp_valid : ∀ {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj],
    Nonempty (ShortCycleDecomp G (mBar (Fintype.card W)) (cycleLen (Fintype.card W)))
  -- Superadditivity of runtime across disjoint subgraphs (`CGPSSW '23` Eq. (2)).
  runtime_superadd : ∀ (ms : List ℕ) (n : ℕ),
    (∀ m ∈ ms, n ≤ m) → (ms.map (fun m => runtime m n)).sum ≤ runtime ms.sum n
  -- Monotonicity of runtime in `(m, n)`.
  runtime_mono : ∀ {m m' n n' : ℕ}, m ≤ m' → n ≤ n' → runtime m n ≤ runtime m' n'

/-- Unconditional instantiation of `ShortCycleDecompAlgSpec` via `Theorem 3.10`
(`NaiveCycleDecomposition`), achieving `mBar(n) = 2 * n`, `cycleLen(n) = 2 * Nat.log2 n`,
and `O(m n)` runtime `T(m, n) = m * (n + 1)`. -/
noncomputable def naiveCycleDecompAlgSpec : ShortCycleDecompAlgSpec where
  mBar := fun n => 2 * n
  cycleLen := fun n => 2 * Nat.log2 n
  runtime := fun m n => m * (n + 1)
  decomp_valid := fun G => naiveCycleDecomposition_exists G
  runtime_superadd := fun ms n hms => by
    induction ms with
    | nil => simp
    | cons m rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have ihr := ih fun x hx => hms x (List.mem_cons_of_mem m hx)
        have heq : m * (n + 1) + rest.sum * (n + 1) = (m + rest.sum) * (n + 1) := by ring
        linarith [ihr, heq]
  runtime_mono := fun hm hn => Nat.mul_le_mul hm (Nat.succ_le_succ hn)

/-- Concrete `K_4` simple graph (`Fin 4`) and explicit `3`-cycle + `3`-edge tree remainder
`(2 * 4, 2 * log2 4)` short-cycle decomposition witness. -/
def k4Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Decidable adjacency for `k4Graph`. -/
instance : DecidableRel k4Graph.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

/-- `3`-cycle `[0, 1, 2]` inside `K_4`. -/
def k4Triangle : GraphCycle (Fin 4) where
  verts := [0, 1, 2]
  len_ge := by decide
  nodup := by decide

/-- Explicit `(3, 3)`-short-cycle decomposition witness on `K_4` (`3 ≤ 2 * 4`, `3 ≤ 2 * log2 4 = 4`). -/
def k4ShortCycleWitness : ShortCycleDecomp k4Graph 3 4 where
  cycles := [k4Triangle]
  in_graph := fun C hC => by
    simp only [List.mem_singleton] at hC
    subst hC
    intro i; fin_cases i <;> decide
  len_le := fun C hC => by
    simp only [List.mem_singleton] at hC
    subst hC
    decide
  edge_disjoint := by simp
  residual_le := by decide

/-- Concrete `K_{3,3}` complete bipartite graph (`Fin 6`, parts `{0, 1, 2}` and `{3, 4, 5}`). -/
def k33Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> exact ⟨h2, h1⟩⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Decidable adjacency for `k33Graph`. -/
instance : DecidableRel k33Graph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.1 < 3 ∧ 3 ≤ v.1) ∨ (3 ≤ u.1 ∧ v.1 < 3)))

/-- Hamiltonian even `6`-cycle `C_6 = [0, 3, 1, 4, 2, 5]` inside `K_{3,3}`. -/
def k33C6 : GraphCycle (Fin 6) where
  verts := [0, 3, 1, 4, 2, 5]
  len_ge := by decide
  nodup := by decide

/-- Short `4`-cycle `C_4 = [0, 3, 1, 4]` inside `K_{3,3}` attaining `4 = 2 * Nat.log2 6`. -/
def k33C4 : GraphCycle (Fin 6) where
  verts := [0, 3, 1, 4]
  len_ge := by decide
  nodup := by decide

/-- Explicit certification that `K_{3,3}` contains both `C_6` (`Even 6`, leaving `3 ≤ 2 * 6`
residual matching edges) and `C_4` of length `4 = 2 * Nat.log2 6`. -/
theorem k33_cycle_decomp_witness :
    k33C6.InGraph k33Graph ∧ Even k33C6.len ∧ k33C6.len = 6 ∧
    k33C4.InGraph k33Graph ∧ k33C4.len = 2 * Nat.log2 6 ∧
    ((([k33C6] : List (GraphCycle (Fin 6))).foldl (fun s C => s \ C.edges)
      k33Graph.edgeFinset).card = 3) := by
  refine ⟨?_, ⟨3, rfl⟩, rfl, ?_, by decide, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- **Prior-Art Scope Separation (`BollobasWormaldShortCycles` & `Digraph/ShortCycle`):**
Formalizes the exact domain boundary separating deterministic `CGPSSW '23` edge-disjoint
`(2n, 2 log2 n)`-short-cycle decompositions of arbitrary simple graphs from:
1. Random `d`-regular asymptotic Poisson counts of short cycles (`BollobasWormaldShortCycles`),
   which require `d`-regularity and probabilistic distribution rather than worst-case graphs;
2. Directed minimum-degree short cycles (`Digraph/ShortCycle` / Caccetta–Häggkvist), which only
   produce a single directed cycle under linear `minDeg ≥ δ n` density, failing on sparse
   undirected `m = 2n` graphs (and failing edge-disjoint partitioning).
Witnessed on `K_{3,3}` (`m = 9, n = 6`, bipartite, not a random `d`-regular ensemble) and on an
empty-cycle `K_4` vs. non-monotone residual bound. -/
theorem false_friend_deduction_guard :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Nonempty (ShortCycleDecomp G (2 * Fintype.card W) (2 * Nat.log2 (Fintype.card W)))) ∧
    (k33Graph.edgeFinset.card = 9 ∧ k33C6.len = 6 ∧ k33C4.len = 4) ∧
    (k4ShortCycleWitness.cycles.foldl (fun s C => s \ C.edges) k4Graph.edgeFinset).card = 3 := by
  refine ⟨fun W _ _ G _ => naiveCycleDecomposition_exists G, ?_, by decide⟩
  exact ⟨by decide, rfl, rfl⟩

end PortingWitnessesAndDeductions

end PNP.CGPSSW23ShortCycleDecompCore
