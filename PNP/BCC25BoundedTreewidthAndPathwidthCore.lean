/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneHomomorphismHierarchyCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCC '25 Bounded-Depth Treewidth (`tw_Δ`, `ptw_Δ`) & Bounded-Length Pathwidth (`pw_Δ`, `ppw_Δ`)

This module develops the graph-theoretic core of C. S. Bhargav, Shiteng Chen, Radu Curticapean,
and Prateek Dwivedi, *Monotone Bounded-Depth Complexity of Homomorphism Polynomials*, *50th
International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs
Vol. 345, Art. 19, pp. 19:1–19:18 (`https://doi.org/10.4230/LIPIcs.MFCS.2025.19`; full version
`https://doi.org/10.48550/arXiv.2505.22894`), incorporating all three verified graph-parameter
repairs (`[BCC25-E1]`–`[BCC25-E3]`):

1. **Vertex Degrees, `deg ≤ 1` Pruning `H^†`, & Isolated-Vertex Counterexample (`[BCC25-E2]`):**
   - Formalizes vertex degrees, edge incidence, `nonIsoVertSet`, `coreVertSet` (`deg ≥ 2`), and the
     repaired pruning operator `pruneDegLeOne` (`H^†`, removing all vertices of degree `≤ 1`),
     alongside `pruneDegOneOnly` (removing only degree-`1` vertices).
   - Proves `pruneDegLeOne_eq_pruneDegOneOnly_of_noIsolated`, the handshaking bound
     `coreVertSet_card_le_edges` (`|V(H^†)| ≤ |E(H)|`), and the `[BCC25-E2]` isolated-vertex
     counterexample family `trianglePlusIsolated m` (`K_3 ⊔ I_m`), where `deg = 1`-only pruning
     leaves `m` uncovered degree-`0` vertices while `pruneDegLeOne` yields `K_3`.

2. **Bounded-Depth Tree Decompositions (`twDelta`, `ptwDelta`) & Trimming (`[BCC25-E3]`):**
   - Formalizes rooted bag trees `RootedBagTree α` (where a single-bag tree has `height = 1`),
     subtree connectivity `IsConnectedFor`, valid tree decompositions `IsValidTreeDecomp`, and
     core-subset decompositions `IsValidCoreTreeDecomp` isomorphic to decompositions of `H^†`.
   - Defines `twDelta` (`tw_Δ(H)`) and `ptwDelta` (`ptw_Δ(H) := tw_Δ(H^†)`), proves constructive
     cone-trimming `RootedBagTree.trim` bounding node count by `1 + (Δ - 1) * |V(H)| ≤ Δ * |V(H)|`,
     and proves the exact `1`-treewidth formula `twDelta_one_eq` (`tw_1(H) = |V(H)| - 1` for
     nonempty `H`, refuting `|V(H)|`, `[BCC25-E3]`) and vertex-cover bound `tw_2(H) ≤ vc(H)`.

3. **Inductive Lower Bounds (`Lemma 18`), Complete `d`-ary Trees (`Theorem 17`), & Repaired `H'_Δ`
   Family (`[BCC25-E1]`, `[BCC25-E3]`):**
   - Proves `bcc25_lemma18_disjoint_connected_subgraphs` and `bcc25_theorem17_fullDaryTree` with
     explicit `2 ≤ Δ` guards (`[BCC25-E3]`): `tw_Δ(T_Δ) = 1` and `d - 1 ≤ tw_{Δ-1}(T_Δ)`.
   - Proves the `[BCC25-E1]` scaling blowup `d ^ (Δ + 1) < |V(T_{Δ+2})|` (`85, 121, 364`), constructs
     the repaired `2`-pendant-leaf tree `pendant2Tree d Δ` (`H'_Δ`), and proves
     `2 * d ^ Δ ≤ |V(H'_Δ)| ≤ 4 * d ^ Δ` (`53, 94, 283`), `(H'_Δ)^† = T_{Δ+1}`,
     `ptw_{Δ+1}(H'_Δ) = 1`, and `d - 1 ≤ ptw_Δ(H'_Δ)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCC25BoundedTreewidthAndPathwidthCore

open scoped BigOperators
open PNP.MonotoneHomomorphismHierarchyCore

/-! ## Section 1: Vertex Degrees, `deg ≤ 1` Pruning `H^†`, & `[BCC25-E2]` Counterexample -/

/-- Incidence of oriented pattern edge `e` on vertex `v` in `G : PatternGraph`. -/
def patternIncEdge (G : PatternGraph) (e : Fin G.edges.length) (v : Fin G.numV) : Prop :=
  v.val = (G.edges[e]).1 ∨ v.val = (G.edges[e]).2

instance instDecidableIncEdge (G : PatternGraph) (e : Fin G.edges.length) (v : Fin G.numV) :
    Decidable (patternIncEdge G e v) := by
  unfold patternIncEdge
  infer_instance

/-- Undirected adjacency between two vertices `u, w` in `G : PatternGraph`. -/
def patternAdj (G : PatternGraph) (u w : Fin G.numV) : Prop :=
  (u.val, w.val) ∈ G.edges ∨ (w.val, u.val) ∈ G.edges

instance instDecidableAdj (G : PatternGraph) (u w : Fin G.numV) :
    Decidable (patternAdj G u w) := by
  unfold patternAdj
  infer_instance

/-- Symmetry of `patternAdj`. -/
theorem patternAdj_symm {G : PatternGraph} {u w : Fin G.numV} (h : patternAdj G u w) :
    patternAdj G w u :=
  h.elim Or.inr Or.inl

/-- Irreflexivity of `patternAdj`. -/
theorem patternAdj_ne {G : PatternGraph} {u w : Fin G.numV} (h : patternAdj G u w) :
    u ≠ w := by
  intro heq
  subst heq
  rcases h with h1 | h2
  · have := (G.wf _ h1).2.2; omega
  · have := (G.wf _ h2).2.2; omega

/-- Every adjacency in `G` is witnessed by an edge index `e : Fin G.edges.length`. -/
theorem patternAdj_iff_exists_edge {G : PatternGraph} {u w : Fin G.numV} :
    patternAdj G u w ↔ u ≠ w ∧ ∃ e : Fin G.edges.length, patternIncEdge G e u ∧ patternIncEdge G e w := by
  constructor
  · intro hadj
    refine ⟨patternAdj_ne hadj, ?_⟩
    rcases hadj with h1 | h2
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h1
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · exact Or.inl (congrArg Prod.fst heq).symm
      · exact Or.inr (congrArg Prod.snd heq).symm
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h2
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · exact Or.inr (congrArg Prod.snd heq).symm
      · exact Or.inl (congrArg Prod.fst heq).symm
  · rintro ⟨hne, ⟨e, hu, hw⟩⟩
    have hmem : G.edges[e] ∈ G.edges := List.getElem_mem e.isLt
    have hlt := (G.wf _ hmem).2.2
    rcases hu with hu1 | hu2 <;> rcases hw with hw1 | hw2
    · exfalso; apply hne; exact Fin.ext (hu1.trans hw1.symm)
    · left; rw [hu1, hw2]; exact hmem
    · right; rw [hw1, hu2]; exact hmem
    · exfalso; apply hne; exact Fin.ext (hu2.trans hw2.symm)

/-- Finset of edges of `G` incident to vertex `v : Fin G.numV`. -/
def incEdgeFinset (G : PatternGraph) (v : Fin G.numV) : Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e => patternIncEdge G e v

/-- Degree of vertex `v : Nat` in `G : PatternGraph` (number of incident edges). -/
def patternDegree (G : PatternGraph) (v : Nat) : Nat :=
  (G.edges.filter fun e => decide (v = e.1 ∨ v = e.2)).length

private theorem filter_idx_length_eq {α : Type} :
    ∀ (l : List α) (p : α → Bool),
      (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card = (l.filter p).length
  | [], _ => by simp
  | hd :: tl, p => by
      let l' := hd :: tl
      let z0 : Fin (tl.length + 1) := 0
      change (Finset.univ.filter fun i : Fin (tl.length + 1) => p (l'[i]) = true).card =
        ((hd :: tl).filter p).length
      rw [Finset.card_filter, Fin.sum_univ_succ, List.filter_cons]
      have h0 : l'[z0] = hd := rfl
      have hs : ∀ j : Fin tl.length, l'[j.succ] = tl[j] := fun _ => rfl
      change (if p (l'[z0]) = true then 1 else 0) +
        (∑ i : Fin tl.length, if p (l'[i.succ]) = true then 1 else 0) = _
      simp only [h0, hs, ← Finset.card_filter, filter_idx_length_eq tl p]
      by_cases hp : p hd = true <;> simp [hp, Nat.add_comm]

/-- For every `v : Fin G.numV`, `(incEdgeFinset G v).card = patternDegree G v.val`. -/
theorem incEdgeFinset_card (G : PatternGraph) (v : Fin G.numV) :
    (incEdgeFinset G v).card = patternDegree G v.val := by
  unfold incEdgeFinset patternDegree patternIncEdge
  have h := filter_idx_length_eq G.edges (fun e => decide (v.val = e.1 ∨ v.val = e.2))
  simpa only [decide_eq_true_eq, Fin.getElem_fin] using h

/-- `patternDegree G v.val = 0` iff no edge of `G` is incident to `v`. -/
theorem degree_eq_zero_iff (G : PatternGraph) (v : Fin G.numV) :
    patternDegree G v.val = 0 ↔ ∀ e : Fin G.edges.length, ¬ patternIncEdge G e v := by
  rw [← incEdgeFinset_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [incEdgeFinset]

/-- `1 ≤ patternDegree G v.val` iff at least one edge of `G` is incident to `v`. -/
theorem one_le_degree_iff (G : PatternGraph) (v : Fin G.numV) :
    1 ≤ patternDegree G v.val ↔ ∃ e : Fin G.edges.length, patternIncEdge G e v := by
  rw [← incEdgeFinset_card, Nat.succ_le_iff, Finset.card_pos]
  simp [Finset.Nonempty, incEdgeFinset]

/-- `2 ≤ patternDegree G v.val` iff at least two distinct edges of `G` are incident to `v`. -/
theorem two_le_degree_iff (G : PatternGraph) (v : Fin G.numV) :
    2 ≤ patternDegree G v.val ↔
      ∃ e₁ e₂ : Fin G.edges.length, e₁ ≠ e₂ ∧ patternIncEdge G e₁ v ∧ patternIncEdge G e₂ v := by
  rw [← incEdgeFinset_card, Nat.succ_le_iff, Finset.one_lt_card_iff]
  simp only [incEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e₁, e₂, h1, h2, hne⟩; exact ⟨e₁, e₂, hne, h1, h2⟩
  · rintro ⟨e₁, e₂, hne, h1, h2⟩; exact ⟨e₁, e₂, h1, h2, hne⟩

/-- `patternDegree G v.val = 1` iff `v` has a unique incident edge in `G`. -/
theorem degree_eq_one_iff (G : PatternGraph) (v : Fin G.numV) :
    patternDegree G v.val = 1 ↔
      ∃ e : Fin G.edges.length,
        patternIncEdge G e v ∧ ∀ e' : Fin G.edges.length, patternIncEdge G e' v → e' = e := by
  rw [← incEdgeFinset_card, Finset.card_eq_one]
  constructor
  · rintro ⟨e, heq⟩
    have he : e ∈ incEdgeFinset G v := by rw [heq]; exact Finset.mem_singleton_self e
    refine ⟨e, (Finset.mem_filter.mp he).2, fun e' he' => ?_⟩
    have hm : e' ∈ incEdgeFinset G v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
    rw [heq] at hm
    exact Finset.mem_singleton.mp hm
  · rintro ⟨e, he, hunq⟩
    refine ⟨e, Finset.ext fun e' => ?_⟩
    simp only [incEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hunq e', fun h => h ▸ he⟩

/-- Non-isolated vertices of `G` (degree `≥ 1`). -/
def nonIsoVertSet (G : PatternGraph) : Finset (Fin G.numV) :=
  Finset.univ.filter fun v => 1 ≤ patternDegree G v.val

/-- Core vertices of `G` surviving `deg ≤ 1` pruning (`V(G^†)`, degree `≥ 2`). -/
def coreVertSet (G : PatternGraph) : Finset (Fin G.numV) :=
  Finset.univ.filter fun v => 2 ≤ patternDegree G v.val

/-- Core edges of `G` surviving `deg ≤ 1` pruning (`E(G^†)`, both endpoints of degree `≥ 2`). -/
def coreEdgeSet (G : PatternGraph) : Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e =>
    2 ≤ patternDegree G (G.edges[e]).1 ∧ 2 ≤ patternDegree G (G.edges[e]).2

/-- Every core vertex of `G` is non-isolated. -/
theorem coreVertSet_subset_nonIsoVertSet (G : PatternGraph) :
    coreVertSet G ⊆ nonIsoVertSet G := by
  intro v hv
  simp only [coreVertSet, nonIsoVertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

/-- Handshaking identity `∑ v : Fin G.numV, patternDegree G v.val = 2 * G.edges.length`. -/
theorem sum_degrees_eq_two_mul_edges (G : PatternGraph) :
    (∑ v : Fin G.numV, patternDegree G v.val) = 2 * G.edges.length := by
  simp_rw [← incEdgeFinset_card]
  unfold incEdgeFinset
  have hswap : (∑ v : Fin G.numV, (Finset.univ.filter fun e => patternIncEdge G e v).card) =
      ∑ e : Fin G.edges.length, (Finset.univ.filter fun v => patternIncEdge G e v).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have htwo : ∀ e : Fin G.edges.length,
      (Finset.univ.filter fun v => patternIncEdge G e v).card = 2 := by
    intro e
    have hwf := G.wf (G.edges[e]) (List.getElem_mem e.isLt)
    have hlt : (G.edges[e]).1 < (G.edges[e]).2 := hwf.2.2
    let u : Fin G.numV := ⟨(G.edges[e]).1, hwf.1⟩
    let w : Fin G.numV := ⟨(G.edges[e]).2, hwf.2.1⟩
    have hne : u ≠ w := fun h =>
      Nat.ne_of_lt hlt (congrArg Fin.val h)
    have hset : (Finset.univ.filter fun v : Fin G.numV => patternIncEdge G e v) = {u, w} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, patternIncEdge]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext h2)
      · intro h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hset, Finset.card_pair hne]
  simp_rw [htwo]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- Handshaking upper bound `|V(G^†)| ≤ |E(G)|` for every `G : PatternGraph`. -/
theorem coreVertSet_card_le_edges (G : PatternGraph) :
    (coreVertSet G).card ≤ G.edges.length := by
  have h1 : 2 * (coreVertSet G).card = ∑ _v ∈ coreVertSet G, 2 := by
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2 : (∑ _v ∈ coreVertSet G, 2) ≤ ∑ v ∈ coreVertSet G, patternDegree G v.val := by
    refine Finset.sum_le_sum fun v hv => ?_
    exact (Finset.mem_filter.mp hv).2
  have h3 : (∑ v ∈ coreVertSet G, patternDegree G v.val) ≤
      ∑ v : Fin G.numV, patternDegree G v.val :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have htot := sum_degrees_eq_two_mul_edges G
  omega

private theorem range_pairwise_lt : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ, List.pairwise_append]
      refine ⟨range_pairwise_lt n, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_range] at ha
      rw [List.mem_singleton] at hb
      subst hb
      exact ha

private theorem idxOf_lt_of_mem_nodup {a : Nat} :
    ∀ {l : List Nat}, a ∈ l → l.idxOf a < l.length
  | [], h => nomatch h
  | x :: xs, h => by
      rw [List.idxOf_cons]
      by_cases hxa : x = a
      · simp [hxa]
      · simp only [beq_iff_eq, hxa, ↓reduceIte, List.length_cons]
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hxa
        · exact Nat.succ_lt_succ (idxOf_lt_of_mem_nodup hxs)

/-- Two `PatternGraph`s are equal when their `numV` and `edges` fields coincide. -/
theorem patternGraph_ext {G₁ G₂ : PatternGraph}
    (hV : G₁.numV = G₂.numV) (hE : G₁.edges = G₂.edges) : G₁ = G₂ := by
  cases G₁
  cases G₂
  dsimp at hV hE
  subst hV
  subst hE
  rfl

/-- List indexing equality under equal natural-number indices. -/
theorem getElem_eq_of_idx_eq {α : Type} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem idxOf_getElem_of_nodup :
    ∀ {l : List Nat}, l.Nodup → ∀ (i : Nat) (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, 0, _ => by simp [List.idxOf_cons]
  | x :: xs, hnd, i + 1, hi => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hne : x ≠ xs[i]'hi' := fun heq => hx_nin (heq ▸ List.getElem_mem hi')
      simp [List.idxOf_cons, hne, idxOf_getElem_of_nodup hxs_nd i hi']

private theorem getElem_idxOf_of_mem {a : Nat} :
    ∀ {l : List Nat} (hm : a ∈ l), l[l.idxOf a]'(idxOf_lt_of_mem_nodup hm) = a
  | [], h => nomatch h
  | x :: xs, hm => by
      by_cases hxa : x = a
      · subst hxa
        have h0 : (x :: xs).idxOf x = 0 := by simp [List.idxOf_cons]
        simp [h0]
      · rcases List.mem_cons.mp hm with rfl | hxs
        · exact absurd rfl hxa
        · have hidx : (x :: xs).idxOf a = xs.idxOf a + 1 := by simp [List.idxOf_cons, hxa]
          have ih := getElem_idxOf_of_mem hxs
          simp [hidx, ih]

private theorem pairwise_lt_getElem {l : List Nat} (hp : l.Pairwise (· < ·)) :
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi < l[j]'hj := by
  induction l with
  | nil => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
              exact hx (xs[j']'hj') (List.getElem_mem hj')
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              exact ih hxs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

private theorem idxOf_strictMono_of_pairwise_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {u w : Nat} (hu : u ∈ l) (hw : w ∈ l) (huw : u < w) :
    l.idxOf u < l.idxOf w := by
  have hi := idxOf_lt_of_mem_nodup hu
  have hj := idxOf_lt_of_mem_nodup hw
  have hgu := getElem_idxOf_of_mem hu
  have hgw := getElem_idxOf_of_mem hw
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
  · have : u = w := by rw [← hgu, ← hgw]; simp [heq]
    omega
  · have := pairwise_lt_getElem hp hj hi hgt
    rw [hgu, hgw] at this
    omega

/-- Constructive induced subgraph of `G : PatternGraph` keeping vertices `v < G.numV` with
`keep v = true`, re-indexed in order `0 .. |kept| - 1`. -/
def inducedOnFilter (G : PatternGraph) (keep : Nat → Bool) : PatternGraph :=
  let kept := (List.range G.numV).filter keep
  let es := (G.edges.filter fun e => keep e.1 && keep e.2).map fun e =>
    (kept.idxOf e.1, kept.idxOf e.2)
  { numV := kept.length
    edges := es
    wf := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      rw [List.mem_filter, Bool.and_eq_true] at he
      have hwf := G.wf e he.1
      have hm1 : e.1 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwf.1, he.2.1⟩
      have hm2 : e.2 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwf.2.1, he.2.2⟩
      have hpw : kept.Pairwise (· < ·) := (range_pairwise_lt G.numV).filter keep
      exact ⟨idxOf_lt_of_mem_nodup hm1, idxOf_lt_of_mem_nodup hm2,
        idxOf_strictMono_of_pairwise_lt hpw hm1 hm2 hwf.2.2⟩
    nodup := by
      have hf_nd : (G.edges.filter fun e => keep e.1 && keep e.2).Nodup := G.nodup.filter _
      refine List.Nodup.map_on ?_ hf_nd
      intro a ha b hb heq
      rw [List.mem_filter, Bool.and_eq_true] at ha hb
      have hwa := G.wf a ha.1
      have hwb := G.wf b hb.1
      have ha1 : a.1 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwa.1, ha.2.1⟩
      have ha2 : a.2 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwa.2.1, ha.2.2⟩
      have hb1 : b.1 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwb.1, hb.2.1⟩
      have hb2 : b.2 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwb.2.1, hb.2.2⟩
      have h1 : kept.idxOf a.1 = kept.idxOf b.1 := congrArg Prod.fst heq
      have h2 : kept.idxOf a.2 = kept.idxOf b.2 := congrArg Prod.snd heq
      have eq1 : a.1 = b.1 := by
        rw [← getElem_idxOf_of_mem ha1, ← getElem_idxOf_of_mem hb1]
        exact getElem_eq_of_idx_eq kept _ _ h1
      have eq2 : a.2 = b.2 := by
        rw [← getElem_idxOf_of_mem ha2, ← getElem_idxOf_of_mem hb2]
        exact getElem_eq_of_idx_eq kept _ _ h2
      exact Prod.ext eq1 eq2 }

/-- Order-preserving bijection between vertices of `inducedOnFilter G keep` and
`{v : Fin G.numV // keep v.val = true}`. -/
def inducedVertEquiv (G : PatternGraph) (keep : Nat → Bool) :
    Fin (inducedOnFilter G keep).numV ≃ {v : Fin G.numV // keep v.val = true} :=
  let kept := (List.range G.numV).filter keep
  { toFun := fun i =>
      let val := kept[i.val]'i.isLt
      have hmem : val ∈ kept := List.getElem_mem i.isLt
      ⟨⟨val, List.mem_range.mp (List.mem_filter.mp hmem).1⟩, (List.mem_filter.mp hmem).2⟩
    invFun := fun ⟨v, hv⟩ =>
      have hmem : v.val ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv⟩
      ⟨kept.idxOf v.val, idxOf_lt_of_mem_nodup hmem⟩
    left_inv := fun i => by
      apply Fin.ext
      dsimp only
      have hnd : kept.Nodup := (List.nodup_range).filter keep
      exact idxOf_getElem_of_nodup hnd i.val i.isLt
    right_inv := fun ⟨v, hv⟩ => by
      apply Subtype.ext; apply Fin.ext
      have hmem : v.val ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv⟩
      exact getElem_idxOf_of_mem hmem }

/-- `inducedVertEquiv` preserves and reflects graph adjacency. -/
theorem inducedVertEquiv_adj_iff (G : PatternGraph) (keep : Nat → Bool)
    (i j : Fin (inducedOnFilter G keep).numV) :
    patternAdj (inducedOnFilter G keep) i j ↔
      patternAdj G ((inducedVertEquiv G keep i).1) ((inducedVertEquiv G keep j).1) := by
  let kept := (List.range G.numV).filter keep
  let ui := (inducedVertEquiv G keep i).1
  let uj := (inducedVertEquiv G keep j).1
  have hui : keep ui.val = true := (inducedVertEquiv G keep i).2
  have huj : keep uj.val = true := (inducedVertEquiv G keep j).2
  have hmi : ui.val ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr ui.isLt, hui⟩
  have hmj : uj.val ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr uj.isLt, huj⟩
  have hidxi : kept.idxOf ui.val = i.val :=
    congrArg Fin.val ((inducedVertEquiv G keep).left_inv i)
  have hidxj : kept.idxOf uj.val = j.val :=
    congrArg Fin.val ((inducedVertEquiv G keep).left_inv j)
  have hedge : ∀ (a b : Fin (inducedOnFilter G keep).numV),
      (a.val, b.val) ∈ (inducedOnFilter G keep).edges ↔
        ((inducedVertEquiv G keep a).1.val, (inducedVertEquiv G keep b).1.val) ∈ G.edges := by
    intro a b
    let va := (inducedVertEquiv G keep a).1
    let vb := (inducedVertEquiv G keep b).1
    have hva : keep va.val = true := (inducedVertEquiv G keep a).2
    have hvb : keep vb.val = true := (inducedVertEquiv G keep b).2
    have hidxa : kept.idxOf va.val = a.val :=
      congrArg Fin.val ((inducedVertEquiv G keep).left_inv a)
    have hidxb : kept.idxOf vb.val = b.val :=
      congrArg Fin.val ((inducedVertEquiv G keep).left_inv b)
    dsimp only [inducedOnFilter]
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, heq⟩
      rw [List.mem_filter, Bool.and_eq_true] at he
      have hwfe := G.wf e he.1
      have he1 : e.1 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwfe.1, he.2.1⟩
      have he2 : e.2 ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr hwfe.2.1, he.2.2⟩
      have h1 : kept.idxOf e.1 = a.val := congrArg Prod.fst heq
      have h2 : kept.idxOf e.2 = b.val := congrArg Prod.snd heq
      have eq1 : e.1 = va.val := by
        have hg := getElem_idxOf_of_mem he1
        have hva_def : va.val = kept[a.val]'a.isLt := rfl
        rw [hva_def, ← hg]
        exact getElem_eq_of_idx_eq kept _ _ h1
      have eq2 : e.2 = vb.val := by
        have hg := getElem_idxOf_of_mem he2
        have hvb_def : vb.val = kept[b.val]'b.isLt := rfl
        rw [hvb_def, ← hg]
        exact getElem_eq_of_idx_eq kept _ _ h2
      have hpair : e = (va.val, vb.val) := Prod.ext eq1 eq2
      change (va.val, vb.val) ∈ G.edges
      rw [← hpair]
      exact he.1
    · intro hmem
      refine ⟨(va.val, vb.val), List.mem_filter.mpr ⟨hmem, by simp [hva, hvb]⟩, ?_⟩
      exact Prod.ext hidxa hidxb
  unfold patternAdj
  rw [hedge i j, hedge j i]

/-- Repaired BCC '25 pruning operator `G^†` (`pruneDegLeOne G`, `[BCC25-E2]`): removes all vertices
of degree `≤ 1` (retaining strictly vertices of degree `≥ 2`). -/
def pruneDegLeOne (G : PatternGraph) : PatternGraph :=
  inducedOnFilter G (fun v => decide (2 ≤ patternDegree G v))

/-- Unrepaired Definition 14 / Claim 22 pruning operator (`pruneDegOneOnly G`, `[BCC25-E2]`):
removes only vertices of degree `= 1`, erroneously retaining isolated degree-`0` vertices. -/
def pruneDegOneOnly (G : PatternGraph) : PatternGraph :=
  inducedOnFilter G (fun v => decide (patternDegree G v ≠ 1))

/-- Exact vertex count `(pruneDegLeOne G).numV = (coreVertSet G).card`. -/
theorem pruneDegLeOne_numV_eq_coreVertSet_card (G : PatternGraph) :
    (pruneDegLeOne G).numV = (coreVertSet G).card := by
  unfold pruneDegLeOne
  have heq := Fintype.card_congr (inducedVertEquiv G (fun v => decide (2 ≤ patternDegree G v)))
  rw [Fintype.card_fin, Fintype.card_subtype] at heq
  rw [heq]
  congr 1
  ext v
  simp [coreVertSet]

/-- When `G` has no isolated degree-`0` vertices (`∀ v : Fin G.numV, 1 ≤ patternDegree G v.val`),
`pruneDegLeOne G` and `pruneDegOneOnly G` coincide. -/
theorem pruneDegLeOne_eq_pruneDegOneOnly_of_noIsolated (G : PatternGraph)
    (hno : ∀ v : Fin G.numV, 1 ≤ patternDegree G v.val) :
    pruneDegLeOne G = pruneDegOneOnly G := by
  unfold pruneDegLeOne pruneDegOneOnly inducedOnFilter
  have hfilt : (List.range G.numV).filter (fun v => decide (2 ≤ patternDegree G v)) =
      (List.range G.numV).filter (fun v => decide (patternDegree G v ≠ 1)) := by
    refine List.filter_congr fun v hv => ?_
    have h1 := hno ⟨v, List.mem_range.mp hv⟩
    dsimp only at h1
    by_cases h2 : 2 ≤ patternDegree G v
    · have hne : patternDegree G v ≠ 1 := by omega
      simp [h2, hne]
    · have heq1 : patternDegree G v = 1 := by omega
      simp [h2, heq1]
  have hefilt : G.edges.filter (fun e =>
        decide (2 ≤ patternDegree G e.1) && decide (2 ≤ patternDegree G e.2)) =
      G.edges.filter (fun e =>
        decide (patternDegree G e.1 ≠ 1) && decide (patternDegree G e.2 ≠ 1)) := by
    refine List.filter_congr fun e he => ?_
    have hwf := G.wf e he
    have h1 := hno ⟨e.1, hwf.1⟩
    have h2 := hno ⟨e.2, hwf.2.1⟩
    dsimp only at h1 h2
    have eq1 : decide (2 ≤ patternDegree G e.1) = decide (patternDegree G e.1 ≠ 1) := by
      by_cases hc : 2 ≤ patternDegree G e.1 <;>
        [simp [hc, show patternDegree G e.1 ≠ 1 by omega];
         simp [hc, show patternDegree G e.1 = 1 by omega]]
    have eq2 : decide (2 ≤ patternDegree G e.2) = decide (patternDegree G e.2 ≠ 1) := by
      by_cases hc : 2 ≤ patternDegree G e.2 <;>
        [simp [hc, show patternDegree G e.2 ≠ 1 by omega];
         simp [hc, show patternDegree G e.2 = 1 by omega]]
    rw [eq1, eq2]
  simp only [hfilt, hefilt]

/-- Helper: when `keep` holds on `0 .. M - 1` and fails on `M .. G.numV - 1` (`M ≤ G.numV`),
`(List.range G.numV).filter keep = List.range M`. -/
theorem filter_range_eq_range_of_prefix {N M : Nat} (hM : M ≤ N) (keep : Nat → Bool)
    (hlo : ∀ v < M, keep v = true) (hhi : ∀ v, M ≤ v → v < N → keep v = false) :
    (List.range N).filter keep = List.range M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero =>
      rw [Nat.add_zero]
      refine List.filter_eq_self.mpr fun v hv => hlo v (List.mem_range.mp hv)
  | succ k ih =>
      rw [show M + (k + 1) = (M + k) + 1 from by omega, List.range_succ, List.filter_append]
      have ih' := ih (by omega) (fun v hv1 hv2 => hhi v hv1 (by omega))
      have hlast : keep (M + k) = false := hhi (M + k) (by omega) (by omega)
      simp [ih', hlast]

/-- `[BCC25-E2]` Isolated-vertex counterexample graph `trianglePlusIsolated m` (`K_3 ⊔ I_m`):
triangle `{0, 1, 2}` plus `m` isolated degree-`0` vertices `{3, ..., m + 2}`. -/
def trianglePlusIsolated (m : Nat) : PatternGraph where
  numV := 3 + m
  edges := [(0, 1), (0, 2), (1, 2)]
  wf := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
  nodup := by decide

/-- `[BCC25-E2]` Verification on `trianglePlusIsolated m`:
1. Every triangle vertex `0, 1, 2` has degree `2`, while every isolated vertex `3 + i` has degree `0`;
2. `pruneDegLeOne (trianglePlusIsolated m)` prunes all `m` isolated vertices (`numV = 3`);
3. `pruneDegOneOnly (trianglePlusIsolated m)` leaves all `m` isolated vertices intact (`numV = 3 + m`),
   producing `m` vertices absent from every edge of `trianglePlusIsolated m`. -/
theorem bcc25_e2_trianglePlusIsolated_pruning_discrepancy (m : Nat) :
    (pruneDegLeOne (trianglePlusIsolated m)).numV = 3 ∧
    (pruneDegOneOnly (trianglePlusIsolated m)).numV = 3 + m ∧
    (∀ i < m, patternDegree (trianglePlusIsolated m) (3 + i) = 0) := by
  have hdeg012 : patternDegree (trianglePlusIsolated m) 0 = 2 ∧
      patternDegree (trianglePlusIsolated m) 1 = 2 ∧
      patternDegree (trianglePlusIsolated m) 2 = 2 := by
    exact ⟨rfl, rfl, rfl⟩
  have hdeg_iso : ∀ v, 3 ≤ v → patternDegree (trianglePlusIsolated m) v = 0 := by
    intro v hv
    dsimp only [patternDegree, trianglePlusIsolated, List.filter]
    have h0 : decide (v = 0 ∨ v = 1) = false := decide_eq_false (by omega)
    have h1 : decide (v = 0 ∨ v = 2) = false := decide_eq_false (by omega)
    have h2 : decide (v = 1 ∨ v = 2) = false := decide_eq_false (by omega)
    rw [h0, h1, h2]
    rfl
  have h1 : (pruneDegLeOne (trianglePlusIsolated m)).numV = 3 := by
    unfold pruneDegLeOne inducedOnFilter
    dsimp only
    rw [filter_range_eq_range_of_prefix (M := 3) (by dsimp [trianglePlusIsolated]; omega)]
    · exact List.length_range
    · intro v hv
      interval_cases v <;> simp [hdeg012.1, hdeg012.2.1, hdeg012.2.2]
    · intro v hv _
      simp [hdeg_iso v hv]
  have h2 : (pruneDegOneOnly (trianglePlusIsolated m)).numV = 3 + m := by
    unfold pruneDegOneOnly inducedOnFilter
    dsimp only
    rw [List.filter_eq_self.mpr]
    · exact List.length_range
    · intro v hv
      by_cases hv3 : v < 3
      · interval_cases v <;> simp [hdeg012.1, hdeg012.2.1, hdeg012.2.2]
      · simp [hdeg_iso v (by omega)]
  exact ⟨h1, h2, fun i _ => hdeg_iso (3 + i) (by omega)⟩

/-! ## Section 2: Bounded-Depth Tree Decompositions (`twDelta`, `ptwDelta`) & Trimming -/

/-- Rooted tree of vertex bags `Finset α` for bounded-depth tree and path decompositions. -/
inductive RootedBagTree (α : Type) where
  -- Root bag `bag` together with ordered child subtrees `children`.
  | node (bag : Finset α) (children : List (RootedBagTree α))

namespace RootedBagTree

/-- Root bag of a `RootedBagTree`. -/
def rootBag {α : Type} : RootedBagTree α → Finset α
  | .node b _ => b

/-- Child list of the root of a `RootedBagTree`. -/
def children {α : Type} : RootedBagTree α → List (RootedBagTree α)
  | .node _ cs => cs

mutual
  /-- Height (maximum number of nodes along a root-to-leaf path; single node has `height = 1`). -/
  def height {α : Type} : RootedBagTree α → Nat
    | .node _ cs => 1 + listMaxHeight cs

  /-- Maximum `height` across a list of child `RootedBagTree`s (`0` on `[]`). -/
  def listMaxHeight {α : Type} : List (RootedBagTree α) → Nat
    | [] => 0
    | c :: cs => max c.height (listMaxHeight cs)
end

mutual
  /-- Maximum bag cardinality `max_{t ∈ V(T)} |X_t|` across all nodes of `T`. -/
  def maxBagSize {α : Type} : RootedBagTree α → Nat
    | .node b cs => max b.card (listMaxBagSize cs)

  /-- Maximum `maxBagSize` across a list of `RootedBagTree`s. -/
  def listMaxBagSize {α : Type} : List (RootedBagTree α) → Nat
    | [] => 0
    | c :: cs => max c.maxBagSize (listMaxBagSize cs)
end

/-- Tree-decomposition width `maxBagSize - 1` (Definition 11 of BCC '25). -/
def width {α : Type} (T : RootedBagTree α) : Nat :=
  T.maxBagSize - 1

mutual
  /-- Cone `γ(T) = ⋃_{s ∈ V(T)} X_s` of all vertices appearing in `T`. -/
  def cone {α : Type} [DecidableEq α] : RootedBagTree α → Finset α
    | .node b cs => b ∪ listCone cs

  /-- Union of `cone` across a list of `RootedBagTree`s. -/
  def listCone {α : Type} [DecidableEq α] : List (RootedBagTree α) → Finset α
    | [] => ∅
    | c :: cs => c.cone ∪ listCone cs
end

mutual
  /-- Total number of nodes `|V(T)|` in a `RootedBagTree`. -/
  def numNodes {α : Type} : RootedBagTree α → Nat
    | .node _ cs => 1 + listNumNodes cs

  /-- Sum of `numNodes` across a list of `RootedBagTree`s. -/
  def listNumNodes {α : Type} : List (RootedBagTree α) → Nat
    | [] => 0
    | c :: cs => c.numNodes + listNumNodes cs
end

mutual
  /-- Number of nodes at exact distance `d` from the root of `T`. -/
  def nodesAtDepth {α : Type} : Nat → RootedBagTree α → Nat
    | 0, .node _ _ => 1
    | d + 1, .node _ cs => listNodesAtDepth d cs

  /-- Sum of `nodesAtDepth d` across a list of child `RootedBagTree`s. -/
  def listNodesAtDepth {α : Type} : Nat → List (RootedBagTree α) → Nat
    | _, [] => 0
    | d, c :: cs => nodesAtDepth d c + listNodesAtDepth d cs
end

mutual
  /-- True iff `T` is a linear chain (every node has at most `1` child). -/
  def IsPath {α : Type} : RootedBagTree α → Prop
    | .node _ cs => cs.length ≤ 1 ∧ ListIsPath cs

  /-- Conjunction of `IsPath` across a list of `RootedBagTree`s. -/
  def ListIsPath {α : Type} : List (RootedBagTree α) → Prop
    | [] => True
    | c :: cs => c.IsPath ∧ ListIsPath cs
end

mutual
  /-- True iff some bag in `T` contains both `u` and `w`. -/
  def CoversPair {α : Type} [DecidableEq α] (u w : α) : RootedBagTree α → Prop
    | .node b cs => (u ∈ b ∧ w ∈ b) ∨ ListCoversPair u w cs

  /-- Disjunction of `CoversPair u w` across a list of `RootedBagTree`s. -/
  def ListCoversPair {α : Type} [DecidableEq α] (u w : α) : List (RootedBagTree α) → Prop
    | [] => False
    | c :: cs => c.CoversPair u w ∨ ListCoversPair u w cs
end

mutual
  /-- Subtree-connectivity (running-intersection) predicate for vertex `v` in `T`:
  1. Every child subtree satisfies `IsConnectedFor v`;
  2. If `v` lies in the root bag and in a child's cone, `v` lies in that child's root bag;
  3. If `v` lies in two distinct children's cones, `v` lies in the root bag. -/
  def IsConnectedFor {α : Type} [DecidableEq α] (v : α) : RootedBagTree α → Prop
    | .node b cs =>
        ListIsConnectedFor v cs ∧
        (∀ c ∈ cs, v ∈ b → v ∈ c.cone → v ∈ c.rootBag) ∧
        (∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length),
          i ≠ j → v ∈ (cs[i]'hi).cone → v ∈ (cs[j]'hj).cone → v ∈ b)

  /-- Conjunction of `IsConnectedFor v` across a list of `RootedBagTree`s. -/
  def ListIsConnectedFor {α : Type} [DecidableEq α] (v : α) : List (RootedBagTree α) → Prop
    | [] => True
    | c :: cs => c.IsConnectedFor v ∧ ListIsConnectedFor v cs
end

mutual
  /-- Image of a `RootedBagTree` under `f : α → β`. -/
  def map {α β : Type} [DecidableEq β] (f : α → β) : RootedBagTree α → RootedBagTree β
    | .node b cs => .node (b.image f) (listMap f cs)

  /-- List helper for `RootedBagTree.map`. -/
  def listMap {α β : Type} [DecidableEq β] (f : α → β) :
      List (RootedBagTree α) → List (RootedBagTree β)
    | [] => []
    | c :: cs => c.map f :: listMap f cs
end

mutual
  /-- Pullback of a `RootedBagTree β` along `f : α → β` onto `Finset.univ : Finset α`. -/
  def pullback {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) : RootedBagTree β → RootedBagTree α
    | .node b cs => .node (Finset.univ.filter fun a => f a ∈ b) (listPullback f cs)

  /-- List helper for `RootedBagTree.pullback`. -/
  def listPullback {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) : List (RootedBagTree β) → List (RootedBagTree α)
    | [] => []
    | c :: cs => c.pullback f :: listPullback f cs
end

/-- Every `RootedBagTree` has `1 ≤ height`. -/
theorem height_pos {α : Type} (T : RootedBagTree α) : 1 ≤ T.height := by
  cases T with
  | node _ cs => simp [height]

/-- Every child `c ∈ cs` satisfies `c.height ≤ listMaxHeight cs`. -/
theorem le_listMaxHeight_of_mem {α : Type} {c : RootedBagTree α} {cs : List (RootedBagTree α)}
    (hc : c ∈ cs) : c.height ≤ listMaxHeight cs := by
  induction cs with
  | nil => nomatch hc
  | cons x xs ih =>
      rcases List.mem_cons.mp hc with rfl | hxs
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

/-- `listMaxHeight cs ≤ M` iff every `c ∈ cs` has `c.height ≤ M`. -/
theorem listMaxHeight_le_iff {α : Type} {cs : List (RootedBagTree α)} {M : Nat} :
    listMaxHeight cs ≤ M ↔ ∀ c ∈ cs, c.height ≤ M := by
  induction cs with
  | nil => simp [listMaxHeight]
  | cons c cs ih =>
      simp only [listMaxHeight, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

/-- Every child `c ∈ cs` satisfies `c.maxBagSize ≤ listMaxBagSize cs`. -/
theorem le_listMaxBagSize_of_mem {α : Type} {c : RootedBagTree α} {cs : List (RootedBagTree α)}
    (hc : c ∈ cs) : c.maxBagSize ≤ listMaxBagSize cs := by
  induction cs with
  | nil => nomatch hc
  | cons x xs ih =>
      rcases List.mem_cons.mp hc with rfl | hxs
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

/-- `listMaxBagSize cs ≤ M` iff every `c ∈ cs` has `c.maxBagSize ≤ M`. -/
theorem listMaxBagSize_le_iff {α : Type} {cs : List (RootedBagTree α)} {M : Nat} :
    listMaxBagSize cs ≤ M ↔ ∀ c ∈ cs, c.maxBagSize ≤ M := by
  induction cs with
  | nil => simp [listMaxBagSize]
  | cons c cs ih =>
      simp only [listMaxBagSize, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

/-- Root bag cardinality is bounded by `maxBagSize`. -/
theorem rootBag_card_le_maxBagSize {α : Type} (T : RootedBagTree α) :
    T.rootBag.card ≤ T.maxBagSize := by
  cases T with
  | node b cs => exact Nat.le_max_left _ _

/-- Membership in `listCone cs` iff membership in `c.cone` for some `c ∈ cs`. -/
theorem mem_listCone_iff {α : Type} [DecidableEq α] {v : α} {cs : List (RootedBagTree α)} :
    v ∈ listCone cs ↔ ∃ c ∈ cs, v ∈ c.cone := by
  induction cs with
  | nil => simp [listCone]
  | cons c cs ih =>
      simp only [listCone, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- `rootBag` is always a subset of `cone`. -/
theorem rootBag_subset_cone {α : Type} [DecidableEq α] (T : RootedBagTree α) :
    T.rootBag ⊆ T.cone := by
  cases T with
  | node b cs => exact Finset.subset_union_left

/-- `ListCoversPair u w cs` iff `c.CoversPair u w` for some `c ∈ cs`. -/
theorem listCoversPair_iff {α : Type} [DecidableEq α] {u w : α} {cs : List (RootedBagTree α)} :
    ListCoversPair u w cs ↔ ∃ c ∈ cs, c.CoversPair u w := by
  induction cs with
  | nil => simp [ListCoversPair]
  | cons c cs ih =>
      simp only [ListCoversPair, ih, List.mem_cons, exists_eq_or_imp]

/-- `ListIsConnectedFor v cs` iff `c.IsConnectedFor v` for every `c ∈ cs`. -/
theorem listIsConnectedFor_iff {α : Type} [DecidableEq α] {v : α} {cs : List (RootedBagTree α)} :
    ListIsConnectedFor v cs ↔ ∀ c ∈ cs, c.IsConnectedFor v := by
  induction cs with
  | nil => simp [ListIsConnectedFor]
  | cons c cs ih =>
      simp only [ListIsConnectedFor, ih, List.mem_cons, forall_eq_or_imp]

/-- `ListIsPath cs` iff `c.IsPath` for every `c ∈ cs`. -/
theorem listIsPath_iff {α : Type} {cs : List (RootedBagTree α)} :
    ListIsPath cs ↔ ∀ c ∈ cs, c.IsPath := by
  induction cs with
  | nil => simp [ListIsPath]
  | cons c cs ih =>
      simp only [ListIsPath, ih, List.mem_cons, forall_eq_or_imp]

/-- If `T.CoversPair u w`, then both `u ∈ T.cone` and `w ∈ T.cone`. -/
theorem coversPair_mem_cone {α : Type} [DecidableEq α] {u w : α} :
    ∀ {T : RootedBagTree α}, T.CoversPair u w → u ∈ T.cone ∧ w ∈ T.cone
  | .node b cs, h => by
      simp only [CoversPair, listCoversPair_iff] at h
      simp only [cone, Finset.mem_union, mem_listCone_iff]
      rcases h with ⟨hu, hw⟩ | ⟨c, hc, hcov⟩
      · exact ⟨Or.inl hu, Or.inl hw⟩
      · have ih := coversPair_mem_cone hcov
        exact ⟨Or.inr ⟨c, hc, ih.1⟩, Or.inr ⟨c, hc, ih.2⟩⟩

/-- For any linear path tree `T`, `T.numNodes = T.height`. -/
theorem numNodes_eq_height_of_isPath {α : Type} :
    ∀ {T : RootedBagTree α}, T.IsPath → T.numNodes = T.height
  | .node b [], _ => rfl
  | .node b [c], hp => by
      obtain ⟨_, hc, _⟩ := hp
      have ih := numNodes_eq_height_of_isPath hc
      simp [numNodes, listNumNodes, height, listMaxHeight, ih]
  | .node b (_ :: _ :: _), hp => by
      exfalso; simp only [IsPath, List.length_cons] at hp; omega

end RootedBagTree

/-- Valid tree decomposition of `G : PatternGraph` (Definition 11 of BCC '25). -/
def IsValidTreeDecomp (G : PatternGraph) (T : RootedBagTree (Fin G.numV)) : Prop :=
  (∀ v : Fin G.numV, v ∈ T.cone) ∧
  (∀ e : Fin G.edges.length,
    T.CoversPair ⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩
      ⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩) ∧
  (∀ v : Fin G.numV, T.IsConnectedFor v)

/-- Valid path decomposition of `G : PatternGraph` (Definition 12 of BCC '25). -/
def IsValidPathDecomp (G : PatternGraph) (T : RootedBagTree (Fin G.numV)) : Prop :=
  IsValidTreeDecomp G T ∧ T.IsPath

/-- Valid tree decomposition of `G`'s pruned `deg ≥ 2` core (`coreVertSet G`, `coreEdgeSet G`),
expressed directly over ambient vertex indices `Fin G.numV` without re-indexing. -/
def IsValidCoreTreeDecomp (G : PatternGraph) (T : RootedBagTree (Fin G.numV)) : Prop :=
  T.cone = coreVertSet G ∧
  (∀ e ∈ coreEdgeSet G,
    T.CoversPair ⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩
      ⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩) ∧
  (∀ v : Fin G.numV, T.IsConnectedFor v)

/-- Trivial single-bag tree/path decomposition `.node Finset.univ []` of height `1` and width
`G.numV - 1`. -/
def trivialTreeDecomp (G : PatternGraph) : RootedBagTree (Fin G.numV) :=
  .node Finset.univ []

/-- `trivialTreeDecomp G` is always a valid path (and tree) decomposition of height `1` and width
`G.numV - 1`. -/
theorem trivialTreeDecomp_valid (G : PatternGraph) :
    IsValidPathDecomp G (trivialTreeDecomp G) ∧
    (trivialTreeDecomp G).height = 1 ∧
    (trivialTreeDecomp G).width = G.numV - 1 := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl, ?_⟩
  · intro v; simp [trivialTreeDecomp, RootedBagTree.cone]
  · intro e; simp [trivialTreeDecomp, RootedBagTree.CoversPair]
  · intro v; simp [trivialTreeDecomp, RootedBagTree.IsConnectedFor, RootedBagTree.ListIsConnectedFor]
  · simp [trivialTreeDecomp, RootedBagTree.IsPath, RootedBagTree.ListIsPath]
  · simp [trivialTreeDecomp, RootedBagTree.width, RootedBagTree.maxBagSize,
      RootedBagTree.listMaxBagSize]

private theorem maxBagSize_pos_of_mem_cone {α : Type} [DecidableEq α] {x : α} :
    ∀ {T' : RootedBagTree α}, x ∈ T'.cone → 1 ≤ T'.maxBagSize
  | .node b cs, hm => by
      simp only [RootedBagTree.cone, Finset.mem_union, RootedBagTree.mem_listCone_iff] at hm
      rcases hm with hb | ⟨c, hc, hcm⟩
      · exact Nat.le_trans (Finset.card_pos.mpr ⟨_, hb⟩) (Nat.le_max_left _ _)
      · have ih := maxBagSize_pos_of_mem_cone hcm
        exact Nat.le_trans ih (Nat.le_trans (RootedBagTree.le_listMaxBagSize_of_mem hc)
          (Nat.le_max_right _ _))

/-- Whenever `1 ≤ G.numV`, every valid tree decomposition `T` of `G` has `1 ≤ T.maxBagSize` and
`T.width + 1 = T.maxBagSize`. -/
theorem validTreeDecomp_width_add_one {G : PatternGraph} (hne : 1 ≤ G.numV)
    {T : RootedBagTree (Fin G.numV)} (hT : IsValidTreeDecomp G T) :
    T.width + 1 = T.maxBagSize := by
  have := maxBagSize_pos_of_mem_cone (hT.1 ⟨0, hne⟩)
  unfold RootedBagTree.width
  omega

/-- Existence predicate for a height-`≤ Δ` tree decomposition of `G` of width `≤ w`. -/
def HasTreeDecompAtDepth (G : PatternGraph) (Δ w : Nat) : Prop :=
  ∃ T : RootedBagTree (Fin G.numV), IsValidTreeDecomp G T ∧ T.height ≤ Δ ∧ T.width ≤ w

/-- Existence predicate for a length-`≤ Δ` path decomposition of `G` of width `≤ w`. -/
def HasPathDecompAtLength (G : PatternGraph) (Δ w : Nat) : Prop :=
  ∃ T : RootedBagTree (Fin G.numV), IsValidPathDecomp G T ∧ T.height ≤ Δ ∧ T.width ≤ w

/-- For `1 ≤ Δ`, `HasPathDecompAtLength G Δ (G.numV - 1)` always holds via `trivialTreeDecomp G`. -/
theorem hasPathDecompAtLength_numV_sub_one (G : PatternGraph) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    HasPathDecompAtLength G Δ (G.numV - 1) := by
  obtain ⟨hv, hh, hw⟩ := trivialTreeDecomp_valid G
  exact ⟨trivialTreeDecomp G, hv, hh ▸ hΔ, hw.le⟩

/-- For `1 ≤ Δ`, `HasTreeDecompAtDepth G Δ (G.numV - 1)` always holds via `trivialTreeDecomp G`. -/
theorem hasTreeDecompAtDepth_numV_sub_one (G : PatternGraph) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    HasTreeDecompAtDepth G Δ (G.numV - 1) := by
  obtain ⟨T, hv, hh, hw⟩ := hasPathDecompAtLength_numV_sub_one G hΔ
  exact ⟨T, hv.1, hh, hw⟩

/-- Bounded-depth `Δ`-treewidth `tw_Δ(G)` (Definition 13 of BCC '25; `0` when `Δ = 0`). -/
noncomputable def twDelta (G : PatternGraph) (Δ : Nat) : Nat := by
  classical
  exact if hΔ : 1 ≤ Δ then
    Nat.find ⟨G.numV - 1, hasTreeDecompAtDepth_numV_sub_one G hΔ⟩
  else 0

/-- Pruned `Δ`-treewidth `ptw_Δ(G) := tw_Δ(G^†)` using repaired `deg ≤ 1` pruning (`[BCC25-E2]`). -/
noncomputable def ptwDelta (G : PatternGraph) (Δ : Nat) : Nat :=
  twDelta (pruneDegLeOne G) Δ

/-- Bounded-length `Δ`-pathwidth `pw_Δ(G)` (Definition 15 of BCC '25; `0` when `Δ = 0`). -/
noncomputable def pwDelta (G : PatternGraph) (Δ : Nat) : Nat := by
  classical
  exact if hΔ : 1 ≤ Δ then
    Nat.find ⟨G.numV - 1, hasPathDecompAtLength_numV_sub_one G hΔ⟩
  else 0

/-- Pruned `Δ`-pathwidth `ppw_Δ(G) := pw_Δ(G^†)` using repaired `deg ≤ 1` pruning (`[BCC25-E2]`). -/
noncomputable def ppwDelta (G : PatternGraph) (Δ : Nat) : Nat :=
  pwDelta (pruneDegLeOne G) Δ

/-- Optimal height-`≤ Δ` tree decomposition achieving `width = twDelta G Δ` (`1 ≤ Δ`). -/
theorem exists_optimal_treeDecomp (G : PatternGraph) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    ∃ T : RootedBagTree (Fin G.numV),
      IsValidTreeDecomp G T ∧ T.height ≤ Δ ∧ T.width = twDelta G Δ := by
  classical
  unfold twDelta
  rw [dite_eq_left hΔ]
  let ex : ∃ w, HasTreeDecompAtDepth G Δ w := ⟨G.numV - 1, hasTreeDecompAtDepth_numV_sub_one G hΔ⟩
  obtain ⟨T, hT, hh, hw⟩ := Nat.find_spec ex
  have hge : Nat.find ex ≤ T.width := by
    by_contra hlt
    exact Nat.find_min ex (Nat.lt_of_not_le hlt) ⟨T, hT, hh, le_rfl⟩
  exact ⟨T, hT, hh, Nat.le_antisymm hw hge⟩

/-- Upper-bound equivalence `twDelta G Δ ≤ w ↔ HasTreeDecompAtDepth G Δ w` for `1 ≤ Δ`. -/
theorem twDelta_le_iff {G : PatternGraph} {Δ w : Nat} (hΔ : 1 ≤ Δ) :
    twDelta G Δ ≤ w ↔ HasTreeDecompAtDepth G Δ w := by
  classical
  constructor
  · intro hle
    obtain ⟨T, hT, hh, hw⟩ := exists_optimal_treeDecomp G hΔ
    exact ⟨T, hT, hh, hw ▸ hle⟩
  · intro hex
    unfold twDelta
    rw [dite_eq_left hΔ]
    exact Nat.find_min' _ hex

/-- Lower-bound equivalence `w ≤ twDelta G Δ` for `1 ≤ Δ`. -/
theorem le_twDelta_iff {G : PatternGraph} {Δ w : Nat} (hΔ : 1 ≤ Δ) :
    w ≤ twDelta G Δ ↔
      ∀ T : RootedBagTree (Fin G.numV), IsValidTreeDecomp G T → T.height ≤ Δ → w ≤ T.width := by
  constructor
  · intro hle T hT hh
    have htw : twDelta G Δ ≤ T.width := (twDelta_le_iff hΔ).mpr ⟨T, hT, hh, le_rfl⟩
    exact Nat.le_trans hle htw
  · intro hall
    obtain ⟨T, hT, hh, hw⟩ := exists_optimal_treeDecomp G hΔ
    exact hw ▸ hall T hT hh

/-- Optimal length-`≤ Δ` path decomposition achieving `width = pwDelta G Δ` (`1 ≤ Δ`). -/
theorem exists_optimal_pathDecomp (G : PatternGraph) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    ∃ T : RootedBagTree (Fin G.numV),
      IsValidPathDecomp G T ∧ T.height ≤ Δ ∧ T.width = pwDelta G Δ := by
  classical
  unfold pwDelta
  rw [dite_eq_left hΔ]
  let ex : ∃ w, HasPathDecompAtLength G Δ w := ⟨G.numV - 1, hasPathDecompAtLength_numV_sub_one G hΔ⟩
  obtain ⟨T, hT, hh, hw⟩ := Nat.find_spec ex
  have hge : Nat.find ex ≤ T.width := by
    by_contra hlt
    exact Nat.find_min ex (Nat.lt_of_not_le hlt) ⟨T, hT, hh, le_rfl⟩
  exact ⟨T, hT, hh, Nat.le_antisymm hw hge⟩

/-- Upper-bound equivalence `pwDelta G Δ ≤ w ↔ HasPathDecompAtLength G Δ w` for `1 ≤ Δ`. -/
theorem pwDelta_le_iff {G : PatternGraph} {Δ w : Nat} (hΔ : 1 ≤ Δ) :
    pwDelta G Δ ≤ w ↔ HasPathDecompAtLength G Δ w := by
  classical
  constructor
  · intro hle
    obtain ⟨T, hT, hh, hw⟩ := exists_optimal_pathDecomp G hΔ
    exact ⟨T, hT, hh, hw ▸ hle⟩
  · intro hex
    unfold pwDelta
    rw [dite_eq_left hΔ]
    exact Nat.find_min' _ hex

/-- Lower-bound equivalence `w ≤ pwDelta G Δ` for `1 ≤ Δ`. -/
theorem le_pwDelta_iff {G : PatternGraph} {Δ w : Nat} (hΔ : 1 ≤ Δ) :
    w ≤ pwDelta G Δ ↔
      ∀ T : RootedBagTree (Fin G.numV), IsValidPathDecomp G T → T.height ≤ Δ → w ≤ T.width := by
  constructor
  · intro hle T hT hh
    have hpw : pwDelta G Δ ≤ T.width := (pwDelta_le_iff hΔ).mpr ⟨T, hT, hh, le_rfl⟩
    exact Nat.le_trans hle hpw
  · intro hall
    obtain ⟨T, hT, hh, hw⟩ := exists_optimal_pathDecomp G hΔ
    exact hw ▸ hall T hT hh

/-- Antitonicity of `twDelta` in `Δ`: deeper trees never increase width (`1 ≤ Δ₁ ≤ Δ₂`). -/
theorem twDelta_anti (G : PatternGraph) {Δ₁ Δ₂ : Nat} (h1 : 1 ≤ Δ₁) (h12 : Δ₁ ≤ Δ₂) :
    twDelta G Δ₂ ≤ twDelta G Δ₁ := by
  obtain ⟨T, hT, hh, hw⟩ := exists_optimal_treeDecomp G h1
  exact (twDelta_le_iff (Nat.le_trans h1 h12)).mpr ⟨T, hT, Nat.le_trans hh h12, hw.le⟩

/-- Antitonicity of `pwDelta` in `Δ`: longer paths never increase width (`1 ≤ Δ₁ ≤ Δ₂`). -/
theorem pwDelta_anti (G : PatternGraph) {Δ₁ Δ₂ : Nat} (h1 : 1 ≤ Δ₁) (h12 : Δ₁ ≤ Δ₂) :
    pwDelta G Δ₂ ≤ pwDelta G Δ₁ := by
  obtain ⟨T, hT, hh, hw⟩ := exists_optimal_pathDecomp G h1
  exact (pwDelta_le_iff (Nat.le_trans h1 h12)).mpr ⟨T, hT, Nat.le_trans hh h12, hw.le⟩

/-- Every path decomposition is a tree decomposition, so `twDelta G Δ ≤ pwDelta G Δ`. -/
theorem twDelta_le_pwDelta (G : PatternGraph) (Δ : Nat) :
    twDelta G Δ ≤ pwDelta G Δ := by
  by_cases hΔ : 1 ≤ Δ
  · obtain ⟨T, hT, hh, hw⟩ := exists_optimal_pathDecomp G hΔ
    exact (twDelta_le_iff hΔ).mpr ⟨T, hT.1, hh, hw.le⟩
  · unfold twDelta pwDelta
    rw [dite_eq_right hΔ, dite_eq_right hΔ]

/-- **[BCC25-E3] Exact `1`-Treewidth Formula (`twDelta_one_eq`):**
for every nonempty `G : PatternGraph` (`1 ≤ G.numV`), `tw_1(G) = |V(G)| - 1`. -/
theorem twDelta_one_eq (G : PatternGraph) (_hne : 1 ≤ G.numV) :
    twDelta G 1 = G.numV - 1 := by
  apply Nat.le_antisymm
  · exact (twDelta_le_iff le_rfl).mpr (hasTreeDecompAtDepth_numV_sub_one G le_rfl)
  · rw [le_twDelta_iff le_rfl]
    intro T hT hh
    cases T with
    | node b cs =>
        have hcs : cs = [] := by
          cases cs with
          | nil => rfl
          | cons c rest =>
              have hcpos := c.height_pos
              dsimp only [RootedBagTree.height, RootedBagTree.listMaxHeight] at hh
              omega
        subst hcs
        have hb : b = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          have hv := hT.1 v
          simpa [RootedBagTree.cone, RootedBagTree.listCone] using hv
        subst hb
        simp [RootedBagTree.width, RootedBagTree.maxBagSize, RootedBagTree.listMaxBagSize]

/-- **[BCC25-E3] Refutation of `tw_1(H) = |V(H)|` Off-by-One (`twDelta_one_ne_numV`):**
for every nonempty `G : PatternGraph` (`1 ≤ G.numV`), `tw_1(G) ≠ G.numV`. -/
theorem twDelta_one_ne_numV (G : PatternGraph) (hne : 1 ≤ G.numV) :
    twDelta G 1 ≠ G.numV := by
  rw [twDelta_one_eq G hne]
  omega

/-- Exact `1`-pathwidth formula `pw_1(G) = |V(G)| - 1`. -/
theorem pwDelta_one_eq (G : PatternGraph) (hne : 1 ≤ G.numV) :
    pwDelta G 1 = G.numV - 1 := by
  apply Nat.le_antisymm
  · exact (pwDelta_le_iff le_rfl).mpr (hasPathDecompAtLength_numV_sub_one G le_rfl)
  · exact Nat.le_trans (twDelta_one_eq G hne).symm.le (twDelta_le_pwDelta G 1)

/-- Vertex-cover upper bound `tw_2(G) ≤ |C|` (BCC '25 Section 3.1): any vertex cover `C` of `G`
induces a height-`≤ 2` star tree decomposition of width `≤ |C|`. -/
theorem twDelta_two_le_vertexCover (G : PatternGraph) (C : Finset (Fin G.numV))
    (hcov : ∀ e : Fin G.edges.length,
      (⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩ : Fin G.numV) ∈ C ∨
      (⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩ : Fin G.numV) ∈ C) :
    twDelta G 2 ≤ C.card := by
  let rest : List (Fin G.numV) := (List.finRange G.numV).filter fun v => decide (v ∉ C)
  let T : RootedBagTree (Fin G.numV) :=
    .node C (rest.map fun v => .node (insert v C) [])
  refine (twDelta_le_iff (by decide : 1 ≤ 2)).mpr ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ C
    · exact Finset.mem_union_left _ hv
    · refine Finset.mem_union_right _ (RootedBagTree.mem_listCone_iff.mpr ?_)
      have hmem : v ∈ rest := List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
      exact ⟨.node (insert v C) [], List.mem_map.mpr ⟨v, hmem, rfl⟩,
        Finset.mem_union_left _ (Finset.mem_insert_self v C)⟩
  · intro e
    let u : Fin G.numV := ⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩
    let w : Fin G.numV := ⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩
    by_cases hu : u ∈ C
    · by_cases hw : w ∈ C
      · exact Or.inl ⟨hu, hw⟩
      · refine Or.inr (RootedBagTree.listCoversPair_iff.mpr ?_)
        have hmem : w ∈ rest := List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw⟩
        exact ⟨.node (insert w C) [], List.mem_map.mpr ⟨w, hmem, rfl⟩,
          Or.inl ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self w C⟩⟩
    · have hw : w ∈ C := (hcov e).resolve_left hu
      refine Or.inr (RootedBagTree.listCoversPair_iff.mpr ?_)
      have hmem : u ∈ rest := List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩
      exact ⟨.node (insert u C) [], List.mem_map.mpr ⟨u, hmem, rfl⟩,
        Or.inl ⟨Finset.mem_insert_self u C, Finset.mem_insert_of_mem hw⟩⟩
  · intro v
    refine ⟨RootedBagTree.listIsConnectedFor_iff.mpr ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      refine ⟨trivial, ?_, ?_⟩
      · intro _ h; nomatch h
      · intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    · intro c hc hvC _
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      exact Finset.mem_insert_of_mem hvC
    · intro i j hi hj hij hvi hvj
      by_contra hnv
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hvi hvj
      have hi_eq : rest[i]'hi = v := by
        simp only [RootedBagTree.cone, RootedBagTree.listCone, Finset.union_empty,
          Finset.mem_insert] at hvi
        exact (hvi.resolve_right hnv).symm
      have hj_eq : rest[j]'hj = v := by
        simp only [RootedBagTree.cone, RootedBagTree.listCone, Finset.union_empty,
          Finset.mem_insert] at hvj
        exact (hvj.resolve_right hnv).symm
      have hnd : rest.Nodup := (List.nodup_finRange G.numV).filter _
      exact hij ((List.Nodup.getElem_inj_iff hnd).mp (hi_eq.trans hj_eq.symm))
  · dsimp only [T, RootedBagTree.height]
    suffices RootedBagTree.listMaxHeight (rest.map fun v => RootedBagTree.node (insert v C) []) ≤ 1 by
      omega
    rw [RootedBagTree.listMaxHeight_le_iff]
    intro c hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    rfl
  · dsimp only [RootedBagTree.width, T, RootedBagTree.maxBagSize]
    suffices max C.card (RootedBagTree.listMaxBagSize
        (rest.map fun v => RootedBagTree.node (insert v C) [])) ≤ C.card + 1 by
      omega
    rw [Nat.max_le]
    refine ⟨by omega, RootedBagTree.listMaxBagSize_le_iff.mpr fun c hc => ?_⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
    simp only [RootedBagTree.maxBagSize, RootedBagTree.listMaxBagSize, Nat.max_zero]
    exact Finset.card_insert_le u C

/-! ## Section 2B: Cone-Trimming (`|V(T)| ≤ Δ · |V(G)|`) & Core-Subset Equivalence -/

namespace RootedBagTree

mutual
  /-- Constructively prune redundant child subtrees whose cone is already contained in the
  parent bag (`c'.cone ⊆ b`), preserving validity while bounding node count by `Δ · |V(G)|`. -/
  def trim {α : Type} [DecidableEq α] : RootedBagTree α → RootedBagTree α
    | .node b cs => .node b (listTrimFilter b cs)

  /-- Filter trimmed children keeping strictly those adding at least one vertex outside `b`. -/
  def listTrimFilter {α : Type} [DecidableEq α] (b : Finset α) :
      List (RootedBagTree α) → List (RootedBagTree α)
    | [] => []
    | c :: cs =>
        let c' := c.trim
        if c'.cone ⊆ b then listTrimFilter b cs else c' :: listTrimFilter b cs
end

mutual
  /-- True iff every child `c` of every node `.node b cs` satisfies `¬ (c.cone ⊆ b)`. -/
  def IsTrimmed {α : Type} [DecidableEq α] : RootedBagTree α → Prop
    | .node b cs => (∀ c ∈ cs, ¬ (c.cone ⊆ b)) ∧ ListIsTrimmed cs

  /-- Conjunction of `IsTrimmed` across a list of `RootedBagTree`s. -/
  def ListIsTrimmed {α : Type} [DecidableEq α] : List (RootedBagTree α) → Prop
    | [] => True
    | c :: cs => c.IsTrimmed ∧ ListIsTrimmed cs
end

private theorem mem_listTrimFilter_iff {α : Type} [DecidableEq α] (b : Finset α)
    (t : RootedBagTree α) :
    ∀ cs : List (RootedBagTree α),
      t ∈ listTrimFilter b cs ↔ ¬ (t.cone ⊆ b) ∧ ∃ c ∈ cs, c.trim = t
  | [] => by simp [listTrimFilter]
  | c :: cs => by
      dsimp only [listTrimFilter]
      by_cases hsub : c.trim.cone ⊆ b
      · rw [ite_eq_left hsub, mem_listTrimFilter_iff b t cs]
        constructor
        · rintro ⟨hnsub, c₀, hc₀, rfl⟩
          exact ⟨hnsub, c₀, List.mem_cons_of_mem c hc₀, rfl⟩
        · rintro ⟨hnsub, c₀, hc₀, rfl⟩
          rcases List.mem_cons.mp hc₀ with rfl | hc₀'
          · exact absurd hsub hnsub
          · exact ⟨hnsub, c₀, hc₀', rfl⟩
      · rw [ite_eq_right hsub, List.mem_cons, mem_listTrimFilter_iff b t cs]
        constructor
        · rintro (rfl | ⟨hnsub, c₀, hc₀, rfl⟩)
          · exact ⟨hsub, c, List.mem_cons_self, rfl⟩
          · exact ⟨hnsub, c₀, List.mem_cons_of_mem c hc₀, rfl⟩
        · rintro ⟨hnsub, c₀, hc₀, rfl⟩
          rcases List.mem_cons.mp hc₀ with rfl | hc₀'
          · exact Or.inl rfl
          · exact Or.inr ⟨hnsub, c₀, hc₀', rfl⟩

/-- `trim` preserves `rootBag`. -/
theorem trim_rootBag {α : Type} [DecidableEq α] (T : RootedBagTree α) :
    T.trim.rootBag = T.rootBag := by
  cases T; rfl

mutual
  /-- `trim` preserves `cone` identically. -/
  theorem trim_cone {α : Type} [DecidableEq α] :
      ∀ T : RootedBagTree α, T.trim.cone = T.cone
    | .node b cs => by
        dsimp only [trim, cone]
        exact listTrimFilter_union_cone b cs

  /-- Helper: `b ∪ listCone (listTrimFilter b cs) = b ∪ listCone cs`. -/
  theorem listTrimFilter_union_cone {α : Type} [DecidableEq α] (b : Finset α) :
      ∀ cs : List (RootedBagTree α),
        b ∪ listCone (listTrimFilter b cs) = b ∪ listCone cs
    | [] => rfl
    | c :: cs => by
        dsimp only [listTrimFilter, listCone]
        have ihc := trim_cone c
        have ihs := listTrimFilter_union_cone b cs
        by_cases hsub : c.trim.cone ⊆ b
        · rw [ite_eq_left hsub, ihs]
          rw [ihc] at hsub
          ext x
          simp only [Finset.mem_union]
          exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)),
            fun h => h.elim Or.inl (fun h2 => h2.elim (fun hc => Or.inl (hsub hc))
              (fun hcs => Or.inr hcs))⟩
        · rw [ite_eq_right hsub]
          dsimp only [listCone]
          rw [ihc]
          ext x
          simp only [Finset.mem_union]
          have hmem : x ∈ b ∨ x ∈ listCone (listTrimFilter b cs) ↔ x ∈ b ∨ x ∈ listCone cs := by
            simpa only [Finset.mem_union] using Finset.ext_iff.mp ihs x
          tauto
end

mutual
  /-- `trim` never increases `height`. -/
  theorem trim_height_le {α : Type} [DecidableEq α] :
      ∀ T : RootedBagTree α, T.trim.height ≤ T.height
    | .node b cs => Nat.add_le_add_left (listTrimFilter_height_le b cs) 1

  /-- `listMaxHeight (listTrimFilter b cs) ≤ listMaxHeight cs`. -/
  theorem listTrimFilter_height_le {α : Type} [DecidableEq α] (b : Finset α) :
      ∀ cs : List (RootedBagTree α),
        listMaxHeight (listTrimFilter b cs) ≤ listMaxHeight cs
    | [] => le_rfl
    | c :: cs => by
        dsimp only [listTrimFilter, listMaxHeight]
        have ihc := trim_height_le c
        have ihs := listTrimFilter_height_le b cs
        split_ifs
        · exact Nat.le_trans ihs (Nat.le_max_right _ _)
        · dsimp only [listMaxHeight]
          exact max_le_max ihc ihs
end

mutual
  /-- `trim` never increases `maxBagSize`. -/
  theorem trim_maxBagSize_le {α : Type} [DecidableEq α] :
      ∀ T : RootedBagTree α, T.trim.maxBagSize ≤ T.maxBagSize
    | .node b cs => max_le_max le_rfl (listTrimFilter_maxBagSize_le b cs)

  /-- `listMaxBagSize (listTrimFilter b cs) ≤ listMaxBagSize cs`. -/
  theorem listTrimFilter_maxBagSize_le {α : Type} [DecidableEq α] (b : Finset α) :
      ∀ cs : List (RootedBagTree α),
        listMaxBagSize (listTrimFilter b cs) ≤ listMaxBagSize cs
    | [] => le_rfl
    | c :: cs => by
        dsimp only [listTrimFilter, listMaxBagSize]
        have ihc := trim_maxBagSize_le c
        have ihs := listTrimFilter_maxBagSize_le b cs
        split_ifs
        · exact Nat.le_trans ihs (Nat.le_max_right _ _)
        · dsimp only [listMaxBagSize]
          exact max_le_max ihc ihs
end

/-- `trim` never increases `width`. -/
theorem trim_width_le {α : Type} [DecidableEq α] (T : RootedBagTree α) :
    T.trim.width ≤ T.width :=
  Nat.sub_le_sub_right T.trim_maxBagSize_le 1

mutual
  /-- `trim` produces a tree satisfying `IsTrimmed`. -/
  theorem trim_isTrimmed {α : Type} [DecidableEq α] :
      ∀ T : RootedBagTree α, T.trim.IsTrimmed
    | .node b cs =>
        ⟨fun t ht => ((mem_listTrimFilter_iff b t cs).mp ht).1, listTrimFilter_isTrimmed b cs⟩

  /-- Helper: `ListIsTrimmed (listTrimFilter b cs)`. -/
  theorem listTrimFilter_isTrimmed {α : Type} [DecidableEq α] (b : Finset α) :
      ∀ cs : List (RootedBagTree α), ListIsTrimmed (listTrimFilter b cs)
    | [] => trivial
    | c :: cs => by
        dsimp only [listTrimFilter]
        have ihc := trim_isTrimmed c
        have ihs := listTrimFilter_isTrimmed b cs
        split_ifs
        · exact ihs
        · exact ⟨ihc, ihs⟩
end

mutual
  /-- `trim` preserves `CoversPair u w`. -/
  theorem trim_coversPair {α : Type} [DecidableEq α] {u w : α} :
      ∀ {T : RootedBagTree α}, T.CoversPair u w → T.trim.CoversPair u w
    | .node b cs, h => by
        dsimp only [trim, CoversPair] at h ⊢
        rcases h with h0 | hcs
        · exact Or.inl h0
        · exact listTrimFilter_coversPair b hcs

  /-- Helper for `trim_coversPair` on child lists. -/
  theorem listTrimFilter_coversPair {α : Type} [DecidableEq α] {u w : α} (b : Finset α) :
      ∀ {cs : List (RootedBagTree α)},
        ListCoversPair u w cs → (u ∈ b ∧ w ∈ b) ∨ ListCoversPair u w (listTrimFilter b cs)
    | [], h => nomatch h
    | c :: cs, h => by
        dsimp only [listTrimFilter, ListCoversPair] at h ⊢
        rcases h with hc | hcs
        · have ihc := trim_coversPair hc
          by_cases hsub : c.trim.cone ⊆ b
          · have hmem := coversPair_mem_cone ihc
            exact Or.inl ⟨hsub hmem.1, hsub hmem.2⟩
          · rw [ite_eq_right hsub]
            exact Or.inr (Or.inl ihc)
        · rcases listTrimFilter_coversPair b hcs with h0 | hrest
          · exact Or.inl h0
          · split_ifs
            · exact Or.inr hrest
            · exact Or.inr (Or.inr hrest)
end

private theorem listTrimFilter_sublist_idx {α : Type} [DecidableEq α] (b : Finset α) :
    ∀ (cs : List (RootedBagTree α)),
      ∃ f : (i : Nat) → i < (listTrimFilter b cs).length → Fin cs.length,
        (∀ (i j : Nat) (hi : i < (listTrimFilter b cs).length)
          (hj : j < (listTrimFilter b cs).length),
          f i hi = f j hj → i = j) ∧
        ∀ (i : Nat) (hi : i < (listTrimFilter b cs).length),
          GetElem.getElem (listTrimFilter b cs) i hi = (cs[(f i hi).val]'(f i hi).isLt).trim
  | [] => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | c :: cs => by
      obtain ⟨f, hfinj, hfget⟩ := listTrimFilter_sublist_idx b cs
      dsimp only [listTrimFilter]
      by_cases hsub : c.trim.cone ⊆ b
      · rw [ite_eq_left hsub]
        exact ⟨fun i hi => (f i hi).succ,
          fun i j hi hj h => hfinj i j hi hj (Fin.succ_inj.mp h),
          fun i hi => hfget i hi⟩
      · rw [ite_eq_right hsub]
        let g : (i : Nat) → i < (c.trim :: listTrimFilter b cs).length → Fin (c :: cs).length
          | 0, _ => ⟨0, Nat.zero_lt_succ _⟩
          | i + 1, hi => (f i (Nat.lt_of_succ_lt_succ hi)).succ
        refine ⟨g, ?_, ?_⟩
        · intro i j hi hj hij
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j' => exact absurd hij.symm (Fin.succ_ne_zero _)
          | succ i' =>
              cases j with
              | zero => exact absurd hij (Fin.succ_ne_zero _)
              | succ j' =>
                  exact congrArg (· + 1) (hfinj i' j'
                    (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                    (Fin.succ_inj.mp hij))
        · intro i hi
          cases i with
          | zero => rfl
          | succ i' => exact hfget i' (Nat.lt_of_succ_lt_succ hi)

mutual
  /-- `trim` preserves subtree connectivity `IsConnectedFor v`. -/
  theorem trim_isConnectedFor {α : Type} [DecidableEq α] {v : α} :
      ∀ {T : RootedBagTree α}, T.IsConnectedFor v → T.trim.IsConnectedFor v
    | .node b cs, ⟨hlist, hroot, hdisj⟩ => by
        dsimp only [trim, IsConnectedFor]
        refine ⟨listTrimFilter_isConnectedFor b hlist, ?_, ?_⟩
        · intro t ht hvb hvt
          obtain ⟨_, c, hc, rfl⟩ := (mem_listTrimFilter_iff b t cs).mp ht
          rw [trim_cone] at hvt
          rw [trim_rootBag]
          exact hroot c hc hvb hvt
        · intro i j hi hj hij hvi hvj
          obtain ⟨f, hfinj, hfget⟩ := listTrimFilter_sublist_idx b cs
          let fi := f i hi
          let fj := f j hj
          have hne : fi.val ≠ fj.val := fun heq =>
            hij (hfinj i j hi hj (Fin.ext heq))
          have h1 : GetElem.getElem (listTrimFilter b cs) i hi = (cs[fi.val]'fi.isLt).trim :=
            hfget i hi
          have h2 : GetElem.getElem (listTrimFilter b cs) j hj = (cs[fj.val]'fj.isLt).trim :=
            hfget j hj
          rw [h1, trim_cone] at hvi
          rw [h2, trim_cone] at hvj
          exact hdisj fi.val fj.val fi.isLt fj.isLt hne hvi hvj

  /-- Helper for `trim_isConnectedFor` on child lists. -/
  theorem listTrimFilter_isConnectedFor {α : Type} [DecidableEq α] {v : α} (b : Finset α) :
      ∀ {cs : List (RootedBagTree α)},
        ListIsConnectedFor v cs → ListIsConnectedFor v (listTrimFilter b cs)
    | [], _ => trivial
    | c :: cs, ⟨hc, hcs⟩ => by
        dsimp only [listTrimFilter]
        have ihc := trim_isConnectedFor hc
        have ihs := listTrimFilter_isConnectedFor b hcs
        split_ifs
        · exact ihs
        · exact ⟨ihc, ihs⟩
end

private theorem listTrimFilter_length_le {α : Type} [DecidableEq α] (b : Finset α) :
    ∀ cs : List (RootedBagTree α), (listTrimFilter b cs).length ≤ cs.length
  | [] => le_rfl
  | c :: cs => by
      dsimp only [listTrimFilter]
      have ih := listTrimFilter_length_le b cs
      split_ifs <;> simp only [List.length_cons] <;> omega

mutual
  /-- `trim` preserves `IsPath`. -/
  theorem trim_isPath {α : Type} [DecidableEq α] :
      ∀ {T : RootedBagTree α}, T.IsPath → T.trim.IsPath
    | .node b cs, ⟨hlen, hlist⟩ =>
        ⟨Nat.le_trans (listTrimFilter_length_le b cs) hlen, listTrimFilter_isPath b hlist⟩

  /-- Helper for `trim_isPath` on child lists. -/
  theorem listTrimFilter_isPath {α : Type} [DecidableEq α] (b : Finset α) :
      ∀ {cs : List (RootedBagTree α)}, ListIsPath cs → ListIsPath (listTrimFilter b cs)
    | [], _ => trivial
    | c :: cs, ⟨hc, hcs⟩ => by
        dsimp only [listTrimFilter]
        have ihc := trim_isPath hc
        have ihs := listTrimFilter_isPath b hcs
        split_ifs
        · exact ihs
        · exact ⟨ihc, ihs⟩
end

mutual
  /-- For `d ≥ T.height`, `nodesAtDepth d T = 0`. -/
  theorem nodesAtDepth_eq_zero_of_ge {α : Type} :
      ∀ (d : Nat) (T : RootedBagTree α), T.height ≤ d → nodesAtDepth d T = 0
    | 0, T, h => absurd h (Nat.not_le_of_gt T.height_pos)
    | d + 1, .node _ cs, h => by
        dsimp only [height] at h
        exact listNodesAtDepth_eq_zero_of_ge d cs (by omega)

  /-- Helper: `listNodesAtDepth d cs = 0` when `listMaxHeight cs ≤ d`. -/
  theorem listNodesAtDepth_eq_zero_of_ge {α : Type} :
      ∀ (d : Nat) (cs : List (RootedBagTree α)), listMaxHeight cs ≤ d → listNodesAtDepth d cs = 0
    | _, [], _ => rfl
    | d, c :: cs, h => by
        dsimp only [listMaxHeight] at h
        rw [Nat.max_le] at h
        dsimp only [listNodesAtDepth]
        rw [nodesAtDepth_eq_zero_of_ge d c h.1, listNodesAtDepth_eq_zero_of_ge d cs h.2]
end

mutual
  /-- Sum of `nodesAtDepth d T` over `0 ≤ d < H` equals `T.numNodes` whenever `T.height ≤ H`. -/
  theorem sum_nodesAtDepth_eq_numNodes {α : Type} :
      ∀ (H : Nat) (T : RootedBagTree α), T.height ≤ H →
        (∑ d ∈ Finset.range H, nodesAtDepth d T) = T.numNodes
    | 0, T, h => absurd h (Nat.not_le_of_gt T.height_pos)
    | H + 1, .node b cs, h => by
        rw [Finset.sum_range_succ']
        dsimp only [nodesAtDepth, numNodes]
        dsimp only [height] at h
        rw [Nat.add_comm _ 1, sum_listNodesAtDepth_eq_listNumNodes H cs (by omega)]

  /-- Helper: sum of `listNodesAtDepth d cs` over `d < H` equals `listNumNodes cs`. -/
  theorem sum_listNodesAtDepth_eq_listNumNodes {α : Type} :
      ∀ (H : Nat) (cs : List (RootedBagTree α)), listMaxHeight cs ≤ H →
        (∑ d ∈ Finset.range H, listNodesAtDepth d cs) = listNumNodes cs
    | _, [], _ => by simp [listNodesAtDepth, listNumNodes]
    | H, c :: cs, h => by
        dsimp only [listMaxHeight] at h
        rw [Nat.max_le] at h
        dsimp only [listNodesAtDepth, listNumNodes]
        rw [Finset.sum_add_distrib, sum_nodesAtDepth_eq_numNodes H c h.1,
          sum_listNodesAtDepth_eq_listNumNodes H cs h.2]
end

private theorem sum_disjoint_diff_card_le {α : Type} [DecidableEq α] (b : Finset α)
    (cs : List (RootedBagTree α))
    (hdisj : ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length),
      i ≠ j → ∀ v, v ∈ (cs[i]'hi).cone → v ∈ (cs[j]'hj).cone → v ∈ b) :
    (∑ i : Fin cs.length, ((cs[i.val]'i.isLt).cone \ b).card) ≤
      ((.node b cs : RootedBagTree α).cone \ b).card := by
  have hpw : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
      (fun i : Fin cs.length => (cs[i.val]'i.isLt).cone \ b) := by
    intro i _ j _ hij
    change Disjoint ((cs[i.val]'i.isLt).cone \ b) ((cs[j.val]'j.isLt).cone \ b)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [Finset.mem_sdiff] at hvi hvj
    exact hvi.2 (hdisj i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h)) v hvi.1 hvj.1)
  rw [← Finset.card_biUnion hpw]
  refine Finset.card_le_card ?_
  intro v hv
  rw [Finset.mem_biUnion] at hv
  obtain ⟨i, _, hvi⟩ := hv
  rw [Finset.mem_sdiff] at hvi ⊢
  refine ⟨Finset.mem_union_right _ (mem_listCone_iff.mpr ⟨cs[i.val]'i.isLt,
    List.getElem_mem i.isLt, hvi.1⟩), hvi.2⟩

private theorem list_map_sum_eq_fin_sum {β : Type} (l : List β) (f : β → Nat) :
    (l.map f).sum = ∑ i : Fin l.length, f (l[i.val]'i.isLt) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      let l' := hd :: tl
      let z0 : Fin (tl.length + 1) := 0
      rw [List.map_cons, List.sum_cons, ih]
      symm
      change (∑ i : Fin (tl.length + 1), f (l'[i])) = _
      rw [Fin.sum_univ_succ]
      rfl

private theorem listNodesAtDepth_eq_map_sum {α : Type} (d : Nat) :
    ∀ cs : List (RootedBagTree α), listNodesAtDepth d cs = (cs.map (nodesAtDepth d)).sum
  | [] => rfl
  | c :: cs => by
      dsimp only [listNodesAtDepth]
      rw [List.map_cons, List.sum_cons, listNodesAtDepth_eq_map_sum d cs]

private theorem listIsTrimmed_iff {α : Type} [DecidableEq α] {cs : List (RootedBagTree α)} :
    ListIsTrimmed cs ↔ ∀ c ∈ cs, c.IsTrimmed := by
  induction cs with
  | nil => simp [ListIsTrimmed]
  | cons c cs ih => simp only [ListIsTrimmed, ih, List.mem_cons, forall_eq_or_imp]

/-- In any trimmed, connected `RootedBagTree`, every positive depth `d + 1` has at most
`(T.cone \ T.rootBag).card` nodes. -/
theorem nodesAtDepth_succ_le_cone_sdiff {α : Type} [DecidableEq α] :
    ∀ (d : Nat) (T : RootedBagTree α),
      T.IsTrimmed → (∀ v ∈ T.cone, T.IsConnectedFor v) →
      nodesAtDepth (d + 1) T ≤ (T.cone \ T.rootBag).card
  | 0, .node b cs, ⟨htrim, _⟩, hconn => by
      dsimp only [nodesAtDepth, rootBag]
      rw [listNodesAtDepth_eq_map_sum 0]
      have h1 : (cs.map (nodesAtDepth 0)).sum = ∑ _i : Fin cs.length, 1 := by
        rw [list_map_sum_eq_fin_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hci : cs[i.val]'i.isLt
        rfl
      rw [h1]
      have hpos : ∀ i : Fin cs.length, 1 ≤ ((cs[i.val]'i.isLt).cone \ b).card := by
        intro i
        rw [Nat.succ_le_iff, Finset.card_pos, Finset.sdiff_nonempty]
        exact htrim (cs[i.val]'i.isLt) (List.getElem_mem i.isLt)
      refine Nat.le_trans (Finset.sum_le_sum fun i _ => hpos i) ?_
      refine sum_disjoint_diff_card_le b cs fun i j hi hj hij v hvi hvj => ?_
      have hv_cone : v ∈ (RootedBagTree.node b cs).cone :=
        Finset.mem_union_right _ (mem_listCone_iff.mpr ⟨cs[i]'hi, List.getElem_mem hi, hvi⟩)
      exact (hconn v hv_cone).2.2 i j hi hj hij hvi hvj
  | d + 1, .node b cs, ⟨_, hlist_trim⟩, hconn => by
      dsimp only [nodesAtDepth, rootBag]
      rw [listNodesAtDepth_eq_map_sum (d + 1), list_map_sum_eq_fin_sum]
      have hchild : ∀ i : Fin cs.length,
          nodesAtDepth (d + 1) (cs[i.val]'i.isLt) ≤ ((cs[i.val]'i.isLt).cone \ b).card := by
        intro i
        let ci := cs[i.val]'i.isLt
        have hci_mem : ci ∈ cs := List.getElem_mem i.isLt
        have hci_trim : ci.IsTrimmed := (listIsTrimmed_iff.mp hlist_trim) ci hci_mem
        have hci_conn : ∀ v ∈ ci.cone, ci.IsConnectedFor v := by
          intro v hv
          have hv_all : v ∈ (RootedBagTree.node b cs).cone :=
            Finset.mem_union_right _ (mem_listCone_iff.mpr ⟨ci, hci_mem, hv⟩)
          exact (listIsConnectedFor_iff.mp (hconn v hv_all).1) ci hci_mem
        have ih := nodesAtDepth_succ_le_cone_sdiff d ci hci_trim hci_conn
        refine Nat.le_trans ih (Finset.card_le_card fun v hv => ?_)
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨hv.1, fun hvb => hv.2 ?_⟩
        have hv_all : v ∈ (RootedBagTree.node b cs).cone :=
          Finset.mem_union_right _ (mem_listCone_iff.mpr ⟨ci, hci_mem, hv.1⟩)
        exact (hconn v hv_all).2.1 ci hci_mem hvb hv.1
      refine Nat.le_trans (Finset.sum_le_sum fun i _ => hchild i) ?_
      refine sum_disjoint_diff_card_le b cs fun i j hi hj hij v hvi hvj => ?_
      have hv_cone : v ∈ (RootedBagTree.node b cs).cone :=
        Finset.mem_union_right _ (mem_listCone_iff.mpr ⟨cs[i]'hi, List.getElem_mem hi, hvi⟩)
      exact (hconn v hv_cone).2.2 i j hi hj hij hvi hvj

/-- **Trimmed Tree Node-Count Bound (`trimmed_numNodes_le`):**
every trimmed connected `RootedBagTree` satisfies
`T.numNodes ≤ 1 + (T.height - 1) * T.cone.card`. -/
theorem trimmed_numNodes_le {α : Type} [DecidableEq α] (T : RootedBagTree α)
    (htrim : T.IsTrimmed) (hconn : ∀ v ∈ T.cone, T.IsConnectedFor v) :
    T.numNodes ≤ 1 + (T.height - 1) * T.cone.card := by
  have hhpos := T.height_pos
  have hEq : T.height = (T.height - 1) + 1 := by omega
  rw [← sum_nodesAtDepth_eq_numNodes T.height T le_rfl, hEq, Finset.sum_range_succ']
  have h0 : nodesAtDepth 0 T = 1 := by cases T; rfl
  rw [h0, Nat.add_comm _ 1]
  refine Nat.add_le_add_left ?_ 1
  calc (∑ k ∈ Finset.range (T.height - 1), nodesAtDepth (k + 1) T)
      ≤ ∑ _k ∈ Finset.range (T.height - 1), T.cone.card := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact Nat.le_trans (nodesAtDepth_succ_le_cone_sdiff k T htrim hconn)
          (Finset.card_le_card Finset.sdiff_subset)
    _ = (T.height - 1) * T.cone.card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end RootedBagTree

/-- Trimming preserves `IsValidTreeDecomp G` and bounds `numNodes ≤ 1 + (Δ - 1) * G.numV`. -/
theorem trim_validTreeDecomp {G : PatternGraph} {T : RootedBagTree (Fin G.numV)}
    (hT : IsValidTreeDecomp G T) :
    IsValidTreeDecomp G T.trim ∧
    T.trim.height ≤ T.height ∧
    T.trim.width ≤ T.width ∧
    T.trim.numNodes ≤ 1 + (T.height - 1) * G.numV := by
  have hvalid : IsValidTreeDecomp G T.trim :=
    ⟨fun v => T.trim_cone.symm ▸ hT.1 v,
     fun e => T.trim_coversPair (hT.2.1 e),
     fun v => T.trim_isConnectedFor (hT.2.2 v)⟩
  have hnodes1 := T.trim.trimmed_numNodes_le T.trim_isTrimmed (fun v _ => hvalid.2.2 v)
  have hcard_le : T.trim.cone.card ≤ G.numV := by
    simpa using Finset.card_le_univ T.trim.cone
  have hsub_le : T.trim.height - 1 ≤ T.height - 1 := Nat.sub_le_sub_right T.trim_height_le 1
  have hnodes2 : T.trim.numNodes ≤ 1 + (T.height - 1) * G.numV :=
    Nat.le_trans hnodes1 (Nat.add_le_add_left (Nat.mul_le_mul hsub_le hcard_le) 1)
  exact ⟨hvalid, T.trim_height_le, T.trim_width_le, hnodes2⟩

/-- Existence of an optimal height-`≤ Δ` tree decomposition of `G` with at most
`1 + (Δ - 1) * G.numV` nodes (`1 ≤ Δ`). -/
theorem exists_trimmed_optimal_treeDecomp (G : PatternGraph) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    ∃ T : RootedBagTree (Fin G.numV),
      IsValidTreeDecomp G T ∧
      T.height ≤ Δ ∧
      T.width = twDelta G Δ ∧
      T.numNodes ≤ 1 + (Δ - 1) * G.numV := by
  obtain ⟨T₀, hT₀, hh₀, hw₀⟩ := exists_optimal_treeDecomp G hΔ
  obtain ⟨hv, hh, hw, hnodes⟩ := trim_validTreeDecomp hT₀
  have hhΔ : T₀.trim.height ≤ Δ := Nat.le_trans hh hh₀
  have hge : twDelta G Δ ≤ T₀.trim.width := (twDelta_le_iff hΔ).mpr ⟨T₀.trim, hv, hhΔ, le_rfl⟩
  have hle : T₀.trim.width ≤ twDelta G Δ := hw₀ ▸ hw
  have hnodes' : T₀.trim.numNodes ≤ 1 + (Δ - 1) * G.numV :=
    Nat.le_trans hnodes (Nat.add_le_add_left
      (Nat.mul_le_mul_right G.numV (Nat.sub_le_sub_right hh₀ 1)) 1)
  exact ⟨T₀.trim, hv, hhΔ, Nat.le_antisymm hle hge, hnodes'⟩

section CoreEquiv

mutual
  private theorem pullback_height_eq {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) :
      ∀ T : RootedBagTree β, (T.pullback f).height = T.height
    | .node _ cs => congrArg (1 + ·) (listPullback_height_eq f cs)

  private theorem listPullback_height_eq {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) :
      ∀ cs : List (RootedBagTree β),
        RootedBagTree.listMaxHeight (RootedBagTree.listPullback f cs) =
          RootedBagTree.listMaxHeight cs
    | [] => rfl
    | c :: cs => by
        dsimp only [RootedBagTree.listPullback, RootedBagTree.listMaxHeight]
        rw [pullback_height_eq f c, listPullback_height_eq f cs]
end

mutual
  private theorem pullback_maxBagSize_le {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) :
      ∀ T : RootedBagTree β, (T.pullback f).maxBagSize ≤ T.maxBagSize
    | .node b cs => by
        dsimp only [RootedBagTree.pullback, RootedBagTree.maxBagSize]
        refine max_le_max ?_ (listPullback_maxBagSize_le hf cs)
        have hsub : (Finset.univ.filter fun a => f a ∈ b).image f ⊆ b := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact (Finset.mem_filter.mp ha).2
        rw [← Finset.card_image_of_injective _ hf]
        exact Finset.card_le_card hsub

  private theorem listPullback_maxBagSize_le {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) :
      ∀ cs : List (RootedBagTree β),
        RootedBagTree.listMaxBagSize (RootedBagTree.listPullback f cs) ≤
          RootedBagTree.listMaxBagSize cs
    | [] => le_rfl
    | c :: cs =>
        max_le_max (pullback_maxBagSize_le hf c) (listPullback_maxBagSize_le hf cs)
end

mutual
  private theorem pullback_cone_mem_iff {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) (a : α) :
      ∀ T : RootedBagTree β, a ∈ (T.pullback f).cone ↔ f a ∈ T.cone
    | .node b cs => by
        dsimp only [RootedBagTree.pullback, RootedBagTree.cone]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact or_congr Iff.rfl (listPullback_cone_mem_iff f a cs)

  private theorem listPullback_cone_mem_iff {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) (a : α) :
      ∀ cs : List (RootedBagTree β),
        a ∈ RootedBagTree.listCone (RootedBagTree.listPullback f cs) ↔
          f a ∈ RootedBagTree.listCone cs
    | [] => by simp [RootedBagTree.listPullback, RootedBagTree.listCone]
    | c :: cs => by
        dsimp only [RootedBagTree.listPullback, RootedBagTree.listCone]
        simp only [Finset.mem_union, pullback_cone_mem_iff f a c,
          listPullback_cone_mem_iff f a cs]
end

mutual
  private theorem pullback_coversPair_iff {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) (u w : α) :
      ∀ T : RootedBagTree β, (T.pullback f).CoversPair u w ↔ T.CoversPair (f u) (f w)
    | .node b cs => by
        dsimp only [RootedBagTree.pullback, RootedBagTree.CoversPair]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact or_congr Iff.rfl (listPullback_coversPair_iff f u w cs)

  private theorem listPullback_coversPair_iff {α β : Type} [Fintype α] [DecidableEq α]
      [DecidableEq β] (f : α → β) (u w : α) :
      ∀ cs : List (RootedBagTree β),
        RootedBagTree.ListCoversPair u w (RootedBagTree.listPullback f cs) ↔
          RootedBagTree.ListCoversPair (f u) (f w) cs
    | [] => by simp [RootedBagTree.listPullback, RootedBagTree.ListCoversPair]
    | c :: cs => by
        dsimp only [RootedBagTree.listPullback, RootedBagTree.ListCoversPair]
        rw [pullback_coversPair_iff f u w c, listPullback_coversPair_iff f u w cs]
end

private theorem listPullback_length {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    ∀ cs : List (RootedBagTree β), (RootedBagTree.listPullback f cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg (· + 1) (listPullback_length f cs)

private theorem listPullback_getElem {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    ∀ (cs : List (RootedBagTree β)) (i : Nat) (hi : i < (RootedBagTree.listPullback f cs).length),
      GetElem.getElem (RootedBagTree.listPullback f cs) i hi =
        (cs[i]'((listPullback_length f cs) ▸ hi)).pullback f
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: cs, i + 1, hi => listPullback_getElem f cs i (Nat.lt_of_succ_lt_succ hi)

mutual
  private theorem pullback_isPath {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) :
      ∀ {T : RootedBagTree β}, T.IsPath → (T.pullback f).IsPath
    | .node _ cs, ⟨hlen, hlist⟩ =>
        ⟨(listPullback_length f cs).symm ▸ hlen, listPullback_isPath f hlist⟩

  private theorem listPullback_isPath {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) :
      ∀ {cs : List (RootedBagTree β)},
        RootedBagTree.ListIsPath cs → RootedBagTree.ListIsPath (RootedBagTree.listPullback f cs)
    | [], _ => trivial
    | _ :: _, ⟨hc, hcs⟩ => ⟨pullback_isPath f hc, listPullback_isPath f hcs⟩
end

private theorem mem_listPullback_iff {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (c' : RootedBagTree α) :
    ∀ cs : List (RootedBagTree β),
      c' ∈ RootedBagTree.listPullback f cs ↔ ∃ c ∈ cs, c' = c.pullback f
  | [] => by simp [RootedBagTree.listPullback]
  | x :: xs => by
      dsimp only [RootedBagTree.listPullback]
      rw [List.mem_cons, mem_listPullback_iff f c' xs]
      simp [List.mem_cons]

mutual
  private theorem pullback_isConnectedFor {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (f : α → β) (a : α) :
      ∀ {T : RootedBagTree β}, T.IsConnectedFor (f a) → (T.pullback f).IsConnectedFor a
    | .node b cs, ⟨hlist, hroot, hdisj⟩ => by
        dsimp only [RootedBagTree.pullback, RootedBagTree.IsConnectedFor]
        refine ⟨listPullback_isConnectedFor f a hlist, ?_, ?_⟩
        · intro c' hc' hab hcone
          have hfa_b : f a ∈ b := (Finset.mem_filter.mp hab).2
          obtain ⟨c, hc_mem, rfl⟩ := (mem_listPullback_iff f c' cs).mp hc'
          rw [pullback_cone_mem_iff] at hcone
          have hrb := hroot c hc_mem hfa_b hcone
          cases c
          simpa [RootedBagTree.pullback, RootedBagTree.rootBag] using hrb
        · intro i j hi hj hij hvi hvj
          have hget_i := listPullback_getElem f cs i hi
          have hget_j := listPullback_getElem f cs j hj
          change a ∈ (GetElem.getElem (RootedBagTree.listPullback f cs) i hi).cone at hvi
          change a ∈ (GetElem.getElem (RootedBagTree.listPullback f cs) j hj).cone at hvj
          rw [hget_i, pullback_cone_mem_iff] at hvi
          rw [hget_j, pullback_cone_mem_iff] at hvj
          have hi' : i < cs.length := (listPullback_length f cs) ▸ hi
          have hj' : j < cs.length := (listPullback_length f cs) ▸ hj
          have hfb := hdisj i j hi' hj' hij hvi hvj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfb⟩

  private theorem listPullback_isConnectedFor {α β : Type} [Fintype α] [DecidableEq α]
      [DecidableEq β] (f : α → β) (a : α) :
      ∀ {cs : List (RootedBagTree β)},
        RootedBagTree.ListIsConnectedFor (f a) cs →
          RootedBagTree.ListIsConnectedFor a (RootedBagTree.listPullback f cs)
    | [], _ => trivial
    | _ :: _, ⟨hc, hcs⟩ => ⟨pullback_isConnectedFor f a hc, listPullback_isConnectedFor f a hcs⟩
end

mutual
  /-- Symmetry of `RootedBagTree.CoversPair`. -/
  theorem coversPair_symm {α : Type} [DecidableEq α] {u w : α} :
      ∀ {T : RootedBagTree α}, T.CoversPair u w → T.CoversPair w u
    | .node _ _, Or.inl ⟨hu, hw⟩ => Or.inl ⟨hw, hu⟩
    | .node _ _, Or.inr hcs => Or.inr (listCoversPair_symm hcs)

  /-- List helper for `coversPair_symm`. -/
  theorem listCoversPair_symm {α : Type} [DecidableEq α] {u w : α} :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListCoversPair u w cs → RootedBagTree.ListCoversPair w u cs
    | [], h => nomatch h
    | _ :: _, Or.inl hc => Or.inl (coversPair_symm hc)
    | _ :: _, Or.inr hcs => Or.inr (listCoversPair_symm hcs)
end

/-- **Pullback of Subgraph Tree Decomposition (`pullback_validTreeDecomp`):**
if `emb : Fin H.numV → Fin G.numV` is an injective homomorphism (`patternAdj H u w →
patternAdj G (emb u) (emb w)`), and `T` is a subtree of a tree decomposition covering all
vertices (`emb u ∈ T.cone`) and edges (`T.CoversPair (emb u) (emb w)`) of `H` while satisfying
`T.IsConnectedFor (emb u)`, then `T.pullback emb` is a valid tree decomposition of `H` with
`(T.pullback emb).height = T.height` and `(T.pullback emb).width ≤ T.width`. -/
theorem pullback_validTreeDecomp {H G : PatternGraph}
    (emb : Fin H.numV → Fin G.numV) (hinj : Function.Injective emb)
    (T : RootedBagTree (Fin G.numV))
    (hcovV : ∀ u : Fin H.numV, emb u ∈ T.cone)
    (hcovE : ∀ e : Fin H.edges.length,
      T.CoversPair
        (emb ⟨(H.edges[e]).1, (H.wf _ (List.getElem_mem e.isLt)).1⟩)
        (emb ⟨(H.edges[e]).2, (H.wf _ (List.getElem_mem e.isLt)).2.1⟩))
    (hconn : ∀ u : Fin H.numV, T.IsConnectedFor (emb u)) :
    IsValidTreeDecomp H (T.pullback emb) ∧
    (T.pullback emb).height = T.height ∧
    (T.pullback emb).width ≤ T.width ∧
    (T.IsPath → (T.pullback emb).IsPath) := by
  refine ⟨⟨fun u => (pullback_cone_mem_iff emb u T).mpr (hcovV u),
    fun e => (pullback_coversPair_iff emb _ _ T).mpr (hcovE e),
    fun u => pullback_isConnectedFor emb u (hconn u)⟩,
    pullback_height_eq emb T,
    Nat.sub_le_sub_right (pullback_maxBagSize_le hinj T) 1,
    fun hp => pullback_isPath emb hp⟩

/-- **Core-Subset Decomposition Yields `ptw_Δ` & `ppw_Δ` Upper Bounds (`ptwDelta_le_of_coreTreeDecomp`):**
any `T : RootedBagTree (Fin G.numV)` satisfying `IsValidCoreTreeDecomp G T` and `T.height ≤ Δ`
(`1 ≤ Δ`) certifies `ptwDelta G Δ ≤ T.width`, and if `T.IsPath` then `ppwDelta G Δ ≤ T.width`. -/
theorem ptwDelta_le_of_coreTreeDecomp {G : PatternGraph} {Δ : Nat} (hΔ : 1 ≤ Δ)
    {T : RootedBagTree (Fin G.numV)} (hcore : IsValidCoreTreeDecomp G T) (hh : T.height ≤ Δ) :
    ptwDelta G Δ ≤ T.width ∧ (T.IsPath → ppwDelta G Δ ≤ T.width) := by
  let keep : Nat → Bool := fun v => decide (2 ≤ patternDegree G v)
  let eqv := inducedVertEquiv G keep
  let emb : Fin (pruneDegLeOne G).numV → Fin G.numV := fun i => (eqv i).1
  have hinj : Function.Injective emb := fun i j h => eqv.injective (Subtype.ext h)
  have hcovV : ∀ u : Fin (pruneDegLeOne G).numV, emb u ∈ T.cone := by
    intro u
    rw [hcore.1]
    have hu : keep (emb u).val = true := (eqv u).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hu⟩
  have hcovE : ∀ e : Fin (pruneDegLeOne G).edges.length,
      let P := pruneDegLeOne G
      T.CoversPair
        (emb ⟨(P.edges[e]).1, (P.wf _ (List.getElem_mem e.isLt)).1⟩)
        (emb ⟨(P.edges[e]).2, (P.wf _ (List.getElem_mem e.isLt)).2.1⟩) := by
    intro e
    let P := pruneDegLeOne G
    let i : Fin P.numV := ⟨(P.edges[e]).1, (P.wf _ (List.getElem_mem e.isLt)).1⟩
    let j : Fin P.numV := ⟨(P.edges[e]).2, (P.wf _ (List.getElem_mem e.isLt)).2.1⟩
    have hadj_p : patternAdj P i j :=
      Or.inl (List.getElem_mem e.isLt)
    have hadj_G : patternAdj G (emb i) (emb j) :=
      (inducedVertEquiv_adj_iff G keep i j).mp hadj_p
    have hi_deg : 2 ≤ patternDegree G (emb i).val := of_decide_eq_true (eqv i).2
    have hj_deg : 2 ≤ patternDegree G (emb j).val := of_decide_eq_true (eqv j).2
    rcases hadj_G with h1 | h2
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h1
      let ek : Fin G.edges.length := ⟨k, hk⟩
      have hk_core : ek ∈ coreEdgeSet G := by
        rw [coreEdgeSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · change 2 ≤ patternDegree G (G.edges[k]'hk).1
          rw [congrArg Prod.fst heq]; exact hi_deg
        · change 2 ≤ patternDegree G (G.edges[k]'hk).2
          rw [congrArg Prod.snd heq]; exact hj_deg
      have hcov := hcore.2.1 ek hk_core
      have he1 : (⟨(G.edges[ek]).1, (G.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin G.numV) = emb i :=
        Fin.ext (congrArg Prod.fst heq)
      have he2 : (⟨(G.edges[ek]).2, (G.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin G.numV) = emb j :=
        Fin.ext (congrArg Prod.snd heq)
      rw [he1, he2] at hcov
      exact hcov
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem h2
      let ek : Fin G.edges.length := ⟨k, hk⟩
      have hk_core : ek ∈ coreEdgeSet G := by
        rw [coreEdgeSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · change 2 ≤ patternDegree G (G.edges[k]'hk).1
          rw [congrArg Prod.fst heq]; exact hj_deg
        · change 2 ≤ patternDegree G (G.edges[k]'hk).2
          rw [congrArg Prod.snd heq]; exact hi_deg
      have hcov := hcore.2.1 ek hk_core
      have he1 : (⟨(G.edges[ek]).1, (G.wf _ (List.getElem_mem ek.isLt)).1⟩ : Fin G.numV) = emb j :=
        Fin.ext (congrArg Prod.fst heq)
      have he2 : (⟨(G.edges[ek]).2, (G.wf _ (List.getElem_mem ek.isLt)).2.1⟩ : Fin G.numV) = emb i :=
        Fin.ext (congrArg Prod.snd heq)
      rw [he1, he2] at hcov
      exact coversPair_symm hcov
  obtain ⟨hv, hheq, hwle, hpath⟩ := pullback_validTreeDecomp emb hinj T hcovV hcovE
    (fun u => hcore.2.2 (emb u))
  refine ⟨(twDelta_le_iff hΔ).mpr ⟨T.pullback emb, hv, hheq.symm ▸ hh, hwle⟩, fun hp => ?_⟩
  exact (pwDelta_le_iff hΔ).mpr ⟨T.pullback emb, ⟨hv, hpath hp⟩, hheq.symm ▸ hh, hwle⟩

end CoreEquiv

/-! ## Section 3: Lemma 18, Complete `d`-ary Trees (`Thm 17`), & Repaired `H'_Δ` (`[BCC25-E1]`) -/

/-- Undirected walk relation between vertices of `G : PatternGraph`. -/
inductive PatternWalk (G : PatternGraph) : Fin G.numV → Fin G.numV → Prop where
  -- Zero-step walk from `u` to `u`.
  | refl (u : Fin G.numV) : PatternWalk G u u
  -- Prepend an undirected adjacency step `patternAdj G u v`.
  | step {u v w : Fin G.numV} : patternAdj G u v → PatternWalk G v w → PatternWalk G u w

/-- Transitivity of `PatternWalk`. -/
theorem PatternWalk.trans {G : PatternGraph} {u v w : Fin G.numV}
    (h1 : PatternWalk G u v) (h2 : PatternWalk G v w) : PatternWalk G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact .step hadj (ih h2)

/-- Symmetry of `PatternWalk`. -/
theorem PatternWalk.symm {G : PatternGraph} {u v : Fin G.numV}
    (h : PatternWalk G u v) : PatternWalk G v u := by
  induction h with
  | refl u => exact .refl u
  | step hadj _ ih => exact ih.trans (.step (patternAdj_symm hadj) (.refl _))

/-- Nonempty connected `PatternGraph` predicate. -/
def IsConnectedGraph (G : PatternGraph) : Prop :=
  1 ≤ G.numV ∧ ∀ u w : Fin G.numV, PatternWalk G u w

/-- Injective subgraph homomorphism embedding `H` into `G`. -/
structure SubgraphEmbedding (H G : PatternGraph) where
  -- Injective vertex map `V(H) → V(G)`.
  toFun : Fin H.numV → Fin G.numV
  -- Injectivity of `toFun`.
  inj' : Function.Injective toFun
  -- Preservation of undirected edges.
  map_adj : ∀ u w : Fin H.numV, patternAdj H u w → patternAdj G (toFun u) (toFun w)

/-- **[BCC25-E3] Repaired Lemma 18 (`bcc25_lemma18_disjoint_connected_subgraphs`):**
for `2 ≤ Δ` and any `d`, if `G` contains `d` pairwise vertex-disjoint connected subgraphs
`H_0, ..., H_{d-1}` such that `d - 1 ≤ tw_{Δ - 1}(H_i)` for every `i : Fin d`, then
`d - 1 ≤ tw_Δ(G)`. -/
theorem bcc25_lemma18_disjoint_connected_subgraphs {G : PatternGraph} {d Δ : Nat}
    (hΔ : 2 ≤ Δ) (H : Fin d → PatternGraph)
    (emb : (i : Fin d) → SubgraphEmbedding (H i) G)
    (hconn : ∀ i : Fin d, IsConnectedGraph (H i))
    (hdisj : ∀ (i j : Fin d), i ≠ j → ∀ u w, (emb i).toFun u ≠ (emb j).toFun w)
    (htw : ∀ i : Fin d, d - 1 ≤ twDelta (H i) (Δ - 1)) :
    d - 1 ≤ twDelta G Δ := by
  classical
  by_cases hd1 : d ≤ 1
  · have : d - 1 = 0 := by omega
    rw [this]; exact Nat.zero_le _
  · have hd2 : 2 ≤ d := by omega
    rw [le_twDelta_iff (by omega : 1 ≤ Δ)]
    intro T hT hh
    cases T with
    | node R cs =>
        by_cases hallR : ∀ i : Fin d, ∃ u : Fin (H i).numV, (emb i).toFun u ∈ R
        · let pick (i : Fin d) : Fin G.numV := (emb i).toFun (Classical.choose (hallR i))
          have hpick_mem : ∀ i : Fin d, pick i ∈ R :=
            fun i => Classical.choose_spec (hallR i)
          have hpick_inj : Function.Injective pick := by
            intro i j hij
            by_contra hne
            exact hdisj i j hne _ _ hij
          have hcard : d ≤ R.card := by
            have hsub : (Finset.univ : Finset (Fin d)).image pick ⊆ R := by
              intro x hx
              rw [Finset.mem_image] at hx
              obtain ⟨i, _, rfl⟩ := hx
              exact hpick_mem i
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_fin] at hc
            exact hc
          have hmax : d ≤ (RootedBagTree.node R cs).maxBagSize :=
            Nat.le_trans hcard (Nat.le_max_left _ _)
          dsimp only [RootedBagTree.width]
          omega
        · simp only [not_forall, not_exists] at hallR
          obtain ⟨i, hi_noR⟩ := hallR
          let f := (emb i).toFun
          let u₀ : Fin (H i).numV := ⟨0, (hconn i).1⟩
          have hu₀_cone : f u₀ ∈ (RootedBagTree.node R cs).cone := hT.1 (f u₀)
          have hu₀_notR : f u₀ ∉ R := hi_noR u₀
          have hu₀_lcone : f u₀ ∈ RootedBagTree.listCone cs :=
            (Finset.mem_union.mp hu₀_cone).resolve_left hu₀_notR
          obtain ⟨c, hc_mem, hu₀_c⟩ := RootedBagTree.mem_listCone_iff.mp hu₀_lcone
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc_mem
          let ck := cs[k]'hk
          have step_in_ck : ∀ {a b : Fin (H i).numV},
              f a ∈ ck.cone → patternAdj (H i) a b →
              f b ∈ ck.cone ∧ ck.CoversPair (f a) (f b) := by
            intro a b ha_ck hadj
            have hadjG : patternAdj G (f a) (f b) := (emb i).map_adj a b hadj
            have hcovT : (RootedBagTree.node R cs).CoversPair (f a) (f b) := by
              rcases hadjG with h1 | h2
              · obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem h1
                let eidx : Fin G.edges.length := ⟨idx, hidx⟩
                have hc0 := hT.2.1 eidx
                have he1 : (⟨(G.edges[eidx]).1, (G.wf _ (List.getElem_mem eidx.isLt)).1⟩ :
                    Fin G.numV) = f a := Fin.ext (congrArg Prod.fst heq)
                have he2 : (⟨(G.edges[eidx]).2, (G.wf _ (List.getElem_mem eidx.isLt)).2.1⟩ :
                    Fin G.numV) = f b := Fin.ext (congrArg Prod.snd heq)
                rw [he1, he2] at hc0; exact hc0
              · obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem h2
                let eidx : Fin G.edges.length := ⟨idx, hidx⟩
                have hc0 := hT.2.1 eidx
                have he1 : (⟨(G.edges[eidx]).1, (G.wf _ (List.getElem_mem eidx.isLt)).1⟩ :
                    Fin G.numV) = f b := Fin.ext (congrArg Prod.fst heq)
                have he2 : (⟨(G.edges[eidx]).2, (G.wf _ (List.getElem_mem eidx.isLt)).2.1⟩ :
                    Fin G.numV) = f a := Fin.ext (congrArg Prod.snd heq)
                rw [he1, he2] at hc0; exact coversPair_symm hc0
            dsimp only [RootedBagTree.CoversPair] at hcovT
            rcases hcovT with ⟨haR, _⟩ | hcs
            · exact absurd haR (hi_noR a)
            · obtain ⟨c', hc'_mem, hcov'⟩ := RootedBagTree.listCoversPair_iff.mp hcs
              obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hc'_mem
              have hmem' := RootedBagTree.coversPair_mem_cone hcov'
              have hkeq : k = k' := by
                by_contra hkne
                exact hi_noR a ((hT.2.2 (f a)).2.2 k k' hk hk' hkne ha_ck hmem'.1)
              subst hkeq
              exact ⟨hmem'.2, hcov'⟩
          have walk_in_ck : ∀ {a b : Fin (H i).numV},
              PatternWalk (H i) a b → f a ∈ ck.cone → f b ∈ ck.cone := by
            intro a b hw
            induction hw with
            | refl _ => exact id
            | step hadj _ ih =>
                intro ha
                exact ih (step_in_ck ha hadj).1
          have hcovV : ∀ u : Fin (H i).numV, f u ∈ ck.cone :=
            fun u => walk_in_ck ((hconn i).2 u₀ u) hu₀_c
          have hcovE : ∀ e : Fin (H i).edges.length,
              let Hi := H i
              ck.CoversPair
                (f ⟨(Hi.edges[e]).1, (Hi.wf _ (List.getElem_mem e.isLt)).1⟩)
                (f ⟨(Hi.edges[e]).2, (Hi.wf _ (List.getElem_mem e.isLt)).2.1⟩) := by
            intro e
            let Hi := H i
            let a : Fin Hi.numV := ⟨(Hi.edges[e]).1, (Hi.wf _ (List.getElem_mem e.isLt)).1⟩
            let b : Fin Hi.numV := ⟨(Hi.edges[e]).2, (Hi.wf _ (List.getElem_mem e.isLt)).2.1⟩
            have hadj : patternAdj Hi a b := Or.inl (List.getElem_mem e.isLt)
            exact (step_in_ck (hcovV a) hadj).2
          have hconn_ck : ∀ u : Fin (H i).numV, ck.IsConnectedFor (f u) :=
            fun u => (RootedBagTree.listIsConnectedFor_iff.mp (hT.2.2 (f u)).1)
              ck (List.getElem_mem hk)
          obtain ⟨hv_sub, hh_sub, hw_sub, _⟩ :=
            pullback_validTreeDecomp f (emb i).inj' ck hcovV hcovE hconn_ck
          have hck_h : ck.height ≤ Δ - 1 := by
            have : ck.height ≤ RootedBagTree.listMaxHeight cs :=
              RootedBagTree.le_listMaxHeight_of_mem (List.getElem_mem hk)
            dsimp only [RootedBagTree.height] at hh
            omega
          have hck_w : ck.width ≤ (RootedBagTree.node R cs).width := by
            have := RootedBagTree.le_listMaxBagSize_of_mem (List.getElem_mem hk)
            dsimp only [RootedBagTree.width, RootedBagTree.maxBagSize]
            have : ck.maxBagSize ≤ max R.card (RootedBagTree.listMaxBagSize cs) :=
              Nat.le_trans this (Nat.le_max_right _ _)
            exact Nat.sub_le_sub_right this 1
          have hlb_i : d - 1 ≤ (ck.pullback f).width :=
            (le_twDelta_iff (by omega : 1 ≤ Δ - 1)).mp (htw i) (ck.pullback f) hv_sub
              (hh_sub.symm ▸ hck_h)
          exact Nat.le_trans hlb_i (Nat.le_trans hw_sub hck_w)

/-- Vertex count `1 + d + ... + d^k` of the complete `d`-ary tree of edge-depth `k`
(height `h = k + 1`). -/
def daryVerts (d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + d * daryVerts d k

private theorem daryVerts_pos (d : Nat) : ∀ k : Nat, 1 ≤ daryVerts d k
  | 0 => le_rfl
  | k + 1 => by dsimp only [daryVerts]; omega

/-- Closed-form geometric identity `daryVerts d k * (d - 1) + 1 = d ^ (k + 1)` for `1 ≤ d`. -/
theorem daryVerts_geom_eq {d : Nat} (hd : 1 ≤ d) :
    ∀ k : Nat, daryVerts d k * (d - 1) + 1 = d ^ (k + 1)
  | 0 => by dsimp only [daryVerts]; simp; omega
  | k + 1 => by
      have ih := daryVerts_geom_eq hd k
      dsimp only [daryVerts]
      calc (1 + d * daryVerts d k) * (d - 1) + 1
          = (d - 1 + 1) + d * (daryVerts d k * (d - 1)) := by ring
        _ = d + d * (daryVerts d k * (d - 1)) := by rw [Nat.sub_add_cancel hd]
        _ = d * (daryVerts d k * (d - 1) + 1) := by ring
        _ = d * d ^ (k + 1) := by rw [ih]
        _ = d ^ (k + 2) := (pow_succ' d (k + 1)).symm

/-- Scaling bounds `d ^ k ≤ daryVerts d k` and `daryVerts d k < 2 * d ^ k` for `2 ≤ d`. -/
theorem daryVerts_bounds {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    d ^ k ≤ daryVerts d k ∧ daryVerts d k < 2 * d ^ k := by
  induction k with
  | zero => simp [daryVerts]
  | succ k ih =>
      dsimp only [daryVerts]
      rw [pow_succ']
      refine ⟨?_, ?_⟩
      · have : d * d ^ k ≤ d * daryVerts d k := Nat.mul_le_mul_left d ih.1
        omega
      · have h1 : d * (daryVerts d k + 1) ≤ d * (2 * d ^ k) :=
          Nat.mul_le_mul_left d ih.2
        nlinarith

private def shiftEdges (off : Nat) (es : List (Nat × Nat)) : List (Nat × Nat) :=
  es.map fun e => (e.1 + off, e.2 + off)

private def concatBranchEdges (n : Nat) (es : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | j + 1 => concatBranchEdges n es j ++ shiftEdges (1 + j * n) es

private theorem mem_concatBranchEdges_iff (n : Nat) (es : List (Nat × Nat)) :
    ∀ (m : Nat) (p : Nat × Nat),
      p ∈ concatBranchEdges n es m ↔
        ∃ j < m, ∃ e ∈ es, p = (e.1 + (1 + j * n), e.2 + (1 + j * n))
  | 0, _ => by simp [concatBranchEdges]
  | m + 1, p => by
      dsimp only [concatBranchEdges, shiftEdges]
      rw [List.mem_append, mem_concatBranchEdges_iff n es m p, List.mem_map]
      constructor
      · rintro (⟨j, hj, e, he, rfl⟩ | ⟨e, he, rfl⟩)
        · exact ⟨j, Nat.lt_succ_of_lt hj, e, he, rfl⟩
        · exact ⟨m, Nat.lt_succ_self m, e, he, rfl⟩
      · rintro ⟨j, hj, e, he, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, e, he, rfl⟩
        · exact Or.inr ⟨e, he, rfl⟩

/-- Oriented edge list of the complete `d`-ary tree of edge-depth `k`. -/
def daryEdges (d : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 =>
      let n := daryVerts d k
      ((List.range d).map fun j => (0, 1 + j * n)) ++
        concatBranchEdges n (daryEdges d k) d

private theorem daryEdges_wf (d : Nat) :
    ∀ (k : Nat), ∀ e ∈ daryEdges d k,
      e.1 < daryVerts d k ∧ e.2 < daryVerts d k ∧ e.1 < e.2
  | 0, _, he => nomatch he
  | k + 1, p, hp => by
      let n := daryVerts d k
      have hn : 1 ≤ n := daryVerts_pos d k
      dsimp only [daryEdges] at hp
      rcases List.mem_append.mp hp with hbr | hsub
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hbr
        rw [List.mem_range] at hj
        have hlt : j * n < d * n := Nat.mul_lt_mul_of_pos_right hj hn
        dsimp only [daryVerts]
        exact ⟨by omega, by change 1 + j * n < 1 + d * n; omega, by omega⟩
      · obtain ⟨j, hj, e, he, rfl⟩ := (mem_concatBranchEdges_iff n (daryEdges d k) d p).mp hsub
        have hw := daryEdges_wf d k e he
        have hj1 : (j + 1) * n ≤ d * n := Nat.mul_le_mul_right n hj
        have he2 : e.2 + (1 + j * n) < 1 + d * n := by
          calc e.2 + (1 + j * n) < n + (1 + j * n) := Nat.add_lt_add_right hw.2.1 _
            _ = 1 + (j + 1) * n := by ring
            _ ≤ 1 + d * n := Nat.add_le_add_left hj1 1
        dsimp only [daryVerts, n] at he2 ⊢
        exact ⟨by omega, he2, by omega⟩

private theorem concatBranchEdges_nodup {n : Nat} {es : List (Nat × Nat)}
    (hwf : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 < e.2) (hnd : es.Nodup) :
    ∀ m : Nat, (concatBranchEdges n es m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
      dsimp only [concatBranchEdges]
      refine List.nodup_append.mpr ⟨concatBranchEdges_nodup hwf hnd m, ?_, ?_⟩
      · exact hnd.map fun a b hab => Prod.ext
          (Nat.add_right_cancel (congrArg Prod.fst hab))
          (Nat.add_right_cancel (congrArg Prod.snd hab))
      · intro p hp1 q hp2 hpq
        subst hpq
        obtain ⟨j, hj, e1, he1, heq1⟩ :=
          (mem_concatBranchEdges_iff n es m p).mp hp1
        obtain ⟨e2, he2, heq2⟩ := List.mem_map.mp hp2
        have hw1 := hwf e1 he1
        have h1 : p.1 < 1 + m * n := by
          rw [congrArg Prod.fst heq1]
          have : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj
          calc e1.1 + (1 + j * n) < n + (1 + j * n) := Nat.add_lt_add_right hw1.1 _
            _ = 1 + (j + 1) * n := by ring
            _ ≤ 1 + m * n := Nat.add_le_add_left this 1
        have h2 : 1 + m * n ≤ p.1 := by
          have := congrArg Prod.fst heq2; dsimp at this; omega
        omega

private theorem daryEdges_nodup (d : Nat) : ∀ k : Nat, (daryEdges d k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      let n := daryVerts d k
      have hn : 1 ≤ n := daryVerts_pos d k
      dsimp only [daryEdges]
      refine List.nodup_append.mpr ⟨?_,
        concatBranchEdges_nodup (daryEdges_wf d k) (daryEdges_nodup d k) d, ?_⟩
      · refine (List.nodup_range).map fun i j hij => ?_
        have h := congrArg Prod.snd hij
        dsimp only [n] at h hn
        have hmul : i * daryVerts d k = j * daryVerts d k := by omega
        exact Nat.eq_of_mul_eq_mul_right hn hmul
      · intro p hp1 q hp2 hpq
        subst hpq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, e, _, heq⟩ := (mem_concatBranchEdges_iff n (daryEdges d k) d _).mp hp2
        have := congrArg Prod.fst heq
        dsimp only at this
        omega

/-- Complete `d`-ary tree `PatternGraph` of edge-depth `k` (`k = 0` is `1` vertex). -/
def fullDaryTreeAux (d k : Nat) : PatternGraph where
  numV := daryVerts d k
  edges := daryEdges d k
  wf := daryEdges_wf d k
  nodup := daryEdges_nodup d k

/-- Complete `d`-ary tree `T_h` (`fullDaryTree d h`) of BCC '25 vertex-height `h` (`h ≥ 1`;
a single vertex `T_1` has height `1`, and `T_h` has `(d^h - 1)/(d - 1)` vertices). -/
def fullDaryTree (d h : Nat) : PatternGraph :=
  fullDaryTreeAux d (h - 1)

private def fullDaryTreeAux_branch_emb (d k : Nat) (j : Fin d) :
    SubgraphEmbedding (fullDaryTreeAux d k) (fullDaryTreeAux d (k + 1)) where
  toFun u := ⟨1 + j.val * daryVerts d k + u.val, by
    have hu := u.isLt
    have hj1 : (j.val + 1) * daryVerts d k ≤ d * daryVerts d k :=
      Nat.mul_le_mul_right _ j.isLt
    dsimp only [fullDaryTreeAux, daryVerts]
    calc 1 + j.val * daryVerts d k + u.val
        < 1 + j.val * daryVerts d k + daryVerts d k := Nat.add_lt_add_left hu _
      _ = 1 + (j.val + 1) * daryVerts d k := by ring
      _ ≤ 1 + d * daryVerts d k := Nat.add_le_add_left hj1 1⟩
  inj' u w huw := Fin.ext (by
    have h := congrArg Fin.val huw; dsimp only at h; omega)
  map_adj u w hadj := by
    let off := 1 + j.val * daryVerts d k
    rcases hadj with h1 | h2
    · left
      dsimp only [fullDaryTreeAux, daryEdges]
      refine List.mem_append_right _ ((mem_concatBranchEdges_iff _ _ d _).mpr ?_)
      refine ⟨j.val, j.isLt, (u.val, w.val), h1, ?_⟩
      exact Prod.ext (by dsimp [off]; omega) (by dsimp [off]; omega)
    · right
      dsimp only [fullDaryTreeAux, daryEdges]
      refine List.mem_append_right _ ((mem_concatBranchEdges_iff _ _ d _).mpr ?_)
      refine ⟨j.val, j.isLt, (w.val, u.val), h2, ?_⟩
      exact Prod.ext (by dsimp [off]; omega) (by dsimp [off]; omega)

private theorem patternWalk_map_emb {H G : PatternGraph} (emb : SubgraphEmbedding H G)
    {u w : Fin H.numV} (hw : PatternWalk H u w) :
    PatternWalk G (emb.toFun u) (emb.toFun w) := by
  induction hw with
  | refl u => exact .refl _
  | step hadj _ ih => exact .step (emb.map_adj _ _ hadj) ih

/-- Every complete `d`-ary tree `fullDaryTreeAux d k` is connected. -/
theorem fullDaryTreeAux_connected (d : Nat) :
    ∀ k : Nat, IsConnectedGraph (fullDaryTreeAux d k)
  | 0 => by
      refine ⟨le_rfl, fun u w => ?_⟩
      have hu : u = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have := u.isLt; change u.val < 1 at this; change u.val = 0; omega)
      have hw : w = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
        have := w.isLt; change w.val < 1 at this; change w.val = 0; omega)
      subst hu; subst hw; exact .refl _
  | k + 1 => by
      let n := daryVerts d k
      have hn : 1 ≤ n := daryVerts_pos d k
      have ih := fullDaryTreeAux_connected d k
      let root : Fin (fullDaryTreeAux d (k + 1)).numV := ⟨0, daryVerts_pos d (k + 1)⟩
      suffices toRoot : ∀ u : Fin (fullDaryTreeAux d (k + 1)).numV, PatternWalk _ root u by
        exact ⟨daryVerts_pos d (k + 1), fun u w => (toRoot u).symm.trans (toRoot w)⟩
      intro u
      by_cases hu0 : u.val = 0
      · have heq : u = root := Fin.ext hu0
        subst heq; exact .refl _
      · let jval := (u.val - 1) / n
        let rval := (u.val - 1) % n
        have hu_lt : u.val - 1 < d * n := by
          have := u.isLt; dsimp only [fullDaryTreeAux, daryVerts, n] at this ⊢; omega
        have hj_lt : jval < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr_lt : rval < n := Nat.mod_lt _ hn
        let j : Fin d := ⟨jval, hj_lt⟩
        let emb := fullDaryTreeAux_branch_emb d k j
        have hdecomp : 1 + jval * n + rval = u.val := by
          have hdm := Nat.div_add_mod (u.val - 1) n
          rw [Nat.mul_comm] at hdm
          dsimp [jval, rval]
          omega
        have hemb_r : emb.toFun ⟨rval, hr_lt⟩ = u := Fin.ext hdecomp
        have hwalk_branch : PatternWalk _ (emb.toFun ⟨0, hn⟩) u := by
          rw [← hemb_r]
          exact patternWalk_map_emb emb (ih.2 ⟨0, hn⟩ ⟨rval, hr_lt⟩)
        have hbridge : patternAdj (fullDaryTreeAux d (k + 1)) root (emb.toFun ⟨0, hn⟩) := by
          left
          dsimp only [fullDaryTreeAux, daryEdges, root, emb, fullDaryTreeAux_branch_emb]
          rw [Nat.add_zero]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨jval, List.mem_range.mpr hj_lt, rfl⟩)
        exact PatternWalk.step hbridge hwalk_branch

private def addParentToRoot {α : Type} [DecidableEq α] (p : α) :
    RootedBagTree α → RootedBagTree α
  | .node b cs => .node (insert p b) cs

/-- Canonical height-`(k + 1)`, width-`≤ 1`, `(daryVerts d k)`-node tree decomposition of
`fullDaryTreeAux d k` with root bag `{0}`. -/
def daryTreeDecompAux (d : Nat) :
    (k : Nat) → RootedBagTree (Fin (fullDaryTreeAux d k).numV)
  | 0 => .node {⟨0, Nat.zero_lt_one⟩} []
  | k + 1 =>
      let root : Fin (fullDaryTreeAux d (k + 1)).numV := ⟨0, daryVerts_pos d (k + 1)⟩
      let sub := daryTreeDecompAux d k
      let children := (List.finRange d).map fun j =>
        addParentToRoot root (sub.map (fullDaryTreeAux_branch_emb d k j).toFun)
      .node {root} children

mutual
  private theorem map_height_eq {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).height = T.height
    | .node _ cs => congrArg (1 + ·) (listMap_height_eq f cs)

  private theorem listMap_height_eq {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listMaxHeight (RootedBagTree.listMap f cs) = RootedBagTree.listMaxHeight cs
    | [] => rfl
    | c :: cs => by
        dsimp only [RootedBagTree.listMap, RootedBagTree.listMaxHeight]
        rw [map_height_eq f c, listMap_height_eq f cs]
end

mutual
  private theorem map_numNodes_eq {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).numNodes = T.numNodes
    | .node _ cs => congrArg (1 + ·) (listMap_numNodes_eq f cs)

  private theorem listMap_numNodes_eq {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listNumNodes (RootedBagTree.listMap f cs) = RootedBagTree.listNumNodes cs
    | [] => rfl
    | c :: cs => by
        dsimp only [RootedBagTree.listMap, RootedBagTree.listNumNodes]
        rw [map_numNodes_eq f c, listMap_numNodes_eq f cs]
end

mutual
  private theorem map_maxBagSize_le {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).maxBagSize ≤ T.maxBagSize
    | .node _ cs => max_le_max Finset.card_image_le (listMap_maxBagSize_le f cs)

  private theorem listMap_maxBagSize_le {α β : Type} [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listMaxBagSize (RootedBagTree.listMap f cs) ≤ RootedBagTree.listMaxBagSize cs
    | [] => le_rfl
    | c :: cs => max_le_max (map_maxBagSize_le f c) (listMap_maxBagSize_le f cs)
end

mutual
  private theorem map_cone_eq {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
      ∀ T : RootedBagTree α, (T.map f).cone = T.cone.image f
    | .node _ cs => by
        dsimp only [RootedBagTree.map, RootedBagTree.cone]
        rw [Finset.image_union, listMap_cone_eq f cs]

  private theorem listMap_cone_eq {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
      ∀ cs : List (RootedBagTree α),
        RootedBagTree.listCone (RootedBagTree.listMap f cs) = (RootedBagTree.listCone cs).image f
    | [] => by simp [RootedBagTree.listMap, RootedBagTree.listCone]
    | c :: cs => by
        dsimp only [RootedBagTree.listMap, RootedBagTree.listCone]
        rw [Finset.image_union, map_cone_eq f c, listMap_cone_eq f cs]
end

mutual
  private theorem map_coversPair {α β : Type} [DecidableEq α] [DecidableEq β]
      (f : α → β) {u w : α} :
      ∀ {T : RootedBagTree α}, T.CoversPair u w → (T.map f).CoversPair (f u) (f w)
    | .node _ _, Or.inl ⟨hu, hw⟩ =>
        Or.inl ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hw⟩
    | .node _ _, Or.inr hcs => Or.inr (listMap_coversPair f hcs)

  private theorem listMap_coversPair {α β : Type} [DecidableEq α] [DecidableEq β]
      (f : α → β) {u w : α} :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListCoversPair u w cs →
          RootedBagTree.ListCoversPair (f u) (f w) (RootedBagTree.listMap f cs)
    | [], h => nomatch h
    | _ :: _, Or.inl hc => Or.inl (map_coversPair f hc)
    | _ :: _, Or.inr hcs => Or.inr (listMap_coversPair f hcs)
end

private theorem listMap_length {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ cs : List (RootedBagTree α), (RootedBagTree.listMap f cs).length = cs.length
  | [] => rfl
  | _ :: cs => congrArg (· + 1) (listMap_length f cs)

private theorem listMap_getElem {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (cs : List (RootedBagTree α)) (i : Nat) (hi : i < (RootedBagTree.listMap f cs).length),
      GetElem.getElem (RootedBagTree.listMap f cs) i hi =
        (cs[i]'((listMap_length f cs) ▸ hi)).map f
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: cs, i + 1, hi => listMap_getElem f cs i (Nat.lt_of_succ_lt_succ hi)

private theorem mem_listMap_iff {α β : Type} [DecidableEq β] (f : α → β) (c' : RootedBagTree β) :
    ∀ cs : List (RootedBagTree α),
      c' ∈ RootedBagTree.listMap f cs ↔ ∃ c ∈ cs, c' = c.map f
  | [] => by simp [RootedBagTree.listMap]
  | _ :: xs => by
      dsimp only [RootedBagTree.listMap]
      rw [List.mem_cons, mem_listMap_iff f c' xs]
      simp [List.mem_cons]

private theorem isConnectedFor_of_notMem_cone {α : Type} [DecidableEq α] {v : α} :
    ∀ {T : RootedBagTree α}, v ∉ T.cone → T.IsConnectedFor v
  | .node b cs, hnin => by
      have hnb : v ∉ b := fun hb => hnin (Finset.mem_union_left _ hb)
      have hncs : ∀ c ∈ cs, v ∉ c.cone := fun c hc hvc =>
        hnin (Finset.mem_union_right _ (RootedBagTree.mem_listCone_iff.mpr ⟨c, hc, hvc⟩))
      refine ⟨RootedBagTree.listIsConnectedFor_iff.mpr fun c hc =>
        isConnectedFor_of_notMem_cone (hncs c hc),
        fun _ _ hb => absurd hb hnb,
        fun i _ hi _ _ hvi _ => absurd hvi (hncs (cs[i]'hi) (List.getElem_mem hi))⟩

mutual
  private theorem map_isConnectedFor {α β : Type} [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) (a : α) :
      ∀ {T : RootedBagTree α}, T.IsConnectedFor a → (T.map f).IsConnectedFor (f a)
    | .node b cs, ⟨hlist, hroot, hdisj⟩ => by
        dsimp only [RootedBagTree.map, RootedBagTree.IsConnectedFor]
        refine ⟨listMap_isConnectedFor hf a hlist, ?_, ?_⟩
        · intro c' hc' hfb hcone
          obtain ⟨c, hc_mem, rfl⟩ := (mem_listMap_iff f c' cs).mp hc'
          rw [Finset.mem_image] at hfb
          obtain ⟨a', ha', heq⟩ := hfb
          obtain rfl := hf heq
          rw [map_cone_eq, Finset.mem_image] at hcone
          obtain ⟨a'', ha'', heq2⟩ := hcone
          obtain rfl := hf heq2
          have hrb := hroot c hc_mem ha' ha''
          cases c
          exact Finset.mem_image_of_mem f hrb
        · intro i j hi hj hij hvi hvj
          have hgi := listMap_getElem f cs i hi
          have hgj := listMap_getElem f cs j hj
          change f a ∈ (GetElem.getElem (RootedBagTree.listMap f cs) i hi).cone at hvi
          change f a ∈ (GetElem.getElem (RootedBagTree.listMap f cs) j hj).cone at hvj
          rw [hgi, map_cone_eq, Finset.mem_image] at hvi
          rw [hgj, map_cone_eq, Finset.mem_image] at hvj
          obtain ⟨a1, ha1, he1⟩ := hvi
          obtain ⟨a2, ha2, he2⟩ := hvj
          obtain rfl := hf he1
          obtain rfl := hf he2
          have hi' : i < cs.length := (listMap_length f cs) ▸ hi
          have hj' : j < cs.length := (listMap_length f cs) ▸ hj
          exact Finset.mem_image_of_mem f (hdisj i j hi' hj' hij ha1 ha2)

  private theorem listMap_isConnectedFor {α β : Type} [DecidableEq α] [DecidableEq β]
      {f : α → β} (hf : Function.Injective f) (a : α) :
      ∀ {cs : List (RootedBagTree α)},
        RootedBagTree.ListIsConnectedFor a cs →
          RootedBagTree.ListIsConnectedFor (f a) (RootedBagTree.listMap f cs)
    | [], _ => trivial
    | _ :: _, ⟨hc, hcs⟩ => ⟨map_isConnectedFor hf a hc, listMap_isConnectedFor hf a hcs⟩
end

/-- Validity, exact height `k + 1`, exact node count `daryVerts d k`, and width `≤ 1` of
`daryTreeDecompAux d k`. -/
theorem daryTreeDecompAux_spec (d : Nat) :
    ∀ k : Nat,
      let G := fullDaryTreeAux d k
      let T := daryTreeDecompAux d k
      IsValidTreeDecomp G T ∧
      T.rootBag = {⟨0, daryVerts_pos d k⟩} ∧
      T.height ≤ k + 1 ∧
      T.maxBagSize ≤ 2 ∧
      T.numNodes = daryVerts d k
  | 0 => by
      refine ⟨⟨?_, ?_, ?_⟩, rfl, le_rfl,
        by simp [daryTreeDecompAux, RootedBagTree.maxBagSize, RootedBagTree.listMaxBagSize], rfl⟩
      · intro v
        have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
          have := v.isLt; change v.val < 1 at this; change v.val = 0; omega)
        subst hv
        simp [daryTreeDecompAux, RootedBagTree.cone, RootedBagTree.listCone]
      · intro e; exact Fin.elim0 e
      · intro _
        refine ⟨trivial, ?_, ?_⟩
        · intro _ h; nomatch h
        · intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  | k + 1 => by
      let n := daryVerts d k
      have hn : 1 ≤ n := daryVerts_pos d k
      obtain ⟨ih_val, ih_rb, ih_h, ih_bag, ih_nodes⟩ := daryTreeDecompAux_spec d k
      let G := fullDaryTreeAux d (k + 1)
      let root : Fin G.numV := ⟨0, daryVerts_pos d (k + 1)⟩
      let sub := daryTreeDecompAux d k
      let mkChild (j : Fin d) : RootedBagTree (Fin G.numV) :=
        addParentToRoot root (sub.map (fullDaryTreeAux_branch_emb d k j).toFun)
      let children := (List.finRange d).map mkChild
      have hchild_props : ∀ j : Fin d,
          let f := (fullDaryTreeAux_branch_emb d k j).toFun
          let cj := mkChild j
          cj.rootBag = {root, f ⟨0, hn⟩} ∧
          cj.cone = insert root (Finset.univ.image f) ∧
          cj.height = sub.height ∧
          cj.maxBagSize ≤ 2 ∧
          cj.numNodes = n ∧
          (∀ v : Fin G.numV, cj.IsConnectedFor v) := by
        intro j f cj
        have hsub_map : ∃ b0 cs0, sub.map f = .node b0 cs0 ∧ b0 = {f ⟨0, hn⟩} := by
          have hrb_sub : sub.rootBag = {⟨0, hn⟩} := ih_rb
          cases hsub : sub with
          | node sb scs =>
              rw [hsub] at hrb_sub
              dsimp only [RootedBagTree.rootBag] at hrb_sub
              subst hrb_sub
              exact ⟨({⟨0, hn⟩} : Finset _).image f, RootedBagTree.listMap f scs, rfl, by simp⟩
        obtain ⟨b0, cs0, hmap_eq, hb0⟩ := hsub_map
        have hcj_eq : cj = .node (insert root b0) cs0 := by
          dsimp only [cj, mkChild, addParentToRoot]; rw [hmap_eq]
        have hrb_cj : cj.rootBag = {root, f ⟨0, hn⟩} := by
          rw [hcj_eq, hb0]; rfl
        have hcone_map : (sub.map f).cone = Finset.univ.image f := by
          rw [map_cone_eq]
          have hsu : sub.cone = Finset.univ := Finset.eq_univ_iff_forall.mpr ih_val.1
          rw [hsu]
        have hcone_cj : cj.cone = insert root (Finset.univ.image f) := by
          rw [hcj_eq]
          dsimp only [RootedBagTree.cone]
          have hm_cone : (RootedBagTree.node b0 cs0).cone = Finset.univ.image f :=
            hmap_eq ▸ hcone_map
          dsimp only [RootedBagTree.cone] at hm_cone
          rw [← hm_cone, Finset.insert_union]
        have hh_cj : cj.height = sub.height := by
          have hm_h := map_height_eq f sub
          rw [hmap_eq] at hm_h
          rw [hcj_eq]; exact hm_h
        have hbag_cj : cj.maxBagSize ≤ 2 := by
          have hm_b := Nat.le_trans (map_maxBagSize_le f sub) ih_bag
          rw [hmap_eq] at hm_b
          dsimp only [RootedBagTree.maxBagSize] at hm_b
          rw [Nat.max_le] at hm_b
          rw [hcj_eq]
          dsimp only [RootedBagTree.maxBagSize]
          rw [Nat.max_le]
          refine ⟨?_, hm_b.2⟩
          rw [hb0]
          exact Finset.card_le_two
        have hnodes_cj : cj.numNodes = n := by
          have hm_n := (map_numNodes_eq f sub).trans ih_nodes
          rw [hmap_eq] at hm_n
          rw [hcj_eq]; exact hm_n
        have hroot_not_in_f : ∀ u, f u ≠ root := by
          intro u h
          have hv := congrArg Fin.val h
          dsimp [f, fullDaryTreeAux_branch_emb, root] at hv
          omega
        have hconn_cj : ∀ v : Fin G.numV, cj.IsConnectedFor v := by
          intro v
          by_cases hvr : v = root
          · subst hvr
            rw [hcj_eq]
            have hnot_cs0 : ∀ c ∈ cs0, root ∉ c.cone := by
              intro c hc hrc
              have : root ∈ (RootedBagTree.node b0 cs0).cone :=
                Finset.mem_union_right _ (RootedBagTree.mem_listCone_iff.mpr ⟨c, hc, hrc⟩)
              rw [← hmap_eq, hcone_map, Finset.mem_image] at this
              obtain ⟨u, _, hu⟩ := this
              exact hroot_not_in_f u hu
            refine ⟨RootedBagTree.listIsConnectedFor_iff.mpr fun c hc =>
              isConnectedFor_of_notMem_cone (hnot_cs0 c hc),
              fun c hc _ hrc => absurd hrc (hnot_cs0 c hc),
              fun i _ hi _ _ hri _ => absurd hri (hnot_cs0 (cs0[i]'hi) (List.getElem_mem hi))⟩
          · by_cases hvf : ∃ u, f u = v
            · obtain ⟨u, rfl⟩ := hvf
              have hm_conn := map_isConnectedFor (fullDaryTreeAux_branch_emb d k j).inj' u
                (ih_val.2.2 u)
              rw [hmap_eq] at hm_conn
              obtain ⟨hl0, hr0, hd0⟩ := hm_conn
              rw [hcj_eq]
              refine ⟨hl0, ?_, ?_⟩
              · intro c hc hfb hfc
                have hfb' : f u ∈ b0 := (Finset.mem_insert.mp hfb).resolve_left hvr
                exact hr0 c hc hfb' hfc
              · intro i1 i2 hi1 hi2 hne h1 h2
                exact Finset.mem_insert_of_mem (hd0 i1 i2 hi1 hi2 hne h1 h2)
            · simp only [not_exists] at hvf
              refine isConnectedFor_of_notMem_cone ?_
              rw [hcone_cj, Finset.mem_insert, Finset.mem_image]
              rintro (rfl | ⟨u, _, rfl⟩)
              · exact hvr rfl
              · exact hvf u rfl
        exact ⟨hrb_cj, hcone_cj, hh_cj, hbag_cj, hnodes_cj, hconn_cj⟩
      refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
      · intro v
        dsimp only [daryTreeDecompAux, RootedBagTree.cone]
        by_cases hv0 : v.val = 0
        · have hv_eq : v = root := Fin.ext hv0
          subst hv_eq
          exact Finset.mem_union_left _ (Finset.mem_singleton_self root)
        · let jval := (v.val - 1) / n
          let rval := (v.val - 1) % n
          have hv_lt : v.val - 1 < d * n := by
            have := v.isLt; dsimp only [G, fullDaryTreeAux, daryVerts, n] at this ⊢; omega
          have hj_lt : jval < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr_lt : rval < n := Nat.mod_lt _ hn
          let j : Fin d := ⟨jval, hj_lt⟩
          have hdecomp : 1 + jval * n + rval = v.val := by
            have hdm := Nat.div_add_mod (v.val - 1) n
            rw [Nat.mul_comm] at hdm; dsimp [jval, rval]; omega
          have hemb : (fullDaryTreeAux_branch_emb d k j).toFun ⟨rval, hr_lt⟩ = v := Fin.ext hdecomp
          refine Finset.mem_union_right _ (RootedBagTree.mem_listCone_iff.mpr ?_)
          refine ⟨mkChild j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
          rw [(hchild_props j).2.1, ← hemb]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · intro e
        have he_mem : G.edges[e] ∈ daryEdges d (k + 1) := List.getElem_mem e.isLt
        dsimp only [daryEdges] at he_mem
        rcases List.mem_append.mp he_mem with hbr | hsub
        · obtain ⟨jval, hj_rng, heq⟩ := List.mem_map.mp hbr
          have hj_lt : jval < d := List.mem_range.mp hj_rng
          let j : Fin d := ⟨jval, hj_lt⟩
          refine Or.inr (RootedBagTree.listCoversPair_iff.mpr ?_)
          refine ⟨mkChild j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
          have hrb := (hchild_props j).1
          cases hcj : mkChild j with
          | node cb ccs =>
              rw [hcj] at hrb
              dsimp only [RootedBagTree.rootBag] at hrb
              refine Or.inl ?_
              rw [hrb]
              have hu : (⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩ : Fin G.numV) = root :=
                Fin.ext (congrArg Prod.fst heq).symm
              have hw : (⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩ : Fin G.numV) =
                  (fullDaryTreeAux_branch_emb d k j).toFun ⟨0, hn⟩ :=
                Fin.ext (by
                  have hsnd := (congrArg Prod.snd heq).symm
                  change (G.edges[e]).2 = _
                  dsimp only [fullDaryTreeAux_branch_emb, j] at hsnd ⊢
                  omega)
              rw [hu, hw]
              exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · obtain ⟨jval, hj_lt, e0, he0, heq⟩ :=
            (mem_concatBranchEdges_iff n (daryEdges d k) d _).mp hsub
          let j : Fin d := ⟨jval, hj_lt⟩
          obtain ⟨idx0, hidx0, he0_get⟩ := List.getElem_of_mem he0
          let eidx0 : Fin (fullDaryTreeAux d k).edges.length := ⟨idx0, hidx0⟩
          have hcov0 := ih_val.2.1 eidx0
          have hcov_map := map_coversPair (fullDaryTreeAux_branch_emb d k j).toFun hcov0
          have hcov_cj : (mkChild j).CoversPair
              ((fullDaryTreeAux_branch_emb d k j).toFun
                ⟨((fullDaryTreeAux d k).edges[eidx0]).1,
                  ((fullDaryTreeAux d k).wf _ (List.getElem_mem eidx0.isLt)).1⟩)
              ((fullDaryTreeAux_branch_emb d k j).toFun
                ⟨((fullDaryTreeAux d k).edges[eidx0]).2,
                  ((fullDaryTreeAux d k).wf _ (List.getElem_mem eidx0.isLt)).2.1⟩) := by
            dsimp only [mkChild, addParentToRoot]
            cases hm : sub.map (fullDaryTreeAux_branch_emb d k j).toFun with
            | node mb mcs =>
                rw [hm] at hcov_map
                rcases hcov_map with ⟨h1, h2⟩ | hcs
                · exact Or.inl ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
                · exact Or.inr hcs
          refine Or.inr (RootedBagTree.listCoversPair_iff.mpr ?_)
          refine ⟨mkChild j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
          have hu : (⟨(G.edges[e]).1, (G.wf _ (List.getElem_mem e.isLt)).1⟩ : Fin G.numV) =
              (fullDaryTreeAux_branch_emb d k j).toFun
                ⟨((fullDaryTreeAux d k).edges[eidx0]).1,
                  ((fullDaryTreeAux d k).wf _ (List.getElem_mem eidx0.isLt)).1⟩ := by
            apply Fin.ext
            change (G.edges[e]).1 = _
            have hfst := (congrArg Prod.fst heq).symm
            have h1 : ((fullDaryTreeAux d k).edges[eidx0]).1 = e0.1 := congrArg Prod.fst he0_get
            dsimp only [fullDaryTreeAux_branch_emb, j, n] at hfst h1 ⊢
            omega
          have hw : (⟨(G.edges[e]).2, (G.wf _ (List.getElem_mem e.isLt)).2.1⟩ : Fin G.numV) =
              (fullDaryTreeAux_branch_emb d k j).toFun
                ⟨((fullDaryTreeAux d k).edges[eidx0]).2,
                  ((fullDaryTreeAux d k).wf _ (List.getElem_mem eidx0.isLt)).2.1⟩ := by
            apply Fin.ext
            change (G.edges[e]).2 = _
            have hsnd := (congrArg Prod.snd heq).symm
            have h2 : ((fullDaryTreeAux d k).edges[eidx0]).2 = e0.2 := congrArg Prod.snd he0_get
            dsimp only [fullDaryTreeAux_branch_emb, j, n] at hsnd h2 ⊢
            omega
          rw [hu, hw]
          exact hcov_cj
      · intro v
        refine ⟨RootedBagTree.listIsConnectedFor_iff.mpr ?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
          exact (hchild_props j).2.2.2.2.2 v
        · intro c hc hvr _
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
          rw [Finset.mem_singleton] at hvr
          subst hvr
          rw [(hchild_props j).1]
          exact Finset.mem_insert_self _ _
        · intro i1 i2 hi1 hi2 hne hv1 hv2
          by_contra hnv
          rw [Finset.mem_singleton] at hnv
          have hlen_ch : children.length = d := by
            dsimp [children]; rw [List.length_map, List.length_finRange]
          let j1 : Fin d := ⟨i1, hlen_ch ▸ hi1⟩
          let j2 : Fin d := ⟨i2, hlen_ch ▸ hi2⟩
          have hg1 : children[i1]'hi1 = mkChild j1 := by
            dsimp [children]; simp [j1]
          have hg2 : children[i2]'hi2 = mkChild j2 := by
            dsimp [children]; simp [j2]
          change v ∈ (children[i1]'hi1).cone at hv1
          change v ∈ (children[i2]'hi2).cone at hv2
          rw [hg1, (hchild_props j1).2.1, Finset.mem_insert] at hv1
          rw [hg2, (hchild_props j2).2.1, Finset.mem_insert] at hv2
          have hm1 := hv1.resolve_left hnv
          have hm2 := hv2.resolve_left hnv
          rw [Finset.mem_image] at hm1 hm2
          obtain ⟨u1, _, hu1⟩ := hm1
          obtain ⟨u2, _, hu2⟩ := hm2
          have hv_eq : (fullDaryTreeAux_branch_emb d k j1).toFun u1 =
              (fullDaryTreeAux_branch_emb d k j2).toFun u2 := hu1.trans hu2.symm
          have hval := congrArg Fin.val hv_eq
          dsimp only [fullDaryTreeAux_branch_emb] at hval
          have hu1_lt := u1.isLt
          have hu2_lt := u2.isLt
          dsimp only [fullDaryTreeAux, n] at hu1_lt hu2_lt hval ⊢
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have : (i1 + 1) * daryVerts d k ≤ i2 * daryVerts d k := Nat.mul_le_mul_right _ hlt
            nlinarith
          · have : (i2 + 1) * daryVerts d k ≤ i1 * daryVerts d k := Nat.mul_le_mul_right _ hlt
            nlinarith
      · dsimp only [daryTreeDecompAux, RootedBagTree.height]
        change 1 + RootedBagTree.listMaxHeight children ≤ k + 1 + 1
        suffices RootedBagTree.listMaxHeight children ≤ k + 1 by omega
        rw [RootedBagTree.listMaxHeight_le_iff]
        intro c hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        rw [(hchild_props j).2.2.1]
        exact ih_h
      · dsimp only [daryTreeDecompAux, RootedBagTree.maxBagSize]
        rw [Nat.max_le]
        refine ⟨by simp, RootedBagTree.listMaxBagSize_le_iff.mpr fun c hc => ?_⟩
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        exact (hchild_props j).2.2.2.1
      · dsimp only [daryTreeDecompAux, RootedBagTree.numNodes, daryVerts]
        congr 1
        change RootedBagTree.listNumNodes ((List.finRange d).map mkChild) = d * n
        have hlist_sum : ∀ l : List (Fin d),
            RootedBagTree.listNumNodes (l.map mkChild) = l.length * n := by
          intro l
          induction l with
          | nil => simp [RootedBagTree.listNumNodes]
          | cons j js ihj =>
              rw [List.map_cons, List.length_cons]
              dsimp only [RootedBagTree.listNumNodes]
              rw [(hchild_props j).2.2.2.2.1, ihj]
              ring
        have := hlist_sum (List.finRange d)
        rwa [List.length_finRange] at this

private theorem coversPair_two_le_maxBagSize {α : Type} [DecidableEq α]
    {a b : α} (hne : a ≠ b) :
    ∀ {T : RootedBagTree α}, T.CoversPair a b → 2 ≤ T.maxBagSize
  | .node _ _, Or.inl ⟨ha, hb⟩ =>
      Nat.le_trans (Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩) (Nat.le_max_left _ _)
  | .node _ _, Or.inr hcs => by
      obtain ⟨c, hc, hcp⟩ := RootedBagTree.listCoversPair_iff.mp hcs
      exact Nat.le_trans (coversPair_two_le_maxBagSize hne hcp)
        (Nat.le_trans (RootedBagTree.le_listMaxBagSize_of_mem hc) (Nat.le_max_right _ _))

/-- **[BCC25-E3] Repaired Theorem 17 (`bcc25_theorem17_fullDaryTree`):**
for all integers `2 ≤ Δ` and `1 ≤ d`, the complete `d`-ary tree `T_Δ` (`fullDaryTree d Δ`)
has `tw_Δ(T_Δ) = 1` and `d - 1 ≤ tw_{Δ - 1}(T_Δ)`. -/
theorem bcc25_theorem17_fullDaryTree {d Δ : Nat} (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) :
    twDelta (fullDaryTree d Δ) Δ = 1 ∧
    d - 1 ≤ twDelta (fullDaryTree d Δ) (Δ - 1) := by
  have haux : ∀ m : Nat, 1 ≤ m →
      twDelta (fullDaryTreeAux d m) (m + 1) = 1 ∧
      d - 1 ≤ twDelta (fullDaryTreeAux d m) m := by
    intro m hm
    have hub : twDelta (fullDaryTreeAux d m) (m + 1) ≤ 1 := by
      obtain ⟨hv, _, hh, hbag, _⟩ := daryTreeDecompAux_spec d m
      refine (twDelta_le_iff (by omega)).mpr ⟨daryTreeDecompAux d m, hv, hh, ?_⟩
      dsimp only [RootedBagTree.width]; omega
    have hge1 : 1 ≤ twDelta (fullDaryTreeAux d m) (m + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 1 + k = k + 1 from Nat.add_comm 1 k]
      rw [le_twDelta_iff (by omega)]
      intro T hT _
      have he0_mem : (0, 1) ∈ (fullDaryTreeAux d (k + 1)).edges := by
        dsimp only [fullDaryTreeAux, daryEdges]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hd, by simp⟩)
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem he0_mem
      let eidx : Fin (fullDaryTreeAux d (k + 1)).edges.length := ⟨idx, hidx⟩
      have hcov := hT.2.1 eidx
      have hne : (⟨((fullDaryTreeAux d (k + 1)).edges[eidx]).1,
          ((fullDaryTreeAux d (k + 1)).wf _ (List.getElem_mem eidx.isLt)).1⟩ :
          Fin (fullDaryTreeAux d (k + 1)).numV) ≠
          ⟨((fullDaryTreeAux d (k + 1)).edges[eidx]).2,
          ((fullDaryTreeAux d (k + 1)).wf _ (List.getElem_mem eidx.isLt)).2.1⟩ := by
        intro h
        have hv := congrArg Fin.val h
        change ((fullDaryTreeAux d (k + 1)).edges[idx]'hidx).1 =
          ((fullDaryTreeAux d (k + 1)).edges[idx]'hidx).2 at hv
        rw [heq] at hv
        dsimp only at hv
        omega
      have := coversPair_two_le_maxBagSize hne hcov
      dsimp only [RootedBagTree.width]; omega
    have hlb : ∀ r : Nat, 1 ≤ r → d - 1 ≤ twDelta (fullDaryTreeAux d r) r := by
      intro r hr
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
      induction s with
      | zero =>
          change d - 1 ≤ twDelta (fullDaryTreeAux d 1) 1
          rw [twDelta_one_eq _ (daryVerts_pos d 1)]
          dsimp only [fullDaryTreeAux, daryVerts]
          omega
      | succ s ih =>
          have hr_eq : 1 + (s + 1) = (1 + s) + 1 := by omega
          rw [hr_eq]
          refine bcc25_lemma18_disjoint_connected_subgraphs (by omega : 2 ≤ 1 + s + 1)
            (fun _ : Fin d => fullDaryTreeAux d (1 + s))
            (fun j => fullDaryTreeAux_branch_emb d (1 + s) j)
            (fun _ => fullDaryTreeAux_connected d (1 + s))
            (fun i j hij u w heq => ?_)
            (fun _ => by simpa using ih)
          have hv := congrArg Fin.val heq
          dsimp only [fullDaryTreeAux_branch_emb] at hv
          have hu := u.isLt; have hw := w.isLt
          dsimp only [fullDaryTreeAux] at hu hw
          rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
          · have : (i.val + 1) * daryVerts d (1 + s) ≤ j.val * daryVerts d (1 + s) :=
              Nat.mul_le_mul_right _ hlt
            nlinarith
          · have : (j.val + 1) * daryVerts d (1 + s) ≤ i.val * daryVerts d (1 + s) :=
              Nat.mul_le_mul_right _ hlt
            nlinarith
    exact ⟨Nat.le_antisymm hub hge1, hlb m hm⟩
  have hEq : Δ - 1 + 1 = Δ := by omega
  obtain ⟨h1, h2⟩ := haux (Δ - 1) (by omega)
  unfold fullDaryTree
  rw [hEq] at h1
  exact ⟨h1, h2⟩

private def concatShiftNat (n : Nat) (sub : List Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => concatShiftNat n sub j ++ sub.map (· + (1 + j * n))

/-- Leaf vertex indices of `fullDaryTreeAux d k` (`d^k` leaves). -/
def daryLeaves (d : Nat) : Nat → List Nat
  | 0 => [0]
  | k + 1 => concatShiftNat (daryVerts d k) (daryLeaves d k) d

private theorem daryLeaves_succ (d k : Nat) :
    daryLeaves d (k + 1) = concatShiftNat (daryVerts d k) (daryLeaves d k) d :=
  rfl

private theorem mem_concatShiftNat_iff (n : Nat) (sub : List Nat) :
    ∀ (m v : Nat), v ∈ concatShiftNat n sub m ↔ ∃ j < m, ∃ u ∈ sub, v = u + (1 + j * n)
  | 0, _ => by simp [concatShiftNat]
  | m + 1, v => by
      dsimp only [concatShiftNat]
      rw [List.mem_append, mem_concatShiftNat_iff n sub m v, List.mem_map]
      constructor
      · rintro (⟨j, hj, u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨j, Nat.lt_succ_of_lt hj, u, hu, rfl⟩
        · exact ⟨m, Nat.lt_succ_self m, u, hu, rfl⟩
      · rintro ⟨j, hj, u, hu, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

/-- Exact leaf count `(daryLeaves d k).length = d ^ k`. -/
theorem daryLeaves_length (d : Nat) : ∀ k : Nat, (daryLeaves d k).length = d ^ k
  | 0 => rfl
  | k + 1 => by
      rw [daryLeaves_succ]
      have go : ∀ m, (concatShiftNat (daryVerts d k) (daryLeaves d k) m).length =
          m * (daryLeaves d k).length := by
        intro m; induction m with
        | zero => simp [concatShiftNat]
        | succ m ih =>
            dsimp only [concatShiftNat]
            rw [List.length_append, ih, List.length_map]; ring
      rw [go d, daryLeaves_length d k, pow_succ']

private theorem daryLeaves_lt_and_nodup (d : Nat) :
    ∀ k : Nat, (∀ v ∈ daryLeaves d k, v < daryVerts d k) ∧ (daryLeaves d k).Nodup
  | 0 => ⟨fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact Nat.zero_lt_one,
      List.nodup_singleton 0⟩
  | k + 1 => by
      rw [daryLeaves_succ]
      let n := daryVerts d k
      obtain ⟨hlt, hnd⟩ := daryLeaves_lt_and_nodup d k
      have go : ∀ m,
          (∀ v ∈ concatShiftNat n (daryLeaves d k) m, v < 1 + m * n) ∧
          (concatShiftNat n (daryLeaves d k) m).Nodup := by
        intro m; induction m with
        | zero => exact ⟨(fun _ h => nomatch h), List.nodup_nil⟩
        | succ m ih =>
            dsimp only [concatShiftNat]
            refine ⟨?_, List.nodup_append.mpr ⟨ih.2,
              (hnd.map fun _ _ h => Nat.add_right_cancel h), ?_⟩⟩
            · intro v hv
              rcases List.mem_append.mp hv with h1 | h2
              · have := ih.1 v h1
                have hmn : m * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ m)
                omega
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
                have hu_lt := hlt u hu
                calc u + (1 + m * n) < n + (1 + m * n) := Nat.add_lt_add_right hu_lt _
                  _ = 1 + (m + 1) * n := by ring
            · intro a ha b hb hab
              subst hab
              have ha_lt := ih.1 a ha
              obtain ⟨u, _, heq⟩ := List.mem_map.mp hb
              omega
      exact go d

private theorem daryAux_nonLeaf_deg_ge_two {d : Nat} (hd : 2 ≤ d) :
    ∀ k : Nat, 1 ≤ k → ∀ v < daryVerts d k,
      v ∉ daryLeaves d k → 2 ≤ patternDegree (fullDaryTreeAux d k) v := by
  intro k hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero =>
      change ∀ v < daryVerts d 1,
        v ∉ daryLeaves d 1 → 2 ≤ patternDegree (fullDaryTreeAux d 1) v
      intro v hv hnot_leaf
      dsimp only [daryVerts] at hv
      have hleaves : ∀ x, 1 ≤ x → x ≤ d → x ∈ daryLeaves d 1 := by
        intro x hx1 hxd
        rw [daryLeaves_succ, mem_concatShiftNat_iff]
        dsimp only [daryVerts, daryLeaves]
        exact ⟨x - 1, by omega, 0, List.mem_singleton_self 0, by omega⟩
      by_cases hv0 : v = 0
      · subst hv0
        have hedges : (fullDaryTreeAux d 1).edges = (List.range d).map fun j => (0, 1 + j) := by
          dsimp only [fullDaryTreeAux, daryEdges, daryVerts]
          have hemp : ∀ m, concatBranchEdges 1 [] m = [] := by
            intro m; induction m with
            | zero => rfl
            | succ m ih => dsimp [concatBranchEdges, shiftEdges]; rw [ih]; rfl
          rw [hemp d, List.append_nil]
          simp
        unfold patternDegree
        rw [hedges, List.filter_map]
        have hflt : (List.range d).filter
            ((fun e : Nat × Nat => decide (0 = e.1 ∨ 0 = e.2)) ∘ fun j => (0, 1 + j)) =
            List.range d := List.filter_eq_self.mpr fun _ _ => rfl
        rw [List.length_map, hflt, List.length_range]
        exact hd
      · exact absurd (hleaves v (by omega) (by omega)) hnot_leaf
  | succ s ih =>
      have hk1 : 1 + (s + 1) = (1 + s) + 1 := by omega
      rw [hk1]
      let m := 1 + s
      have hm : 1 ≤ m := by omega
      have ih_m := ih hm
      let n := daryVerts d m
      have hn : 1 ≤ n := daryVerts_pos d m
      let G := fullDaryTreeAux d (m + 1)
      intro v hv hnot_leaf
      by_cases hv0 : v = 0
      · subst hv0
        rw [two_le_degree_iff G ⟨0, hv⟩]
        have he0 : (0, 1) ∈ G.edges := by
          dsimp only [G, fullDaryTreeAux, daryEdges]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩)
        have he1 : (0, 1 + n) ∈ G.edges := by
          dsimp only [G, fullDaryTreeAux, daryEdges]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨1, List.mem_range.mpr hd, by simp [n]⟩)
        obtain ⟨i0, hi0, hg0⟩ := List.getElem_of_mem he0
        obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem he1
        refine ⟨⟨i0, hi0⟩, ⟨i1, hi1⟩, ?_,
          Or.inl (congrArg Prod.fst hg0).symm, Or.inl (congrArg Prod.fst hg1).symm⟩
        intro heq
        have hv_eq := congrArg (fun idx : Fin G.edges.length => G.edges[idx]) heq
        change G.edges[i0]'hi0 = G.edges[i1]'hi1 at hv_eq
        rw [hg0, hg1] at hv_eq
        have := congrArg Prod.snd hv_eq
        dsimp [n] at this hn; omega
      · let jval := (v - 1) / n
        let rval := (v - 1) % n
        have hv_lt : v - 1 < d * n := by
          dsimp only [daryVerts, n, m] at hv ⊢; omega
        have hj_lt : jval < d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr_lt : rval < n := Nat.mod_lt _ hn
        have hdecomp : rval + (1 + jval * n) = v := by
          have hdm := Nat.div_add_mod (v - 1) n
          rw [Nat.mul_comm] at hdm; dsimp [jval, rval]; omega
        have hr_not_leaf : rval ∉ daryLeaves d m := fun hr_mem =>
          hnot_leaf ((daryLeaves_succ d m).symm ▸
            (mem_concatShiftNat_iff n (daryLeaves d m) d v).mpr
              ⟨jval, hj_lt, rval, hr_mem, hdecomp.symm⟩)
        have hr_deg2 := ih_m rval hr_lt hr_not_leaf
        obtain ⟨e1, e2, hne12, hinc1, hinc2⟩ :=
          (two_le_degree_iff (fullDaryTreeAux d m) ⟨rval, hr_lt⟩).mp hr_deg2
        let q1 := (fullDaryTreeAux d m).edges[e1]
        let q2 := (fullDaryTreeAux d m).edges[e2]
        have hq1_mem : (q1.1 + (1 + jval * n), q1.2 + (1 + jval * n)) ∈ G.edges :=
          List.mem_append_right _ ((mem_concatBranchEdges_iff n _ d _).mpr
            ⟨jval, hj_lt, q1, List.getElem_mem e1.isLt, rfl⟩)
        have hq2_mem : (q2.1 + (1 + jval * n), q2.2 + (1 + jval * n)) ∈ G.edges :=
          List.mem_append_right _ ((mem_concatBranchEdges_iff n _ d _).mpr
            ⟨jval, hj_lt, q2, List.getElem_mem e2.isLt, rfl⟩)
        obtain ⟨g1, hg1, hget1⟩ := List.getElem_of_mem hq1_mem
        obtain ⟨g2, hg2, hget2⟩ := List.getElem_of_mem hq2_mem
        rw [two_le_degree_iff G ⟨v, hv⟩]
        refine ⟨⟨g1, hg1⟩, ⟨g2, hg2⟩, ?_, ?_, ?_⟩
        · intro heq
          have hp : G.edges[g1]'hg1 = G.edges[g2]'hg2 :=
            congrArg (fun idx : Fin G.edges.length => G.edges[idx]) heq
          rw [hget1, hget2] at hp
          have hq_eq : q1 = q2 := Prod.ext
            (Nat.add_right_cancel (congrArg Prod.fst hp))
            (Nat.add_right_cancel (congrArg Prod.snd hp))
          exact hne12 (Fin.ext ((List.Nodup.getElem_inj_iff
            (fullDaryTreeAux d m).nodup).mp hq_eq))
        · dsimp only [patternIncEdge] at hinc1 ⊢
          change v = (G.edges[g1]'hg1).1 ∨ v = (G.edges[g1]'hg1).2
          rw [hget1]
          dsimp only [q1] at hinc1 ⊢
          rcases hinc1 with h1 | h2
          · left; omega
          · right; omega
        · dsimp only [patternIncEdge] at hinc2 ⊢
          change v = (G.edges[g2]'hg2).1 ∨ v = (G.edges[g2]'hg2).2
          rw [hget2]
          dsimp only [q2] at hinc2 ⊢
          rcases hinc2 with h1 | h2
          · left; omega
          · right; omega

private def pendantPairEdges (M : Nat) : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | l :: ls, idx => (l, M + 2 * idx) :: (l, M + 2 * idx + 1) :: pendantPairEdges M ls (idx + 1)

private theorem mem_pendantPairEdges_iff (M : Nat) :
    ∀ (ls : List Nat) (off : Nat) (p : Nat × Nat),
      p ∈ pendantPairEdges M ls off ↔
        ∃ (i : Nat) (hi : i < ls.length),
          p = (ls[i]'hi, M + 2 * (off + i)) ∨ p = (ls[i]'hi, M + 2 * (off + i) + 1)
  | [], _, _ => by simp [pendantPairEdges]
  | l :: ls, off, p => by
      dsimp only [pendantPairEdges]
      rw [List.mem_cons, List.mem_cons, mem_pendantPairEdges_iff M ls (off + 1) p]
      constructor
      · rintro (rfl | rfl | ⟨i, hi, hp⟩)
        · exact ⟨0, Nat.zero_lt_succ _, Or.inl (by simp)⟩
        · exact ⟨0, Nat.zero_lt_succ _, Or.inr (by simp)⟩
        · refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
          have heq : off + 1 + i = off + (i + 1) := by omega
          rw [heq] at hp
          exact hp
      · rintro ⟨i, hi, hp⟩
        cases i with
        | zero =>
            rcases hp with rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inl (by simp))
        | succ i' =>
            refine Or.inr (Or.inr ⟨i', Nat.lt_of_succ_lt_succ hi, ?_⟩)
            have heq : off + (i' + 1) = off + 1 + i' := by omega
            rw [← heq]
            exact hp

private theorem pendantPairEdges_nodup (M : Nat) :
    ∀ (ls : List Nat) (off : Nat), (pendantPairEdges M ls off).Nodup
  | [], _ => List.nodup_nil
  | l :: ls, off => by
      dsimp only [pendantPairEdges]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, pendantPairEdges_nodup M ls (off + 1)⟩⟩
      · rw [List.mem_cons, mem_pendantPairEdges_iff]
        rintro (heq | ⟨i, _, hp⟩)
        · have := congrArg Prod.snd heq; dsimp at this; omega
        · rcases hp with h1 | h2
          · have := congrArg Prod.snd h1; dsimp at this; omega
          · have := congrArg Prod.snd h2; dsimp at this; omega
      · rw [mem_pendantPairEdges_iff]
        rintro ⟨i, _, hp⟩
        rcases hp with h1 | h2
        · have := congrArg Prod.snd h1; dsimp at this; omega
        · have := congrArg Prod.snd h2; dsimp at this; omega

/-- **[BCC25-E1] Repaired `2`-Pendant-Leaf Tree `pendant2Tree d Δ` (`H'_Δ`):**
`T_{Δ+1}` (`fullDaryTreeAux d Δ`, vertices `0 .. M - 1`) augmented with `2` pendant degree-`1`
leaves attached to every one of the `d^Δ` leaves of `T_{Δ+1}` (`2 * d^Δ` pendant vertices
`M .. M + 2 * d^Δ - 1`). -/
def pendant2Tree (d Δ : Nat) : PatternGraph :=
  let M := daryVerts d Δ
  let ls := daryLeaves d Δ
  { numV := M + 2 * ls.length
    edges := daryEdges d Δ ++ pendantPairEdges M ls 0
    wf := by
      intro p hp
      have hlt_l := (daryLeaves_lt_and_nodup d Δ).1
      rcases List.mem_append.mp hp with h1 | h2
      · have hw := daryEdges_wf d Δ p h1
        dsimp only [M, ls] at hw ⊢
        exact ⟨by omega, by omega, hw.2.2⟩
      · obtain ⟨i, hi, heq | heq⟩ := (mem_pendantPairEdges_iff M ls 0 p).mp h2
        · rw [heq]; have := hlt_l (ls[i]'hi) (List.getElem_mem hi)
          dsimp only [M, ls] at this hi ⊢; exact ⟨by omega, by omega, by omega⟩
        · rw [heq]; have := hlt_l (ls[i]'hi) (List.getElem_mem hi)
          dsimp only [M, ls] at this hi ⊢; exact ⟨by omega, by omega, by omega⟩
    nodup := by
      refine List.nodup_append.mpr ⟨daryEdges_nodup d Δ, pendantPairEdges_nodup M ls 0, ?_⟩
      intro p hp1 q hp2 hpq
      subst hpq
      have hw1 := daryEdges_wf d Δ p hp1
      obtain ⟨i, hi, h1 | h2⟩ := (mem_pendantPairEdges_iff M ls 0 p).mp hp2
      · have := congrArg Prod.snd h1; dsimp only [M] at this hw1; omega
      · have := congrArg Prod.snd h2; dsimp only [M] at this hw1; omega }

/-- **[BCC25-E1] Exact Vertex-Count & Scaling Bounds of `pendant2Tree d Δ` (`H'_Δ`):**
for all `2 ≤ d` and `1 ≤ Δ`:
1. `(pendant2Tree d Δ).numV = (fullDaryTree d (Δ + 1)).numV + 2 * d ^ Δ`;
2. `2 * d ^ Δ ≤ (pendant2Tree d Δ).numV ∧ (pendant2Tree d Δ).numV ≤ 4 * d ^ Δ`
   (and strictly `3 * d ^ Δ ≤ (pendant2Tree d Δ).numV < 4 * d ^ Δ`);
3. Whereas published `T_{Δ+2}` (`fullDaryTree d (Δ + 2)`) satisfies
   `d ^ (Δ + 1) < (fullDaryTree d (Δ + 2)).numV`. -/
theorem bcc25_e1_pendant2Tree_vertex_bounds {d Δ : Nat} (hd : 2 ≤ d) (_hΔ : 1 ≤ Δ) :
    (pendant2Tree d Δ).numV = (fullDaryTree d (Δ + 1)).numV + 2 * d ^ Δ ∧
    2 * d ^ Δ ≤ (pendant2Tree d Δ).numV ∧
    (pendant2Tree d Δ).numV ≤ 4 * d ^ Δ ∧
    3 * d ^ Δ ≤ (pendant2Tree d Δ).numV ∧
    d ^ (Δ + 1) < (fullDaryTree d (Δ + 2)).numV := by
  have h1 : (pendant2Tree d Δ).numV = (fullDaryTree d (Δ + 1)).numV + 2 * d ^ Δ := by
    dsimp only [pendant2Tree, fullDaryTree, fullDaryTreeAux]
    rw [Nat.add_sub_cancel, daryLeaves_length]
  obtain ⟨hlo, hhi⟩ := daryVerts_bounds hd Δ
  have hT_eq : (fullDaryTree d (Δ + 1)).numV = daryVerts d Δ := by
    dsimp [fullDaryTree, fullDaryTreeAux]
  have h1' : (pendant2Tree d Δ).numV = daryVerts d Δ + 2 * d ^ Δ := by
    rw [h1, hT_eq]
  have hT2 : d ^ (Δ + 1) < (fullDaryTree d (Δ + 2)).numV := by
    dsimp only [fullDaryTree, fullDaryTreeAux]
    rw [show Δ + 2 - 1 = Δ + 1 from by omega]
    dsimp only [daryVerts]
    have hb := (daryVerts_bounds hd Δ).1
    have hmul : d * d ^ Δ ≤ d * daryVerts d Δ := Nat.mul_le_mul_left d hb
    rw [pow_succ']
    omega
  refine ⟨h1, ?_, ?_, ?_, hT2⟩ <;> omega

/-- **[BCC25-E1] Exact Pruning Identity `(pendant2Tree d Δ)^† = fullDaryTree d (Δ + 1)`:**
for all `2 ≤ d` and `1 ≤ Δ`, removing vertices of degree `≤ 1` from `pendant2Tree d Δ` yields
`fullDaryTree d (Δ + 1)` identically as a `PatternGraph`, with zero isolated vertices in
`pendant2Tree d Δ`. -/
theorem bcc25_e1_pendant2Tree_prune_eq {d Δ : Nat} (hd : 2 ≤ d) (hΔ : 1 ≤ Δ) :
    pruneDegLeOne (pendant2Tree d Δ) = fullDaryTree d (Δ + 1) ∧
    (∀ v : Fin (pendant2Tree d Δ).numV, 1 ≤ patternDegree (pendant2Tree d Δ) v.val) := by
  let M := daryVerts d Δ
  let ls := daryLeaves d Δ
  let H' := pendant2Tree d Δ
  have hls_nd := (daryLeaves_lt_and_nodup d Δ).2
  have hls_lt := (daryLeaves_lt_and_nodup d Δ).1
  have hdeg_split : ∀ v < H'.numV,
      if v < M then 2 ≤ patternDegree H' v else patternDegree H' v = 1 := by
    intro v hv
    unfold patternDegree
    dsimp only [H', pendant2Tree]
    rw [List.filter_append, List.length_append]
    by_cases hvM : v < M
    · rw [ite_eq_left hvM]
      have hcore_deg : ((daryEdges d Δ).filter fun e => decide (v = e.1 ∨ v = e.2)).length =
          patternDegree (fullDaryTreeAux d Δ) v := rfl
      rw [hcore_deg]
      by_cases hvl : v ∈ ls
      · obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvl
        have hp1 : (v, M + 2 * i) ∈ pendantPairEdges M ls 0 := by
          rw [← hvi]
          exact (mem_pendantPairEdges_iff M ls 0 _).mpr ⟨i, hi, Or.inl (by simp)⟩
        have hp2 : (v, M + 2 * i + 1) ∈ pendantPairEdges M ls 0 := by
          rw [← hvi]
          exact (mem_pendantPairEdges_iff M ls 0 _).mpr ⟨i, hi, Or.inr (by simp)⟩
        have hf1 : (v, M + 2 * i) ∈ (pendantPairEdges M ls 0).filter
            (fun e => decide (v = e.1 ∨ v = e.2)) :=
          List.mem_filter.mpr ⟨hp1, by simp⟩
        have hf2 : (v, M + 2 * i + 1) ∈ (pendantPairEdges M ls 0).filter
            (fun e => decide (v = e.1 ∨ v = e.2)) :=
          List.mem_filter.mpr ⟨hp2, by simp⟩
        have hne_p : (v, M + 2 * i) ≠ (v, M + 2 * i + 1) := by
          intro h; have := congrArg Prod.snd h; dsimp at this; omega
        have h2p : 2 ≤ ((pendantPairEdges M ls 0).filter
            (fun e => decide (v = e.1 ∨ v = e.2))).length := by
          obtain ⟨a, ha, heq_a⟩ := List.getElem_of_mem hf1
          obtain ⟨b, hb, heq_b⟩ := List.getElem_of_mem hf2
          by_contra hlt2
          have hab : a = b := by omega
          subst hab
          rw [heq_a] at heq_b
          exact hne_p heq_b
        dsimp only [M, ls] at h2p
        omega
      · have hd2 := daryAux_nonLeaf_deg_ge_two hd Δ hΔ v hvM hvl
        omega
    · rw [ite_eq_right hvM]
      have h0 : (daryEdges d Δ).filter (fun e => decide (v = e.1 ∨ v = e.2)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have hw := daryEdges_wf d Δ e he
        dsimp only [M] at hvM
        simp; omega
      rw [h0, List.length_nil, Nat.zero_add]
      let k := v - M
      let i := k / 2
      have hi : i < ls.length := by
        dsimp only [H', pendant2Tree, M, ls, i, k] at hv ⊢
        omega
      let tgt : Nat × Nat := if k % 2 = 0 then (ls[i]'hi, M + 2 * i) else (ls[i]'hi, M + 2 * i + 1)
      have htgt_snd : tgt.2 = v := by
        dsimp only [tgt, i, k]; split_ifs <;> omega
      have htgt_mem : tgt ∈ pendantPairEdges M ls 0 := by
        rw [mem_pendantPairEdges_iff]
        refine ⟨i, hi, ?_⟩
        dsimp only [tgt]
        by_cases hmod : k % 2 = 0
        · rw [ite_eq_left hmod]; exact Or.inl (by simp)
        · rw [ite_eq_right hmod]; exact Or.inr (by simp)
      have hunq : ∀ q ∈ pendantPairEdges M ls 0,
          decide (v = q.1 ∨ v = q.2) = true ↔ q = tgt := by
        intro q hq
        obtain ⟨j, hj, hq1 | hq2⟩ := (mem_pendantPairEdges_iff M ls 0 q).mp hq
        · rw [hq1]
          have hjl := hls_lt (ls[j]'hj) (List.getElem_mem hj)
          simp only [decide_eq_true_eq]
          constructor
          · rintro (h1 | h2)
            · dsimp only [M] at hvM; omega
            · have hjeq : j = i := by dsimp only [i, k] at *; omega
              subst hjeq
              have hmod0 : k % 2 = 0 := by dsimp only [i, k] at *; omega
              dsimp only [tgt]; rw [ite_eq_left hmod0]; simp
          · intro hqe
            right; rw [← htgt_snd, ← hqe]
        · rw [hq2]
          have hjl := hls_lt (ls[j]'hj) (List.getElem_mem hj)
          simp only [decide_eq_true_eq]
          constructor
          · rintro (h1 | h2)
            · dsimp only [M] at hvM; omega
            · have hjeq : j = i := by dsimp only [i, k] at *; omega
              subst hjeq
              have hmod1 : k % 2 ≠ 0 := by dsimp only [i, k] at *; omega
              dsimp only [tgt]; rw [ite_eq_right hmod1]; simp
          · intro hqe
            right; rw [← htgt_snd, ← hqe]
      have hnd_p := pendantPairEdges_nodup M ls 0
      have hflt_len : ∀ (l : List (Nat × Nat)), l.Nodup → tgt ∈ l →
          (∀ q ∈ l, decide (v = q.1 ∨ v = q.2) = true ↔ q = tgt) →
          (l.filter fun e => decide (v = e.1 ∨ v = e.2)).length = 1 := by
        intro l hnd hm hiff
        induction l with
        | nil => nomatch hm
        | cons x xs ih =>
            obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
            rw [List.filter_cons]
            rcases List.mem_cons.mp hm with hxt_eq | hxs_m
            · have hxt : decide (v = x.1 ∨ v = x.2) = true :=
                (hiff x List.mem_cons_self).mpr hxt_eq.symm
              rw [ite_eq_left hxt, List.length_cons]
              have hnil : xs.filter (fun e => decide (v = e.1 ∨ v = e.2)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy ht
                have hy_eq := (hiff y (List.mem_cons_of_mem x hy)).mp ht
                rw [hy_eq, hxt_eq] at hy
                exact hx_nin hy
              rw [hnil]; rfl
            · have hxf : ¬ (decide (v = x.1 ∨ v = x.2) = true) := fun ht => by
                have hx_eq := (hiff x List.mem_cons_self).mp ht
                rw [← hx_eq] at hxs_m
                exact hx_nin hxs_m
              rw [ite_eq_right hxf]
              exact ih hxs_nd hxs_m (fun q hq => hiff q (List.mem_cons_of_mem x hq))
      exact hflt_len (pendantPairEdges (daryVerts d Δ) (daryLeaves d Δ) 0) hnd_p htgt_mem hunq
  refine ⟨?_, fun v => ?_⟩
  · unfold pruneDegLeOne inducedOnFilter
    have hkept : (List.range H'.numV).filter (fun v => decide (2 ≤ patternDegree H' v)) =
        List.range M := by
      refine filter_range_eq_range_of_prefix (by dsimp [H', pendant2Tree, M]; omega) _
        (fun v hvM => ?_) (fun v hvM hvH => ?_)
      · have hs := hdeg_split v (by dsimp [H', pendant2Tree, M] at hvM ⊢; omega)
        rw [ite_eq_left hvM] at hs
        exact decide_eq_true hs
      · have hs := hdeg_split v hvH
        rw [ite_eq_right (by omega : ¬ v < M)] at hs
        exact decide_eq_false (by omega)
    have hefilt : H'.edges.filter
        (fun e => decide (2 ≤ patternDegree H' e.1) && decide (2 ≤ patternDegree H' e.2)) =
        daryEdges d Δ := by
      change (daryEdges d Δ ++ pendantPairEdges M ls 0).filter _ = daryEdges d Δ
      rw [List.filter_append]
      have hleft : (daryEdges d Δ).filter
          (fun e => decide (2 ≤ patternDegree H' e.1) && decide (2 ≤ patternDegree H' e.2)) =
          daryEdges d Δ := by
        refine List.filter_eq_self.mpr fun e he => ?_
        have hw := daryEdges_wf d Δ e he
        have s1 := hdeg_split e.1 (by dsimp [H', pendant2Tree]; omega)
        have s2 := hdeg_split e.2 (by dsimp [H', pendant2Tree]; omega)
        rw [ite_eq_left hw.1] at s1
        rw [ite_eq_left hw.2.1] at s2
        simp [s1, s2]
      have hright : (pendantPairEdges M ls 0).filter
          (fun e => decide (2 ≤ patternDegree H' e.1) && decide (2 ≤ patternDegree H' e.2)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨i, hi, h1 | h2⟩ := (mem_pendantPairEdges_iff M ls 0 e).mp he
        · have hs2 := hdeg_split e.2 (by
            have : e ∈ H'.edges := List.mem_append_right _ he
            exact (H'.wf e this).2.1)
          have hge : ¬ e.2 < M := by have := congrArg Prod.snd h1; dsimp at this; omega
          rw [ite_eq_right hge] at hs2
          simp [hs2]
        · have hs2 := hdeg_split e.2 (by
            have : e ∈ H'.edges := List.mem_append_right _ he
            exact (H'.wf e this).2.1)
          have hge : ¬ e.2 < M := by have := congrArg Prod.snd h2; dsimp at this; omega
          rw [ite_eq_right hge] at hs2
          simp [hs2]
      rw [hleft, hright, List.append_nil]
    have hidx_range : ∀ x < M, (List.range M).idxOf x = x := by
      intro x hx
      let rng := List.range M
      have hlt : x < rng.length := by dsimp [rng]; rw [List.length_range]; exact hx
      have hget : rng[x]'hlt = x := by simp [rng]
      have := idxOf_getElem_of_nodup (l := rng) List.nodup_range x hlt
      rwa [hget] at this
    dsimp only [fullDaryTree, fullDaryTreeAux]
    rw [Nat.add_sub_cancel]
    refine patternGraph_ext ?_ ?_
    · dsimp only
      change ((List.range H'.numV).filter (fun v => decide (2 ≤ patternDegree H' v))).length = M
      rw [hkept, List.length_range]
    · dsimp only
      change ((H'.edges.filter fun e =>
          decide (2 ≤ patternDegree H' e.1) && decide (2 ≤ patternDegree H' e.2)).map fun e =>
          (((List.range H'.numV).filter fun v => decide (2 ≤ patternDegree H' v)).idxOf e.1,
           ((List.range H'.numV).filter fun v => decide (2 ≤ patternDegree H' v)).idxOf e.2)) =
        daryEdges d Δ
      rw [hkept, hefilt]
      conv_rhs => rw [← List.map_id (daryEdges d Δ)]
      refine List.map_congr_left fun e he => ?_
      have hw := daryEdges_wf d Δ e he
      exact Prod.ext (hidx_range e.1 hw.1) (hidx_range e.2 hw.2.1)
  · have hs := hdeg_split v.val v.isLt
    by_cases hvM : v.val < M
    · rw [ite_eq_left hvM] at hs; dsimp only [H'] at hs; omega
    · rw [ite_eq_right hvM] at hs; dsimp only [H'] at hs; omega

/-- **[BCC25-E1] Exact Pruned Widths of `pendant2Tree d Δ` (`H'_Δ`):**
for all `2 ≤ d` and `1 ≤ Δ`, `ptw_{Δ + 1}(H'_Δ) = 1` whereas `d - 1 ≤ ptw_Δ(H'_Δ)`. -/
theorem bcc25_e1_pendant2Tree_ptw_phase_transition {d Δ : Nat} (hd : 2 ≤ d) (hΔ : 1 ≤ Δ) :
    ptwDelta (pendant2Tree d Δ) (Δ + 1) = 1 ∧
    d - 1 ≤ ptwDelta (pendant2Tree d Δ) Δ := by
  unfold ptwDelta
  rw [(bcc25_e1_pendant2Tree_prune_eq hd hΔ).1]
  have h17 := bcc25_theorem17_fullDaryTree (Nat.le_trans (by decide : 1 ≤ 2) hd)
    (by omega : 2 ≤ Δ + 1)
  simpa using h17

end PNP.BCC25BoundedTreewidthAndPathwidthCore

