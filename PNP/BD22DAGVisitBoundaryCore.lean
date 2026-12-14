/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HPV77ComputationDAGPebbleCore

/-!
# Bilardi-De Stefani (2022) Core I: DAG Visits, Boundary Complexity, Pebbling, and Depth Bounds

This module formalizes the foundational DAG-visit framework, black-pebbling lower bound,
enabled-reach decomposition, and general depth-based boundary upper bound from Gianfranco Bilardi
and Lorenzo De Stefani, *"The DAG Visit Approach for Pebbling and I/O Lower Bounds"*
(*FSTTCS 2022*, LIPIcs Vol. 250, Art. 7, pp. 7:1-7:23,
`https://doi.org/10.4230/LIPIcs.FSTTCS.2022.7`; full version `https://arxiv.org/abs/2210.01897`):

1. **Finite Acyclic DAGs (`Section 1`):**
   - `VisitDAG V` over any finite type `V` with decidable edges and strict topological `rank`,
     supporting zero-cost graph reversal `rev`, induced sub-DAGs `induce`, paths `IsPath`,
     reflexive/strict reachability `Reach`/`ProperReach`, `des`/`anc`, and exact topological
     longest-path depth `dagDepth`.
2. **Visit Rules, Visits, and Boundary Complexity (`Section 2`, Definitions 1-4):**
   - `VisitRule G`, canonical topological rule `ruleTop` and singleton rule `ruleSin`,
     `IsVisitSeq`, `IsVisit`, `visitBoundary`, `seqBoundaryComplexity`, and `boundaryComplexity`,
     plus monotonicity between `ruleTop`, standard rules, and `ruleSin`.
3. **Black Pebbling Lower Bound and Surjectivity (`Section 3`, Theorem 5 & Lemma 6):**
   - Clean bridge `ofBoundedDAG` to `PNP.HPV77ComputationDAGPebbleCore.BoundedDAG`,
     backward visit extraction `extractVisit`, Theorem 5 (`boundaryComplexity G^R r <= peakPebbles`
     and `PebbleTrace.maxPebbles` corollary), and Lemma 6 (every `r`-visit of `G^R` is realized as
     `extractVisit` of a valid complete pebbling schedule of `G`).
4. **Enabled Reach and General Depth Upper Bound (`Section 4`, Definition 7, Lemma 8, Theorem 9):**
   - `enabledReach` and `inducedRule`, Lemma 8 (full arXiv Lemma 12) including exact zero-boundary
     completion `visitBoundary G r (psi ++ psi').toFinset = ∅` when `visitBoundary G r psi ⊆ reach`,
     and Theorem 9 (full arXiv Theorem 13): `boundaryComplexity G r <= (d_out - 1) * depth + 1`
     for every visit rule `r`.
-/

set_option autoImplicit false

namespace PNP.BD22DAGVisitBoundaryCore

open PNP.HPV77ComputationDAGPebbleCore

/-! ## Section 1: Finite Acyclic DAGs, Reversal, Induced Sub-DAGs, and Topological Depth -/

/-- A finite directed acyclic graph on vertex type `V`, certified acyclic by a strict topological
rank function `rank : V → ℕ`. -/
structure VisitDAG (V : Type) [Fintype V] [DecidableEq V] where
  -- Directed edge indicator: `edge u v = true` iff `(u, v) ∈ E`.
  edge : V → V → Bool
  -- Topological rank certifying acyclicity.
  rank : V → ℕ
  -- Every directed edge strictly increases `rank`.
  acyclic : ∀ u v, edge u v = true → rank u < rank v

namespace VisitDAG

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Immediate predecessors of `v` in `G`. -/
def pre (G : VisitDAG V) (v : V) : Finset V :=
  Finset.univ.filter fun u => G.edge u v = true

/-- Immediate successors of `v` in `G`. -/
def suc (G : VisitDAG V) (v : V) : Finset V :=
  Finset.univ.filter fun u => G.edge v u = true

/-- Membership characterization for `VisitDAG.pre`. -/
@[simp] theorem mem_pre (G : VisitDAG V) (u v : V) :
    u ∈ G.pre v ↔ G.edge u v = true := by
  simp [pre]

/-- Membership characterization for `VisitDAG.suc`. -/
@[simp] theorem mem_suc (G : VisitDAG V) (v u : V) :
    u ∈ G.suc v ↔ G.edge v u = true := by
  simp [suc]

/-- No vertex has a self-loop in a `VisitDAG`. -/
theorem edge_self_false (G : VisitDAG V) (v : V) : G.edge v v = false := by
  by_contra h
  have ht : G.edge v v = true := by cases h' : G.edge v v <;> simp_all
  exact Nat.lt_irrefl _ (G.acyclic v v ht)

/-- Endpoints of any directed edge are distinct. -/
theorem ne_of_edge (G : VisitDAG V) {u v : V} (h : G.edge u v = true) : u ≠ v := by
  intro hEq
  subst hEq
  exact Nat.lt_irrefl _ (G.acyclic u u h)

/-- Input vertices (sources with no predecessors) of `G`. -/
def inputs (G : VisitDAG V) : Finset V :=
  Finset.univ.filter fun v => G.pre v = ∅

/-- Output vertices (sinks with no successors) of `G`. -/
def outputs (G : VisitDAG V) : Finset V :=
  Finset.univ.filter fun v => G.suc v = ∅

/-- Membership characterization for `VisitDAG.inputs`. -/
@[simp] theorem mem_inputs (G : VisitDAG V) (v : V) :
    v ∈ G.inputs ↔ G.pre v = ∅ := by
  simp [inputs]

/-- Membership characterization for `VisitDAG.outputs`. -/
@[simp] theorem mem_outputs (G : VisitDAG V) (v : V) :
    v ∈ G.outputs ↔ G.suc v = ∅ := by
  simp [outputs]

/-- Maximum out-degree `d_out` of `G`. -/
def maxOutDeg (G : VisitDAG V) : ℕ :=
  Finset.univ.sup fun v => (G.suc v).card

/-- Maximum in-degree `d_in` of `G`. -/
def maxInDeg (G : VisitDAG V) : ℕ :=
  Finset.univ.sup fun v => (G.pre v).card

/-- Every vertex has at most `G.maxOutDeg` successors. -/
theorem card_suc_le_maxOutDeg (G : VisitDAG V) (v : V) :
    (G.suc v).card ≤ G.maxOutDeg :=
  Finset.le_sup (f := fun x => (G.suc x).card) (Finset.mem_univ v)

/-- Every vertex has at most `G.maxInDeg` predecessors. -/
theorem card_pre_le_maxInDeg (G : VisitDAG V) (v : V) :
    (G.pre v).card ≤ G.maxInDeg :=
  Finset.le_sup (f := fun x => (G.pre x).card) (Finset.mem_univ v)

/-- `G.maxOutDeg = 0` iff `G` has no directed edges. -/
theorem maxOutDeg_eq_zero_iff (G : VisitDAG V) :
    G.maxOutDeg = 0 ↔ ∀ u v, G.edge u v = false := by
  constructor
  · intro h0 u v
    have hcard : (G.suc u).card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ G.card_suc_le_maxOutDeg u)
    have hemp : G.suc u = ∅ := Finset.card_eq_zero.mp hcard
    by_contra hne
    have ht : G.edge u v = true := by cases h' : G.edge u v <;> simp_all
    have hmem : v ∈ G.suc u := (G.mem_suc u v).mpr ht
    rw [hemp] at hmem
    exact Finset.notMem_empty v hmem
  · intro hno
    unfold maxOutDeg
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]
    intro v _
    have hemp : G.suc v = ∅ := by
      ext u
      simp [hno v u]
    simp [hemp]

/-- Every vertex has out-degree at most `Fintype.card V`. -/
theorem maxOutDeg_le_card (G : VisitDAG V) : G.maxOutDeg ≤ Fintype.card V := by
  unfold maxOutDeg
  rw [Finset.sup_le_iff]
  intro v _
  exact Finset.card_le_univ (G.suc v)

/-- Every nonempty finite set `S` has a vertex of minimum `G.rank`. -/
theorem exists_min_rank_mem (G : VisitDAG V) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, G.rank v ≤ G.rank u := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S G.rank hS
  exact ⟨v, hv, hmin⟩

/-- Every nonempty finite set `S` has a vertex of maximum `G.rank`. -/
theorem exists_max_rank_mem (G : VisitDAG V) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, G.rank u ≤ G.rank v := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S G.rank hS
  exact ⟨v, hv, hmax⟩

/-- Every nonempty DAG has at least one input vertex. -/
theorem inputs_nonempty [Nonempty V] (G : VisitDAG V) : G.inputs.Nonempty := by
  obtain ⟨v, _, hmin⟩ := G.exists_min_rank_mem Finset.univ_nonempty
  refine ⟨v, (G.mem_inputs v).mpr ?_⟩
  ext u
  simp only [mem_pre, Finset.notMem_empty, iff_false]
  intro h
  have hlt := G.acyclic u v h
  have hle := hmin u (Finset.mem_univ u)
  omega

/-- Every nonempty DAG has at least one output vertex. -/
theorem outputs_nonempty [Nonempty V] (G : VisitDAG V) : G.outputs.Nonempty := by
  obtain ⟨v, _, hmax⟩ := G.exists_max_rank_mem Finset.univ_nonempty
  refine ⟨v, (G.mem_outputs v).mpr ?_⟩
  ext u
  simp only [mem_suc, Finset.notMem_empty, iff_false]
  intro h
  have hlt := G.acyclic v u h
  have hle := hmax u (Finset.mem_univ u)
  omega

/-- The reverse DAG `G^R = (V, E^R)` on the same vertex type `V`. -/
def rev (G : VisitDAG V) : VisitDAG V where
  edge u v := G.edge v u
  rank v := Finset.univ.sup G.rank - G.rank v
  acyclic u v h := by
    have hlt : G.rank v < G.rank u := G.acyclic v u h
    have hle : G.rank u ≤ Finset.univ.sup G.rank :=
      Finset.le_sup (f := G.rank) (Finset.mem_univ u)
    omega

/-- Edge predicate of `G.rev`. -/
@[simp] theorem rev_edge (G : VisitDAG V) (u v : V) :
    G.rev.edge u v = G.edge v u := rfl

/-- Predecessors in `G.rev` are successors in `G`. -/
@[simp] theorem rev_pre (G : VisitDAG V) (v : V) : G.rev.pre v = G.suc v := by
  ext u; simp [mem_pre, mem_suc]

/-- Successors in `G.rev` are predecessors in `G`. -/
@[simp] theorem rev_suc (G : VisitDAG V) (v : V) : G.rev.suc v = G.pre v := by
  ext u; simp [mem_pre, mem_suc]

/-- Inputs of `G.rev` are outputs of `G`. -/
@[simp] theorem rev_inputs (G : VisitDAG V) : G.rev.inputs = G.outputs := by
  ext v; simp [inputs, outputs]

/-- Outputs of `G.rev` are inputs of `G`. -/
@[simp] theorem rev_outputs (G : VisitDAG V) : G.rev.outputs = G.inputs := by
  ext v; simp [inputs, outputs]

/-- The induced sub-DAG `G[S]` on vertex subset `S : Finset V`. -/
def induce (G : VisitDAG V) (S : Finset V) : VisitDAG { v : V // v ∈ S } where
  edge u v := G.edge u.1 v.1
  rank v := G.rank v.1
  acyclic u v h := G.acyclic u.1 v.1 h

/-- Edge predicate of `G.induce S`. -/
@[simp] theorem induce_edge (G : VisitDAG V) (S : Finset V)
    (u v : { x : V // x ∈ S }) :
    (G.induce S).edge u v = G.edge u.1 v.1 := rfl

/-- Out-degree of any vertex in an induced sub-DAG is at most its out-degree in `G`. -/
theorem induce_card_suc_le (G : VisitDAG V) (S : Finset V) (u : { x : V // x ∈ S }) :
    ((G.induce S).suc u).card ≤ (G.suc u.1).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro w hw
    exact (G.mem_suc u.1 w.1).mpr ((G.induce S).mem_suc u w |>.mp hw)
  · intro a _ b _ h
    exact Subtype.ext h

/-- Maximum out-degree of any induced sub-DAG is at most `G.maxOutDeg`. -/
theorem induce_maxOutDeg_le (G : VisitDAG V) (S : Finset V) :
    (G.induce S).maxOutDeg ≤ G.maxOutDeg := by
  unfold maxOutDeg
  rw [Finset.sup_le_iff]
  intro u _
  exact le_trans (G.induce_card_suc_le S u) (G.card_suc_le_maxOutDeg u.1)

/-- Reflexive-transitive reachability `u →* v` in `G`. -/
def Reach (G : VisitDAG V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => G.edge a b = true) u v

/-- Non-reflexive (strict) reachability `u →+ v` in `G`. -/
def ProperReach (G : VisitDAG V) (u v : V) : Prop :=
  Relation.TransGen (fun a b => G.edge a b = true) u v

/-- Reflexivity of `Reach`. -/
theorem reach_refl (G : VisitDAG V) (v : V) : G.Reach v v :=
  Relation.ReflTransGen.refl

/-- Single edge implies `ProperReach`. -/
theorem properReach_of_edge (G : VisitDAG V) {u v : V} (h : G.edge u v = true) :
    G.ProperReach u v :=
  Relation.TransGen.single h

/-- `ProperReach` implies `Reach`. -/
theorem reach_of_properReach (G : VisitDAG V) {u v : V} (h : G.ProperReach u v) :
    G.Reach u v :=
  h.to_reflTransGen

/-- Single edge implies `Reach`. -/
theorem reach_of_edge (G : VisitDAG V) {u v : V} (h : G.edge u v = true) :
    G.Reach u v :=
  Relation.ReflTransGen.single h

/-- Transitivity of `Reach`. -/
theorem reach_trans (G : VisitDAG V) {u v w : V}
    (h1 : G.Reach u v) (h2 : G.Reach v w) : G.Reach u w :=
  Relation.ReflTransGen.trans h1 h2

/-- `ProperReach` strictly increases `G.rank`. -/
theorem properReach_rank_lt (G : VisitDAG V) {u v : V} (h : G.ProperReach u v) :
    G.rank u < G.rank v := by
  induction h with
  | single h1 => exact G.acyclic _ _ h1
  | tail _ hbc ih => exact Nat.lt_trans ih (G.acyclic _ _ hbc)

/-- `Reach` weakly increases `G.rank`. -/
theorem reach_rank_le (G : VisitDAG V) {u v : V} (h : G.Reach u v) :
    G.rank u ≤ G.rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (G.acyclic _ _ hbc))

/-- `ProperReach` is equivalent to `Reach ∧ u ≠ v`. -/
theorem properReach_iff_reach_ne (G : VisitDAG V) (u v : V) :
    G.ProperReach u v ↔ G.Reach u v ∧ u ≠ v := by
  constructor
  · intro h
    refine ⟨h.to_reflTransGen, ?_⟩
    intro hEq
    subst hEq
    exact Nat.lt_irrefl _ (G.properReach_rank_lt h)
  · rintro ⟨hr, hne⟩
    cases Relation.reflTransGen_iff_eq_or_transGen.mp hr with
    | inl hEq => exact absurd hEq.symm hne
    | inr ht => exact ht

/-- Antisymmetry of `Reach` in a `VisitDAG`. -/
theorem reach_antisymm (G : VisitDAG V) {u v : V}
    (h1 : G.Reach u v) (h2 : G.Reach v u) : u = v := by
  by_contra hne
  have ht1 : G.ProperReach u v := (G.properReach_iff_reach_ne u v).mpr ⟨h1, hne⟩
  have hlt := G.properReach_rank_lt ht1
  have hle := G.reach_rank_le h2
  omega

/-- Reachability in `G.rev` is reversed reachability in `G`. -/
theorem reach_rev_iff (G : VisitDAG V) (u v : V) :
    G.rev.Reach u v ↔ G.Reach v u := by
  constructor
  · intro h
    induction h with
    | refl => exact G.reach_refl u
    | tail _ hbc ih => exact G.reach_trans (G.reach_of_edge hbc) ih
  · intro h
    induction h with
    | refl => exact G.rev.reach_refl v
    | tail _ hbc ih => exact G.rev.reach_trans (G.rev.reach_of_edge hbc) ih

/-- Reachability in `G.induce S` lifts to `Reach` in `G`. -/
theorem reach_of_induce (G : VisitDAG V) {S : Finset V} {u v : { x : V // x ∈ S }}
    (h : (G.induce S).Reach u v) : G.Reach u.1 v.1 := by
  induction h with
  | refl => exact G.reach_refl u.1
  | tail _ hbc ih => exact G.reach_trans ih (G.reach_of_edge hbc)

/-- Strict reachability in `G.induce S` lifts to `ProperReach` in `G`. -/
theorem properReach_of_induce (G : VisitDAG V) {S : Finset V} {u v : { x : V // x ∈ S }}
    (h : (G.induce S).ProperReach u v) : G.ProperReach u.1 v.1 := by
  induction h with
  | single h1 => exact G.properReach_of_edge h1
  | tail _ hbc ih => exact Relation.TransGen.tail ih hbc

/-- Directed path predicate on nonempty vertex lists: consecutive elements are linked by edges. -/
def IsPath (G : VisitDAG V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.edge u v = true ∧ G.IsPath (v :: rest)

/-- Any vertex along a directed path is reachable from the head, and reaches the tail. -/
theorem isPath_head_reach_last (G : VisitDAG V) :
    ∀ (p : List V) (u v : V), G.IsPath p → p.head? = some u → p.getLast? = some v → G.Reach u v
  | [], _, _, h, _, _ => False.elim h
  | [x], u, v, _, hu, hv => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      subst hu; subst hv
      exact G.reach_refl x
  | x :: y :: rest, u, v, ⟨hxy, hrest⟩, hu, hv => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hlast : (y :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hv
      exact G.reach_trans (G.reach_of_edge hxy)
        (isPath_head_reach_last G (y :: rest) y v hrest rfl hlast)

/-- Every `Reach u v` is witnessed by a directed path `p` from `u` to `v`. -/
theorem exists_isPath_of_reach (G : VisitDAG V) {u v : V} (h : G.Reach u v) :
    ∃ p : List V, G.IsPath p ∧ p.head? = some u ∧ p.getLast? = some v := by
  induction h with
  | refl => exact ⟨[u], trivial, rfl, rfl⟩
  | @tail b c _ hbc ih =>
      rcases ih with ⟨p, hp, hhead, hlast⟩
      refine ⟨p ++ [c], ?_, ?_, ?_⟩
      · clear hhead
        induction p with
        | nil => exact False.elim hp
        | cons x xs ihp =>
            cases xs with
            | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast
                exact ⟨hbc, trivial⟩
            | cons y ys =>
                have hlast' : (y :: ys).getLast? = some b := by
                  simpa [List.getLast?_cons_cons] using hlast
                exact ⟨hp.1, ihp hp.2 hlast'⟩
      · cases p with
        | nil => exact False.elim hp
        | cons x xs => simpa using hhead
      · simp

/-- Reversing a directed path in `G` produces a directed path in `G.rev`. -/
theorem isPath_reverse_rev (G : VisitDAG V) :
    ∀ (p : List V), G.IsPath p → G.rev.IsPath p.reverse := by
  intro p hp
  induction p with
  | nil => exact False.elim hp
  | cons x xs ih =>
      cases xs with
      | nil => simp [IsPath]
      | cons y ys =>
          have hrev := ih hp.2
          have happ : ∀ (q : List V) (a b : V), G.rev.IsPath q →
              q.getLast? = some b → G.edge a b = true → G.rev.IsPath (q ++ [a]) := by
            intro q a b hq hql hab
            induction q with
            | nil => exact False.elim hq
            | cons u us ihq =>
                cases us with
                | nil =>
                    simp only [List.getLast?_singleton, Option.some.injEq] at hql
                    subst hql
                    exact ⟨hab, trivial⟩
                | cons w ws =>
                    have hql' : (w :: ws).getLast? = some b := by
                      simpa [List.getLast?_cons_cons] using hql
                    exact ⟨hq.1, ihq hq.2 hql'⟩
          have hlast_rev : (y :: ys).reverse.getLast? = some y := by
            simp [List.reverse_cons]
          simpa [List.reverse_cons] using happ (y :: ys).reverse x y hrev hlast_rev hp.1

/-- Inclusive set of descendants `des_G(v) = { w | v →* w }`. -/
noncomputable def des (G : VisitDAG V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.Reach v w

/-- Proper descendants `{ w | v →+ w }`. -/
noncomputable def properDes (G : VisitDAG V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.ProperReach v w

/-- Inclusive set of ancestors `anc_G(v) = { w | w →* v }`. -/
noncomputable def anc (G : VisitDAG V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.Reach w v

/-- Proper ancestors `{ w | w →+ v }`. -/
noncomputable def properAnc (G : VisitDAG V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.ProperReach w v

/-- Membership in `VisitDAG.des`. -/
@[simp] theorem mem_des (G : VisitDAG V) (v w : V) :
    w ∈ G.des v ↔ G.Reach v w := by
  classical simp [des]

/-- Membership in `VisitDAG.properDes`. -/
@[simp] theorem mem_properDes (G : VisitDAG V) (v w : V) :
    w ∈ G.properDes v ↔ G.ProperReach v w := by
  classical simp [properDes]

/-- Membership in `VisitDAG.anc`. -/
@[simp] theorem mem_anc (G : VisitDAG V) (v w : V) :
    w ∈ G.anc v ↔ G.Reach w v := by
  classical simp [anc]

/-- Membership in `VisitDAG.properAnc`. -/
@[simp] theorem mem_properAnc (G : VisitDAG V) (v w : V) :
    w ∈ G.properAnc v ↔ G.ProperReach w v := by
  classical simp [properAnc]

/-- Every vertex belongs to its own inclusive descendant set. -/
theorem self_mem_des (G : VisitDAG V) (v : V) : v ∈ G.des v :=
  (G.mem_des v v).mpr (G.reach_refl v)

/-- `v` is never a proper descendant of itself. -/
theorem self_notMem_properDes (G : VisitDAG V) (v : V) : v ∉ G.properDes v := by
  intro h
  exact Nat.lt_irrefl _ (G.properReach_rank_lt ((G.mem_properDes v v).mp h))

/-- Every vertex is reachable from some input vertex of `G`. -/
theorem exists_input_reach (G : VisitDAG V) (v : V) :
    ∃ u ∈ G.inputs, G.Reach u v := by
  have haux : ∀ k (x : V), G.rank x ≤ k → ∃ u ∈ G.inputs, G.Reach u x := by
    intro k
    induction k with
    | zero =>
        intro x hx
        refine ⟨x, (G.mem_inputs x).mpr ?_, G.reach_refl x⟩
        ext p
        simp only [mem_pre, Finset.notMem_empty, iff_false]
        intro hp
        have hlt := G.acyclic p x hp
        omega
    | succ k ih =>
        intro x hx
        by_cases hpre : G.pre x = ∅
        · exact ⟨x, (G.mem_inputs x).mpr hpre, G.reach_refl x⟩
        · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hpre
          have hlt := G.acyclic p x ((G.mem_pre p x).mp hp)
          obtain ⟨u, hu, hup⟩ := ih p (by omega)
          exact ⟨u, hu, G.reach_trans hup (G.reach_of_edge ((G.mem_pre p x).mp hp))⟩
  exact haux (G.rank v) v le_rfl

/-- Every vertex can reach some output vertex of `G`. -/
theorem exists_reach_output (G : VisitDAG V) (v : V) :
    ∃ o ∈ G.outputs, G.Reach v o := by
  obtain ⟨o, ho, hro⟩ := G.rev.exists_input_reach v
  exact ⟨o, by simpa using ho, (G.reach_rev_iff o v).mp hro⟩

/-- Fuel-bounded longest directed path length (number of edges) starting from `v`. -/
def depthFromFuel (G : VisitDAG V) : ℕ → V → ℕ
  | 0, _ => 0
  | k + 1, v => (G.suc v).sup fun w => depthFromFuel G k w + 1

/-- `depthFromFuel G k v` stabilizes once `k ≥ sup rank - rank v`. -/
theorem depthFromFuel_eq_of_ge (G : VisitDAG V) :
    ∀ (k₁ k₂ : ℕ) (v : V),
      Finset.univ.sup G.rank - G.rank v ≤ k₁ →
      Finset.univ.sup G.rank - G.rank v ≤ k₂ →
      depthFromFuel G k₁ v = depthFromFuel G k₂ v := by
  have haux : ∀ (m : ℕ) (v : V),
      Finset.univ.sup G.rank - G.rank v ≤ m →
      ∀ (k₁ k₂ : ℕ),
        Finset.univ.sup G.rank - G.rank v ≤ k₁ →
        Finset.univ.sup G.rank - G.rank v ≤ k₂ →
        depthFromFuel G k₁ v = depthFromFuel G k₂ v := by
    intro m
    induction m with
    | zero =>
        intro v hv k₁ k₂ _ _
        have hno : G.suc v = ∅ := by
          ext w
          simp only [mem_suc, Finset.notMem_empty, iff_false]
          intro hvw
          have hlt := G.acyclic v w hvw
          have hle : G.rank w ≤ Finset.univ.sup G.rank :=
            Finset.le_sup (f := G.rank) (Finset.mem_univ w)
          omega
        cases k₁ <;> cases k₂ <;> simp [depthFromFuel, hno]
    | succ m ih =>
        intro v hv k₁ k₂ hk₁ hk₂
        by_cases hno : G.suc v = ∅
        · cases k₁ <;> cases k₂ <;> simp [depthFromFuel, hno]
        · obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hno
          have hlt0 := G.acyclic v w0 ((G.mem_suc v w0).mp hw0)
          have hle0 : G.rank w0 ≤ Finset.univ.sup G.rank :=
            Finset.le_sup (f := G.rank) (Finset.mem_univ w0)
          have hpos : 1 ≤ Finset.univ.sup G.rank - G.rank v := by omega
          cases k₁ with
          | zero => omega
          | succ k₁' =>
              cases k₂ with
              | zero => omega
              | succ k₂' =>
                  simp only [depthFromFuel]
                  refine Finset.sup_congr rfl fun w hw => ?_
                  have hlt := G.acyclic v w ((G.mem_suc v w).mp hw)
                  have hle : G.rank w ≤ Finset.univ.sup G.rank :=
                    Finset.le_sup (f := G.rank) (Finset.mem_univ w)
                  rw [ih w (by omega) k₁' k₂' (by omega) (by omega)]
  intro k₁ k₂ v hk₁ hk₂
  exact haux (Finset.univ.sup G.rank - G.rank v) v le_rfl k₁ k₂ hk₁ hk₂

/-- Exact maximum edge-length of a directed path starting at `v`. -/
def depthFrom (G : VisitDAG V) (v : V) : ℕ :=
  depthFromFuel G (Finset.univ.sup G.rank - G.rank v) v

/-- Recursive characterization of `depthFrom`. -/
theorem depthFrom_eq (G : VisitDAG V) (v : V) :
    G.depthFrom v = (G.suc v).sup fun w => G.depthFrom w + 1 := by
  have h1 := depthFromFuel_eq_of_ge G
    (Finset.univ.sup G.rank - G.rank v)
    (Finset.univ.sup G.rank - G.rank v + 1) v le_rfl (Nat.le_succ _)
  unfold depthFrom
  rw [h1]
  simp only [depthFromFuel]
  refine Finset.sup_congr rfl fun w hw => ?_
  have hlt := G.acyclic v w ((G.mem_suc v w).mp hw)
  have hle : G.rank w ≤ Finset.univ.sup G.rank :=
    Finset.le_sup (f := G.rank) (Finset.mem_univ w)
  have h2 := depthFromFuel_eq_of_ge G
    (Finset.univ.sup G.rank - G.rank v)
    (Finset.univ.sup G.rank - G.rank w) w (by omega) le_rfl
  rw [h2]

/-- Every directed edge `(v, w)` strictly decreases `depthFrom`. -/
theorem depthFrom_lt_of_edge (G : VisitDAG V) {v w : V} (h : G.edge v w = true) :
    G.depthFrom w < G.depthFrom v := by
  rw [G.depthFrom_eq v]
  have hle : G.depthFrom w + 1 ≤ (G.suc v).sup (fun x => G.depthFrom x + 1) :=
    Finset.le_sup (f := fun x => G.depthFrom x + 1) ((G.mem_suc v w).mpr h)
  omega

/-- Strict reachability `v →+ w` strictly decreases `depthFrom`. -/
theorem depthFrom_lt_of_properReach (G : VisitDAG V) {v w : V} (h : G.ProperReach v w) :
    G.depthFrom w < G.depthFrom v := by
  induction h with
  | single h1 => exact G.depthFrom_lt_of_edge h1
  | tail _ hbc ih => exact Nat.lt_trans (G.depthFrom_lt_of_edge hbc) ih

/-- Topological depth `ℓ` of `G`: maximum edge-length of any directed path in `G`. -/
def dagDepth (G : VisitDAG V) : ℕ :=
  Finset.univ.sup G.depthFrom

/-- `depthFrom` in an induced sub-DAG is at most `depthFrom` in `G`. -/
theorem induce_depthFrom_le (G : VisitDAG V) (S : Finset V) (u : { x : V // x ∈ S }) :
    (G.induce S).depthFrom u ≤ G.depthFrom u.1 := by
  have haux : ∀ (m : ℕ) (x : { v : V // v ∈ S }),
      Finset.univ.sup G.rank - G.rank x.1 ≤ m →
      (G.induce S).depthFrom x ≤ G.depthFrom x.1 := by
    intro m
    induction m with
    | zero =>
        intro x hx
        rw [(G.induce S).depthFrom_eq x]
        have hno : (G.induce S).suc x = ∅ := by
          ext w
          simp only [mem_suc, induce_edge, Finset.notMem_empty, iff_false]
          intro hxw
          have hlt := G.acyclic x.1 w.1 hxw
          have hle : G.rank w.1 ≤ Finset.univ.sup G.rank :=
            Finset.le_sup (f := G.rank) (Finset.mem_univ w.1)
          omega
        simp [hno]
    | succ m ih =>
        intro x hx
        rw [(G.induce S).depthFrom_eq x, G.depthFrom_eq x.1]
        rw [Finset.sup_le_iff]
        intro w hw
        have hxw : G.edge x.1 w.1 = true := ((G.induce S).mem_suc x w).mp hw
        have hlt := G.acyclic x.1 w.1 hxw
        have hle : G.rank w.1 ≤ Finset.univ.sup G.rank :=
          Finset.le_sup (f := G.rank) (Finset.mem_univ w.1)
        have hih := ih w (by omega)
        have hsup : G.depthFrom w.1 + 1 ≤ (G.suc x.1).sup (fun z => G.depthFrom z + 1) :=
          Finset.le_sup (f := fun z => G.depthFrom z + 1) ((G.mem_suc x.1 w.1).mpr hxw)
        omega
  exact haux (Finset.univ.sup G.rank - G.rank u.1) u le_rfl

/-- Any sub-DAG induced by a subset of `G.properDes v` has topological depth at most
`G.dagDepth - 1`. -/
theorem induce_properDes_dagDepth_le (G : VisitDAG V) (v : V) {S : Finset V}
    (hS : S ⊆ G.properDes v) :
    (G.induce S).dagDepth ≤ G.dagDepth - 1 := by
  unfold dagDepth
  rw [Finset.sup_le_iff]
  intro u _
  have h1 := G.induce_depthFrom_le S u
  have h2 := G.depthFrom_lt_of_properReach ((G.mem_properDes v u.1).mp (hS u.2))
  have h3 : G.depthFrom v ≤ Finset.univ.sup G.depthFrom :=
    Finset.le_sup (f := G.depthFrom) (Finset.mem_univ v)
  omega

/-- `G.dagDepth = 0` iff `G` has no directed edges. -/
theorem dagDepth_eq_zero_iff (G : VisitDAG V) :
    G.dagDepth = 0 ↔ ∀ u v, G.edge u v = false := by
  constructor
  · intro h0 u v
    by_contra hne
    have ht : G.edge u v = true := by cases h' : G.edge u v <;> simp_all
    have hlt := G.depthFrom_lt_of_edge ht
    have hle : G.depthFrom u ≤ G.dagDepth :=
      Finset.le_sup (f := G.depthFrom) (Finset.mem_univ u)
    omega
  · intro hno
    unfold dagDepth
    apply Nat.eq_zero_of_le_zero
    rw [Finset.sup_le_iff]
    intro v _
    rw [G.depthFrom_eq v]
    have hemp : G.suc v = ∅ := by
      ext w
      simp [hno v w]
    simp [hemp]

end VisitDAG

/-! ## Section 2: Visit Rules, Visits, Boundary, and Boundary Complexity (Definitions 1-4) -/

/-- Definition 1 (Visit rule): assigns each vertex `v` a nonempty family of subsets of
`G.pre v`, called enablers of `v`. -/
structure VisitRule {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) where
  -- Nonempty family of enabling predecessor subsets for each vertex.
  enablers : V → Finset (Finset V)
  -- Every vertex has at least one enabler set.
  nonempty : ∀ v, (enablers v).Nonempty
  -- Every enabler of `v` consists strictly of immediate predecessors of `v`.
  subset_pre : ∀ v Q, Q ∈ enablers v → Q ⊆ G.pre v

/-- Topological visit rule `r^(top)`: the sole enabler of `v` is `G.pre v`. -/
def ruleTop {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) : VisitRule G where
  enablers v := {G.pre v}
  nonempty v := Finset.singleton_nonempty (G.pre v)
  subset_pre v Q hQ := by
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact Finset.Subset.refl _

/-- Singleton visit rule `r^(sin)`: `v` is enabled by `{u}` for each `u ∈ G.pre v`, or by `∅`
when `G.pre v = ∅`. -/
def ruleSin {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) : VisitRule G where
  enablers v := if (G.pre v).Nonempty then (G.pre v).image fun u => {u} else {∅}
  nonempty v := by
    split_ifs with h
    · exact h.image _
    · exact Finset.singleton_nonempty ∅
  subset_pre v Q hQ := by
    split_ifs at hQ with h
    · rcases Finset.mem_image.mp hQ with ⟨u, hu, rfl⟩
      exact Finset.singleton_subset_iff.mpr hu
    · rw [Finset.mem_singleton] at hQ
      subst hQ
      exact Finset.empty_subset _

/-- A visit rule `r` is standard if `∅` enables `v` precisely when `v` is an input vertex. -/
def StandardRule {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) : Prop :=
  ∀ v, ∅ ∈ r.enablers v ↔ G.pre v = ∅

/-- `ruleTop` is a standard visit rule. -/
theorem ruleTop_standard {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) :
    StandardRule G (ruleTop G) := by
  intro v
  simp [ruleTop, eq_comm]

/-- `ruleSin` is a standard visit rule. -/
theorem ruleSin_standard {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) :
    StandardRule G (ruleSin G) := by
  intro v
  dsimp only [ruleSin]
  split_ifs with h
  · constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
      exact absurd hEq (Finset.singleton_ne_empty u)
    · intro hemp
      exact absurd hemp h.ne_empty
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- For every visit rule `r`, any input vertex has `∅` as its sole enabler. -/
theorem enablers_of_input {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) {v : V} (hv : G.pre v = ∅) :
    r.enablers v = {∅} := by
  ext Q
  simp only [Finset.mem_singleton]
  constructor
  · intro hQ
    exact Finset.subset_empty.mp (hv ▸ r.subset_pre v Q hQ)
  · intro hQ
    subst hQ
    obtain ⟨Q₀, hQ₀⟩ := r.nonempty v
    have h0 : Q₀ = ∅ := Finset.subset_empty.mp (hv ▸ r.subset_pre v Q₀ hQ₀)
    exact h0 ▸ hQ₀

/-- Vertex `v` is `r`-enabled by visited set `S` if some `Q ∈ r.enablers v` satisfies `Q ⊆ S`. -/
def EnabledBy {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) (S : Finset V) (v : V) : Prop :=
  ∃ Q ∈ r.enablers v, Q ⊆ S

/-- Vertex `v` has a nonempty `r`-enabler contained in `S`. -/
def NonemptyEnabledBy {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) (S : Finset V) (v : V) : Prop :=
  ∃ Q ∈ r.enablers v, Q.Nonempty ∧ Q ⊆ S

/-- Characterization of `EnabledBy` for `ruleTop`. -/
@[simp] theorem enabledBy_ruleTop {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (S : Finset V) (v : V) :
    EnabledBy (ruleTop G) S v ↔ G.pre v ⊆ S := by
  simp [EnabledBy, ruleTop]

/-- Characterization of `NonemptyEnabledBy` for `ruleTop`. -/
@[simp] theorem nonemptyEnabledBy_ruleTop {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (S : Finset V) (v : V) :
    NonemptyEnabledBy (ruleTop G) S v ↔ (G.pre v).Nonempty ∧ G.pre v ⊆ S := by
  simp [NonemptyEnabledBy, ruleTop]

/-- Characterization of `EnabledBy` for `ruleSin`. -/
theorem enabledBy_ruleSin {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (S : Finset V) (v : V) :
    EnabledBy (ruleSin G) S v ↔ G.pre v = ∅ ∨ ∃ u ∈ G.pre v, u ∈ S := by
  dsimp only [EnabledBy, ruleSin]
  split_ifs with h
  · constructor
    · rintro ⟨Q, hQ, hsub⟩
      rcases Finset.mem_image.mp hQ with ⟨u, hu, rfl⟩
      exact Or.inr ⟨u, hu, Finset.singleton_subset_iff.mp hsub⟩
    · rintro (hemp | ⟨u, hu, huS⟩)
      · exact absurd hemp h.ne_empty
      · exact ⟨{u}, Finset.mem_image_of_mem _ hu, Finset.singleton_subset_iff.mpr huS⟩
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hemp]

/-- Characterization of `NonemptyEnabledBy` for `ruleSin`. -/
theorem nonemptyEnabledBy_ruleSin {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (S : Finset V) (v : V) :
    NonemptyEnabledBy (ruleSin G) S v ↔ ∃ u ∈ G.pre v, u ∈ S := by
  dsimp only [NonemptyEnabledBy, ruleSin]
  split_ifs with h
  · constructor
    · rintro ⟨Q, hQ, _, hsub⟩
      rcases Finset.mem_image.mp hQ with ⟨u, hu, rfl⟩
      exact ⟨u, hu, Finset.singleton_subset_iff.mp hsub⟩
    · rintro ⟨u, hu, huS⟩
      exact ⟨{u}, Finset.mem_image_of_mem _ hu, Finset.singleton_nonempty u,
        Finset.singleton_subset_iff.mpr huS⟩
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hemp]

/-- Monotonicity of `EnabledBy` under set inclusion. -/
theorem enabledBy_mono {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {S T : Finset V} (hST : S ⊆ T) {v : V}
    (h : EnabledBy r S v) : EnabledBy r T v := by
  rcases h with ⟨Q, hQ, hQS⟩
  exact ⟨Q, hQ, Finset.Subset.trans hQS hST⟩

/-- Monotonicity of `NonemptyEnabledBy` under set inclusion. -/
theorem nonemptyEnabledBy_mono {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {S T : Finset V} (hST : S ⊆ T) {v : V}
    (h : NonemptyEnabledBy r S v) : NonemptyEnabledBy r T v := by
  rcases h with ⟨Q, hQ, hne, hQS⟩
  exact ⟨Q, hQ, hne, Finset.Subset.trans hQS hST⟩

/-- Definition 2 (`r`-sequence): a duplicate-free sequence `ψ` in which every vertex `ψ[i]` is
`r`-enabled by the prefix `ψ.take i`. -/
def IsVisitSeq {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) : Prop :=
  ψ.Nodup ∧ ∀ (i : ℕ) (hi : i < ψ.length),
    EnabledBy r (ψ.take i).toFinset (ψ.get ⟨i, hi⟩)

/-- Definition 2 (`r`-visit): an `r`-sequence containing every vertex of `G`. -/
def IsVisit {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) : Prop :=
  IsVisitSeq G r ψ ∧ ψ.length = Fintype.card V

/-- In an `r`-visit, `ψ.toFinset = Finset.univ`. -/
theorem isVisit_toFinset_eq_univ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {ψ : List V} (hψ : IsVisit G r ψ) :
    ψ.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup hψ.1.1, hψ.2]

/-- Every vertex of `V` appears in any `r`-visit `ψ`. -/
theorem mem_of_isVisit {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {ψ : List V} (hψ : IsVisit G r ψ) (v : V) : v ∈ ψ := by
  have h := isVisit_toFinset_eq_univ hψ
  have hv : v ∈ ψ.toFinset := h ▸ Finset.mem_univ v
  exact List.mem_toFinset.mp hv

/-- Any prefix of an `r`-sequence is an `r`-sequence. -/
theorem isVisitSeq_take {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {ψ : List V} (hψ : IsVisitSeq G r ψ) (k : ℕ) :
    IsVisitSeq G r (ψ.take k) := by
  refine ⟨hψ.1.take, fun i hi => ?_⟩
  have hlen : (ψ.take k).length = min k ψ.length := List.length_take
  have hlt : i < ψ.length := by omega
  have hik : i < k := by omega
  have hget : (ψ.take k).get ⟨i, hi⟩ = ψ.get ⟨i, hlt⟩ := List.getElem_take
  have htake : (ψ.take k).take i = ψ.take i := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hik)]
  rw [hget, htake]
  exact hψ.2 i hlt

/-- The empty list is always an `r`-sequence. -/
theorem isVisitSeq_nil {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) : IsVisitSeq G r [] :=
  ⟨List.nodup_nil, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- Concatenation characterization for `IsVisitSeq`. -/
theorem isVisitSeq_append_iff {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} (ψ₁ ψ₂ : List V) :
    IsVisitSeq G r (ψ₁ ++ ψ₂) ↔
      IsVisitSeq G r ψ₁ ∧ ψ₂.Nodup ∧ Disjoint ψ₁.toFinset ψ₂.toFinset ∧
      ∀ (i : ℕ) (hi : i < ψ₂.length),
        EnabledBy r (ψ₁.toFinset ∪ (ψ₂.take i).toFinset) (ψ₂.get ⟨i, hi⟩) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [List.take_left] using isVisitSeq_take h ψ₁.length
    · exact (List.nodup_append.mp h.1).2.1
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (List.nodup_append.mp h.1).2.2 x (List.mem_toFinset.mp hx1) x
        (List.mem_toFinset.mp hx2) rfl
    · intro i hi
      have hlt : ψ₁.length + i < (ψ₁ ++ ψ₂).length := by
        simp only [List.length_append]; omega
      have hstep := h.2 (ψ₁.length + i) hlt
      have hget : (ψ₁ ++ ψ₂).get ⟨ψ₁.length + i, hlt⟩ = ψ₂.get ⟨i, hi⟩ := by
        simp [List.getElem_append_right]
      have htake : ((ψ₁ ++ ψ₂).take (ψ₁.length + i)).toFinset =
          ψ₁.toFinset ∪ (ψ₂.take i).toFinset := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.toFinset_append]
      rw [hget, htake] at hstep
      exact hstep
  · rintro ⟨h1, hnd2, hdisj, h2⟩
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨h1.1, hnd2, fun a ha b hb hab => ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha)
        (List.mem_toFinset.mpr hb)
    · intro i hi
      by_cases hil : i < ψ₁.length
      · have hget : (ψ₁ ++ ψ₂).get ⟨i, hi⟩ = ψ₁.get ⟨i, hil⟩ := by
          simp [List.getElem_append_left hil]
        have htake : (ψ₁ ++ ψ₂).take i = ψ₁.take i :=
          List.take_append_of_le_length (Nat.le_of_lt hil)
        rw [hget, htake]
        exact h1.2 i hil
      · push Not at hil
        let j := i - ψ₁.length
        have hj : j < ψ₂.length := by
          simp only [List.length_append] at hi
          omega
        have hiEq : i = ψ₁.length + j := by omega
        have hget : (ψ₁ ++ ψ₂).get ⟨i, hi⟩ = ψ₂.get ⟨j, hj⟩ := by
          simp [List.getElem_append_right hil, j]
        have htake : ((ψ₁ ++ ψ₂).take i).toFinset =
            ψ₁.toFinset ∪ (ψ₂.take j).toFinset := by
          rw [hiEq, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.toFinset_append]
        rw [hget, htake]
        exact h2 j hj

/-- Appending a single enabled unvisited vertex preserves `IsVisitSeq`. -/
theorem isVisitSeq_append_singleton {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {ψ : List V} {v : V}
    (hψ : IsVisitSeq G r ψ) (hv : v ∉ ψ) (hen : EnabledBy r ψ.toFinset v) :
    IsVisitSeq G r (ψ ++ [v]) := by
  rw [isVisitSeq_append_iff]
  refine ⟨hψ, List.nodup_singleton v, ?_, ?_⟩
  · simp [hv]
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using hen

/-- Every `r^(top)`-sequence is an `r`-sequence for every visit rule `r ∈ R(G)`. -/
theorem isVisitSeq_of_top {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) {ψ : List V} (hψ : IsVisitSeq G (ruleTop G) ψ) :
    IsVisitSeq G r ψ := by
  refine ⟨hψ.1, fun i hi => ?_⟩
  have hpre : G.pre (ψ.get ⟨i, hi⟩) ⊆ (ψ.take i).toFinset :=
    (enabledBy_ruleTop _ _).mp (hψ.2 i hi)
  obtain ⟨Q, hQ⟩ := r.nonempty (ψ.get ⟨i, hi⟩)
  exact ⟨Q, hQ, Finset.Subset.trans (r.subset_pre _ Q hQ) hpre⟩

/-- Every `r^(top)`-visit is an `r`-visit for every visit rule `r ∈ R(G)`. -/
theorem isVisit_of_top {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) {ψ : List V} (hψ : IsVisit G (ruleTop G) ψ) :
    IsVisit G r ψ :=
  ⟨isVisitSeq_of_top r hψ.1, hψ.2⟩

/-- Every `r`-sequence under a standard visit rule `r` is an `r^(sin)`-sequence. -/
theorem isVisitSeq_sin_of_standard {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} (hr : StandardRule G r) {ψ : List V} (hψ : IsVisitSeq G r ψ) :
    IsVisitSeq G (ruleSin G) ψ := by
  refine ⟨hψ.1, fun i hi => ?_⟩
  rw [enabledBy_ruleSin]
  rcases hψ.2 i hi with ⟨Q, hQ, hQsub⟩
  by_cases hQne : Q.Nonempty
  · obtain ⟨u, hu⟩ := hQne
    exact Or.inr ⟨u, r.subset_pre _ Q hQ hu, hQsub hu⟩
  · have hQ0 : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQne
    subst hQ0
    exact Or.inl ((hr _).mp hQ)

/-- Every `VisitDAG` admits at least one topological (`r^(top)`) visit, built greedily by
repeatedly appending an unvisited vertex of minimum `G.rank`. -/
theorem exists_top_visit {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) :
    ∃ ψ : List V, IsVisit G (ruleTop G) ψ := by
  have hloop : ∀ (rem : ℕ) (ψ₀ : List V),
      IsVisitSeq G (ruleTop G) ψ₀ →
      Fintype.card V - ψ₀.length ≤ rem →
      ∃ ψ : List V, IsVisit G (ruleTop G) ψ := by
    intro rem
    induction rem with
    | zero =>
        intro ψ₀ hψ₀ hrem
        have hle : ψ₀.length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hψ₀.1]
          exact Finset.card_le_univ _
        exact ⟨ψ₀, hψ₀, by omega⟩
    | succ rem ih =>
        intro ψ₀ hψ₀ hrem
        by_cases hdone : ψ₀.length = Fintype.card V
        · exact ⟨ψ₀, hψ₀, hdone⟩
        · have hle : ψ₀.length ≤ Fintype.card V := by
            rw [← List.toFinset_card_of_nodup hψ₀.1]
            exact Finset.card_le_univ _
          let U : Finset V := Finset.univ \ ψ₀.toFinset
          have hU_ne : U.Nonempty := by
            rw [← Finset.card_pos]
            have hcard : U.card = Fintype.card V - ψ₀.length := by
              simp only [U, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                List.toFinset_card_of_nodup hψ₀.1]
            omega
          obtain ⟨v, hvU, hmin⟩ := G.exists_min_rank_mem hU_ne
          have hv_not : v ∉ ψ₀ := fun h => (Finset.mem_sdiff.mp hvU).2 (List.mem_toFinset.mpr h)
          have hen : EnabledBy (ruleTop G) ψ₀.toFinset v := by
            rw [enabledBy_ruleTop]
            intro p hp
            by_contra hpnot
            have hpU : p ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩
            have hlt := G.acyclic p v ((G.mem_pre p v).mp hp)
            have := hmin p hpU
            omega
          exact ih (ψ₀ ++ [v]) (isVisitSeq_append_singleton hψ₀ hv_not hen) (by simp; omega)
  exact hloop (Fintype.card V) [] (isVisitSeq_nil G (ruleTop G)) (by simp)

/-- Every `VisitDAG` and `VisitRule` admits at least one `r`-visit. -/
theorem exists_visit {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (r : VisitRule G) :
    ∃ ψ : List V, IsVisit G r ψ := by
  obtain ⟨ψ, hψ⟩ := exists_top_visit G
  exact ⟨ψ, isVisit_of_top r hψ⟩

/-- Definition 3 (`r`-boundary): vertices outside `S` enabled by a nonempty enabler in `S`. -/
noncomputable def visitBoundary {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (S : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun v => v ∉ S ∧ NonemptyEnabledBy r S v

/-- Membership characterization for `visitBoundary`. -/
@[simp] theorem mem_visitBoundary {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (S : Finset V) (v : V) :
    v ∈ visitBoundary G r S ↔ v ∉ S ∧ NonemptyEnabledBy r S v := by
  classical simp [visitBoundary]

/-- The `r`-boundary of the empty set is empty. -/
@[simp] theorem visitBoundary_empty {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) : visitBoundary G r ∅ = ∅ := by
  ext v
  simp only [mem_visitBoundary, Finset.notMem_empty, not_false_eq_true, true_and, iff_false]
  rintro ⟨Q, _, hne, hsub⟩
  exact hne.ne_empty (Finset.subset_empty.mp hsub)

/-- The `r`-boundary of `Finset.univ` is empty. -/
@[simp] theorem visitBoundary_univ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) : visitBoundary G r Finset.univ = ∅ := by
  ext v
  simp

/-- Input vertices never appear in the `r`-boundary of any set `S`. -/
theorem input_notMem_visitBoundary {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) (S : Finset V) {v : V} (hv : G.pre v = ∅) :
    v ∉ visitBoundary G r S := by
  intro hmem
  rcases ((mem_visitBoundary G r S v).mp hmem).2 with ⟨Q, hQ, hne, _⟩
  have hQ0 : Q = ∅ := Finset.subset_empty.mp (hv ▸ r.subset_pre v Q hQ)
  exact hne.ne_empty hQ0

/-- For any standard rule `r`, `B_{r^(top)}(S) ⊆ B_r(S)`. -/
theorem visitBoundary_top_subset {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} (hr : StandardRule G r) (S : Finset V) :
    visitBoundary G (ruleTop G) S ⊆ visitBoundary G r S := by
  intro v hv
  rw [mem_visitBoundary] at hv ⊢
  refine ⟨hv.1, ?_⟩
  rcases (nonemptyEnabledBy_ruleTop S v).mp hv.2 with ⟨hne, hpre⟩
  obtain ⟨Q, hQ⟩ := r.nonempty v
  have hQne : Q.Nonempty := by
    by_contra h0
    have hQ0 : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    subst hQ0
    exact hne.ne_empty ((hr v).mp hQ)
  exact ⟨Q, hQ, hQne, Finset.Subset.trans (r.subset_pre v Q hQ) hpre⟩

/-- For every visit rule `r`, `B_r(S) ⊆ B_{r^(sin)}(S)`. -/
theorem visitBoundary_subset_sin {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) (S : Finset V) :
    visitBoundary G r S ⊆ visitBoundary G (ruleSin G) S := by
  intro v hv
  rw [mem_visitBoundary] at hv ⊢
  refine ⟨hv.1, ?_⟩
  rw [nonemptyEnabledBy_ruleSin]
  rcases hv.2 with ⟨Q, hQ, ⟨u, hu⟩, hQsub⟩
  exact ⟨u, r.subset_pre v Q hQ hu, hQsub hu⟩

/-- Definition 4 (`b_r(ψ)`): peak `r`-boundary cardinality over all prefixes of `ψ`. -/
noncomputable def seqBoundaryComplexity {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) (ψ : List V) : ℕ :=
  (Finset.range (ψ.length + 1)).sup fun i => (visitBoundary G r (ψ.take i).toFinset).card

/-- `seqBoundaryComplexity G r ψ ≤ b` iff every prefix of `ψ` has boundary cardinality at most
`b`. -/
theorem seqBoundaryComplexity_le_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) (ψ : List V) (b : ℕ) :
    seqBoundaryComplexity G r ψ ≤ b ↔
      ∀ i ≤ ψ.length, (visitBoundary G r (ψ.take i).toFinset).card ≤ b := by
  unfold seqBoundaryComplexity
  rw [Finset.sup_le_iff]
  constructor
  · intro h i hi
    exact h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · intro h i hi
    exact h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Prefix boundary cardinality is bounded by `seqBoundaryComplexity`. -/
theorem card_visitBoundary_take_le {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) (ψ : List V) {i : ℕ} (hi : i ≤ ψ.length) :
    (visitBoundary G r (ψ.take i).toFinset).card ≤ seqBoundaryComplexity G r ψ :=
  (seqBoundaryComplexity_le_iff G r ψ _).mp le_rfl i hi

/-- `seqBoundaryComplexity` of the empty list is `0`. -/
@[simp] theorem seqBoundaryComplexity_nil {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) :
    seqBoundaryComplexity G r [] = 0 := by
  simp [seqBoundaryComplexity]

/-- Monotonicity: `b_{r^(top)}(ψ) ≤ b_r(ψ)` for any standard rule `r`. -/
theorem seqBoundaryComplexity_top_le {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} (hr : StandardRule G r) (ψ : List V) :
    seqBoundaryComplexity G (ruleTop G) ψ ≤ seqBoundaryComplexity G r ψ := by
  rw [seqBoundaryComplexity_le_iff]
  intro i hi
  exact le_trans (Finset.card_le_card (visitBoundary_top_subset hr _))
    (card_visitBoundary_take_le G r ψ hi)

/-- Monotonicity: `b_r(ψ) ≤ b_{r^(sin)}(ψ)` for any rule `r`. -/
theorem seqBoundaryComplexity_le_sin {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    (r : VisitRule G) (ψ : List V) :
    seqBoundaryComplexity G r ψ ≤ seqBoundaryComplexity G (ruleSin G) ψ := by
  rw [seqBoundaryComplexity_le_iff]
  intro i hi
  exact le_trans (Finset.card_le_card (visitBoundary_subset_sin r _))
    (card_visitBoundary_take_le G (ruleSin G) ψ hi)

/-- Existence of a finite boundary complexity for any DAG and visit rule. -/
theorem exists_visit_boundary_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) :
    ∃ b : ℕ, ∃ ψ : List V, IsVisit G r ψ ∧ seqBoundaryComplexity G r ψ ≤ b := by
  obtain ⟨ψ, hψ⟩ := exists_visit G r
  exact ⟨seqBoundaryComplexity G r ψ, ψ, hψ, le_rfl⟩

/-- Definition 4 (`b_r(G)`): minimum `r`-boundary complexity over all `r`-visits of `G`. -/
noncomputable def boundaryComplexity {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) : ℕ := by
  classical exact Nat.find (exists_visit_boundary_bound G r)

/-- Any `r`-visit with complexity at most `b` upper-bounds `boundaryComplexity G r`. -/
theorem boundaryComplexity_le {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {ψ : List V} {b : ℕ}
    (hψ : IsVisit G r ψ) (hb : seqBoundaryComplexity G r ψ ≤ b) :
    boundaryComplexity G r ≤ b := by
  classical exact Nat.find_min' (exists_visit_boundary_bound G r) ⟨ψ, hψ, hb⟩

/-- Every `r`-visit has complexity at least `boundaryComplexity G r`. -/
theorem boundaryComplexity_le_seq {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {ψ : List V} (hψ : IsVisit G r ψ) :
    boundaryComplexity G r ≤ seqBoundaryComplexity G r ψ :=
  boundaryComplexity_le hψ le_rfl

/-- There exists an optimal `r`-visit attaining `boundaryComplexity G r`. -/
theorem exists_optimal_visit {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) :
    ∃ ψ : List V, IsVisit G r ψ ∧ seqBoundaryComplexity G r ψ = boundaryComplexity G r := by
  classical
  obtain ⟨ψ, hψ, hle⟩ := Nat.find_spec (exists_visit_boundary_bound G r)
  exact ⟨ψ, hψ, Nat.le_antisymm hle (boundaryComplexity_le_seq hψ)⟩

/-- If every `r`-visit has complexity at least `b`, then `b ≤ boundaryComplexity G r`. -/
theorem le_boundaryComplexity {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V}
    {r : VisitRule G} {b : ℕ}
    (h : ∀ ψ, IsVisit G r ψ → b ≤ seqBoundaryComplexity G r ψ) :
    b ≤ boundaryComplexity G r := by
  obtain ⟨ψ, hψ, hEq⟩ := exists_optimal_visit G r
  exact hEq ▸ h ψ hψ

/-- Any edgeless DAG (`maxOutDeg = 0`) has `r`-boundary complexity `0` for every rule `r`. -/
theorem boundaryComplexity_eq_zero_of_maxOutDeg_zero {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} (h0 : G.maxOutDeg = 0) (r : VisitRule G) :
    boundaryComplexity G r = 0 := by
  have hno := G.maxOutDeg_eq_zero_iff.mp h0
  obtain ⟨ψ, hψ⟩ := exists_visit G r
  apply Nat.eq_zero_of_le_zero
  apply boundaryComplexity_le hψ
  rw [seqBoundaryComplexity_le_iff]
  intro i _
  have hemp : visitBoundary G r (ψ.take i).toFinset = ∅ := by
    ext v
    simp only [mem_visitBoundary, Finset.notMem_empty, iff_false, not_and]
    intro _ hne
    rcases hne with ⟨Q, hQ, ⟨u, hu⟩, _⟩
    have huPre := r.subset_pre v Q hQ hu
    have htrue := (G.mem_pre u v).mp huPre
    simp [hno u v] at htrue
  simp [hemp]

/-! ## Section 3: Black Pebbling Lower Bound and Surjectivity (Theorem 5 & Lemma 6) -/

/-- Converts an `HPV77ComputationDAGPebbleCore.BoundedDAG n d` into a `VisitDAG (Fin n)`. -/
def ofBoundedDAG {n d : ℕ} (G : BoundedDAG n d) : VisitDAG (Fin n) where
  edge u v := decide (u ∈ G.preds v)
  rank v := v.val
  acyclic u v h := G.acyclic v u (of_decide_eq_true h)

/-- Edge characterization for `ofBoundedDAG`. -/
@[simp] theorem ofBoundedDAG_edge {n d : ℕ} (G : BoundedDAG n d) (u v : Fin n) :
    (ofBoundedDAG G).edge u v = true ↔ u ∈ G.preds v := by
  simp [ofBoundedDAG]

/-- Predecessors of `ofBoundedDAG G` coincide exactly with `G.preds`. -/
@[simp] theorem ofBoundedDAG_pre {n d : ℕ} (G : BoundedDAG n d) (v : Fin n) :
    (ofBoundedDAG G).pre v = G.preds v := by
  ext u
  simp [VisitDAG.mem_pre]

/-- Configuration after executing the first `t` moves of `moves` starting from `∅`. -/
def cfgAt {n : ℕ} (moves : List (PebbleMove n)) (t : ℕ) : PebbleConfig n :=
  runMoves ∅ (moves.take t)

/-- At `t = 0`, `cfgAt` is empty. -/
@[simp] theorem cfgAt_zero {n : ℕ} (moves : List (PebbleMove n)) :
    cfgAt moves 0 = ∅ := rfl

/-- One-step recurrence for `cfgAt`. -/
theorem cfgAt_succ {n : ℕ} (moves : List (PebbleMove n)) {t : ℕ} (ht : t < moves.length) :
    cfgAt moves (t + 1) = applyMove (cfgAt moves t) (moves.get ⟨t, ht⟩) := by
  unfold cfgAt
  rw [List.take_succ_eq_append_getElem ht, runMoves_append]
  rfl

/-- Every intermediate configuration has cardinality at most `peakPebbles ∅ moves`. -/
theorem cfgAt_card_le_peakPebbles {n : ℕ} (moves : List (PebbleMove n)) (t : ℕ) :
    (cfgAt moves t).card ≤ peakPebbles ∅ moves := by
  have hsplit : moves = moves.take t ++ moves.drop t := (List.take_append_drop t moves).symm
  calc (cfgAt moves t).card
      = (runMoves ∅ (moves.take t)).card := rfl
    _ ≤ peakPebbles ∅ (moves.take t) := runMoves_card_le_peakPebbles ∅ (moves.take t)
    _ ≤ max (peakPebbles ∅ (moves.take t))
          (peakPebbles (runMoves ∅ (moves.take t)) (moves.drop t)) := Nat.le_max_left _ _
    _ = peakPebbles ∅ (moves.take t ++ moves.drop t) := (peakPebbles_append ∅ _ _).symm
    _ = peakPebbles ∅ moves := by rw [← hsplit]

/-- Validity at step `t` from `validMoves G ∅ moves`. -/
theorem validMove_at {n d : ℕ} {G : BoundedDAG n d} {moves : List (PebbleMove n)}
    (hv : validMoves G ∅ moves) {t : ℕ} (ht : t < moves.length) :
    validMove G (cfgAt moves t) (moves.get ⟨t, ht⟩) := by
  have hsplit : moves = moves.take t ++ moves.drop t := (List.take_append_drop t moves).symm
  rw [hsplit, validMoves_append] at hv
  have hdrop : moves.drop t = moves.get ⟨t, ht⟩ :: moves.drop (t + 1) :=
    List.drop_eq_getElem_cons ht
  rw [hdrop] at hv
  exact hv.2.1

/-- If `w ∈ cfgAt moves t₂` and no step `t ∈ [t₁, t₂)` places `w`, then `w ∈ cfgAt moves t₁`. -/
theorem mem_cfgAt_backward {n : ℕ} (moves : List (PebbleMove n)) {w : Fin n} :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ (hlen : t₂ ≤ moves.length), w ∈ cfgAt moves t₂ →
      (∀ t, t₁ ≤ t → ∀ ht : t < t₂, moves.get ⟨t, lt_of_lt_of_le ht hlen⟩ ≠ .place w) →
      w ∈ cfgAt moves t₁ := by
  intro t₁ t₂ hle hlen hw hno
  induction hle with
  | refl => exact hw
  | @step m hm ih =>
      have hmt : m < moves.length := by omega
      have hsucc := cfgAt_succ moves hmt
      rw [hsucc] at hw
      have hne : moves.get ⟨m, hmt⟩ ≠ .place w := hno m hm (Nat.lt_succ_self m)
      have hwm : w ∈ cfgAt moves m := by
        cases hmv : moves.get ⟨m, hmt⟩ with
        | place u =>
            rw [hmv, applyMove] at hw
            rcases Finset.mem_insert.mp hw with rfl | hmem
            · exact absurd hmv hne
            · exact hmem
        | remove u =>
            rw [hmv, applyMove] at hw
            exact Finset.mem_of_mem_erase hw
      exact ih (by omega) hwm (fun t ht1 ht2 => hno t ht1 (Nat.lt_succ_of_lt ht2))

/-- If `w ∈ cfgAt moves t`, then `w` was placed at some step `t' < t`. -/
theorem exists_place_lt_of_mem_cfgAt {n : ℕ} (moves : List (PebbleMove n)) {w : Fin n}
    {t : ℕ} (ht : t ≤ moves.length) (hw : w ∈ cfgAt moves t) :
    ∃ (t' : ℕ) (ht' : t' < t), moves.get ⟨t', lt_of_lt_of_le ht' ht⟩ = .place w := by
  by_contra hnone
  push Not at hnone
  have h0 : w ∈ cfgAt moves 0 :=
    mem_cfgAt_backward moves (Nat.zero_le t) ht hw (fun k _ hk => hnone k hk)
  simp at h0

/-- A complete black-pebbling schedule of `G : BoundedDAG n d`: a valid move list from `∅` that
places a pebble on every output vertex (sink) of `G`. -/
structure CompletePebbleSchedule {n d : ℕ} (G : BoundedDAG n d) where
  -- Sequence of black pebble place/remove moves.
  moves : List (PebbleMove n)
  -- Every move is valid under the predecessor rule of `G`.
  valid : validMoves G ∅ moves
  -- Every output vertex (sink) of `G` is pebbled at some step.
  pebbles_outputs : ∀ o ∈ (ofBoundedDAG G).outputs,
    ∃ (t : ℕ) (ht : t < moves.length), moves.get ⟨t, ht⟩ = .place o

/-- Any `HPV77.PebbleTrace G o` on a DAG whose unique output is `o` yields a
`CompletePebbleSchedule G`. -/
def completePebbleScheduleOfTrace {n d : ℕ} {G : BoundedDAG n d} {o : Fin n}
    (huniq : (ofBoundedDAG G).outputs = {o}) (tr : PebbleTrace G o) :
    CompletePebbleSchedule G where
  moves := tr.moves
  valid := tr.valid
  pebbles_outputs := by
    intro v hv
    rw [huniq, Finset.mem_singleton] at hv
    rw [hv]
    have ho : o ∈ cfgAt tr.moves tr.moves.length := by
      unfold cfgAt
      rw [List.take_length, tr.final_eq]
      exact Finset.mem_singleton_self o
    obtain ⟨t, ht, hpl⟩ := exists_place_lt_of_mem_cfgAt tr.moves le_rfl ho
    exact ⟨t, ht, hpl⟩

/-- Every vertex of `G` is pebbled at least once in any `CompletePebbleSchedule G`. -/
theorem completePebbleSchedule_places_all {n d : ℕ} {G : BoundedDAG n d}
    (sched : CompletePebbleSchedule G) (v : Fin n) :
    ∃ (t : ℕ) (ht : t < sched.moves.length), sched.moves.get ⟨t, ht⟩ = .place v := by
  have haux : ∀ k (x : Fin n), n - 1 - x.val ≤ k →
      ∃ (t : ℕ) (ht : t < sched.moves.length), sched.moves.get ⟨t, ht⟩ = .place x := by
    intro k
    induction k with
    | zero =>
        intro x hx
        have hout : x ∈ (ofBoundedDAG G).outputs := by
          rw [VisitDAG.mem_outputs]
          ext w
          simp only [VisitDAG.mem_suc, ofBoundedDAG_edge, Finset.notMem_empty, iff_false]
          intro hxw
          have hlt := G.acyclic w x hxw
          omega
        exact sched.pebbles_outputs x hout
    | succ k ih =>
        intro x hx
        by_cases hout : (ofBoundedDAG G).suc x = ∅
        · exact sched.pebbles_outputs x ((ofBoundedDAG G).mem_outputs x |>.mpr hout)
        · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hout
          have hxw : x ∈ G.preds w := (ofBoundedDAG_edge G x w).mp ((ofBoundedDAG G).mem_suc x w |>.mp hw)
          have hlt : x.val < w.val := G.acyclic w x hxw
          obtain ⟨tw, htw, hplw⟩ := ih w (by omega)
          have hval := validMove_at sched.valid htw
          rw [hplw] at hval
          have hx_cfg : x ∈ cfgAt sched.moves tw := hval hxw
          obtain ⟨tx, htx, hplx⟩ := exists_place_lt_of_mem_cfgAt sched.moves (Nat.le_of_lt htw) hx_cfg
          exact ⟨tx, lt_trans htx htw, hplx⟩
  exact haux (n - 1 - v.val) v le_rfl

/-- Single backward-extraction step for `f_r`: records `v` on `.place v` iff `v` is not yet in
`vis` and `v` is `r`-enabled by `vis.toFinset`. -/
noncomputable def extractVisitStep {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n)) :
    PebbleMove n → List (Fin n)
  | .remove _ => vis
  | .place v => by
      classical
      exact if v ∉ vis ∧ EnabledBy r vis.toFinset v then vis ++ [v] else vis

/-- Left-fold helper scanning a reversed list of pebble moves to build the `r`-visit. -/
noncomputable def extractVisitAux {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n)) :
    List (PebbleMove n) → List (Fin n)
  | [] => vis
  | m :: ms => extractVisitAux G r (extractVisitStep G r vis m) ms

/-- Backward visit extraction map `f_r(φ)` from Theorem 5 & Lemma 6. -/
noncomputable def extractVisit {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n)) : List (Fin n) :=
  extractVisitAux G r [] moves.reverse

/-- Append law for `extractVisitAux`. -/
theorem extractVisitAux_append {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n))
    (ms₁ ms₂ : List (PebbleMove n)) :
    extractVisitAux G r vis (ms₁ ++ ms₂) =
      extractVisitAux G r (extractVisitAux G r vis ms₁) ms₂ := by
  induction ms₁ generalizing vis with
  | nil => rfl
  | cons m ms ih => exact ih (extractVisitStep G r vis m)

/-- `extractVisitStep` preserves `IsVisitSeq`. -/
theorem extractVisitStep_isVisitSeq {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) {vis : List (Fin n)}
    (hvis : IsVisitSeq (ofBoundedDAG G).rev r vis) (m : PebbleMove n) :
    IsVisitSeq (ofBoundedDAG G).rev r (extractVisitStep G r vis m) := by
  cases m with
  | remove _ => exact hvis
  | place v =>
      classical
      dsimp only [extractVisitStep]
      split_ifs with h
      · exact isVisitSeq_append_singleton hvis h.1 h.2
      · exact hvis

/-- `extractVisitAux` preserves `IsVisitSeq`. -/
theorem extractVisitAux_isVisitSeq {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) {vis : List (Fin n)}
    (hvis : IsVisitSeq (ofBoundedDAG G).rev r vis) (ms : List (PebbleMove n)) :
    IsVisitSeq (ofBoundedDAG G).rev r (extractVisitAux G r vis ms) := by
  induction ms generalizing vis with
  | nil => exact hvis
  | cons m ms ih => exact ih (extractVisitStep_isVisitSeq G r hvis m)

/-- `extractVisitStep` extends `vis` as a prefix. -/
theorem extractVisitStep_prefix {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n)) (m : PebbleMove n) :
    vis <+: extractVisitStep G r vis m := by
  cases m with
  | remove _ => exact List.prefix_rfl
  | place v =>
      classical
      dsimp only [extractVisitStep]
      split_ifs
      · exact ⟨[v], rfl⟩
      · exact List.prefix_rfl

/-- `extractVisitAux` extends `vis` as a prefix. -/
theorem extractVisitAux_prefix {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n)) (ms : List (PebbleMove n)) :
    vis <+: extractVisitAux G r vis ms := by
  induction ms generalizing vis with
  | nil => exact List.prefix_rfl
  | cons m ms ih => exact (extractVisitStep_prefix G r vis m).trans (ih _)

/-- Partial visited list after scanning the last `k` moves of `moves` in reverse. -/
noncomputable def visAfter {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n)) (k : ℕ) : List (Fin n) :=
  extractVisitAux G r [] (moves.reverse.take k)

/-- `visAfter` is prefix-monotone in `k`. -/
theorem visAfter_prefix_mono {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    visAfter G r moves k₁ <+: visAfter G r moves k₂ := by
  unfold visAfter
  have hsplit : moves.reverse.take k₂ =
      moves.reverse.take k₁ ++ (moves.reverse.take k₂).drop k₁ := by
    conv_lhs => rw [← List.take_append_drop k₁ (moves.reverse.take k₂)]
    rw [List.take_take, Nat.min_eq_left h]
  rw [hsplit, extractVisitAux_append]
  exact extractVisitAux_prefix G r _ _

/-- One-step update law for `visAfter`. -/
theorem visAfter_succ {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n))
    {k : ℕ} (hk : k < moves.length) :
    visAfter G r moves (k + 1) =
      extractVisitStep G r (visAfter G r moves k)
        (moves.get ⟨moves.length - 1 - k, by omega⟩) := by
  unfold visAfter
  have hk' : k < moves.reverse.length := by simpa using hk
  rw [List.take_succ_eq_append_getElem hk', extractVisitAux_append]
  simp only [extractVisitAux]
  have hrev : moves.reverse[k]'hk' = moves[moves.length - 1 - k]'(by omega) :=
    List.getElem_reverse hk'
  rw [hrev]
  rfl

/-- Every element in `extractVisit G r moves` was appended at a unique step `t < moves.length`
where `moves[t] = .place v`, and every element in `visAfter k` was added at some `t ≥ T - k`. -/
theorem exists_step_of_mem_visAfter {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n)) :
    ∀ {k : ℕ} (_hk : k ≤ moves.length) {v : Fin n},
      v ∈ visAfter G r moves k →
      ∃ (t : ℕ) (ht : t < moves.length),
        moves.length - k ≤ t ∧
        moves.get ⟨t, ht⟩ = .place v ∧
        v ∉ visAfter G r moves (moves.length - 1 - t) ∧
        v ∈ visAfter G r moves (moves.length - t) := by
  intro k hk
  induction k with
  | zero =>
      intro v hv
      simp [visAfter, extractVisitAux] at hv
  | succ k ih =>
      intro v hv
      have hklt : k < moves.length := by omega
      rw [visAfter_succ G r moves hklt] at hv
      by_cases hprev : v ∈ visAfter G r moves k
      · obtain ⟨t, ht, hge, hpl, hnot, hmem⟩ := ih (by omega) hprev
        exact ⟨t, ht, by omega, hpl, hnot, hmem⟩
      · cases hm : moves.get ⟨moves.length - 1 - k, by omega⟩ with
        | remove _ =>
            rw [hm] at hv
            exact absurd hv hprev
        | place u =>
            classical
            rw [hm] at hv
            dsimp only [extractVisitStep] at hv
            split_ifs at hv with hcond
            · rcases List.mem_append.mp hv with h1 | h2
              · exact absurd h1 hprev
              · have huv : v = u := List.mem_singleton.mp h2
                subst huv
                refine ⟨moves.length - 1 - k, by omega, by omega, hm, ?_, ?_⟩
                · have hidx : moves.length - 1 - (moves.length - 1 - k) = k := by omega
                  rw [hidx]
                  exact hprev
                · have hidx : moves.length - (moves.length - 1 - k) = k + 1 := by omega
                  rw [hidx, visAfter_succ G r moves hklt, hm]
                  dsimp only [extractVisitStep]
                  simp only [hcond]
                  exact List.mem_append_right _ (List.mem_singleton_self v)
            · exact absurd hv hprev

/-- Every vertex added at step `t` appears in `visAfter k` iff `k ≥ moves.length - t`. -/
theorem mem_visAfter_of_step_lt {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n))
    {k : ℕ} (_hk : k ≤ moves.length) {v : Fin n} (hv : v ∈ visAfter G r moves k) :
    ∀ {k' : ℕ}, k ≤ k' → v ∈ visAfter G r moves k' := by
  intro k' hkk'
  exact (visAfter_prefix_mono G r moves hkk').subset hv

/-- Length of `visAfter` increases by at most `1` per step. -/
theorem visAfter_length_step {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n))
    {k : ℕ} (hk : k < moves.length) :
    (visAfter G r moves (k + 1)).length = (visAfter G r moves k).length ∨
      (visAfter G r moves (k + 1)).length = (visAfter G r moves k).length + 1 := by
  rw [visAfter_succ G r moves hk]
  cases moves.get ⟨moves.length - 1 - k, by omega⟩ with
  | remove _ => exact Or.inl rfl
  | place v =>
      classical
      dsimp only [extractVisitStep]
      split_ifs
      · exact Or.inr (by simp)
      · exact Or.inl rfl

/-- For every prefix index `1 ≤ i ≤ (extractVisit G r moves).length`, there is a step `k`
where `visAfter` jumps from length `i - 1` to `i` (so `visAfter (k + 1) = (extractVisit).take i`). -/
theorem exists_jump_visAfter {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (moves : List (PebbleMove n))
    {i : ℕ} (hi1 : 1 ≤ i) (hile : i ≤ (extractVisit G r moves).length) :
    ∃ (k : ℕ), k < moves.length ∧
      (visAfter G r moves k).length = i - 1 ∧
      (visAfter G r moves (k + 1)).length = i ∧
      visAfter G r moves (k + 1) = (extractVisit G r moves).take i := by
  have hex : ∃ m ≤ moves.length, i ≤ (visAfter G r moves m).length := by
    refine ⟨moves.length, le_rfl, ?_⟩
    dsimp only [visAfter]
    have htl : moves.reverse.take moves.length = moves.reverse := by
      apply List.take_of_length_le
      simp
    rw [htl]
    exact hile
  classical
  let m := Nat.find hex
  have hm_spec : m ≤ moves.length ∧ i ≤ (visAfter G r moves m).length := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec
    simp [visAfter, extractVisitAux] at hm_spec
    omega
  let k := m - 1
  have hklt : k < moves.length := by omega
  have hkm : k + 1 = m := by omega
  have hk_lt_i : (visAfter G r moves k).length < i := by
    have hnot := Nat.find_min hex (show k < m by omega)
    push Not at hnot
    exact hnot (by omega)
  have hstep := visAfter_length_step G r moves hklt
  rw [hkm] at hstep
  have hk_len : (visAfter G r moves k).length = i - 1 := by omega
  have hm_len : (visAfter G r moves (k + 1)).length = i := by
    rw [hkm]; omega
  have hpref : visAfter G r moves (k + 1) <+: extractVisit G r moves := by
    have h1 := visAfter_prefix_mono G r moves (show k + 1 ≤ moves.length by omega)
    unfold visAfter at h1
    have htl : moves.reverse.take moves.length = moves.reverse := by
      apply List.take_of_length_le
      simp
    rw [htl] at h1
    exact h1
  have htake : visAfter G r moves (k + 1) = (extractVisit G r moves).take i := by
    rcases hpref with ⟨tail, hEq⟩
    rw [← hEq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact ⟨k, hklt, hk_len, hm_len, htake⟩

/-- Theorem 5 (Part 1): for any complete pebbling schedule `sched` of `G` and any rule `r` on
`G^R`, `extractVisit G r sched.moves` is a complete `r`-visit of `G^R`. -/
theorem extractVisit_isVisit {n d : ℕ} {G : BoundedDAG n d}
    (r : VisitRule (ofBoundedDAG G).rev) (sched : CompletePebbleSchedule G) :
    IsVisit (ofBoundedDAG G).rev r (extractVisit G r sched.moves) := by
  have hseq : IsVisitSeq (ofBoundedDAG G).rev r (extractVisit G r sched.moves) :=
    extractVisitAux_isVisitSeq G r (isVisitSeq_nil _ r) sched.moves.reverse
  refine ⟨hseq, ?_⟩
  have hall : ∀ v : Fin n, v ∈ extractVisit G r sched.moves := by
    have haux : ∀ m (v : Fin n), n - 1 - v.val ≤ m → v ∈ extractVisit G r sched.moves := by
      intro m
      induction m with
      | zero =>
          intro v hv
          have hout : (ofBoundedDAG G).rev.pre v = ∅ := by
            rw [VisitDAG.rev_pre]
            ext w
            simp only [VisitDAG.mem_suc, ofBoundedDAG_edge, Finset.notMem_empty, iff_false]
            intro hvw
            have hlt := G.acyclic w v hvw
            omega
          obtain ⟨t, ht, hpl⟩ := completePebbleSchedule_places_all sched v
          let k := sched.moves.length - 1 - t
          have hklt : k < sched.moves.length := by omega
          have hstep := visAfter_succ G r sched.moves hklt
          have hget : sched.moves.get ⟨sched.moves.length - 1 - k, by omega⟩ = .place v := by
            have hEq : (⟨sched.moves.length - 1 - k, by omega⟩ : Fin sched.moves.length) = ⟨t, ht⟩ :=
              Fin.ext (by dsimp [k]; omega)
            rw [hEq]
            exact hpl
          rw [hget] at hstep
          have hmem : v ∈ visAfter G r sched.moves (k + 1) := by
            by_cases hprev : v ∈ visAfter G r sched.moves k
            · exact (visAfter_prefix_mono G r sched.moves (Nat.le_succ k)).subset hprev
            · rw [hstep]
              classical
              dsimp only [extractVisitStep]
              have hen : EnabledBy r (visAfter G r sched.moves k).toFinset v := by
                refine ⟨∅, ?_, Finset.empty_subset _⟩
                rw [enablers_of_input r hout]
                exact Finset.mem_singleton_self ∅
              simp only [hprev, hen, not_false_eq_true, and_self, ↓reduceIte]
              exact List.mem_append_right _ (List.mem_singleton_self v)
          have hpref : visAfter G r sched.moves (k + 1) <+: extractVisit G r sched.moves := by
            have h1 := visAfter_prefix_mono G r sched.moves (show k + 1 ≤ sched.moves.length by omega)
            unfold visAfter at h1
            have htl : sched.moves.reverse.take sched.moves.length = sched.moves.reverse := by
              apply List.take_of_length_le; simp
            rw [htl] at h1
            exact h1
          exact hpref.subset hmem
      | succ m ih =>
          intro v hv
          -- Take the earliest step `t₀` where `v` is placed.
          have hexp : ∃ t, ∃ ht : t < sched.moves.length, sched.moves.get ⟨t, ht⟩ = .place v :=
            completePebbleSchedule_places_all sched v
          classical
          let t₀ := Nat.find hexp
          obtain ⟨ht₀, hpl₀⟩ := Nat.find_spec hexp
          let k := sched.moves.length - 1 - t₀
          have hklt : k < sched.moves.length := by omega
          -- Every successor `w` of `v` in `G` has `w.val > v.val`, hence is in `extractVisit`,
          -- and was added at some step `t_w > t₀` (because `v ∈ cfgAt t_w` requires a placement `< t_w`).
          have hpre_sub : (ofBoundedDAG G).rev.pre v ⊆ (visAfter G r sched.moves k).toFinset := by
            intro w hw
            rw [VisitDAG.rev_pre, VisitDAG.mem_suc, ofBoundedDAG_edge] at hw
            have hlt : v.val < w.val := G.acyclic w v hw
            have hw_vis : w ∈ extractVisit G r sched.moves := ih w (by omega)
            have hw_va : w ∈ visAfter G r sched.moves sched.moves.length := by
              dsimp only [visAfter]
              have htl : sched.moves.reverse.take sched.moves.length = sched.moves.reverse := by
                apply List.take_of_length_le; simp
              rw [htl]
              exact hw_vis
            obtain ⟨tw, htw, _, hplw, _, hw_mem⟩ :=
              exists_step_of_mem_visAfter G r sched.moves le_rfl hw_va
            have hvalw := validMove_at sched.valid htw
            rw [hplw] at hvalw
            have hv_cfg : v ∈ cfgAt sched.moves tw := hvalw hw
            obtain ⟨tv, htv, hplv⟩ :=
              exists_place_lt_of_mem_cfgAt sched.moves (Nat.le_of_lt htw) hv_cfg
            have ht₀_le : t₀ ≤ tv := Nat.find_min' hexp ⟨lt_trans htv htw, hplv⟩
            have hle_k : sched.moves.length - tw ≤ k := by omega
            exact List.mem_toFinset.mpr
              (mem_visAfter_of_step_lt G r sched.moves (by omega) hw_mem hle_k)
          have hmem : v ∈ visAfter G r sched.moves (k + 1) := by
            by_cases hprev : v ∈ visAfter G r sched.moves k
            · exact (visAfter_prefix_mono G r sched.moves (Nat.le_succ k)).subset hprev
            · have hstep := visAfter_succ G r sched.moves hklt
              have hget : sched.moves.get ⟨sched.moves.length - 1 - k, by omega⟩ = .place v := by
                have hEq : (⟨sched.moves.length - 1 - k, by omega⟩ : Fin sched.moves.length) = ⟨t₀, ht₀⟩ :=
                  Fin.ext (by dsimp [k]; omega)
                rw [hEq]
                exact hpl₀
              rw [hget] at hstep
              rw [hstep]
              dsimp only [extractVisitStep]
              have hen : EnabledBy r (visAfter G r sched.moves k).toFinset v := by
                obtain ⟨Q, hQ⟩ := r.nonempty v
                exact ⟨Q, hQ, Finset.Subset.trans (r.subset_pre v Q hQ) hpre_sub⟩
              simp only [hprev, hen, not_false_eq_true, and_self, ↓reduceIte]
              exact List.mem_append_right _ (List.mem_singleton_self v)
          have hpref : visAfter G r sched.moves (k + 1) <+: extractVisit G r sched.moves := by
            have h1 := visAfter_prefix_mono G r sched.moves (show k + 1 ≤ sched.moves.length by omega)
            unfold visAfter at h1
            have htl : sched.moves.reverse.take sched.moves.length = sched.moves.reverse := by
              apply List.take_of_length_le; simp
            rw [htl] at h1
            exact h1
          exact hpref.subset hmem
    intro v
    exact haux (n - 1 - v.val) v le_rfl
  have huniv : (extractVisit G r sched.moves).toFinset = Finset.univ := by
    ext v
    simp [hall v]
  rw [← List.toFinset_card_of_nodup hseq.1, huniv, Finset.card_univ]

/-- Theorem 5 (Part 2): the boundary complexity of `extractVisit G r sched.moves` is at most
`peakPebbles ∅ sched.moves`. -/
theorem extractVisit_boundary_le_peakPebbles {n d : ℕ} {G : BoundedDAG n d}
    (r : VisitRule (ofBoundedDAG G).rev) (sched : CompletePebbleSchedule G) :
    seqBoundaryComplexity (ofBoundedDAG G).rev r (extractVisit G r sched.moves) ≤
      peakPebbles ∅ sched.moves := by
  rw [seqBoundaryComplexity_le_iff]
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    simp
  · obtain ⟨k, hklt, _, _, htake⟩ :=
      exists_jump_visAfter G r sched.moves (by omega) hi
    let t := sched.moves.length - 1 - k
    have htlt : t < sched.moves.length := by omega
    have hsub : visitBoundary (ofBoundedDAG G).rev r ((extractVisit G r sched.moves).take i).toFinset
        ⊆ cfgAt sched.moves t := by
      intro w hw
      rw [← htake, mem_visitBoundary] at hw
      rcases hw with ⟨hw_not, ⟨Q, hQ, hQne, hQsub⟩⟩
      -- Every q ∈ Q was added to `visAfter (k + 1)` at some step `t_q ≥ t`.
      have hq_step : ∀ q ∈ Q, ∃ (tq : ℕ) (htq : tq < sched.moves.length),
          t ≤ tq ∧ sched.moves.get ⟨tq, htq⟩ = .place q ∧
          q ∈ visAfter G r sched.moves (sched.moves.length - tq) := by
        intro q hq
        have hqm : q ∈ visAfter G r sched.moves (k + 1) := List.mem_toFinset.mp (hQsub hq)
        obtain ⟨tq, htq, hge, hpl, _, hmem⟩ :=
          exists_step_of_mem_visAfter G r sched.moves (by omega) hqm
        exact ⟨tq, htq, by omega, hpl, hmem⟩
      -- Choose minimum step `t_min` among `{ t_q | q ∈ Q }`.
      classical
      let stepOf : Fin n → ℕ := fun q =>
        if hq : q ∈ Q then Nat.find (hq_step q hq) else 0
      obtain ⟨qstar, hqstar, hqmin⟩ := Finset.exists_min_image Q stepOf hQne
      let tmin := stepOf qstar
      have hspec : ∃ htq : tmin < sched.moves.length,
          t ≤ tmin ∧ sched.moves.get ⟨tmin, htq⟩ = .place qstar ∧
          qstar ∈ visAfter G r sched.moves (sched.moves.length - tmin) := by
        have hs := Nat.find_spec (hq_step qstar hqstar)
        simpa [tmin, stepOf, hqstar] using hs
      rcases hspec with ⟨htmin, ht_le_tmin, hpl_star, _⟩
      -- Since `qstar ∈ Q ⊆ pre_{G^R}(w) = suc_G(w)`, `w ∈ G.preds qstar`, so `w ∈ cfgAt tmin`.
      have hw_pre : w ∈ G.preds qstar := by
        have hmem := r.subset_pre w Q hQ hqstar
        rw [VisitDAG.rev_pre, VisitDAG.mem_suc, ofBoundedDAG_edge] at hmem
        exact hmem
      have hval_star := validMove_at sched.valid htmin
      rw [hpl_star] at hval_star
      have hw_tmin : w ∈ cfgAt sched.moves tmin := hval_star hw_pre
      -- Prove no step `s ∈ [t, tmin)` places `w`.
      apply mem_cfgAt_backward sched.moves ht_le_tmin (Nat.le_of_lt htmin) hw_tmin
      intro s hts hstmin hpls
      let ks := sched.moves.length - 1 - s
      have hkslt : ks < sched.moves.length := by omega
      -- At step `s < tmin`, every `q ∈ Q` was already added at `t_q ≥ tmin > s`,
      -- so `Q ⊆ visAfter ks`.
      have hQ_sub_ks : Q ⊆ (visAfter G r sched.moves ks).toFinset := by
        intro q hq
        have hsq := Nat.find_spec (hq_step q hq)
        rcases hsq with ⟨_, _, _, hqmem⟩
        have hle_min : tmin ≤ Nat.find (hq_step q hq) := by
          have := hqmin q hq
          simpa [tmin, stepOf, hq] using this
        have hle_ks : sched.moves.length - Nat.find (hq_step q hq) ≤ ks := by omega
        exact List.mem_toFinset.mpr
          (mem_visAfter_of_step_lt G r sched.moves (by omega) hqmem hle_ks)
      have hw_not_ks : w ∉ visAfter G r sched.moves ks := by
        intro hmem
        have hle : ks ≤ k + 1 := by omega
        exact hw_not (List.mem_toFinset.mpr (mem_visAfter_of_step_lt G r sched.moves (by omega) hmem hle))
      have hstep_ks := visAfter_succ G r sched.moves hkslt
      have hget_ks : sched.moves.get ⟨sched.moves.length - 1 - ks, by omega⟩ = .place w := by
        have hEq : (⟨sched.moves.length - 1 - ks, by omega⟩ : Fin sched.moves.length) =
            ⟨s, lt_of_lt_of_le hstmin (Nat.le_of_lt htmin)⟩ :=
          Fin.ext (by dsimp [ks]; omega)
        rw [hEq]
        exact hpls
      rw [hget_ks] at hstep_ks
      have hw_added : w ∈ visAfter G r sched.moves (ks + 1) := by
        rw [hstep_ks]
        dsimp only [extractVisitStep]
        have hen : EnabledBy r (visAfter G r sched.moves ks).toFinset w := ⟨Q, hQ, hQ_sub_ks⟩
        simp only [hw_not_ks, hen, not_false_eq_true, and_self, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_singleton_self w)
      have hle_k1 : ks + 1 ≤ k + 1 := by omega
      exact hw_not (List.mem_toFinset.mpr
        (mem_visAfter_of_step_lt G r sched.moves (by omega) hw_added hle_k1))
    exact le_trans (Finset.card_le_card hsub) (cfgAt_card_le_peakPebbles sched.moves t)

/-- Theorem 5 (Bilardi-De Stefani 2022, Pebbling Lower Bound):
for any DAG `G`, visit rule `r ∈ R(G^R)`, and complete pebbling schedule `sched` of `G`,
`b_r(G^R) ≤ peakPebbles ∅ sched.moves`. -/
theorem bd22_thm5_pebbling_lower_bound {n d : ℕ} {G : BoundedDAG n d}
    (r : VisitRule (ofBoundedDAG G).rev) (sched : CompletePebbleSchedule G) :
    boundaryComplexity (ofBoundedDAG G).rev r ≤ peakPebbles ∅ sched.moves :=
  boundaryComplexity_le (extractVisit_isVisit r sched)
    (extractVisit_boundary_le_peakPebbles r sched)

/-- Theorem 5 direct corollary for `HPV77ComputationDAGPebbleCore.PebbleTrace` on unique-sink
DAGs: `b_r(G^R) ≤ tr.maxPebbles`. -/
theorem bd22_thm5_hpv77_pebbleTrace_lb {n d : ℕ} {G : BoundedDAG n d} {o : Fin n}
    (huniq : (ofBoundedDAG G).outputs = {o})
    (r : VisitRule (ofBoundedDAG G).rev) (tr : PebbleTrace G o) :
    boundaryComplexity (ofBoundedDAG G).rev r ≤ tr.maxPebbles :=
  bd22_thm5_pebbling_lower_bound r (completePebbleScheduleOfTrace huniq tr)

/-- Helper: place a list of vertices in order. -/
def placeList {n : ℕ} (vs : List (Fin n)) : List (PebbleMove n) :=
  vs.map PebbleMove.place

/-- Executing `placeList vs` inserts all vertices in `vs`. -/
theorem runMoves_placeList {n : ℕ} (S : PebbleConfig n) (vs : List (Fin n)) :
    runMoves S (placeList vs) = S ∪ vs.toFinset := by
  induction vs generalizing S with
  | nil => simp [placeList, runMoves]
  | cons v vs ih =>
      simp only [placeList, List.map_cons, runMoves, applyMove, List.toFinset_cons]
      change runMoves (insert v S) (placeList vs) = _
      rw [ih]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

/-- Validity of `placeList vs` when `vs` is sorted by `.val` and every predecessor of `v ∈ vs`
lies in `S ∪ {u ∈ vs | u.val < v.val}`. -/
theorem validMoves_placeList_sorted {n d : ℕ} (G : BoundedDAG n d) :
    ∀ (S : PebbleConfig n) (vs : List (Fin n)),
      vs.Pairwise (fun a b => a.val < b.val) →
      (∀ v ∈ vs, ∀ p ∈ G.preds v, p ∈ S ∨ p ∈ vs) →
      validMoves G S (placeList vs) := by
  intro S vs hpw hcl
  induction vs generalizing S with
  | nil => trivial
  | cons v vs ih =>
      rw [List.pairwise_cons] at hpw
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases hcl v (List.mem_cons_self ..) p hp with hS | hmem
        · exact hS
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact absurd (G.acyclic p p hp) (Nat.lt_irrefl _)
          · have hlt1 := G.acyclic v p hp
            have hlt2 := hpw.1 p htail
            omega
      · apply ih (insert v S) hpw.2
        intro u hu p hp
        rcases hcl u (List.mem_cons_of_mem v hu) p hp with hS | hmem
        · exact Or.inl (Finset.mem_insert_of_mem hS)
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact Or.inl (Finset.mem_insert_self p S)
          · exact Or.inr htail

/-- `extractVisitAux` ignores all `.remove` moves. -/
theorem extractVisitAux_removeList {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n)) (vs : List (Fin n)) :
    extractVisitAux G r vis (removeList vs).reverse = vis := by
  have haux : ∀ (l : List (Fin n)) (v : List (Fin n)),
      extractVisitAux G r v (l.map PebbleMove.remove) = v := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih => intro v; exact ih v
  have hrev : (removeList vs).reverse = vs.reverse.map PebbleMove.remove := by
    simp [removeList, List.map_reverse]
  rw [hrev]
  exact haux vs.reverse vis

/-- `extractVisitAux` ignores `.place x` moves whenever every `x` is already in `vis`. -/
theorem extractVisitAux_placeList_of_mem {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) (vis : List (Fin n)) (vs : List (Fin n))
    (hmem : ∀ x ∈ vs, x ∈ vis) :
    extractVisitAux G r vis (placeList vs).reverse = vis := by
  have haux : ∀ (l : List (Fin n)), (∀ x ∈ l, x ∈ vis) →
      extractVisitAux G r vis (l.map PebbleMove.place) = vis := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, extractVisitAux]
        have ha : a ∈ vis := hl a (List.mem_cons_self ..)
        have hstep : extractVisitStep G r vis (.place a) = vis := by
          classical
          dsimp only [extractVisitStep]
          simp [ha]
        rw [hstep]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
  have hrev : (placeList vs).reverse = vs.reverse.map PebbleMove.place := by
    simp [placeList, List.map_reverse]
  rw [hrev]
  exact haux vs.reverse (fun x hx => hmem x (List.mem_reverse.mp hx))

/-- One stage of the Lemma 6 schedule realizing `ψ`: given currently pebbled suffix `S = (ψ.drop (i + 1)).toFinset`,
temporarily pebbles `{ x ∈ ψ.take i | x.val < (ψ[i]).val }` in topological order, places `ψ[i]`,
and removes the temporary pebbles so the configuration becomes `insert ψ[i] S`. -/
def stageMoves {n : ℕ} (ψ : List (Fin n)) (i : ℕ) (hi : i < ψ.length) :
    List (PebbleMove n) :=
  let v := ψ.get ⟨i, hi⟩
  let tmp : List (Fin n) :=
    ((ψ.take i).toFinset.filter (fun x => x.val < v.val)).sort (· ≤ ·)
  placeList tmp ++ [.place v] ++ removeList tmp

/-- Lemma 6 (Bilardi-De Stefani 2022, Visit from pebbling schedule):
for every `r ∈ R(G^R)` and every `r`-visit `ψ` of `G^R`, there exists a complete pebbling
schedule `sched` of `G` whose backward extraction equals `ψ` (`extractVisit G r sched.moves = ψ`). -/
theorem bd22_lem6_visit_from_pebbling_schedule {n d : ℕ} (G : BoundedDAG n d)
    (r : VisitRule (ofBoundedDAG G).rev) {ψ : List (Fin n)}
    (hψ : IsVisit (ofBoundedDAG G).rev r ψ) :
    ∃ sched : CompletePebbleSchedule G, extractVisit G r sched.moves = ψ := by
  -- Build moves inductively from `k = ψ.length` down to `0` via `m = ψ.length - k`:
  -- after processing `m` stages (indices `ψ.length - 1, ..., ψ.length - m`),
  -- starting from `∅`, we end at `(ψ.drop (ψ.length - m)).toFinset` and backward extraction
  -- starting from `ψ.take (ψ.length - m)` yields `ψ`.
  have hbuild : ∀ (m : ℕ), m ≤ ψ.length →
      ∃ ms : List (PebbleMove n),
        validMoves G ∅ ms ∧
        runMoves ∅ ms = (ψ.drop (ψ.length - m)).toFinset ∧
        extractVisitAux G r (ψ.take (ψ.length - m)) ms.reverse = ψ := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨[], trivial, ?_, ?_⟩
        · simp [runMoves]
        · simp [extractVisitAux]
    | succ m ih =>
        intro hm
        obtain ⟨ms, hval, hrun, hext⟩ := ih (by omega)
        let i := ψ.length - (m + 1)
        have hi : i < ψ.length := by omega
        have hi1 : i + 1 = ψ.length - m := by omega
        let v := ψ.get ⟨i, hi⟩
        let S : PebbleConfig n := (ψ.drop (i + 1)).toFinset
        let tmpSet : Finset (Fin n) := (ψ.take i).toFinset.filter (fun x => x.val < v.val)
        let tmp : List (Fin n) := tmpSet.sort (· ≤ ·)
        have htmp_mem : ∀ x, x ∈ tmp ↔ x ∈ tmpSet := fun x => Finset.mem_sort (· ≤ ·)
        have htmp_toFinset : tmp.toFinset = tmpSet := by
          ext x; simp [htmp_mem]
        have htmp_pw : tmp.Pairwise (fun a b => a.val < b.val) := by
          have hnd : tmp.Nodup := tmpSet.sort_nodup (· ≤ ·)
          have hle : tmp.Pairwise (· ≤ ·) := Finset.pairwise_sort tmpSet (· ≤ ·)
          rw [List.pairwise_iff_getElem] at hle ⊢
          intro a b ha hb hab
          have h1 : tmp[a] ≤ tmp[b] := hle a b ha hb hab
          have hne : tmp[a] ≠ tmp[b] := by
            intro hEq
            have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hEq
            exact Nat.ne_of_lt hab (congrArg Fin.val this)
          exact lt_of_le_of_ne h1 (fun h => hne (Fin.ext h))
        -- Partition of `Finset.univ`: every vertex is in `ψ.take i`, `{v}`, or `S`.
        have hpart : ∀ x : Fin n, x ∈ (ψ.take i).toFinset ∨ x = v ∨ x ∈ S := by
          intro x
          have hmem : x ∈ ψ := mem_of_isVisit hψ x
          have hsp : ψ = ψ.take i ++ v :: ψ.drop (i + 1) := by
            have h1 := (List.take_append_drop i ψ).symm
            rw [List.drop_eq_getElem_cons hi] at h1
            exact h1
          rw [hsp, List.mem_append, List.mem_cons] at hmem
          rcases hmem with h1 | h2 | h3
          · exact Or.inl (List.mem_toFinset.mpr h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (List.mem_toFinset.mpr h3))
        -- Disjointness of `tmpSet` from `insert v S`.
        have hdisj_tmp : Disjoint tmpSet (insert v S) := by
          rw [Finset.disjoint_left]
          intro x hx hvs
          have hx_take : x ∈ ψ.take i := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
          have hsp : ψ = ψ.take i ++ (v :: ψ.drop (i + 1)) := by
            have h1 := (List.take_append_drop i ψ).symm
            rw [List.drop_eq_getElem_cons hi] at h1
            exact h1
          have hnd := hψ.1.1
          rw [hsp, List.nodup_append] at hnd
          rcases Finset.mem_insert.mp hvs with hEq | hxS
          · rw [hEq] at hx_take
            exact hnd.2.2 v hx_take v (List.mem_cons_self ..) rfl
          · exact hnd.2.2 x hx_take x (List.mem_cons_of_mem v (List.mem_toFinset.mp hxS)) rfl
        -- Validity of `stageMoves ψ i hi` starting from `S`.
        have hstage_val : validMoves G S (stageMoves ψ i hi) := by
          unfold stageMoves
          rw [validMoves_append, validMoves_append]
          refine ⟨⟨?_, ?_⟩, validMoves_removeList G _ _⟩
          · apply validMoves_placeList_sorted G S tmp htmp_pw
            intro u hu p hp
            have hu_lt : u.val < v.val := (Finset.mem_filter.mp ((htmp_mem u).mp hu)).2
            have hp_lt : p.val < u.val := G.acyclic u p hp
            rcases hpart p with htake | rfl | hS
            · exact Or.inr ((htmp_mem p).mpr (Finset.mem_filter.mpr ⟨htake, lt_trans hp_lt hu_lt⟩))
            · omega
            · exact Or.inl hS
          · refine ⟨?_, trivial⟩
            rw [runMoves_placeList, htmp_toFinset]
            intro p hp
            have hp_lt : p.val < v.val := G.acyclic v p hp
            rcases hpart p with htake | rfl | hS
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htake, hp_lt⟩)
            · omega
            · exact Finset.mem_union_left _ hS
        -- Resulting configuration of `stageMoves ψ i hi` starting from `S`.
        have hstage_run : runMoves S (stageMoves ψ i hi) = (ψ.drop i).toFinset := by
          unfold stageMoves
          rw [runMoves_append, runMoves_append, runMoves_placeList, htmp_toFinset]
          simp only [runMoves, applyMove]
          rw [runMoves_removeList, htmp_toFinset]
          have hdrop : ψ.drop i = v :: ψ.drop (i + 1) := List.drop_eq_getElem_cons hi
          rw [hdrop, List.toFinset_cons]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hS | htmp, hnot⟩
            · exact Or.inl rfl
            · exact Or.inr hS
            · exact absurd htmp hnot
          · rintro (rfl | hS)
            · exact ⟨Or.inl rfl, fun hx => Finset.disjoint_left.mp hdisj_tmp hx (Finset.mem_insert_self _ _)⟩
            · exact ⟨Or.inr (Or.inl hS),
                fun hx => Finset.disjoint_left.mp hdisj_tmp hx (Finset.mem_insert_of_mem hS)⟩
        -- Backward extraction across `stageMoves ψ i hi`.
        have hstage_ext : extractVisitAux G r (ψ.take i) (stageMoves ψ i hi).reverse =
            ψ.take (i + 1) := by
          unfold stageMoves
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            extractVisitAux_append]
          rw [extractVisitAux_removeList]
          simp only [extractVisitAux]
          have hv_not : v ∉ ψ.take i := by
            have hsp : ψ = ψ.take i ++ (v :: ψ.drop (i + 1)) := by
              have h1 := (List.take_append_drop i ψ).symm
              rw [List.drop_eq_getElem_cons hi] at h1
              exact h1
            have hnd := hψ.1.1
            rw [hsp, List.nodup_append] at hnd
            intro hmem
            exact hnd.2.2 v hmem v (List.mem_cons_self ..) rfl
          have hv_en : EnabledBy r (ψ.take i).toFinset v := hψ.1.2 i hi
          have hstep : extractVisitStep G r (ψ.take i) (.place v) = ψ.take (i + 1) := by
            classical
            dsimp only [extractVisitStep]
            simp only [hv_not, hv_en, not_false_eq_true, and_self, ↓reduceIte]
            exact (List.take_succ_eq_append_getElem hi).symm
          rw [hstep]
          apply extractVisitAux_placeList_of_mem
          intro x hx
          have hx_take : x ∈ ψ.take i := List.mem_toFinset.mp (Finset.mem_filter.mp ((htmp_mem x).mp hx)).1
          have hpref : ψ.take i <+: ψ.take (i + 1) := by
            rw [List.take_succ_eq_append_getElem hi]
            exact ⟨[ψ[i]], rfl⟩
          exact hpref.subset hx_take
        refine ⟨ms ++ stageMoves ψ i hi, ?_, ?_, ?_⟩
        · rw [validMoves_append, hrun, ← hi1]
          exact ⟨hval, hstage_val⟩
        · rw [runMoves_append, hrun, ← hi1]
          exact hstage_run
        · rw [List.reverse_append, extractVisitAux_append, hstage_ext, hi1]
          exact hext
  obtain ⟨ms, hval, hrun, hext⟩ := hbuild ψ.length le_rfl
  rw [Nat.sub_self, List.drop_zero] at hrun
  rw [Nat.sub_self, List.take_zero] at hext
  refine ⟨⟨ms, hval, ?_⟩, hext⟩
  intro o _
  have ho_mem : o ∈ cfgAt ms ms.length := by
    unfold cfgAt
    rw [List.take_length, hrun, isVisit_toFinset_eq_univ hψ]
    exact Finset.mem_univ o
  obtain ⟨t, ht, hpl⟩ := exists_place_lt_of_mem_cfgAt ms le_rfl ho_mem
  exact ⟨t, ht, hpl⟩

/-! ## Section 4: Enabled Reach, Lemma 8 (arXiv Lemma 12), and Theorem 9 (arXiv Theorem 13) -/

/-- Definition 7 / arXiv Definition 11 (`reach_r(v | ψ)`): the set of proper descendants of `v`
reachable by extending `ψ` into an `r`-sequence using only proper descendants of `v`. -/
noncomputable def enabledReach {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u =>
    ∃ ψ' : List V, ψ'.toFinset ⊆ G.properDes v ∧ u ∈ ψ' ∧ IsVisitSeq G r (ψ ++ ψ')

/-- Membership characterization for `enabledReach`. -/
@[simp] theorem mem_enabledReach {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) (v u : V) :
    u ∈ enabledReach G r ψ v ↔
      ∃ ψ' : List V, ψ'.toFinset ⊆ G.properDes v ∧ u ∈ ψ' ∧ IsVisitSeq G r (ψ ++ ψ') := by
  classical simp [enabledReach]

/-- Every element of `enabledReach G r ψ v` is a proper descendant of `v`. -/
theorem enabledReach_subset_properDes {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) (v : V) :
    enabledReach G r ψ v ⊆ G.properDes v := by
  intro u hu
  rcases (mem_enabledReach G r ψ v u).mp hu with ⟨ψ', hsub, hmem, _⟩
  exact hsub (List.mem_toFinset.mpr hmem)

/-- `enabledReach G r ψ v` is disjoint from `ψ.toFinset`. -/
theorem enabledReach_disjoint {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) (v : V) :
    Disjoint ψ.toFinset (enabledReach G r ψ v) := by
  rw [Finset.disjoint_left]
  intro u huψ hureach
  rcases (mem_enabledReach G r ψ v u).mp hureach with ⟨ψ', _, hmem, hseq⟩
  have hdisj := ((isVisitSeq_append_iff ψ ψ').mp hseq).2.2.1
  exact Finset.disjoint_left.mp hdisj huψ (List.mem_toFinset.mpr hmem)

/-- Induced visit rule `r'` on `G.induce (enabledReach G r ψ v)` from Lemma 8 / arXiv Lemma 12:
`r'(w) = { (Q \ ψ) ∩ V' | Q ∈ r(w), Q \ ψ ⊆ V' }`. -/
noncomputable def inducedRule {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) (v : V) :
    VisitRule (G.induce (enabledReach G r ψ v)) where
  enablers w := by
    classical
    let V' := enabledReach G r ψ v
    let raw := (r.enablers w.1).filter fun Q => Q \ ψ.toFinset ⊆ V'
    exact raw.image fun Q => (Finset.univ : Finset { x : V // x ∈ V' }).filter fun y =>
      y.1 ∈ Q \ ψ.toFinset
  nonempty w := by
    classical
    rcases (mem_enabledReach G r ψ v w.1).mp w.2 with ⟨ψ', hsub, hmem, hseq⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hstep := ((isVisitSeq_append_iff ψ ψ').mp hseq).2.2.2 idx hidx
    rw [show ψ'.get ⟨idx, hidx⟩ = w.1 from hget] at hstep
    rcases hstep with ⟨Q, hQ, hQsub⟩
    have hQdiff : Q \ ψ.toFinset ⊆ enabledReach G r ψ v := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hx' : x ∈ (ψ'.take idx).toFinset := by
        rcases Finset.mem_union.mp (hQsub hx.1) with h1 | h2
        · exact absurd h1 hx.2
        · exact h2
      refine (mem_enabledReach G r ψ v x).mpr ⟨ψ'.take idx, ?_, List.mem_toFinset.mp hx', ?_⟩
      · intro y hy
        exact hsub (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hy)))
      · have htk := isVisitSeq_take hseq (ψ.length + idx)
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at htk
        exact htk
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hQ, hQdiff⟩)⟩
  subset_pre w Q' hQ' := by
    classical
    rcases Finset.mem_image.mp hQ' with ⟨Q, hQfilt, rfl⟩
    have hQ : Q ∈ r.enablers w.1 := (Finset.mem_filter.mp hQfilt).1
    intro y hy
    have hyQ : y.1 ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).2).1
    exact ((G.induce _).mem_pre y w).mpr ((G.mem_pre y.1 w.1).mp (r.subset_pre w.1 Q hQ hyQ))

/-- Membership characterization for `inducedRule`. -/
theorem mem_inducedRule_iff {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) (ψ : List V) (v : V) (w : { x : V // x ∈ enabledReach G r ψ v })
    (Q' : Finset { x : V // x ∈ enabledReach G r ψ v }) :
    Q' ∈ (inducedRule G r ψ v).enablers w ↔
      ∃ Q ∈ r.enablers w.1, Q \ ψ.toFinset ⊆ enabledReach G r ψ v ∧
        Q'.image Subtype.val = Q \ ψ.toFinset := by
  classical
  unfold inducedRule
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Q, ⟨hQ, hdiff⟩, rfl⟩
    refine ⟨Q, hQ, hdiff, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hdiff hx⟩, hx, rfl⟩
  · rintro ⟨Q, hQ, hdiff, hImg⟩
    refine ⟨Q, ⟨hQ, hdiff⟩, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hImg, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, hEq⟩
      have : z = y := Subtype.ext hEq
      exact this ▸ hz
    · intro hy; exact ⟨y, hy, rfl⟩

/-- Lemma 8 / arXiv Lemma 12 (a): lifting any `r'`-sequence on `enabledReach G r ψ v` extends `ψ`
to an `r`-sequence of `G`. -/
theorem bd22_lem8_append_isVisitSeq {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) {ψ : List V} (hψ : IsVisitSeq G r ψ) (v : V)
    {ψ' : List { x : V // x ∈ enabledReach G r ψ v }}
    (hψ' : IsVisitSeq (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v) ψ') :
    IsVisitSeq G r (ψ ++ ψ'.map Subtype.val) := by
  rw [isVisitSeq_append_iff]
  refine ⟨hψ, hψ'.1.map Subtype.val_injective, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases List.mem_map.mp (List.mem_toFinset.mp hx2) with ⟨y, _, rfl⟩
    exact Finset.disjoint_left.mp (enabledReach_disjoint G r ψ v) hx1 y.2
  · intro i hi
    have hi' : i < ψ'.length := by simpa using hi
    have hstep := hψ'.2 i hi'
    rcases hstep with ⟨Q', hQ', hQ'sub⟩
    rcases (mem_inducedRule_iff G r ψ v _ Q').mp hQ' with ⟨Q, hQ, _, hImg⟩
    have hget : (ψ'.map Subtype.val).get ⟨i, hi⟩ = (ψ'.get ⟨i, hi'⟩).1 := by simp
    rw [hget]
    refine ⟨Q, hQ, ?_⟩
    intro x hx
    by_cases hxψ : x ∈ ψ.toFinset
    · exact Finset.mem_union_left _ hxψ
    · have hxdiff : x ∈ Q \ ψ.toFinset := Finset.mem_sdiff.mpr ⟨hx, hxψ⟩
      rw [← hImg] at hxdiff
      rcases Finset.mem_image.mp hxdiff with ⟨y, hy, rfl⟩
      have hy_take : y ∈ ψ'.take i := List.mem_toFinset.mp (hQ'sub hy)
      refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
      rw [← List.map_take]
      exact List.mem_map_of_mem hy_take

/-- Lemma 8 / arXiv Lemma 12 (b): boundary containment during `ψ ++ ψ'.take j`. -/
theorem bd22_lem8_boundary_subset {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) {ψ : List V} (hψ : IsVisitSeq G r ψ) (v : V)
    {ψ' : List { x : V // x ∈ enabledReach G r ψ v }}
    (hψ' : IsVisitSeq (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v) ψ')
    (j : ℕ) :
    visitBoundary G r (ψ ++ (ψ'.map Subtype.val).take j).toFinset ⊆
      (visitBoundary G r ψ.toFinset \ ((ψ'.map Subtype.val).take j).toFinset) ∪
      (visitBoundary (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v)
        (ψ'.take j).toFinset).image Subtype.val := by
  intro w hw
  rw [mem_visitBoundary, List.toFinset_append, Finset.mem_union, not_or] at hw
  rcases hw with ⟨⟨hw_notψ, hw_notψ'⟩, ⟨Q, hQ, hQne, hQsub⟩⟩
  by_cases hQψ : Q ⊆ ψ.toFinset
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨(mem_visitBoundary G r ψ.toFinset w).mpr ⟨hw_notψ, ⟨Q, hQ, hQne, hQψ⟩⟩, hw_notψ'⟩)
  · -- Some `x ∈ Q \ ψ` lies in `(ψ'.map val).take j ⊆ enabledReach G r ψ v ⊆ properDes v`.
    have hdiff_ne : (Q \ ψ.toFinset).Nonempty := Finset.sdiff_nonempty.mpr hQψ
    obtain ⟨x, hx⟩ := hdiff_ne
    have hx_mem : x ∈ ((ψ'.map Subtype.val).take j).toFinset := by
      rcases Finset.mem_union.mp (hQsub (Finset.mem_sdiff.mp hx).1) with h1 | h2
      · exact absurd h1 (Finset.mem_sdiff.mp hx).2
      · exact h2
    rw [← List.map_take] at hx_mem
    rcases List.mem_map.mp (List.mem_toFinset.mp hx_mem) with ⟨y, _, rfl⟩
    have hy_des : G.ProperReach v y.1 :=
      (G.mem_properDes v y.1).mp (enabledReach_subset_properDes G r ψ v y.2)
    have hyw : G.edge y.1 w = true :=
      (G.mem_pre y.1 w).mp (r.subset_pre w Q hQ (Finset.mem_sdiff.mp hx).1)
    have hw_des : G.ProperReach v w := Relation.TransGen.tail hy_des hyw
    -- Show `w ∈ enabledReach G r ψ v`.
    have hw_reach : w ∈ enabledReach G r ψ v := by
      let pref := (ψ'.take j).map Subtype.val
      have hseq_pref : IsVisitSeq G r (ψ ++ pref) := by
        have h1 := bd22_lem8_append_isVisitSeq G r hψ v (isVisitSeq_take hψ' j)
        exact h1
      have hseq_w : IsVisitSeq G r (ψ ++ (pref ++ [w])) := by
        rw [← List.append_assoc]
        apply isVisitSeq_append_singleton hseq_pref
        · rw [List.mem_append, not_or]
          refine ⟨fun h => hw_notψ (List.mem_toFinset.mpr h), fun h => hw_notψ' ?_⟩
          rw [← List.map_take]
          exact List.mem_toFinset.mpr h
        · rw [List.toFinset_append]
          refine ⟨Q, hQ, ?_⟩
          simpa [pref, List.map_take] using hQsub
      refine (mem_enabledReach G r ψ v w).mpr
        ⟨pref ++ [w], ?_, List.mem_append_right _ (List.mem_singleton_self w), hseq_w⟩
      intro z hz
      rcases List.mem_append.mp (List.mem_toFinset.mp hz) with hz1 | hz2
      · rcases List.mem_map.mp hz1 with ⟨u, _, rfl⟩
        exact enabledReach_subset_properDes G r ψ v u.2
      · rw [List.mem_singleton.mp hz2]
        exact (G.mem_properDes v w).mpr hw_des
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, hw_reach⟩, ?_, rfl⟩)
    rw [mem_visitBoundary]
    refine ⟨?_, ?_⟩
    · intro hmem
      apply hw_notψ'
      rw [← List.map_take]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp hmem))
    · have hQdiff_sub : Q \ ψ.toFinset ⊆ enabledReach G r ψ v := by
        intro z hz
        have hz2 : z ∈ ((ψ'.map Subtype.val).take j).toFinset := by
          rcases Finset.mem_union.mp (hQsub (Finset.mem_sdiff.mp hz).1) with h1 | h2
          · exact absurd h1 (Finset.mem_sdiff.mp hz).2
          · exact h2
        rw [← List.map_take] at hz2
        rcases List.mem_map.mp (List.mem_toFinset.mp hz2) with ⟨u, _, rfl⟩
        exact u.2
      let Q' : Finset { z : V // z ∈ enabledReach G r ψ v } :=
        Finset.univ.filter fun u => u.1 ∈ Q \ ψ.toFinset
      have hQ'img : Q'.image Subtype.val = Q \ ψ.toFinset := by
        ext z
        simp only [Q', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hz; exact ⟨⟨z, hQdiff_sub hz⟩, hz, rfl⟩
      refine ⟨Q', (mem_inducedRule_iff G r ψ v ⟨w, hw_reach⟩ Q').mpr ⟨Q, hQ, hQdiff_sub, hQ'img⟩,
        ?_, ?_⟩
      · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      · intro u hu
        have hu1 : u.1 ∈ Q \ ψ.toFinset := (Finset.mem_filter.mp hu).2
        have hu2 : u.1 ∈ ((ψ'.map Subtype.val).take j).toFinset := by
          rcases Finset.mem_union.mp (hQsub (Finset.mem_sdiff.mp hu1).1) with h1 | h2
          · exact absurd h1 (Finset.mem_sdiff.mp hu1).2
          · exact h2
        rw [← List.map_take] at hu2
        rcases List.mem_map.mp (List.mem_toFinset.mp hu2) with ⟨z, hz, hEq⟩
        have : z = u := Subtype.ext hEq
        exact this ▸ List.mem_toFinset.mpr hz

/-- Lemma 8 / arXiv Lemma 12 (c): boundary complexity after appending an `r'`-visit `ψ'`. -/
theorem bd22_lem8_boundaryComplexity_le {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G) {ψ : List V} (hψ : IsVisitSeq G r ψ) (v : V)
    {ψ' : List { x : V // x ∈ enabledReach G r ψ v }}
    (hψ' : IsVisitSeq (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v) ψ') :
    seqBoundaryComplexity G r (ψ ++ ψ'.map Subtype.val) ≤
      seqBoundaryComplexity G r ψ +
        seqBoundaryComplexity (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v) ψ' := by
  rw [seqBoundaryComplexity_le_iff]
  intro i hi
  by_cases hil : i ≤ ψ.length
  · rw [List.take_append_of_le_length hil]
    exact le_trans (card_visitBoundary_take_le G r ψ hil) (Nat.le_add_right _ _)
  · push Not at hil
    let j := i - ψ.length
    have hj : j ≤ ψ'.length := by
      simp only [List.length_append, List.length_map] at hi
      omega
    have htk : (ψ ++ ψ'.map Subtype.val).take i = ψ ++ (ψ'.map Subtype.val).take j := by
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hil)]
    rw [htk]
    have hsub := bd22_lem8_boundary_subset G r hψ v hψ' j
    calc (visitBoundary G r (ψ ++ (ψ'.map Subtype.val).take j).toFinset).card
        ≤ ((visitBoundary G r ψ.toFinset \ ((ψ'.map Subtype.val).take j).toFinset) ∪
            (visitBoundary _ (inducedRule G r ψ v) (ψ'.take j).toFinset).image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ (visitBoundary G r ψ.toFinset \ ((ψ'.map Subtype.val).take j).toFinset).card +
            ((visitBoundary _ (inducedRule G r ψ v) (ψ'.take j).toFinset).image Subtype.val).card :=
          Finset.card_union_le _ _
      _ ≤ (visitBoundary G r ψ.toFinset).card +
            (visitBoundary _ (inducedRule G r ψ v) (ψ'.take j).toFinset).card :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) Finset.card_image_le
      _ ≤ seqBoundaryComplexity G r ψ +
            seqBoundaryComplexity _ (inducedRule G r ψ v) ψ' := by
          have h1 : (visitBoundary G r ψ.toFinset).card ≤ seqBoundaryComplexity G r ψ := by
            simpa [List.take_length] using card_visitBoundary_take_le G r ψ le_rfl
          exact Nat.add_le_add h1 (card_visitBoundary_take_le _ _ ψ' hj)

/-- Lemma 8 exact zero-boundary completion: when `visitBoundary G r ψ.toFinset ⊆ enabledReach G r ψ v`
and `ψ'` is a complete `r'`-visit of `enabledReach G r ψ v`, the boundary after `ψ ++ ψ'` is
identically `∅`. -/
theorem bd22_lem8_boundary_empty_after_visit {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) {ψ : List V} (hψ : IsVisitSeq G r ψ) (v : V)
    {ψ' : List { x : V // x ∈ enabledReach G r ψ v }}
    (hψ' : IsVisit (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v) ψ')
    (hcov : visitBoundary G r ψ.toFinset ⊆ enabledReach G r ψ v) :
    visitBoundary G r (ψ ++ ψ'.map Subtype.val).toFinset = ∅ := by
  have hsub := bd22_lem8_boundary_subset G r hψ v hψ'.1 ψ'.length
  rw [List.take_of_length_le (by simp), List.take_length] at hsub
  have huniv : ψ'.toFinset = Finset.univ := isVisit_toFinset_eq_univ hψ'
  rw [huniv, visitBoundary_univ, Finset.image_empty, Finset.union_empty] at hsub
  have hemp : visitBoundary G r ψ.toFinset \ (ψ'.map Subtype.val).toFinset = ∅ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hx
    have hxr : x ∈ enabledReach G r ψ v := hcov hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨x, hxr⟩, mem_of_isVisit hψ' ⟨x, hxr⟩, rfl⟩)
  rw [hemp] at hsub
  exact Finset.subset_empty.mp hsub

/-- Theorem 9 (Bilardi-De Stefani 2022 / arXiv Theorem 13): for EVERY DAG `G` with maximum
out-degree `d_out` and topological depth `ℓ`, and EVERY visit rule `r ∈ R(G)`, there exists an
`r`-visit `ψ` with `b_r(ψ) ≤ (d_out - 1) * ℓ + 1` (and `0` when `ℓ = 0`). -/
theorem bd22_thm9_general_depth_upper_bound_exists :
    ∀ (ℓ : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (r : VisitRule G),
      G.dagDepth ≤ ℓ →
      ∃ ψ : List V, IsVisit G r ψ ∧
        seqBoundaryComplexity G r ψ ≤ (G.maxOutDeg - 1) * ℓ + 1 := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro V _ _ G r hℓ
      have h0 : G.dagDepth = 0 := Nat.eq_zero_of_le_zero hℓ
      have hno := G.dagDepth_eq_zero_iff.mp h0
      have hd0 : G.maxOutDeg = 0 := G.maxOutDeg_eq_zero_iff.mpr hno
      obtain ⟨ψ, hψ, hEq⟩ := exists_optimal_visit G r
      rw [boundaryComplexity_eq_zero_of_maxOutDeg_zero hd0 r] at hEq
      exact ⟨ψ, hψ, by omega⟩
  | succ ℓ ih =>
      intro V _ _ G r hℓ
      -- Build a full `r`-visit iteratively maintaining `visitBoundary G r ψ₀.toFinset = ∅`.
      have hloop : ∀ (rem : ℕ) (ψ₀ : List V),
          IsVisitSeq G r ψ₀ →
          visitBoundary G r ψ₀.toFinset = ∅ →
          seqBoundaryComplexity G r ψ₀ ≤ (G.maxOutDeg - 1) * (ℓ + 1) + 1 →
          Fintype.card V - ψ₀.length ≤ rem →
          ∃ ψ : List V, IsVisit G r ψ ∧
            seqBoundaryComplexity G r ψ ≤ (G.maxOutDeg - 1) * (ℓ + 1) + 1 := by
        intro rem
        induction rem with
        | zero =>
            intro ψ₀ hψ₀ _ hb hrem
            have hle : ψ₀.length ≤ Fintype.card V := by
              rw [← List.toFinset_card_of_nodup hψ₀.1]
              exact Finset.card_le_univ _
            exact ⟨ψ₀, ⟨hψ₀, by omega⟩, hb⟩
        | succ rem ihrem =>
            intro ψ₀ hψ₀ hB0 hb hrem
            by_cases hdone : ψ₀.length = Fintype.card V
            · exact ⟨ψ₀, ⟨hψ₀, hdone⟩, hb⟩
            · have hle : ψ₀.length ≤ Fintype.card V := by
                rw [← List.toFinset_card_of_nodup hψ₀.1]
                exact Finset.card_le_univ _
              let U : Finset V := Finset.univ \ ψ₀.toFinset
              have hU_ne : U.Nonempty := by
                rw [← Finset.card_pos]
                have hcard : U.card = Fintype.card V - ψ₀.length := by
                  simp only [U, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                    List.toFinset_card_of_nodup hψ₀.1]
                omega
              -- Choose `v ∈ { u ∈ U | ∅ ∈ r.enablers u }` of MAXIMUM `G.rank`.
              let Z : Finset V := U.filter fun u => ∅ ∈ r.enablers u
              have hZ_ne : Z.Nonempty := by
                obtain ⟨umin, huminU, hmin⟩ := G.exists_min_rank_mem hU_ne
                have humin_not : umin ∉ ψ₀.toFinset := (Finset.mem_sdiff.mp huminU).2
                have hpre_sub : G.pre umin ⊆ ψ₀.toFinset := by
                  intro p hp
                  by_contra hpnot
                  have hpU : p ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩
                  have hlt := G.acyclic p umin ((G.mem_pre p umin).mp hp)
                  have := hmin p hpU
                  omega
                obtain ⟨Q, hQ⟩ := r.nonempty umin
                have hQ0 : Q = ∅ := by
                  by_contra hne
                  have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
                  have hmem : umin ∈ visitBoundary G r ψ₀.toFinset :=
                    (mem_visitBoundary G r ψ₀.toFinset umin).mpr
                      ⟨humin_not, ⟨Q, hQ, hQne, Finset.Subset.trans (r.subset_pre umin Q hQ) hpre_sub⟩⟩
                  rw [hB0] at hmem
                  exact Finset.notMem_empty umin hmem
                subst hQ0
                exact ⟨umin, Finset.mem_filter.mpr ⟨huminU, hQ⟩⟩
              obtain ⟨v, hvZ, hvmax⟩ := G.exists_max_rank_mem hZ_ne
              have hvU : v ∈ U := (Finset.mem_filter.mp hvZ).1
              have hv_notψ : v ∉ ψ₀ := fun h => (Finset.mem_sdiff.mp hvU).2 (List.mem_toFinset.mpr h)
              have hv_en0 : ∅ ∈ r.enablers v := (Finset.mem_filter.mp hvZ).2
              let ψ₁ := ψ₀ ++ [v]
              have hψ₁ : IsVisitSeq G r ψ₁ :=
                isVisitSeq_append_singleton hψ₀ hv_notψ ⟨∅, hv_en0, Finset.empty_subset _⟩
              -- Every vertex in `B_r(ψ₁)` is a direct successor of `v`!
              have hB1_sub_suc : visitBoundary G r ψ₁.toFinset ⊆ G.suc v := by
                intro w hw
                rw [mem_visitBoundary] at hw
                rcases hw with ⟨hw_not1, ⟨Q, hQ, hQne, hQsub⟩⟩
                have hw_not0 : w ∉ ψ₀.toFinset := fun h =>
                  hw_not1 (by simp [ψ₁, h])
                have hvQ : v ∈ Q := by
                  by_contra hvnot
                  have hQ0 : Q ⊆ ψ₀.toFinset := by
                    intro x hx
                    have hx1 := hQsub hx
                    simp only [ψ₁, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx1
                    rcases hx1 with h1 | rfl
                    · exact h1
                    · exact absurd hx hvnot
                  have hmem : w ∈ visitBoundary G r ψ₀.toFinset :=
                    (mem_visitBoundary G r ψ₀.toFinset w).mpr ⟨hw_not0, ⟨Q, hQ, hQne, hQ0⟩⟩
                  rw [hB0] at hmem
                  exact Finset.notMem_empty w hmem
                exact (G.mem_suc v w).mpr ((G.mem_pre v w).mp (r.subset_pre w Q hQ hvQ))
              by_cases hB1_emp : visitBoundary G r ψ₁.toFinset = ∅
              · have hb1 : seqBoundaryComplexity G r ψ₁ ≤ (G.maxOutDeg - 1) * (ℓ + 1) + 1 := by
                  rw [seqBoundaryComplexity_le_iff]
                  intro i hi
                  by_cases hil : i ≤ ψ₀.length
                  · rw [List.take_append_of_le_length hil]
                    exact le_trans (card_visitBoundary_take_le G r ψ₀ hil) hb
                  · have hlen1 : ψ₁.length = ψ₀.length + 1 := by simp [ψ₁]
                    have hiEq : i = ψ₁.length := by omega
                    rw [hiEq, List.take_length, hB1_emp]
                    simp
                exact ihrem ψ₁ hψ₁ hB1_emp hb1 (by simp [ψ₁]; omega)
              · -- `B_r(ψ₁)` is nonempty, so `v` has a successor (`d_out ≥ 1`) and `B_r(ψ₁) ⊆ enabledReach G r ψ₁ v`.
                obtain ⟨w_ex, hw_ex⟩ := Finset.nonempty_iff_ne_empty.mpr hB1_emp
                have hd_pos : 1 ≤ G.maxOutDeg := by
                  have h1 : 1 ≤ (G.suc v).card :=
                    Finset.card_pos.mpr ⟨w_ex, hB1_sub_suc hw_ex⟩
                  exact le_trans h1 (G.card_suc_le_maxOutDeg v)
                have hB1_card : (visitBoundary G r ψ₁.toFinset).card ≤ G.maxOutDeg :=
                  le_trans (Finset.card_le_card hB1_sub_suc) (G.card_suc_le_maxOutDeg v)
                have hB1_sub_reach : visitBoundary G r ψ₁.toFinset ⊆ enabledReach G r ψ₁ v := by
                  intro w hw
                  have hvw : G.edge v w = true := (G.mem_suc v w).mp (hB1_sub_suc hw)
                  rw [mem_visitBoundary] at hw
                  refine (mem_enabledReach G r ψ₁ v w).mpr ⟨[w], ?_, List.mem_singleton_self w, ?_⟩
                  · simp [VisitDAG.mem_properDes, G.properReach_of_edge hvw]
                  · apply isVisitSeq_append_singleton hψ₁
                    · exact fun h => hw.1 (List.mem_toFinset.mpr h)
                    · rcases hw.2 with ⟨Q, hQ, _, hQsub⟩
                      exact ⟨Q, hQ, hQsub⟩
                -- Apply outer IH to `G' = G.induce (enabledReach G r ψ₁ v)` (depth `≤ ℓ`).
                let V' := enabledReach G r ψ₁ v
                let G' := G.induce V'
                let r' := inducedRule G r ψ₁ v
                have hG'_depth : G'.dagDepth ≤ ℓ := by
                  have h1 : G'.dagDepth ≤ G.dagDepth - 1 :=
                    G.induce_properDes_dagDepth_le v (enabledReach_subset_properDes G r ψ₁ v)
                  omega
                have hG'_deg : G'.maxOutDeg ≤ G.maxOutDeg := G.induce_maxOutDeg_le V'
                obtain ⟨ψ', hψ'_vis, hψ'_b⟩ := ih G' r' hG'_depth
                have hψ'_b' : seqBoundaryComplexity G' r' ψ' ≤ (G.maxOutDeg - 1) * ℓ + 1 :=
                  le_trans hψ'_b (Nat.add_le_add_right
                    (Nat.mul_le_mul_right ℓ (Nat.sub_le_sub_right hG'_deg 1)) 1)
                let ψ₂ := ψ₁ ++ ψ'.map Subtype.val
                have hψ₂ : IsVisitSeq G r ψ₂ := bd22_lem8_append_isVisitSeq G r hψ₁ v hψ'_vis.1
                have hB2_emp : visitBoundary G r ψ₂.toFinset = ∅ :=
                  bd22_lem8_boundary_empty_after_visit G r hψ₁ v hψ'_vis hB1_sub_reach
                -- Crucial step: `w₀ := ψ'[0]` is in `B_r(ψ₁)` (by max-rank choice of `v`!),
                -- so for every `1 ≤ j ≤ ψ'.length`, `|B_r(ψ₁) \ (ψ'.take j)| ≤ d_out - 1`.
                have hψ'_pos : 0 < ψ'.length := by
                  rw [hψ'_vis.2]
                  exact Fintype.card_pos_iff.mpr ⟨⟨w_ex, hB1_sub_reach hw_ex⟩⟩
                let w₀ := ψ'.get ⟨0, hψ'_pos⟩
                have hw₀_B1 : w₀.1 ∈ visitBoundary G r ψ₁.toFinset := by
                  have hstep0 := hψ'_vis.1.2 0 hψ'_pos
                  simp only [List.take_zero, List.toFinset_nil] at hstep0
                  rcases hstep0 with ⟨Q', hQ', hQ'sub⟩
                  have hQ'0 : Q' = ∅ := Finset.subset_empty.mp hQ'sub
                  subst hQ'0
                  rcases (mem_inducedRule_iff G r ψ₁ v w₀ ∅).mp hQ' with ⟨Q, hQ, _, hImg⟩
                  have hQsub1 : Q ⊆ ψ₁.toFinset := by
                    rw [Finset.image_empty] at hImg
                    exact Finset.sdiff_eq_empty_iff_subset.mp hImg.symm
                  have hw₀_not1 : w₀.1 ∉ ψ₁.toFinset :=
                    Finset.disjoint_right.mp (enabledReach_disjoint G r ψ₁ v) w₀.2
                  have hw₀_not0 : w₀.1 ∉ ψ₀.toFinset := fun h => hw₀_not1 (by simp [ψ₁, h])
                  have hQne : Q.Nonempty := by
                    by_contra h0
                    have hQ0 : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
                    subst hQ0
                    have hw₀Z : w₀.1 ∈ Z :=
                      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₀_not0⟩, hQ⟩
                    have hle_rank := hvmax w₀.1 hw₀Z
                    have hlt_rank := G.properReach_rank_lt
                      ((G.mem_properDes v w₀.1).mp (enabledReach_subset_properDes G r ψ₁ v w₀.2))
                    omega
                  exact (mem_visitBoundary G r ψ₁.toFinset w₀.1).mpr ⟨hw₀_not1, ⟨Q, hQ, hQne, hQsub1⟩⟩
                have hb2 : seqBoundaryComplexity G r ψ₂ ≤ (G.maxOutDeg - 1) * (ℓ + 1) + 1 := by
                  rw [seqBoundaryComplexity_le_iff]
                  intro i hi
                  by_cases hi0 : i ≤ ψ₀.length
                  · have htk : ψ₂.take i = ψ₀.take i := by
                      simp only [ψ₂, ψ₁, List.append_assoc]
                      exact List.take_append_of_le_length hi0
                    rw [htk]
                    exact le_trans (card_visitBoundary_take_le G r ψ₀ hi0) hb
                  · by_cases hi1 : i = ψ₁.length
                    · have htk : ψ₂.take i = ψ₁ := by
                        rw [hi1]; exact List.take_left
                      rw [htk]
                      have hd_bound : G.maxOutDeg ≤ (G.maxOutDeg - 1) * (ℓ + 1) + 1 := by
                        have : (G.maxOutDeg - 1) * 1 ≤ (G.maxOutDeg - 1) * (ℓ + 1) :=
                          Nat.mul_le_mul_left _ (Nat.succ_pos ℓ)
                        omega
                      exact le_trans hB1_card hd_bound
                    · have hgt : ψ₁.length < i := by
                        simp only [ψ₁, List.length_append, List.length_singleton] at hi1 ⊢
                        omega
                      let j := i - ψ₁.length
                      have hj1 : 1 ≤ j := by omega
                      have hjle : j ≤ ψ'.length := by
                        simp only [ψ₂, List.length_append, List.length_map] at hi
                        omega
                      have htk : ψ₂.take i = ψ₁ ++ (ψ'.map Subtype.val).take j := by
                        simp only [ψ₂, List.take_append, List.take_of_length_le (Nat.le_of_lt hgt), j]
                      rw [htk]
                      have hsub := bd22_lem8_boundary_subset G r hψ₁ v hψ'_vis.1 j
                      have hw₀_in : w₀.1 ∈ ((ψ'.map Subtype.val).take j).toFinset := by
                        rw [List.mem_toFinset, ← List.map_take]
                        have h0lt : 0 < (ψ'.take j).length := by
                          rw [List.length_take]; omega
                        have h0mem : w₀ ∈ ψ'.take j := by
                          have hEq : (ψ'.take j)[0]'h0lt = w₀ := by
                            simp [w₀]
                          rw [← hEq]
                          exact List.getElem_mem h0lt
                        exact List.mem_map_of_mem h0mem
                      have hsdiff_card :
                          (visitBoundary G r ψ₁.toFinset \ ((ψ'.map Subtype.val).take j).toFinset).card ≤
                            G.maxOutDeg - 1 := by
                        have hsub_er : visitBoundary G r ψ₁.toFinset \ ((ψ'.map Subtype.val).take j).toFinset
                            ⊆ (visitBoundary G r ψ₁.toFinset).erase w₀.1 := by
                          intro x hx
                          rw [Finset.mem_sdiff] at hx
                          exact Finset.mem_erase.mpr ⟨fun hEq => hx.2 (hEq ▸ hw₀_in), hx.1⟩
                        calc (visitBoundary G r ψ₁.toFinset \ ((ψ'.map Subtype.val).take j).toFinset).card
                            ≤ ((visitBoundary G r ψ₁.toFinset).erase w₀.1).card :=
                              Finset.card_le_card hsub_er
                          _ = (visitBoundary G r ψ₁.toFinset).card - 1 :=
                              Finset.card_erase_of_mem hw₀_B1
                          _ ≤ G.maxOutDeg - 1 := Nat.sub_le_sub_right hB1_card 1
                      have hrec_card :
                          ((visitBoundary G' r' (ψ'.take j).toFinset).image Subtype.val).card ≤
                            (G.maxOutDeg - 1) * ℓ + 1 :=
                        le_trans Finset.card_image_le
                          (le_trans (card_visitBoundary_take_le G' r' ψ' hjle) hψ'_b')
                      have hcomb :
                          (visitBoundary G r (ψ₁ ++ (ψ'.map Subtype.val).take j).toFinset).card ≤
                            (visitBoundary G r ψ₁.toFinset \ ((ψ'.map Subtype.val).take j).toFinset).card +
                              ((visitBoundary G' r' (ψ'.take j).toFinset).image Subtype.val).card :=
                        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
                      have halg : (G.maxOutDeg - 1) + ((G.maxOutDeg - 1) * ℓ + 1) =
                          (G.maxOutDeg - 1) * (ℓ + 1) + 1 := by ring
                      omega
                exact ihrem ψ₂ hψ₂ hB2_emp hb2 (by
                  simp only [ψ₂, ψ₁, List.length_append, List.length_singleton, List.length_map]
                  omega)
      exact hloop (Fintype.card V) [] (isVisitSeq_nil G r) (by simp) (by simp) (by simp)

/-- Theorem 9 (Bilardi-De Stefani 2022 / arXiv Theorem 13) stated directly on
`boundaryComplexity G r`. -/
theorem bd22_thm9_general_depth_upper_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) (r : VisitRule G) :
    boundaryComplexity G r ≤ (G.maxOutDeg - 1) * G.dagDepth + 1 := by
  obtain ⟨ψ, hψ, hb⟩ := bd22_thm9_general_depth_upper_bound_exists G.dagDepth G r le_rfl
  exact boundaryComplexity_le hψ hb

end PNP.BD22DAGVisitBoundaryCore
