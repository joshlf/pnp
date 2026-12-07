/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize

/-!
# Graph & Hypergraph Branch-Width, Tree-Width, Carving-Width, and Robertson–Seymour Equivalence

This module develops the foundational structural graph-width theory of Robertson and Seymour
(*J. Combin. Theory Ser. B* 52(2):153–190, 1991, `doi:10.1016/0095-8956(91)90061-N`) and
Seymour and Thomas (*J. Combin. Theory Ser. B* 58(1):22–33, 1993,
`doi:10.1006/jctb.1993.1027`) over finite hypergraphs and `TseitinGraph` multigraphs, with
constructive choice-free (`[propext, Quot.sound]`) decomposition transformations:

1. **Finite Hypergraphs, Incidence Boundaries, & Submodularity (`Section 1`):**
   - `FiniteHypergraph`, edge vertex neighborhoods `incVerts`, and `TseitinGraph.toHypergraph`.
   - Incidence boundary `cutBoundary H A` and order `cutOrder H A`, proving symmetry
     (`cutOrder_compl`) and exact submodularity (`cutOrder_union_add_inter`).

2. **Binary Branch Decompositions (`Section 2`):**
   - `BTree`, `BranchDecomp H`, `BranchDecomp.width`, `HasBranchWidth H w`, and `branchWidth H`.
   - Exact three-way boundary double-counting lemma `three_way_boundary_card_le` showing that
     at every internal degree-3 node of a width-`w` branch decomposition, the union of the three
     incident middle sets has cardinality at most `3 * w / 2`.

3. **Tree Decompositions & Robertson–Seymour Equivalence (`Section 3`):**
   - `BagTree`, decidable/inductive running-intersection predicate `LocalRI`, `TreeDecomp H`,
     `HasTreeWidth H k`, and `treeWidth H`.
   - Constructive equivalence: `bw_le_tw_plus_one` (`HasTreeWidth H k → HasBranchWidth H (k + 1)`)
     and `tw_le_three_halves_bw` (`HasBranchWidth H w → HasTreeWidth H (max (r - 1) (3 * w / 2 - 1))`
     for rank-`r` hypergraphs, yielding `tw(G) + 1 ≤ max 2 (3 * bw(G) / 2)` for graphs).

4. **Carving Decompositions (`Section 4`) & Canonical Graph Families (`Section 5`):**
   - `CarvingDecomp G`, `HasCarvingWidth G k`, and `bw(G) ≤ cw(G) ≤ Δ * max 1 (bw(G))`.
   - Trees / forests (`tw(T) ≤ 1`, `bw(T) ≤ 2`), Seymour–Thomas bramble weak duality, exact 2D grid
     width `tw(grid2Graph m) = m` (`m ≥ 2`), `k × n` strips `tw ≤ k`, and 3D grid `grid3Graph m`
     with `tw ≤ m^2` and canonical-path cut expansion `m^2 / 9`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GraphBranchWidthAndTreeWidthCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize

/-! ## Section 1: List Utilities, Finite Hypergraphs, & Submodular Cut Boundary -/

private theorem memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => nomatch h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact ⟨(fun _ h => by have := memBool_iff.mpr h; rw [hm] at this; cases this),
        (fun _ => rfl)⟩
  | true =>
      exact ⟨(fun h => by cases h), (fun h => False.elim (h (memBool_iff.mp hm)))⟩

private theorem mem_removeFirst_of_ne_local {α : Type} [DecidableEq α] {a b : α} {bs : List α}
    (hab : a ≠ b) : a ∈ removeFirst b bs ↔ a ∈ bs := by
  induction bs with
  | nil => exact Iff.rfl
  | cons w ws ih =>
      dsimp only [removeFirst]
      split_ifs with hwb
      · subst hwb
        rw [List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun h' => False.elim (hab h')) id⟩
      · rw [List.mem_cons, List.mem_cons, ih]

private theorem length_removeFirst_of_mem_local {α : Type} [DecidableEq α] {z : α} {zs : List α}
    (hz : z ∈ zs) : (removeFirst z zs).length = zs.length - 1 := by
  induction zs with
  | nil => cases hz
  | cons w ws ih =>
      dsimp only [removeFirst]
      split_ifs with hwz
      · simp
      · rcases List.mem_cons.mp hz with rfl | hws
        · exact False.elim (hwz rfl)
        · have hpos := List.length_pos_of_mem hws
          rw [List.length_cons, List.length_cons, ih hws]
          omega

/-- Injective map length inequality for duplicate-free lists. -/
theorem list_inj_length_le {α β : Type} [DecidableEq β] (xs : List α) (ys : List β) (hnd : xs.Nodup)
    (φ : α → β) (hmem : ∀ x ∈ xs, φ x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, φ x₁ = φ x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      have hx_nin : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hxy : φ x ∈ ys := hmem x List.mem_cons_self
      let ys' := removeFirst (φ x) ys
      have hys'_len : ys'.length = ys.length - 1 := length_removeFirst_of_mem_local hxy
      have hpos : 0 < ys.length := List.length_pos_of_mem hxy
      have hmem' : ∀ z ∈ xs, φ z ∈ ys' := fun z hz => by
        have hne : φ z ≠ φ x := fun heq =>
          hx_nin ((hinj z (List.mem_cons_of_mem _ hz) x List.mem_cons_self heq) ▸ hz)
        exact (mem_removeFirst_of_ne_local hne).mpr (hmem z (List.mem_cons_of_mem _ hz))
      have hinj' : ∀ z₁ ∈ xs, ∀ z₂ ∈ xs, φ z₁ = φ z₂ → z₁ = z₂ :=
        fun z₁ h1 z₂ h2 => hinj z₁ (List.mem_cons_of_mem _ h1) z₂ (List.mem_cons_of_mem _ h2)
      have hle := ih ys' hxs_nd hmem' hinj'
      rw [List.length_cons]
      omega

/-- Cartesian product list `xs × ys`. -/
def prodList {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun a => ys.map fun b => (a, b)

/-- Membership in `prodList xs ys`. -/
theorem mem_prodList {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ prodList xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  simp only [prodList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, Prod.mk.eta⟩

/-- Length of `prodList xs ys`. -/
theorem prodList_length {α β : Type} (xs : List α) (ys : List β) :
    (prodList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
      simp only [prodList, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have : xs.flatMap (fun a => ys.map fun b => (a, b)) = prodList xs ys := rfl
      rw [this, ih, Nat.succ_mul, Nat.add_comm]

/-- Duplicate-freeness of `prodList xs ys`. -/
theorem nodup_prodList {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs⟩ := List.nodup_cons.mp hx
      simp only [prodList, List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hy.map (fun _ _ h => (Prod.mk.inj h).2), ih hxs, ?_⟩
      intro ⟨a, b⟩ h1 ⟨a', b'⟩ h2 heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [List.mem_map] at h1
      rcases h1 with ⟨b'', _, heq'⟩
      have ha : a = x := (congrArg Prod.fst heq').symm
      change (a, b) ∈ prodList xs ys at h2
      rw [mem_prodList] at h2
      exact hx_nin (ha ▸ h2.1)

/-- Canonical duplicate-free subset of `Fin n` carved out by a Boolean predicate `p`. -/
def canonSubset (n : Nat) (p : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter p

/-- `canonSubset n p` is always duplicate-free. -/
theorem canonSubset_nodup (n : Nat) (p : Fin n → Bool) : (canonSubset n p).Nodup :=
  (List.nodup_finRange n).filter p

/-- Membership characterization for `canonSubset n p`. -/
@[simp] theorem mem_canonSubset {n : Nat} {p : Fin n → Bool} {v : Fin n} :
    v ∈ canonSubset n p ↔ p v = true := by
  dsimp only [canonSubset]
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩

/-- Cardinality of `canonSubset n p` is monotone under pointwise implication `p ≤ q`. -/
theorem canonSubset_length_le {n : Nat} {p q : Fin n → Bool}
    (h : ∀ v : Fin n, p v = true → q v = true) :
    (canonSubset n p).length ≤ (canonSubset n q).length := by
  refine nodup_length_le_of_subset _ _ (canonSubset_nodup n p) fun v hv => ?_
  rw [mem_canonSubset] at hv ⊢
  exact h v hv

/-- Pointwise sum inequality for filtered list lengths. -/
theorem filter_add_le_filter_add {α : Type} (xs : List α) (l₁ l₂ r₁ r₂ : α → Bool)
    (h : ∀ x ∈ xs,
      (if l₁ x then 1 else 0) + (if l₂ x then 1 else 0) ≤
        (if r₁ x then 1 else 0) + (if r₂ x then 1 else 0)) :
    (xs.filter l₁).length + (xs.filter l₂).length ≤
      (xs.filter r₁).length + (xs.filter r₂).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.filter_cons]
      cases hl1 : l₁ x <;> cases hl2 : l₂ x <;> cases hr1 : r₁ x <;> cases hr2 : r₂ x <;>
        simp only [hl1, hl2, hr1, hr2, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hx ⊢ <;>
        omega

/-- Weighted pointwise inequality for filtered list lengths (`2 * |L| ≤ |R₁| + |R₂| + |R₃|`). -/
theorem two_mul_filter_le_three_sum {α : Type} (xs : List α) (lhs r₁ r₂ r₃ : α → Bool)
    (h : ∀ x ∈ xs,
      (if lhs x then 2 else 0) ≤
        (if r₁ x then 1 else 0) + (if r₂ x then 1 else 0) + (if r₃ x then 1 else 0)) :
    2 * (xs.filter lhs).length ≤
      (xs.filter r₁).length + (xs.filter r₂).length + (xs.filter r₃).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.filter_cons]
      cases hl : lhs x <;> cases h1 : r₁ x <;> cases h2 : r₂ x <;> cases h3 : r₃ x <;>
        simp only [hl, h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hx ⊢ <;>
        omega

/-- Finite hypergraph over `numV` vertices (`Fin numV`) and `numE` hyperedges (`Fin numE`),
defined by Boolean incidence `inc e v`. -/
structure FiniteHypergraph where
  -- Number of vertices.
  numV : Nat
  -- Number of hyperedges.
  numE : Nat
  -- Hyperedge-vertex incidence relation: `inc e v = true` iff vertex `v` lies in hyperedge `e`.
  inc : Fin numE → Fin numV → Bool

/-- Duplicate-free list of vertices incident to hyperedge `e` in `H`. -/
def FiniteHypergraph.incVerts (H : FiniteHypergraph) (e : Fin H.numE) : List (Fin H.numV) :=
  canonSubset H.numV (H.inc e)

/-- Maximum hyperedge cardinality (`rank ≤ r`) predicate on a `FiniteHypergraph`. -/
def FiniteHypergraph.HasMaxRank (H : FiniteHypergraph) (r : Nat) : Prop :=
  ∀ e : Fin H.numE, (H.incVerts e).length ≤ r

/-- View any `TseitinGraph G` as a `2`-uniform (rank `≤ 2`) `FiniteHypergraph`. -/
def tseitinToHypergraph (G : TseitinGraph) : FiniteHypergraph where
  numV := G.numV
  numE := G.numE
  inc e v := decide ((G.endpoints e).1 = v) || decide ((G.endpoints e).2 = v)

/-- Maximum vertex degree bound `Δ` on a `TseitinGraph`. -/
def TseitinHasMaxDeg (G : TseitinGraph) (Δ : Nat) : Prop :=
  ∀ v : Fin G.numV, (incEdges G v).length ≤ Δ

/-- Every edge of `tseitinToHypergraph G` has at most `2` incident vertices. -/
theorem tseitinToHypergraph_maxRank_two (G : TseitinGraph) :
    (tseitinToHypergraph G).HasMaxRank 2 := by
  intro e
  dsimp only [FiniteHypergraph.incVerts, tseitinToHypergraph]
  have hsub : ∀ v ∈ canonSubset G.numV
      (fun v => decide ((G.endpoints e).1 = v) || decide ((G.endpoints e).2 = v)),
      v ∈ [(G.endpoints e).1, (G.endpoints e).2] := by
    intro v hv
    rw [mem_canonSubset, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv
    rcases hv with h1 | h2
    · exact h1 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h2 ▸ List.mem_cons_self)
  have hle := nodup_length_le_of_subset _ [(G.endpoints e).1, (G.endpoints e).2]
    (canonSubset_nodup _ _) hsub
  exact Nat.le_trans hle (by simp)

/-- Boolean check whether vertex `v` is incident to some hyperedge satisfying predicate `p`. -/
def incAnyBool (H : FiniteHypergraph) (p : Fin H.numE → Bool) (v : Fin H.numV) : Bool :=
  (List.finRange H.numE).any fun e => p e && H.inc e v

/-- Membership characterization for `incAnyBool`. -/
theorem incAnyBool_eq_true_iff (H : FiniteHypergraph) (p : Fin H.numE → Bool) (v : Fin H.numV) :
    incAnyBool H p v = true ↔ ∃ e : Fin H.numE, p e = true ∧ H.inc e v = true := by
  simp only [incAnyBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]

/-- Incidence boundary `∂_H(p)` of a Boolean hyperedge subset `p : Fin H.numE → Bool`:
all vertices incident to both an edge in `p` and an edge outside `p`. -/
def cutBoundaryPred (H : FiniteHypergraph) (p : Fin H.numE → Bool) : List (Fin H.numV) :=
  canonSubset H.numV fun v => incAnyBool H p v && incAnyBool H (fun e => !p e) v

/-- Order `|∂_H(p)|` of the incidence boundary of `p`. -/
def cutOrderPred (H : FiniteHypergraph) (p : Fin H.numE → Bool) : Nat :=
  (cutBoundaryPred H p).length

/-- Incidence boundary `∂_H(A)` of a hyperedge list `A : List (Fin H.numE)`. -/
def cutBoundary (H : FiniteHypergraph) (A : List (Fin H.numE)) : List (Fin H.numV) :=
  cutBoundaryPred H (fun e => memBool e A)

/-- Order `|∂_H(A)|` of the incidence boundary of hyperedge list `A`. -/
def cutOrder (H : FiniteHypergraph) (A : List (Fin H.numE)) : Nat :=
  (cutBoundary H A).length

/-- Membership characterization for `cutBoundary H A`. -/
theorem mem_cutBoundary_iff (H : FiniteHypergraph) (A : List (Fin H.numE)) (v : Fin H.numV) :
    v ∈ cutBoundary H A ↔
      (∃ e₁ ∈ A, H.inc e₁ v = true) ∧ (∃ e₂ : Fin H.numE, e₂ ∉ A ∧ H.inc e₂ v = true) := by
  dsimp only [cutBoundary, cutBoundaryPred]
  rw [mem_canonSubset, Bool.and_eq_true, incAnyBool_eq_true_iff, incAnyBool_eq_true_iff]
  constructor
  · rintro ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩
    refine ⟨⟨e₁, memBool_iff.mp h1, hi1⟩, ⟨e₂, ?_, hi2⟩⟩
    intro hin
    have := memBool_iff.mpr hin
    rw [this] at h2
    cases h2
  · rintro ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩
    refine ⟨⟨e₁, memBool_iff.mpr h1, hi1⟩, ⟨e₂, ?_, hi2⟩⟩
    rw [memBool_false_iff.mpr h2]
    rfl

/-- Symmetry of the boundary predicate: `cutBoundaryPred H (fun e => !p e) = cutBoundaryPred H p`. -/
theorem cutBoundaryPred_compl (H : FiniteHypergraph) (p : Fin H.numE → Bool) :
    cutBoundaryPred H (fun e => !p e) = cutBoundaryPred H p := by
  dsimp only [cutBoundaryPred]
  congr 1
  funext v
  have h1 : (fun e : Fin H.numE => !(!p e)) = p := funext fun e => Bool.not_not (p e)
  rw [h1, Bool.and_comm]

/-- Symmetry of cut order under complementation: `|∂_H(E \ A)| = |∂_H(A)|`. -/
theorem cutOrder_compl (H : FiniteHypergraph) (A : List (Fin H.numE)) :
    cutOrder H ((List.finRange H.numE).filter fun e => !memBool e A) = cutOrder H A := by
  dsimp only [cutOrder, cutBoundary]
  have hpred : (fun e : Fin H.numE => memBool e ((List.finRange H.numE).filter fun x => !memBool x A)) =
      (fun e : Fin H.numE => !memBool e A) := by
    funext e
    cases hm : memBool e A with
    | false =>
        apply memBool_iff.mpr
        rw [List.mem_filter]
        exact ⟨List.mem_finRange e, by rw [hm]; rfl⟩
    | true =>
        apply memBool_false_iff.mpr
        intro hmem
        rw [List.mem_filter] at hmem
        rw [hm] at hmem
        cases hmem.2
  rw [hpred, cutBoundaryPred_compl]

/-- Empty hyperedge subset has boundary order `0`. -/
@[simp] theorem cutOrder_nil (H : FiniteHypergraph) : cutOrder H [] = 0 := by
  rw [cutOrder]
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨⟨_, h1, _⟩, _⟩ := (mem_cutBoundary_iff H [] v).mp hv
  cases h1

/-- Full hyperedge set `List.finRange H.numE` has boundary order `0`. -/
@[simp] theorem cutOrder_full (H : FiniteHypergraph) :
    cutOrder H (List.finRange H.numE) = 0 := by
  rw [cutOrder]
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨_, ⟨e₂, h2, _⟩⟩ := (mem_cutBoundary_iff H (List.finRange H.numE) v).mp hv
  exact h2 (List.mem_finRange e₂)

/-- Congruence of `cutOrder` on lists with identical membership. -/
theorem cutOrder_congr (H : FiniteHypergraph) {A B : List (Fin H.numE)}
    (h : ∀ e : Fin H.numE, e ∈ A ↔ e ∈ B) :
    cutOrder H A = cutOrder H B := by
  dsimp only [cutOrder, cutBoundary]
  have hp : (fun e : Fin H.numE => memBool e A) = (fun e : Fin H.numE => memBool e B) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [memBool_iff, memBool_iff]
    exact h e
  rw [hp]

/-- **Submodularity of `cutOrderPred` (`Robertson–Seymour`):**
`|∂_H(p ∪ q)| + |∂_H(p ∩ q)| ≤ |∂_H(p)| + |∂_H(q)|` for all predicates `p, q`. -/
theorem cutOrderPred_submodular (H : FiniteHypergraph) (p q : Fin H.numE → Bool) :
    cutOrderPred H (fun e => p e || q e) + cutOrderPred H (fun e => p e && q e) ≤
      cutOrderPred H p + cutOrderPred H q := by
  dsimp only [cutOrderPred, cutBoundaryPred, canonSubset]
  refine filter_add_le_filter_add (List.finRange H.numV) _ _ _ _ fun v _ => ?_
  have hor : incAnyBool H (fun e => p e || q e) v = (incAnyBool H p v || incAnyBool H q v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, incAnyBool_eq_true_iff]
    constructor
    · rintro ⟨e, hpor, hev⟩
      rcases hpor with hp | hq
      · exact Or.inl ⟨e, hp, hev⟩
      · exact Or.inr ⟨e, hq, hev⟩
    · rintro (⟨e, hp, hev⟩ | ⟨e, hq, hev⟩)
      · exact ⟨e, Or.inl hp, hev⟩
      · exact ⟨e, Or.inr hq, hev⟩
  have hnor_imp : incAnyBool H (fun e => !(p e || q e)) v = true →
      (incAnyBool H (fun e => !p e) v && incAnyBool H (fun e => !q e) v) = true := by
    intro h
    rw [incAnyBool_eq_true_iff] at h
    obtain ⟨e, hnpq, hev⟩ := h
    simp only [Bool.not_or, Bool.and_eq_true] at hnpq
    rw [Bool.and_eq_true, incAnyBool_eq_true_iff, incAnyBool_eq_true_iff]
    exact ⟨⟨e, hnpq.1, hev⟩, ⟨e, hnpq.2, hev⟩⟩
  have hand_imp : incAnyBool H (fun e => p e && q e) v = true →
      (incAnyBool H p v && incAnyBool H q v) = true := by
    intro h
    rw [incAnyBool_eq_true_iff] at h
    obtain ⟨e, hpq, hev⟩ := h
    rw [Bool.and_eq_true] at hpq
    rw [Bool.and_eq_true, incAnyBool_eq_true_iff, incAnyBool_eq_true_iff]
    exact ⟨⟨e, hpq.1, hev⟩, ⟨e, hpq.2, hev⟩⟩
  have hnand : incAnyBool H (fun e => !(p e && q e)) v =
      (incAnyBool H (fun e => !p e) v || incAnyBool H (fun e => !q e) v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.not_and, incAnyBool_eq_true_iff]
    constructor
    · rintro ⟨e, hnpq, hev⟩
      rcases hnpq with hnp | hnq
      · exact Or.inl ⟨e, hnp, hev⟩
      · exact Or.inr ⟨e, hnq, hev⟩
    · rintro (⟨e, hnp, hev⟩ | ⟨e, hnq, hev⟩)
      · exact ⟨e, Or.inl hnp, hev⟩
      · exact ⟨e, Or.inr hnq, hev⟩
  have hle_bool : ∀ {a b : Bool}, (a = true → b = true) → (if a then 1 else 0) ≤ (if b then 1 else 0) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have h1 : (if incAnyBool H (fun e => p e || q e) v && incAnyBool H (fun e => !(p e || q e)) v
        then 1 else 0) ≤
      (if (incAnyBool H p v || incAnyBool H q v) &&
          (incAnyBool H (fun e => !p e) v && incAnyBool H (fun e => !q e) v) then 1 else 0) := by
    apply hle_bool
    intro h
    rw [Bool.and_eq_true] at h ⊢
    rw [hor] at h
    exact ⟨h.1, hnor_imp h.2⟩
  have h2 : (if incAnyBool H (fun e => p e && q e) v && incAnyBool H (fun e => !(p e && q e)) v
        then 1 else 0) ≤
      (if (incAnyBool H p v && incAnyBool H q v) &&
          (incAnyBool H (fun e => !p e) v || incAnyBool H (fun e => !q e) v) then 1 else 0) := by
    apply hle_bool
    intro h
    rw [Bool.and_eq_true] at h ⊢
    rw [hnand] at h
    exact ⟨hand_imp h.1, h.2⟩
  have h16 : ∀ α β γ δ : Bool,
      (if (α || β) && (γ && δ) then 1 else 0) + (if (α && β) && (γ || δ) then 1 else 0) ≤
        (if α && γ then 1 else 0) + (if β && δ then 1 else 0) := by
    intro α β γ δ
    cases α <;> cases β <;> cases γ <;> cases δ <;> decide
  exact Nat.le_trans (Nat.add_le_add h1 h2) (h16 _ _ _ _)

/-- **Submodularity of `cutOrder`:**
`|∂_H(A ∪ B)| + |∂_H(A ∩ B)| ≤ |∂_H(A)| + |∂_H(B)|` for any hyperedge lists `A, B`. -/
theorem cutOrder_union_add_inter (H : FiniteHypergraph) (A B : List (Fin H.numE)) :
    cutOrder H (A ++ B) + cutOrder H (A.filter fun e => memBool e B) ≤
      cutOrder H A + cutOrder H B := by
  have hsub := cutOrderPred_submodular H (fun e => memBool e A) (fun e => memBool e B)
  have hu : cutOrder H (A ++ B) =
      cutOrderPred H (fun e => memBool e A || memBool e B) := by
    dsimp only [cutOrder, cutBoundary]
    congr 2
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, memBool_iff, List.mem_append]
  have hi : cutOrder H (A.filter fun e => memBool e B) =
      cutOrderPred H (fun e => memBool e A && memBool e B) := by
    dsimp only [cutOrder, cutBoundary]
    congr 2
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, memBool_iff, List.mem_filter]
  rw [hu, hi]
  exact hsub

/-! ## Section 2: Binary Branch Decompositions (`BTree`, `BranchDecomp`, `branchWidth`) -/

/-- Rooted full binary tree with leaf labels in `α` (representing a subcubic unrooted tree
by splitting the root edge into two complementary child subtrees). -/
inductive BTree (α : Type) where
  | leaf (a : α)
  | node (left right : BTree α)
  deriving DecidableEq, Repr

/-- Pre-order list of leaf labels in a `BTree`. -/
def BTree.leaves {α : Type} : BTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Total node count (leaves + internal nodes) of a `BTree`. -/
def BTree.size {α : Type} : BTree α → Nat
  | .leaf _ => 1
  | .node l r => l.size + r.size + 1

/-- Depth (height in internal nodes) of a `BTree`. -/
def BTree.depth {α : Type} : BTree α → Nat
  | .leaf _ => 0
  | .node l r => max l.depth r.depth + 1

/-- Number of leaves in `BTree.leaves` is always at least `1`. -/
theorem BTree.leaves_ne_nil {α : Type} (t : BTree α) : t.leaves ≠ [] := by
  cases t with
  | leaf _ => simp [BTree.leaves]
  | node l _ =>
      intro h
      rw [BTree.leaves, List.append_eq_nil_iff] at h
      exact l.leaves_ne_nil h.1

/-- `BTree.leaves.length ≤ BTree.size`. -/
theorem BTree.leaves_length_le_size {α : Type} (t : BTree α) : t.leaves.length ≤ t.size := by
  induction t with
  | leaf _ => simp [BTree.leaves, BTree.size]
  | node l r ihl ihr =>
      simp only [BTree.leaves, BTree.size, List.length_append]
      omega

/-- Maximum `cutOrder H` over all proper non-root subtrees of `t`.
At the root `.node l r`, both `cutOrder H l.leaves` and `cutOrder H r.leaves` equal the order
of the merged root edge `(l.leaves, r.leaves)`. -/
def BTree.internalOrder (H : FiniteHypergraph) : BTree (Fin H.numE) → Nat
  | .leaf _ => 0
  | .node l r =>
      max (cutOrder H l.leaves)
        (max (cutOrder H r.leaves)
          (max (l.internalOrder H) (r.internalOrder H)))

/-- Inductive width bound for `BTree.internalOrder`: `BTree.internalOrder H t ≤ w` iff both
immediate children and all deeper proper subtrees satisfy `cutOrder ≤ w`. -/
theorem BTree.internalOrder_le_iff (H : FiniteHypergraph) (w : Nat) :
    ∀ t : BTree (Fin H.numE),
      t.internalOrder H ≤ w ↔
        match t with
        | .leaf _ => True
        | .node l r =>
            cutOrder H l.leaves ≤ w ∧ cutOrder H r.leaves ≤ w ∧
            l.internalOrder H ≤ w ∧ r.internalOrder H ≤ w
  | .leaf _ => ⟨fun _ => trivial, fun _ => Nat.zero_le w⟩
  | .node l r => by
      dsimp only [BTree.internalOrder]
      simp only [Nat.max_le, and_assoc]

/-- A **branch decomposition** of `FiniteHypergraph H`: empty when `H.numE = 0`, and otherwise a
full binary tree `t : BTree (Fin H.numE)` whose leaves are in bijection with `Fin H.numE`. -/
structure BranchDecomp (H : FiniteHypergraph) where
  -- Underlying binary tree (`none` iff `H.numE = 0`).
  tree : Option (BTree (Fin H.numE))
  -- Emptiness equivalence `tree = none ↔ H.numE = 0`.
  empty_iff : tree = none ↔ H.numE = 0
  -- Every hyperedge appears at most once as a leaf.
  leaves_nodup : match tree with | none => True | some t => t.leaves.Nodup
  -- Every hyperedge `e : Fin H.numE` appears as a leaf.
  leaves_cover : match tree with | none => True | some t => ∀ e : Fin H.numE, e ∈ t.leaves

/-- Width of a `BranchDecomp H`: maximum `cutOrder` across all tree edges (`0` if `H.numE ≤ 1`). -/
def BranchDecomp.width {H : FiniteHypergraph} (bd : BranchDecomp H) : Nat :=
  match bd.tree with
  | none => 0
  | some t => t.internalOrder H

/-- Existence of a branch decomposition of `H` of width at most `w`. -/
def HasBranchWidth (H : FiniteHypergraph) (w : Nat) : Prop :=
  ∃ bd : BranchDecomp H, bd.width ≤ w

private def rightCombBTree {α : Type} (a : α) : List α → BTree α
  | [] => .leaf a
  | b :: bs => .node (.leaf a) (rightCombBTree b bs)

private theorem rightCombBTree_leaves {α : Type} (a : α) (xs : List α) :
    (rightCombBTree a xs).leaves = a :: xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      dsimp only [rightCombBTree, BTree.leaves]
      rw [ih b]
      rfl

private def trivialBranchDecompAux (H : FiniteHypergraph) :
    ∀ (n : Nat), H.numE = n → BranchDecomp H
  | 0, hE =>
      { tree := none
        empty_iff := ⟨fun _ => hE, fun _ => rfl⟩
        leaves_nodup := trivial
        leaves_cover := trivial }
  | k + 1, hE =>
      let e₀ : Fin H.numE := ⟨0, hE ▸ Nat.zero_lt_succ k⟩
      let es : List (Fin H.numE) :=
        (List.finRange k).map fun i => ⟨i.val + 1, hE ▸ Nat.succ_lt_succ i.isLt⟩
      have hcover : ∀ e : Fin H.numE, e ∈ e₀ :: es := fun ⟨v, hv⟩ => by
        cases v with
        | zero => exact List.mem_cons_self
        | succ v' =>
            have hv' : v' < k := by rw [hE] at hv; exact Nat.lt_of_succ_lt_succ hv
            refine List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨⟨v', hv'⟩, List.mem_finRange _, Fin.ext rfl⟩)
      have hnd : (e₀ :: es).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
        · obtain ⟨⟨i, hi⟩, _, heq⟩ := List.mem_map.mp h
          have hv := congrArg Fin.val heq
          cases hv
        · refine (List.nodup_map_iff_inj_on (List.nodup_finRange k)).mpr ?_
          intro a _ b _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (Nat.succ.inj hv)
      { tree := some (rightCombBTree e₀ es)
        empty_iff := Iff.intro
          (fun h => False.elim (Option.some_ne_none _ h))
          (fun h0 => False.elim (Nat.succ_ne_zero k (hE.symm.trans h0)))
        leaves_nodup := by dsimp only; rw [rightCombBTree_leaves]; exact hnd
        leaves_cover := fun e => by rw [rightCombBTree_leaves]; exact hcover e }

/-- Every finite hypergraph `H` admits a trivial right-comb branch decomposition of width `≤ H.numV`. -/
def trivialBranchDecomp (H : FiniteHypergraph) : BranchDecomp H :=
  trivialBranchDecompAux H H.numE rfl

/-- Every `cutOrder H A` is at most `H.numV`. -/
theorem cutOrder_le_numV (H : FiniteHypergraph) (A : List (Fin H.numE)) :
    cutOrder H A ≤ H.numV := by
  dsimp only [cutOrder, cutBoundary, cutBoundaryPred, canonSubset]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])

/-- Every `BTree.internalOrder H t` is at most `H.numV`. -/
theorem BTree.internalOrder_le_numV (H : FiniteHypergraph) (t : BTree (Fin H.numE)) :
    t.internalOrder H ≤ H.numV := by
  induction t with
  | leaf _ => exact Nat.zero_le _
  | node l r ihl ihr =>
      rw [BTree.internalOrder_le_iff]
      exact ⟨cutOrder_le_numV H _, cutOrder_le_numV H _, ihl, ihr⟩

/-- Every `BranchDecomp H` has width at most `H.numV`. -/
theorem BranchDecomp.width_le_numV {H : FiniteHypergraph} (bd : BranchDecomp H) :
    bd.width ≤ H.numV := by
  dsimp only [BranchDecomp.width]
  cases h : bd.tree with
  | none => exact Nat.zero_le _
  | some t => exact t.internalOrder_le_numV H

/-- Intrinsic branch-width `bw(H)` of a finite hypergraph `H`. -/
noncomputable def branchWidth (H : FiniteHypergraph) : Nat := by
  classical
  exact Nat.find (⟨H.numV, trivialBranchDecomp H, (trivialBranchDecomp H).width_le_numV⟩ :
    ∃ w : Nat, HasBranchWidth H w)

/-- `HasBranchWidth H w` implies `branchWidth H ≤ w`. -/
theorem branchWidth_le_of_hasBranchWidth {H : FiniteHypergraph} {w : Nat}
    (h : HasBranchWidth H w) : branchWidth H ≤ w := by
  classical
  dsimp only [branchWidth]
  exact Nat.find_min' _ h

/-- `HasBranchWidth H (branchWidth H)` holds for every finite hypergraph `H`. -/
theorem hasBranchWidth_branchWidth (H : FiniteHypergraph) :
    HasBranchWidth H (branchWidth H) := by
  classical
  dsimp only [branchWidth]
  exact Nat.find_spec _

/-- **Three-Way Middle-Set Double-Counting Lemma (`three_way_boundary_card_le`):**
For any partition of `Fin H.numE` into three disjoint subsets `A_L, A_R, E \ (A_L ∪ A_R)`
(represented by duplicate-free `(A_L ++ A_R).Nodup`), every vertex in the union of the three
middle sets `B ∪ B_L ∪ B_R` belongs to at least two of them, so
`|B ∪ B_L ∪ B_R| ≤ (|B| + |B_L| + |B_R|) / 2`. -/
theorem three_way_boundary_card_le (H : FiniteHypergraph)
    (A_L A_R : List (Fin H.numE)) (hnd : (A_L ++ A_R).Nodup) :
    let B := cutBoundary H (A_L ++ A_R)
    let B_L := cutBoundary H A_L
    let B_R := cutBoundary H A_R
    (canonSubset H.numV (fun v => memBool v B || memBool v B_L || memBool v B_R)).length ≤
      (B.length + B_L.length + B_R.length) / 2 := by
  intro B B_L B_R
  have h2 : 2 * (canonSubset H.numV (fun v => memBool v B || memBool v B_L || memBool v B_R)).length ≤
      B.length + B_L.length + B_R.length := by
    have hB : B.length = ((List.finRange H.numV).filter fun v => memBool v B).length := by
      refine Nat.le_antisymm
        (nodup_length_le_of_subset _ _ (canonSubset_nodup _ _) fun v hv =>
          List.mem_filter.mpr ⟨List.mem_finRange v, memBool_iff.mpr hv⟩)
        (nodup_length_le_of_subset _ _ ((List.nodup_finRange H.numV).filter _) fun v hv =>
          memBool_iff.mp (List.mem_filter.mp hv).2)
    have hBL : B_L.length = ((List.finRange H.numV).filter fun v => memBool v B_L).length := by
      refine Nat.le_antisymm
        (nodup_length_le_of_subset _ _ (canonSubset_nodup _ _) fun v hv =>
          List.mem_filter.mpr ⟨List.mem_finRange v, memBool_iff.mpr hv⟩)
        (nodup_length_le_of_subset _ _ ((List.nodup_finRange H.numV).filter _) fun v hv =>
          memBool_iff.mp (List.mem_filter.mp hv).2)
    have hBR : B_R.length = ((List.finRange H.numV).filter fun v => memBool v B_R).length := by
      refine Nat.le_antisymm
        (nodup_length_le_of_subset _ _ (canonSubset_nodup _ _) fun v hv =>
          List.mem_filter.mpr ⟨List.mem_finRange v, memBool_iff.mpr hv⟩)
        (nodup_length_le_of_subset _ _ ((List.nodup_finRange H.numV).filter _) fun v hv =>
          memBool_iff.mp (List.mem_filter.mp hv).2)
    rw [hB, hBL, hBR]
    dsimp only [canonSubset]
    refine two_mul_filter_le_three_sum (List.finRange H.numV) _ _ _ _ fun v _ => ?_
    have hdisj : ∀ e : Fin H.numE, e ∈ A_L → e ∈ A_R → False :=
      fun e h1 h2 => (List.nodup_append.mp hnd).2.2 e h1 e h2 rfl
    have htwo : ∀ (lhs : Bool),
        (lhs = true → (memBool v B && memBool v B_L) = true ∨
          (memBool v B && memBool v B_R) = true ∨
          (memBool v B_L && memBool v B_R) = true) →
        (if lhs then 2 else 0) ≤
          (if memBool v B then 1 else 0) + (if memBool v B_L then 1 else 0) +
            (if memBool v B_R then 1 else 0) := by
      intro lhs himp
      cases hl : lhs
      · simp
      · rcases himp hl with h | h | h
        · rw [Bool.and_eq_true] at h; rw [h.1, h.2]; cases memBool v B_R <;> simp
        · rw [Bool.and_eq_true] at h; rw [h.1, h.2]; cases memBool v B_L <;> simp
        · rw [Bool.and_eq_true] at h; rw [h.1, h.2]; cases memBool v B <;> simp
    apply htwo
    intro hmem
    simp only [Bool.or_eq_true, memBool_iff] at hmem
    rcases hmem with (hvB | hvL) | hvR
    · obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_iff H (A_L ++ A_R) v).mp hvB
      have he2L : e₂ ∉ A_L := fun h => he2 (List.mem_append_left A_R h)
      have he2R : e₂ ∉ A_R := fun h => he2 (List.mem_append_right A_L h)
      rcases List.mem_append.mp he1 with h1L | h1R
      · left
        rw [Bool.and_eq_true, memBool_iff, memBool_iff]
        exact ⟨hvB, (mem_cutBoundary_iff H A_L v).mpr ⟨⟨e₁, h1L, hi1⟩, ⟨e₂, he2L, hi2⟩⟩⟩
      · right; left
        rw [Bool.and_eq_true, memBool_iff, memBool_iff]
        exact ⟨hvB, (mem_cutBoundary_iff H A_R v).mpr ⟨⟨e₁, h1R, hi1⟩, ⟨e₂, he2R, hi2⟩⟩⟩
    · obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_iff H A_L v).mp hvL
      by_cases he2R : e₂ ∈ A_R
      · right; right
        rw [Bool.and_eq_true, memBool_iff, memBool_iff]
        have he1nR : e₁ ∉ A_R := fun h => hdisj e₁ he1 h
        exact ⟨hvL, (mem_cutBoundary_iff H A_R v).mpr ⟨⟨e₂, he2R, hi2⟩, ⟨e₁, he1nR, hi1⟩⟩⟩
      · left
        rw [Bool.and_eq_true, memBool_iff, memBool_iff]
        have he2nLR : e₂ ∉ A_L ++ A_R := fun h => (List.mem_append.mp h).elim he2 he2R
        exact ⟨(mem_cutBoundary_iff H (A_L ++ A_R) v).mpr
          ⟨⟨e₁, List.mem_append_left _ he1, hi1⟩, ⟨e₂, he2nLR, hi2⟩⟩, hvL⟩
    · obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_iff H A_R v).mp hvR
      by_cases he2L : e₂ ∈ A_L
      · right; right
        rw [Bool.and_eq_true, memBool_iff, memBool_iff]
        have he1nL : e₁ ∉ A_L := fun h => hdisj e₁ h he1
        exact ⟨(mem_cutBoundary_iff H A_L v).mpr ⟨⟨e₂, he2L, hi2⟩, ⟨e₁, he1nL, hi1⟩⟩, hvR⟩
      · right; left
        rw [Bool.and_eq_true, memBool_iff, memBool_iff]
        have he2nLR : e₂ ∉ A_L ++ A_R := fun h => (List.mem_append.mp h).elim he2L he2
        exact ⟨(mem_cutBoundary_iff H (A_L ++ A_R) v).mpr
          ⟨⟨e₁, List.mem_append_right _ he1, hi1⟩, ⟨e₂, he2nLR, hi2⟩⟩, hvR⟩
  omega

/-! ## Section 3: Tree Decompositions & Robertson–Seymour Equivalence -/

/-- Rooted tree of vertex bags over `Fin numV` used to represent tree decompositions. -/
inductive BagTree (numV : Nat) where
  | node (bag : List (Fin numV)) (children : List (BagTree numV))
  deriving Repr

/-- Extract the root bag of a `BagTree`. -/
def BagTree.bag {numV : Nat} : BagTree numV → List (Fin numV)
  | .node bag _ => bag

/-- Extract the child subtrees of a `BagTree`. -/
def BagTree.children {numV : Nat} : BagTree numV → List (BagTree numV)
  | .node _ cs => cs

/-- Distinct-vertex cardinality of a bag `b`. -/
def bagCard {numV : Nat} (b : List (Fin numV)) : Nat :=
  (dedupLits b).length

mutual
  /-- Maximum distinct-vertex bag cardinality across all nodes in a `BagTree`. -/
  def BagTree.maxBagCard {numV : Nat} : BagTree numV → Nat
    | .node bag children => max (bagCard bag) (BagTree.maxBagCardList children)

  /-- Maximum distinct-vertex bag cardinality across a list of `BagTree`s. -/
  def BagTree.maxBagCardList {numV : Nat} : List (BagTree numV) → Nat
    | [] => 0
    | c :: cs => max (BagTree.maxBagCard c) (BagTree.maxBagCardList cs)
end

private theorem maxBagCardList_eq_foldl {numV : Nat} :
    ∀ (cs : List (BagTree numV)) (init : Nat),
      max init (BagTree.maxBagCardList cs) = cs.foldl (fun m c => max m c.maxBagCard) init
  | [], init => Nat.max_zero init
  | c :: cs, init => by
      dsimp only [BagTree.maxBagCardList, List.foldl_cons]
      rw [← maxBagCardList_eq_foldl cs (max init c.maxBagCard), Nat.max_assoc]

/-- Unfold `BagTree.maxBagCard` in terms of `List.foldl`. -/
theorem BagTree.maxBagCard_node {numV : Nat} (bag : List (Fin numV)) (children : List (BagTree numV)) :
    (BagTree.node bag children).maxBagCard =
      max (bagCard bag) (children.foldl (fun m c => max m c.maxBagCard) 0) := by
  dsimp only [BagTree.maxBagCard]
  rw [← maxBagCardList_eq_foldl children 0, Nat.zero_max]

private theorem foldl_max_le {α : Type} (f : α → Nat) (M : Nat) (xs : List α) (init : Nat)
    (hi : init ≤ M) (h : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun m x => max m (f x)) init ≤ M := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      dsimp only [List.foldl_cons]
      exact ih (max init (f x)) (Nat.max_le.mpr ⟨hi, h x List.mem_cons_self⟩)
        (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem le_foldl_max_of_mem {α : Type} (f : α → Nat) (xs : List α) :
    ∀ (init : Nat) {x : α}, x ∈ xs → f x ≤ xs.foldl (fun m y => max m (f y)) init := by
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons y ys ih =>
      intro init x hx
      have hmono : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun m z => max m (f z)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ihz =>
            intro a
            exact Nat.le_trans (Nat.le_max_left a (f z)) (ihz _)
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hy
      · exact Nat.le_trans (Nat.le_max_right init (f x)) (hmono ys _)
      · exact ih _ hy

mutual
  /-- Total number of nodes in a `BagTree`. -/
  def BagTree.treeSize {numV : Nat} : BagTree numV → Nat
    | .node _ children => 1 + BagTree.treeSizeList children

  /-- Sum of `treeSize` across a list of child `BagTree`s. -/
  def BagTree.treeSizeList {numV : Nat} : List (BagTree numV) → Nat
    | [] => 0
    | c :: cs => c.treeSize + BagTree.treeSizeList cs
end

private theorem treeSize_le_treeSizeList {numV : Nat} :
    ∀ {cs : List (BagTree numV)} {c : BagTree numV}, c ∈ cs → c.treeSize ≤ BagTree.treeSizeList cs
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, c, h => by
      dsimp only [BagTree.treeSizeList]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (treeSize_le_treeSizeList hxs) (Nat.le_add_left _ _)

/-- Any child of a `.node bag children` has strictly smaller `treeSize`. -/
theorem BagTree.treeSize_lt_of_mem {numV : Nat} {bag : List (Fin numV)}
    {children : List (BagTree numV)} {c : BagTree numV} (hc : c ∈ children) :
    c.treeSize < (BagTree.node bag children).treeSize := by
  dsimp only [BagTree.treeSize]
  have hle := treeSize_le_treeSizeList hc
  omega

/-- Root bag cardinality is bounded by `t.maxBagCard`. -/
theorem BagTree.bagCard_root_le_maxBagCard {numV : Nat} (t : BagTree numV) :
    bagCard t.bag ≤ t.maxBagCard := by
  cases t with
  | node bag children =>
      rw [BagTree.maxBagCard_node]
      exact Nat.le_max_left _ _

/-- Every child subtree's `maxBagCard` is bounded by `t.maxBagCard`. -/
theorem BagTree.child_maxBagCard_le {numV : Nat} (t : BagTree numV) {c : BagTree numV}
    (hc : c ∈ t.children) : c.maxBagCard ≤ t.maxBagCard := by
  cases t with
  | node bag children =>
      rw [BagTree.maxBagCard_node]
      exact Nat.le_trans (le_foldl_max_of_mem BagTree.maxBagCard children 0 hc)
        (Nat.le_max_right _ _)

mutual
  /-- List of all bags in a `BagTree` (in pre-order). -/
  def BagTree.allBags {numV : Nat} : BagTree numV → List (List (Fin numV))
    | .node bag children => bag :: BagTree.allBagsList children

  /-- Concatenated `allBags` across a list of `BagTree`s. -/
  def BagTree.allBagsList {numV : Nat} : List (BagTree numV) → List (List (Fin numV))
    | [] => []
    | c :: cs => BagTree.allBags c ++ BagTree.allBagsList cs
end

private theorem allBagsList_eq_flatMap {numV : Nat} :
    ∀ cs : List (BagTree numV), BagTree.allBagsList cs = cs.flatMap BagTree.allBags
  | [] => rfl
  | c :: cs => by
      dsimp only [BagTree.allBagsList]
      rw [allBagsList_eq_flatMap cs, List.flatMap_cons]

/-- Unfold `BagTree.allBags` on `.node`. -/
theorem BagTree.allBags_node {numV : Nat} (bag : List (Fin numV)) (children : List (BagTree numV)) :
    (BagTree.node bag children).allBags = bag :: children.flatMap BagTree.allBags := by
  dsimp only [BagTree.allBags]
  rw [allBagsList_eq_flatMap children]

/-- Every bag in `t.allBags` has `bagCard ≤ t.maxBagCard`. -/
theorem BagTree.bagCard_le_maxBagCard {numV : Nat} :
    ∀ (t : BagTree numV) {b : List (Fin numV)}, b ∈ t.allBags → bagCard b ≤ t.maxBagCard
  | .node bag children, b, hb => by
      rw [BagTree.allBags_node] at hb
      rw [BagTree.maxBagCard_node]
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact Nat.le_max_left _ _
      · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
        have hrec := BagTree.bagCard_le_maxBagCard c hbc
        exact Nat.le_trans hrec
          (Nat.le_trans (le_foldl_max_of_mem BagTree.maxBagCard children 0 hc) (Nat.le_max_right _ _))

/-- If every bag `b ∈ t.allBags` has `bagCard b ≤ M`, then `t.maxBagCard ≤ M`. -/
theorem BagTree.maxBagCard_le_of_allBags {numV : Nat} (M : Nat) :
    ∀ t : BagTree numV, (∀ b ∈ t.allBags, bagCard b ≤ M) → t.maxBagCard ≤ M
  | .node bag children, h => by
      rw [BagTree.maxBagCard_node]
      refine Nat.max_le.mpr ⟨h bag (by rw [BagTree.allBags_node]; exact List.mem_cons_self),
        foldl_max_le _ M children 0 (Nat.zero_le M) ?_⟩
      intro c hc
      exact BagTree.maxBagCard_le_of_allBags M c fun b hb =>
        h b (by rw [BagTree.allBags_node]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩))

mutual
  /-- Whether vertex `v` appears in at least one bag inside subtree `t`. -/
  def BagTree.hasVert {numV : Nat} (v : Fin numV) : BagTree numV → Bool
    | .node bag children => memBool v bag || BagTree.hasVertList v children

  /-- Whether vertex `v` appears in any subtree of a list of `BagTree`s. -/
  def BagTree.hasVertList {numV : Nat} (v : Fin numV) : List (BagTree numV) → Bool
    | [] => false
    | c :: cs => BagTree.hasVert v c || BagTree.hasVertList v cs
end

private theorem hasVertList_eq_any {numV : Nat} (v : Fin numV) :
    ∀ cs : List (BagTree numV), BagTree.hasVertList v cs = cs.any (BagTree.hasVert v)
  | [] => rfl
  | c :: cs => by
      dsimp only [BagTree.hasVertList, List.any_cons]
      rw [hasVertList_eq_any v cs]

/-- Unfold `BagTree.hasVert` on `.node`. -/
theorem BagTree.hasVert_node {numV : Nat} (v : Fin numV) (bag : List (Fin numV))
    (children : List (BagTree numV)) :
    (BagTree.node bag children).hasVert v = (memBool v bag || children.any (BagTree.hasVert v)) := by
  dsimp only [BagTree.hasVert]
  rw [hasVertList_eq_any v children]

/-- Characterization of `BagTree.hasVert` via `allBags`. -/
theorem BagTree.hasVert_iff_mem_allBags {numV : Nat} (v : Fin numV) :
    ∀ t : BagTree numV, t.hasVert v = true ↔ ∃ b ∈ t.allBags, v ∈ b
  | .node bag children => by
      rw [BagTree.hasVert_node, BagTree.allBags_node]
      rw [Bool.or_eq_true, memBool_iff, List.any_eq_true]
      constructor
      · rintro (hv | ⟨c, hc, hvc⟩)
        · exact ⟨bag, List.mem_cons_self, hv⟩
        · obtain ⟨b, hb, hvb⟩ := (BagTree.hasVert_iff_mem_allBags v c).mp hvc
          exact ⟨b, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩), hvb⟩
      · rintro ⟨b, hb, hvb⟩
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact Or.inl hvb
        · obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
          exact Or.inr ⟨c, hc, (BagTree.hasVert_iff_mem_allBags v c).mpr ⟨b, hbc, hvb⟩⟩

/-- **Running-Intersection Property (`LocalRI v t`):**
In `BagTree t`, the bags containing `v` form a connected subtree:
1. Every child subtree satisfies `LocalRI v`;
2. Whenever `v ∈ t.bag` and `v` appears anywhere inside child `c`, `v ∈ c.bag`;
3. Whenever `v` appears inside two distinct child positions `i ≠ j` of `t`, `v ∈ t.bag`. -/
def BagTree.LocalRI {numV : Nat} (v : Fin numV) (t : BagTree numV) : Prop :=
  match t with
  | .node bag children =>
      (∀ c ∈ children, c.LocalRI v) ∧
      (∀ c ∈ children, v ∈ bag → c.hasVert v = true → v ∈ c.bag) ∧
      (∀ i j : Nat, (hi : i < children.length) → (hj : j < children.length) → i ≠ j →
        children[i].hasVert v = true → children[j].hasVert v = true → v ∈ bag)

/-- Unfolding characterization of `BagTree.LocalRI` at a `.node`. -/
theorem BagTree.localRI_node {numV : Nat} (v : Fin numV) (bag : List (Fin numV))
    (children : List (BagTree numV)) :
    (BagTree.node bag children).LocalRI v ↔
      (∀ c ∈ children, c.LocalRI v) ∧
      (∀ c ∈ children, v ∈ bag → c.hasVert v = true → v ∈ c.bag) ∧
      (∀ i j : Nat, (hi : i < children.length) → (hj : j < children.length) → i ≠ j →
        children[i].hasVert v = true → children[j].hasVert v = true → v ∈ bag) := by
  conv_lhs => rw [BagTree.LocalRI]

/-- Helper: `c ∈ children` and `LocalRI` implies `v ∈ c.bag` when `hasVert v c` and `v ∈ bag`. -/
theorem BagTree.LocalRI.down {numV : Nat} {v : Fin numV} {bag : List (Fin numV)}
    {children : List (BagTree numV)} (hri : (BagTree.node bag children).LocalRI v)
    {c : BagTree numV} (hc : c ∈ children) (hb : v ∈ bag) (hh : c.hasVert v = true) :
    v ∈ c.bag :=
  ((BagTree.localRI_node v bag children).mp hri).2.1 c hc hb hh

/-- Helper: if `v` occurs in two children at distinct indices, `v ∈ bag`. -/
theorem BagTree.LocalRI.join {numV : Nat} {v : Fin numV} {bag : List (Fin numV)}
    {children : List (BagTree numV)} (hri : (BagTree.node bag children).LocalRI v)
    {i j : Nat} (hi : i < children.length) (hj : j < children.length) (hne : i ≠ j)
    (h1 : children[i].hasVert v = true) (h2 : children[j].hasVert v = true) :
    v ∈ bag :=
  ((BagTree.localRI_node v bag children).mp hri).2.2 i j hi hj hne h1 h2

mutual
  /-- Boolean check whether subtree `t` contains a bag covering every vertex incident to hyperedge `e`. -/
  def BagTree.coversHyperedge (H : FiniteHypergraph) (e : Fin H.numE) : BagTree H.numV → Bool
    | .node bag children =>
        (H.incVerts e).all (fun v => memBool v bag) ||
          BagTree.coversHyperedgeList H e children

  /-- Boolean check whether any subtree in a list covers hyperedge `e`. -/
  def BagTree.coversHyperedgeList (H : FiniteHypergraph) (e : Fin H.numE) : List (BagTree H.numV) → Bool
    | [] => false
    | c :: cs => BagTree.coversHyperedge H e c || BagTree.coversHyperedgeList H e cs
end

private theorem coversHyperedgeList_eq_any (H : FiniteHypergraph) (e : Fin H.numE) :
    ∀ cs : List (BagTree H.numV),
      BagTree.coversHyperedgeList H e cs = cs.any (BagTree.coversHyperedge H e)
  | [] => rfl
  | c :: cs => by
      dsimp only [BagTree.coversHyperedgeList, List.any_cons]
      rw [coversHyperedgeList_eq_any H e cs]

/-- Unfolding of `BagTree.coversHyperedge`. -/
theorem BagTree.coversHyperedge_node (H : FiniteHypergraph) (e : Fin H.numE)
    (bag : List (Fin H.numV)) (children : List (BagTree H.numV)) :
    (BagTree.node bag children).coversHyperedge H e =
      ((H.incVerts e).all (fun v => memBool v bag) ||
        children.any (BagTree.coversHyperedge H e)) := by
  dsimp only [BagTree.coversHyperedge]
  rw [coversHyperedgeList_eq_any H e children]

/-- If subtree `t` covers hyperedge `e`, then every vertex incident to `e` satisfies `t.hasVert v = true`. -/
theorem BagTree.hasVert_of_coversHyperedge (H : FiniteHypergraph) (e : Fin H.numE) :
    ∀ t : BagTree H.numV, t.coversHyperedge H e = true →
      ∀ v : Fin H.numV, H.inc e v = true → t.hasVert v = true
  | .node bag children, hcov, v, hiv => by
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
      rw [BagTree.hasVert_node, Bool.or_eq_true]
      rcases hcov with hbag | hch
      · left
        rw [List.all_eq_true] at hbag
        exact hbag v (mem_canonSubset.mpr hiv)
      · right
        rw [List.any_eq_true] at hch ⊢
        obtain ⟨c, hc, hcc⟩ := hch
        exact ⟨c, hc, BagTree.hasVert_of_coversHyperedge H e c hcc v hiv⟩

/-- A **Tree Decomposition** of `FiniteHypergraph H`: a rooted `BagTree H.numV` covering every
vertex and every hyperedge and satisfying the running-intersection property `LocalRI`. -/
structure TreeDecomp (H : FiniteHypergraph) where
  -- Root bag tree.
  root : BagTree H.numV
  -- Every vertex of `H` appears in at least one bag.
  vert_covered : ∀ v : Fin H.numV, root.hasVert v = true
  -- Every hyperedge of `H` is contained in at least one bag.
  edge_covered : ∀ e : Fin H.numE, root.coversHyperedge H e = true
  -- Running intersection: bags containing `v` induce a connected subtree.
  running_intersection : ∀ v : Fin H.numV, root.LocalRI v

/-- Width of a `TreeDecomp H`: `max |bag| - 1` (using distinct vertices per bag). -/
def TreeDecomp.width {H : FiniteHypergraph} (td : TreeDecomp H) : Nat :=
  td.root.maxBagCard - 1

/-- Existence of a tree decomposition of `H` of width at most `k`. -/
def HasTreeWidth (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∃ td : TreeDecomp H, td.width ≤ k

/-- Trivial tree decomposition placing all vertices in a single root bag (`width ≤ H.numV - 1`). -/
def trivialTreeDecomp (H : FiniteHypergraph) : TreeDecomp H where
  root := .node (List.finRange H.numV) []
  vert_covered v := by
    rw [BagTree.hasVert_node, Bool.or_eq_true]
    exact Or.inl (memBool_iff.mpr (List.mem_finRange v))
  edge_covered e := by
    rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true]
    exact Or.inl fun v _ => memBool_iff.mpr (List.mem_finRange v)
  running_intersection v :=
    (BagTree.localRI_node v (List.finRange H.numV) []).mpr
      ⟨(fun _ h => False.elim (List.not_mem_nil h)),
       (fun _ h => False.elim (List.not_mem_nil h)),
       (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩

/-- `trivialTreeDecomp H` has width at most `H.numV - 1`. -/
theorem trivialTreeDecomp_width_le (H : FiniteHypergraph) :
    (trivialTreeDecomp H).width ≤ H.numV - 1 := by
  dsimp only [TreeDecomp.width, trivialTreeDecomp]
  rw [BagTree.maxBagCard_node]
  dsimp only [bagCard]
  have h1 : (dedupLits (List.finRange H.numV)).length ≤ (List.finRange H.numV).length :=
    length_dedupLits_le _
  rw [List.length_finRange] at h1
  rw [List.foldl_nil, Nat.max_zero]
  omega

/-- Intrinsic tree-width `tw(H)` of a finite hypergraph `H`. -/
noncomputable def treeWidth (H : FiniteHypergraph) : Nat := by
  classical
  exact Nat.find (⟨H.numV - 1, trivialTreeDecomp H, trivialTreeDecomp_width_le H⟩ :
    ∃ k : Nat, HasTreeWidth H k)

/-- `HasTreeWidth H k` implies `treeWidth H ≤ k`. -/
theorem treeWidth_le_of_hasTreeWidth {H : FiniteHypergraph} {k : Nat}
    (h : HasTreeWidth H k) : treeWidth H ≤ k := by
  classical
  dsimp only [treeWidth]
  exact Nat.find_min' _ h

/-- `HasTreeWidth H (treeWidth H)` holds for every finite hypergraph `H`. -/
theorem hasTreeWidth_treeWidth (H : FiniteHypergraph) :
    HasTreeWidth H (treeWidth H) := by
  classical
  dsimp only [treeWidth]
  exact Nat.find_spec _

/-! #### Direction 1 of Robertson–Seymour (`bw ≤ tw + 1`) -/

private def mergeBTrees {α : Type} : List (BTree α) → Option (BTree α)
  | [] => none
  | [t] => some t
  | t :: ts =>
      match mergeBTrees ts with
      | none => some t
      | some rest => some (.node t rest)

private theorem mergeBTrees_some_iff {α : Type} (ts : List (BTree α)) :
    (mergeBTrees ts).isSome = true ↔ ts ≠ [] := by
  cases ts with
  | nil => simp [mergeBTrees]
  | cons t ts =>
      cases ts with
      | nil => simp [mergeBTrees]
      | cons t2 ts2 =>
          dsimp only [mergeBTrees]
          cases mergeBTrees (t2 :: ts2) <;> simp

private theorem mergeBTrees_leaves_perm {α : Type} (ts : List (BTree α)) (res : BTree α)
    (h : mergeBTrees ts = some res) :
    res.leaves.Perm (ts.flatMap BTree.leaves) := by
  induction ts generalizing res with
  | nil => cases h
  | cons t ts ih =>
      cases ts with
      | nil =>
          dsimp only [mergeBTrees] at h
          injection h with heq; subst heq
          simp
      | cons t2 ts2 =>
          dsimp only [mergeBTrees] at h
          cases hm : mergeBTrees (t2 :: ts2) with
          | none =>
              have hsome := (mergeBTrees_some_iff (t2 :: ts2)).mpr (List.cons_ne_nil _ _)
              rw [hm] at hsome; cases hsome
          | some rest =>
              rw [hm] at h
              injection h with heq; subst heq
              dsimp only [BTree.leaves, List.flatMap_cons]
              exact List.Perm.append_left t.leaves (ih rest hm)

mutual
  private def assignChildrenBTrees (H : FiniteHypergraph) :
      List (BagTree H.numV) → List (Fin H.numE) → List (BTree (Fin H.numE))
    | [], _ => []
    | c :: cs, rem =>
        let remC := rem.filter fun e => decide (c.coversHyperedge H e = true)
        let remRest := rem.filter fun e => decide (c.coversHyperedge H e = false)
        let restTrees := assignChildrenBTrees H cs remRest
        match bagTreeToBTreeAux H c remC with
        | none => restTrees
        | some bt => bt :: restTrees

  private def bagTreeToBTreeAux (H : FiniteHypergraph) :
      BagTree H.numV → List (Fin H.numE) → Option (BTree (Fin H.numE))
    | .node bag children, avail =>
        let here := avail.filter fun e => (H.incVerts e).all fun v => memBool v bag
        let rem := avail.filter fun e => !((H.incVerts e).all fun v => memBool v bag)
        let childTrees := assignChildrenBTrees H children rem
        mergeBTrees (here.map .leaf ++ childTrees)
end

private theorem nodup_flatMap_leaves {α : Type} [DecidableEq α] :
    ∀ (ts : List (BTree α)),
      (∀ t ∈ ts, t.leaves.Nodup) →
      (∀ i j : Nat, (hi : i < ts.length) → (hj : j < ts.length) → i ≠ j →
        ∀ x, x ∈ ts[i].leaves → x ∈ ts[j].leaves → False) →
      (ts.flatMap BTree.leaves).Nodup
  | [], _, _ => List.nodup_nil
  | t :: ts, hall, hdisj => by
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hall t List.mem_cons_self,
        nodup_flatMap_leaves ts (fun s hs => hall s (List.mem_cons_of_mem t hs))
          (fun i j hi hj hne => hdisj (i + 1) (j + 1)
            (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)), ?_⟩
      intro x hx1 y hy2 heq
      subst heq
      obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.mp hy2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      exact hdisj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_ne_add_one _) x hx1 hxs

private theorem mergeBTrees_spec (H : FiniteHypergraph) (M : Nat)
    (ts : List (BTree (Fin H.numE)))
    (hnd : ∀ t ∈ ts, t.leaves.Nodup)
    (hdisj : ∀ i j : Nat, (hi : i < ts.length) → (hj : j < ts.length) → i ≠ j →
      ∀ e, e ∈ ts[i].leaves → e ∈ ts[j].leaves → False)
    (hord : ∀ t ∈ ts, t.internalOrder H ≤ M)
    (hcut_sub : ∀ (t : BTree (Fin H.numE)), t ∈ ts → cutOrder H t.leaves ≤ M)
    (hcut_suf : ∀ (k : Nat), k < ts.length → cutOrder H ((ts.drop k).flatMap BTree.leaves) ≤ M)
    (res : BTree (Fin H.numE)) (hm : mergeBTrees ts = some res) :
    res.leaves.Nodup ∧ (∀ e, e ∈ res.leaves ↔ ∃ t ∈ ts, e ∈ t.leaves) ∧
    res.internalOrder H ≤ M := by
  have hgen : ∀ (k : Nat) (res : BTree (Fin H.numE)),
      mergeBTrees (ts.drop k) = some res →
      res.leaves.Nodup ∧
      (∀ e, e ∈ res.leaves ↔ ∃ t ∈ ts.drop k, e ∈ t.leaves) ∧
      res.internalOrder H ≤ M := by
    intro k
    have hrec : ∀ (n : Nat) (k : Nat), ts.length - k ≤ n →
        ∀ res, mergeBTrees (ts.drop k) = some res →
        res.leaves.Nodup ∧
        (∀ e, e ∈ res.leaves ↔ ∃ t ∈ ts.drop k, e ∈ t.leaves) ∧
        res.internalOrder H ≤ M := by
      intro n
      induction n with
      | zero =>
          intro k hk res hmk
          have hge : ts.length ≤ k := by omega
          rw [List.drop_of_length_le hge] at hmk
          cases hmk
      | succ n ih =>
          intro k hk res hmk
          by_cases hge : ts.length ≤ k
          · rw [List.drop_of_length_le hge] at hmk; cases hmk
          · have hk_lt : k < ts.length := Nat.lt_of_not_le hge
            have hdrop : ts.drop k = ts[k] :: ts.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
            rw [hdrop] at hmk ⊢
            cases hdrop1 : ts.drop (k + 1) with
            | nil =>
                rw [hdrop1] at hmk
                dsimp only [mergeBTrees] at hmk
                injection hmk with heq; subst heq
                refine ⟨hnd ts[k] (List.getElem_mem hk_lt), ?_, hord ts[k] (List.getElem_mem hk_lt)⟩
                intro e
                exact ⟨fun he => ⟨ts[k], List.mem_cons_self, he⟩,
                  fun ⟨_, ht, he⟩ => (List.mem_singleton.mp ht) ▸ he⟩
            | cons t2 ts2 =>
                rw [hdrop1] at hmk
                dsimp only [mergeBTrees] at hmk
                cases hm_rest : mergeBTrees (t2 :: ts2) with
                | none =>
                    have hsome := (mergeBTrees_some_iff (t2 :: ts2)).mpr (List.cons_ne_nil _ _)
                    rw [hm_rest] at hsome; cases hsome
                | some rest =>
                    rw [hm_rest] at hmk
                    injection hmk with heq; subst heq
                    have hm_rest' : mergeBTrees (ts.drop (k + 1)) = some rest := by
                      rw [hdrop1]; exact hm_rest
                    obtain ⟨hnd_r, hcov_r, hord_r⟩ := ih (k + 1) (by omega) rest hm_rest'
                    have hdisj_k : ∀ e, e ∈ ts[k].leaves → e ∈ rest.leaves → False := by
                      intro e he1 he2
                      obtain ⟨s, hs, hes⟩ := (hcov_r e).mp he2
                      have hs' : s ∈ ts.drop (k + 1) := hs
                      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hs'
                      have hjk_lt : k + 1 + j < ts.length := by
                        rw [List.length_drop] at hj_lt; omega
                      have hget : ts[k + 1 + j] = s := by
                        rw [← hj_eq, List.getElem_drop]
                      exact hdisj k (k + 1 + j) hk_lt hjk_lt (by omega) e he1 (hget ▸ hes)
                    have hnd_node : (BTree.node ts[k] rest).leaves.Nodup := by
                      dsimp only [BTree.leaves]
                      exact List.nodup_append.mpr ⟨hnd ts[k] (List.getElem_mem hk_lt), hnd_r,
                        fun a ha b hb heq => hdisj_k a ha (heq ▸ hb)⟩
                    have hcov_node : ∀ e, e ∈ (BTree.node ts[k] rest).leaves ↔
                        e ∈ ts[k].leaves ∨ ∃ t ∈ t2 :: ts2, e ∈ t.leaves := by
                      intro e
                      dsimp only [BTree.leaves]
                      rw [List.mem_append, hcov_r e, hdrop1]
                    have hcut_t : cutOrder H ts[k].leaves ≤ M :=
                      hcut_sub ts[k] (List.getElem_mem hk_lt)
                    have hcut_rest : cutOrder H rest.leaves ≤ M := by
                      have hk1_lt : k + 1 < ts.length := by
                        by_contra hge1
                        rw [List.drop_of_length_le (Nat.le_of_not_lt hge1)] at hdrop1
                        cases hdrop1
                      have hperm := mergeBTrees_leaves_perm (ts.drop (k + 1)) rest hm_rest'
                      rw [cutOrder_congr H (fun e => hperm.mem_iff)]
                      exact hcut_suf (k + 1) hk1_lt
                    refine ⟨hnd_node, fun e => ?_, ?_⟩
                    · rw [hcov_node]
                      simp only [List.mem_cons, exists_eq_or_imp]
                    · rw [BTree.internalOrder_le_iff]
                      exact ⟨hcut_t, hcut_rest, hord ts[k] (List.getElem_mem hk_lt), hord_r⟩
    exact hrec ts.length k (Nat.sub_le _ _)
  simpa using hgen 0 res (by simpa using hm)

private theorem assignChildren_correct (H : FiniteHypergraph) (M : Nat)
    (cs : List (BagTree H.numV)) (rem : List (Fin H.numE))
    (hrem_nd : rem.Nodup)
    (hrem_cov : ∀ e ∈ rem, ∃ c ∈ cs, c.coversHyperedge H e = true)
    (hnode : ∀ (i : Nat) (hi : i < cs.length) (av : List (Fin H.numE)), av.Nodup →
      (∀ e ∈ av, cs[i].coversHyperedge H e = true) →
      (∀ e ∈ rem, e ∉ av → ∃ (j : Nat) (hj : j < cs.length), j ≠ i ∧
        cs[j].coversHyperedge H e = true) →
      match bagTreeToBTreeAux H cs[i] av with
      | none => av = []
      | some bt => bt.leaves.Nodup ∧ (∀ e, e ∈ bt.leaves ↔ e ∈ av) ∧ bt.internalOrder H ≤ M) :
    let out := assignChildrenBTrees H cs rem
    (∀ bt ∈ out, bt.leaves.Nodup ∧ bt.internalOrder H ≤ M) ∧
    (∃ owner : Nat → Nat,
      (∀ i : Nat, i < out.length → owner i < cs.length) ∧
      (∀ (i : Nat) (hi : i < out.length) (hlt : owner i < cs.length),
        ∀ e ∈ out[i].leaves, (cs[owner i]'hlt).coversHyperedge H e = true) ∧
      (∀ i j : Nat, (hi : i < out.length) → (hj : j < out.length) → i ≠ j →
        owner i ≠ owner j)) ∧
    (∀ e, e ∈ rem ↔ ∃ bt ∈ out, e ∈ bt.leaves) ∧
    (∀ i j : Nat, (hi : i < out.length) → (hj : j < out.length) → i ≠ j →
      ∀ e, e ∈ out[i].leaves → e ∈ out[j].leaves → False) := by
  induction cs generalizing rem with
  | nil =>
      intro out
      dsimp only [out, assignChildrenBTrees]
      refine ⟨(fun _ h => False.elim (List.not_mem_nil h)),
        ⟨fun _ => 0, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun _ hi => False.elim (Nat.not_lt_zero _ hi),
          fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
        fun e => ?_, fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
      constructor
      · intro he; obtain ⟨c, hc, _⟩ := hrem_cov e he; cases hc
      · rintro ⟨_, h, _⟩; cases h
  | cons c cs ih =>
      intro out
      dsimp only [out, assignChildrenBTrees]
      let remC := rem.filter fun e => decide (c.coversHyperedge H e = true)
      let remRest := rem.filter fun e => decide (c.coversHyperedge H e = false)
      have hremC_nd : remC.Nodup := hrem_nd.filter _
      have hremRest_nd : remRest.Nodup := hrem_nd.filter _
      have hremC_cov : ∀ e ∈ remC, c.coversHyperedge H e = true := fun e he =>
        of_decide_eq_true (List.mem_filter.mp he).2
      have hremRest_cov : ∀ e ∈ remRest, ∃ c' ∈ cs, c'.coversHyperedge H e = true := by
        intro e he
        obtain ⟨he_rem, he_f⟩ := List.mem_filter.mp he
        have he_false : c.coversHyperedge H e = false := of_decide_eq_true he_f
        obtain ⟨c', hc', hcov'⟩ := hrem_cov e he_rem
        rcases List.mem_cons.mp hc' with rfl | hcs'
        · rw [he_false] at hcov'; cases hcov'
        · exact ⟨c', hcs', hcov'⟩
      have hnode_cs : ∀ (i : Nat) (hi : i < cs.length) (av : List (Fin H.numE)), av.Nodup →
          (∀ e ∈ av, cs[i].coversHyperedge H e = true) →
          (∀ e ∈ remRest, e ∉ av → ∃ (j : Nat) (hj : j < cs.length), j ≠ i ∧
            cs[j].coversHyperedge H e = true) →
          match bagTreeToBTreeAux H cs[i] av with
          | none => av = []
          | some bt => bt.leaves.Nodup ∧ (∀ e, e ∈ bt.leaves ↔ e ∈ av) ∧ bt.internalOrder H ≤ M := by
        intro i hi av hav_nd hav_cov hmiss
        refine hnode (i + 1) (Nat.succ_lt_succ hi) av hav_nd hav_cov fun e he_rem he_nav => ?_
        by_cases hce : c.coversHyperedge H e = true
        · exact ⟨0, Nat.zero_lt_succ cs.length, Nat.zero_ne_add_one i, hce⟩
        · have hce_f : c.coversHyperedge H e = false := Bool.eq_false_iff.mpr hce
          have he_rest : e ∈ remRest := List.mem_filter.mpr ⟨he_rem, decide_eq_true hce_f⟩
          obtain ⟨j, hj, hjne, hjcov⟩ := hmiss e he_rest he_nav
          exact ⟨j + 1, Nat.succ_lt_succ hj, by omega, hjcov⟩
      obtain ⟨ih_ok, ⟨own_cs, hown_cs_lt, hown_cs_cov, hown_cs_inj⟩, ih_cov, ih_disj⟩ :=
        ih remRest hremRest_nd hremRest_cov hnode_cs
      have hC_miss : ∀ e ∈ rem, e ∉ remC → ∃ (j : Nat) (hj : j < (c :: cs).length), j ≠ 0 ∧
          ((c :: cs).get ⟨j, hj⟩).coversHyperedge H e = true := by
        intro e he_rem he_nC
        have hce_f : c.coversHyperedge H e = false := by
          cases hc : c.coversHyperedge H e
          · rfl
          · exfalso; exact he_nC (List.mem_filter.mpr ⟨he_rem, decide_eq_true hc⟩)
        obtain ⟨c', hc', hcov'⟩ := hremRest_cov e (List.mem_filter.mpr ⟨he_rem, decide_eq_true hce_f⟩)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        exact ⟨j + 1, Nat.succ_lt_succ hj, Nat.add_one_ne_zero j, hcov'⟩
      have hC_spec := hnode 0 (Nat.zero_lt_succ cs.length) remC hremC_nd hremC_cov (by
        simpa only [List.get_eq_getElem] using hC_miss)
      have hdisj_CR : ∀ e, e ∈ remC → e ∈ remRest → False := by
        intro e h1 h2
        have h1t : c.coversHyperedge H e = true := of_decide_eq_true (List.mem_filter.mp h1).2
        have h2f : c.coversHyperedge H e = false := of_decide_eq_true (List.mem_filter.mp h2).2
        rw [h1t] at h2f; cases h2f
      dsimp only [List.getElem_cons_zero] at hC_spec
      cases hC : bagTreeToBTreeAux H c remC with
      | none =>
          rw [hC] at hC_spec
          have hremC_nil : remC = [] := hC_spec
          dsimp only
          refine ⟨ih_ok, ⟨fun i => own_cs i + 1, ?_, ?_, ?_⟩, ?_, ih_disj⟩
          · intro i hi
            exact Nat.succ_lt_succ (hown_cs_lt i hi)
          · intro i hi hlt e he
            exact hown_cs_cov i hi (Nat.lt_of_succ_lt_succ hlt) e he
          · intro i j hi hj hne heq
            dsimp only at heq
            exact hown_cs_inj i j hi hj hne (by omega)
          · intro e
            rw [← ih_cov e]
            constructor
            · intro he
              refine List.mem_filter.mpr ⟨he, decide_eq_true ?_⟩
              cases hce : c.coversHyperedge H e with
              | false => rfl
              | true =>
                  exfalso
                  have hmemC : e ∈ remC := List.mem_filter.mpr ⟨he, decide_eq_true hce⟩
                  rw [hremC_nil] at hmemC; cases hmemC
            · intro he; exact (List.mem_filter.mp he).1
      | some btC =>
          rw [hC] at hC_spec
          obtain ⟨hbtC_nd, hbtC_cov, hbtC_ord⟩ := hC_spec
          dsimp only
          refine ⟨?_, ⟨fun i => match i with | 0 => 0 | i' + 1 => own_cs i' + 1, ?_, ?_, ?_⟩, ?_, ?_⟩
          · intro bt hbt
            rcases List.mem_cons.mp hbt with rfl | hrest
            · exact ⟨hbtC_nd, hbtC_ord⟩
            · exact ih_ok bt hrest
          · intro i hi
            cases i with
            | zero => exact Nat.zero_lt_succ cs.length
            | succ i' => exact Nat.succ_lt_succ (hown_cs_lt i' (Nat.lt_of_succ_lt_succ hi))
          · intro i hi hlt e he
            cases i with
            | zero => exact hremC_cov e ((hbtC_cov e).mp he)
            | succ i' =>
                exact hown_cs_cov i' (Nat.lt_of_succ_lt_succ hi)
                  (Nat.lt_of_succ_lt_succ hlt) e he
          · intro i j hi hj hne heq
            cases i with
            | zero =>
                cases j with
                | zero => exact hne rfl
                | succ j' => exact Nat.zero_ne_add_one _ heq
            | succ i' =>
                cases j with
                | zero => exact Nat.add_one_ne_zero _ heq
                | succ j' =>
                    dsimp only at heq
                    exact hown_cs_inj i' j' (Nat.lt_of_succ_lt_succ hi)
                      (Nat.lt_of_succ_lt_succ hj) (by omega) (by omega)
          · intro e
            constructor
            · intro he
              cases hce : c.coversHyperedge H e with
              | true =>
                  exact ⟨btC, List.mem_cons_self,
                    (hbtC_cov e).mpr (List.mem_filter.mpr ⟨he, decide_eq_true hce⟩)⟩
              | false =>
                  obtain ⟨bt, hbt, hmem⟩ := (ih_cov e).mp (List.mem_filter.mpr ⟨he, decide_eq_true hce⟩)
                  exact ⟨bt, List.mem_cons_of_mem btC hbt, hmem⟩
            · rintro ⟨bt, hbt, hmem⟩
              rcases List.mem_cons.mp hbt with rfl | hrest
              · exact (List.mem_filter.mp ((hbtC_cov e).mp hmem)).1
              · exact (List.mem_filter.mp ((ih_cov e).mpr ⟨bt, hrest, hmem⟩)).1
          · intro i j hi hj hne e hei hej
            cases i with
            | zero =>
                cases j with
                | zero => exact hne rfl
                | succ j =>
                    let rest := assignChildrenBTrees H cs remRest
                    have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
                    have hc_rem : e ∈ remC := (hbtC_cov e).mp hei
                    have hc_remR : e ∈ remRest := (ih_cov e).mpr
                      ⟨rest[j], List.getElem_mem hj', hej⟩
                    exact hdisj_CR e hc_rem hc_remR
            | succ i =>
                cases j with
                | zero =>
                    let rest := assignChildrenBTrees H cs remRest
                    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
                    have hc_rem : e ∈ remC := (hbtC_cov e).mp hej
                    have hc_remR : e ∈ remRest := (ih_cov e).mpr
                      ⟨rest[i], List.getElem_mem hi', hei⟩
                    exact hdisj_CR e hc_rem hc_remR
                | succ j =>
                    exact ih_disj i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) e hei hej

private theorem bagTreeToBTreeAux_spec (H : FiniteHypergraph) (M : Nat) :
    ∀ (t : BagTree H.numV) (avail : List (Fin H.numE)),
      avail.Nodup →
      t.maxBagCard ≤ M →
      (∀ v : Fin H.numV, t.LocalRI v) →
      (∀ e ∈ avail, t.coversHyperedge H e = true) →
      (∀ v : Fin H.numV, t.hasVert v = true →
        (∃ e' : Fin H.numE, e' ∉ avail ∧ H.inc e' v = true) → v ∈ t.bag) →
      match bagTreeToBTreeAux H t avail with
      | none => avail = []
      | some bt => bt.leaves.Nodup ∧ (∀ e, e ∈ bt.leaves ↔ e ∈ avail) ∧ bt.internalOrder H ≤ M
  | .node bag children, avail, hav_nd, hmax, hri, hcov, habove => by
      rw [BagTree.maxBagCard_node] at hmax
      have hbag_le : (dedupLits bag).length ≤ M :=
        Nat.le_trans (Nat.le_max_left _ _) hmax
      have hchild_max : ∀ c ∈ children, c.maxBagCard ≤ M := fun c hc =>
        Nat.le_trans (le_foldl_max_of_mem BagTree.maxBagCard children 0 hc)
          (Nat.le_trans (Nat.le_max_right _ _) hmax)
      let here := avail.filter fun e => (H.incVerts e).all fun v => memBool v bag
      let rem := avail.filter fun e => !((H.incVerts e).all fun v => memBool v bag)
      have hrem_nd : rem.Nodup := hav_nd.filter _
      have hhere_nd : here.Nodup := hav_nd.filter _
      have hrem_cov : ∀ e ∈ rem, ∃ c ∈ children, c.coversHyperedge H e = true := by
        intro e he
        obtain ⟨he_av, he_f⟩ := List.mem_filter.mp he
        have hc := hcov e he_av
        rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hc
        rcases hc with hbag | hch
        · rw [hbag] at he_f; cases he_f
        · exact List.any_eq_true.mp hch
      have hnode : ∀ (i : Nat) (hi : i < children.length) (av : List (Fin H.numE)), av.Nodup →
          (∀ e ∈ av, children[i].coversHyperedge H e = true) →
          (∀ e ∈ rem, e ∉ av → ∃ (j : Nat) (hj : j < children.length), j ≠ i ∧
            children[j].coversHyperedge H e = true) →
          match bagTreeToBTreeAux H children[i] av with
          | none => av = []
          | some bt => bt.leaves.Nodup ∧ (∀ e, e ∈ bt.leaves ↔ e ∈ av) ∧ bt.internalOrder H ≤ M := by
        intro i hi av hav_c_nd hcov_c hmiss_c
        refine bagTreeToBTreeAux_spec H M children[i] av hav_c_nd
          (hchild_max children[i] (List.getElem_mem hi))
          (fun v => ((BagTree.localRI_node v bag children).mp (hri v)).1 children[i] (List.getElem_mem hi))
          hcov_c ?_
        intro v hv_c ⟨e', he'_nav, hiv'⟩
        have hv_parent : v ∈ bag := by
          by_cases he'_av : e' ∈ avail
          · by_cases he'_here : ((H.incVerts e').all fun x => memBool x bag) = true
            · rw [List.all_eq_true] at he'_here
              exact memBool_iff.mp (he'_here v (mem_canonSubset.mpr hiv'))
            · have he'_rem : e' ∈ rem := by
                refine List.mem_filter.mpr ⟨he'_av, ?_⟩
                cases hb : (H.incVerts e').all fun x => memBool x bag
                · rfl
                · exact False.elim (he'_here hb)
              obtain ⟨j, hj, hjne, hjcov⟩ := hmiss_c e' he'_rem he'_nav
              have hv_cj : children[j].hasVert v = true :=
                BagTree.hasVert_of_coversHyperedge H e' children[j] hjcov v hiv'
              exact (hri v).join hj hi hjne hv_cj hv_c
          · have hv_u : (BagTree.node bag children).hasVert v = true := by
              rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
              exact Or.inr ⟨children[i], List.getElem_mem hi, hv_c⟩
            exact habove v hv_u ⟨e', he'_av, hiv'⟩
        exact (hri v).down (List.getElem_mem hi) hv_parent hv_c
      obtain ⟨hc_ok, ⟨own_c, hown_lt, hown_cov, hown_inj⟩, hc_cov, hc_disj⟩ :=
        assignChildren_correct H M children rem hrem_nd hrem_cov hnode
      let cTrees := assignChildrenBTrees H children rem
      let ts := here.map BTree.leaf ++ cTrees
      let HL := (here.map (BTree.leaf (α := Fin H.numE))).length
      have hts_nd : ∀ t ∈ ts, t.leaves.Nodup := by
        intro t ht
        rcases List.mem_append.mp ht with hh | hc
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hh; exact List.nodup_singleton e
        · exact (hc_ok t hc).1
      have hts_ord : ∀ t ∈ ts, t.internalOrder H ≤ M := by
        intro t ht
        rcases List.mem_append.mp ht with hh | hc
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hh; exact Nat.zero_le M
        · exact (hc_ok t hc).2
      have hts_disj : ∀ i j : Nat, (hi : i < ts.length) → (hj : j < ts.length) → i ≠ j →
          ∀ e, e ∈ ts[i].leaves → e ∈ ts[j].leaves → False := by
        intro i j hi hj hne e hei hej
        have hdisj_HC : ∀ (p q : Nat) (hp : p < here.length) (hq : q < cTrees.length),
            ∀ x, x ∈ (BTree.leaf here[p]).leaves → x ∈ cTrees[q].leaves → False := by
          intro p q hp hq x hx1 hx2
          have hx_here : x ∈ here := by
            have := List.mem_singleton.mp hx1; subst this; exact List.getElem_mem hp
          have hx_rem : x ∈ rem := (hc_cov x).mpr ⟨cTrees[q], List.getElem_mem hq, hx2⟩
          have h1 := (List.mem_filter.mp hx_here).2
          have h2 := (List.mem_filter.mp hx_rem).2
          rw [h1] at h2; cases h2
        by_cases hiL : i < HL <;> by_cases hjL : j < HL
        · have hiL' : i < here.length := by simpa [HL] using hiL
          have hjL' : j < here.length := by simpa [HL] using hjL
          rw [List.getElem_append_left hiL, List.getElem_map] at hei
          rw [List.getElem_append_left hjL, List.getElem_map] at hej
          have h1 := List.mem_singleton.mp hei
          have h2 := List.mem_singleton.mp hej
          have heq : here[i] = here[j] := h1.symm.trans h2
          exact hne ((List.Nodup.getElem_inj_iff hhere_nd).mp heq)
        · have hjR : j - HL < cTrees.length := by
            dsimp only [ts] at hj; rw [List.length_append] at hj; omega
          rw [List.getElem_append_left hiL, List.getElem_map] at hei
          rw [List.getElem_append_right (Nat.le_of_not_lt hjL)] at hej
          exact hdisj_HC i (j - HL) (by simpa [HL] using hiL) hjR e hei hej
        · have hiR : i - HL < cTrees.length := by
            dsimp only [ts] at hi; rw [List.length_append] at hi; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hiL)] at hei
          rw [List.getElem_append_left hjL, List.getElem_map] at hej
          exact hdisj_HC j (i - HL) (by simpa [HL] using hjL) hiR e hej hei
        · have hiR : i - HL < cTrees.length := by
            dsimp only [ts] at hi; rw [List.length_append] at hi; omega
          have hjR : j - HL < cTrees.length := by
            dsimp only [ts] at hj; rw [List.length_append] at hj; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hiL)] at hei
          rw [List.getElem_append_right (Nat.le_of_not_lt hjL)] at hej
          exact hc_disj (i - HL) (j - HL) hiR hjR (by omega) e hei hej
      have hts_cov_avail : ∀ e, e ∈ avail ↔ ∃ t ∈ ts, e ∈ t.leaves := by
        intro e
        constructor
        · intro he
          by_cases hhe : ((H.incVerts e).all fun x => memBool x bag) = true
          · refine ⟨.leaf e, List.mem_append_left _ (List.mem_map.mpr
              ⟨e, List.mem_filter.mpr ⟨he, hhe⟩, rfl⟩), List.mem_singleton_self e⟩
          · have hhe_f : ((H.incVerts e).all fun x => memBool x bag) = false :=
              Bool.eq_false_iff.mpr hhe
            obtain ⟨bt, hbt, hmem⟩ := (hc_cov e).mp (List.mem_filter.mpr ⟨he, by rw [hhe_f]; rfl⟩)
            exact ⟨bt, List.mem_append_right _ hbt, hmem⟩
        · rintro ⟨t, ht, het⟩
          rcases List.mem_append.mp ht with hh | hc
          · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hh
            rw [List.mem_singleton.mp het]
            exact (List.mem_filter.mp he₀).1
          · exact (List.mem_filter.mp ((hc_cov e).mpr ⟨t, hc, het⟩)).1
      have hcut_idx_disj : ∀ (p : Nat → Prop) [DecidablePred p],
          cutOrder H (((List.range ts.length).filter (fun i => decide (p i))).flatMap
            fun i => ts[i]?.map BTree.leaves |>.getD []) ≤ M := by
        intro p _
        let idxs := (List.range ts.length).filter fun i => decide (p i)
        let A := idxs.flatMap fun i => (ts[i]?.map BTree.leaves).getD []
        have hA_bag : ∀ v ∈ cutBoundary H A, v ∈ dedupLits bag := by
          intro v hv
          rw [mem_dedupLits]
          obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_iff H A v).mp hv
          obtain ⟨i₁, hi1_mem, he1_t⟩ := List.mem_flatMap.mp he1
          have hi1_lt : i₁ < ts.length := List.mem_range.mp (List.mem_filter.mp hi1_mem).1
          have hp1 : p i₁ := of_decide_eq_true (List.mem_filter.mp hi1_mem).2
          rw [List.getElem?_eq_getElem hi1_lt, Option.map_some, Option.getD_some] at he1_t
          by_cases hi1L : i₁ < HL
          · have hi1L' : i₁ < here.length := by simpa [HL] using hi1L
            rw [List.getElem_append_left hi1L, List.getElem_map] at he1_t
            have he1_eq : e₁ = here[i₁] := List.mem_singleton.mp he1_t
            have hmem_h : here[i₁] ∈ here := List.getElem_mem hi1L'
            have hall := List.all_eq_true.mp (List.mem_filter.mp hmem_h).2
            exact memBool_iff.mp (hall v (mem_canonSubset.mpr (he1_eq ▸ hi1)))
          · have hi1R : i₁ - HL < cTrees.length := by
              dsimp only [ts] at hi1_lt; rw [List.length_append] at hi1_lt; omega
            rw [List.getElem_append_right (Nat.le_of_not_lt hi1L)] at he1_t
            have ho1_lt := hown_lt (i₁ - HL) hi1R
            have ho1_cov := hown_cov (i₁ - HL) hi1R ho1_lt
            have hv_c1 : children[own_c (i₁ - HL)].hasVert v = true :=
              BagTree.hasVert_of_coversHyperedge H e₁ _ (ho1_cov e₁ he1_t) v hi1
            by_cases he2_av : e₂ ∈ avail
            · obtain ⟨t₂, ht2_ts, he2_t2⟩ := (hts_cov_avail e₂).mp he2_av
              obtain ⟨i₂, hi2_lt, rfl⟩ := List.getElem_of_mem ht2_ts
              have hnp2 : ¬p i₂ := by
                intro hp2
                apply he2
                refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr
                  ⟨List.mem_range.mpr hi2_lt, decide_eq_true hp2⟩, ?_⟩
                rw [List.getElem?_eq_getElem hi2_lt, Option.map_some, Option.getD_some]
                exact he2_t2
              have hne12 : i₁ ≠ i₂ := fun heq => hnp2 (heq ▸ hp1)
              by_cases hi2L : i₂ < HL
              · have hi2L' : i₂ < here.length := by simpa [HL] using hi2L
                rw [List.getElem_append_left hi2L, List.getElem_map] at he2_t2
                have he2_eq : e₂ = here[i₂] := List.mem_singleton.mp he2_t2
                have hmem_h : here[i₂] ∈ here := List.getElem_mem hi2L'
                have hall := List.all_eq_true.mp (List.mem_filter.mp hmem_h).2
                exact memBool_iff.mp (hall v (mem_canonSubset.mpr (he2_eq ▸ hi2)))
              · have hi2R : i₂ - HL < cTrees.length := by
                  dsimp only [ts] at hi2_lt; rw [List.length_append] at hi2_lt; omega
                rw [List.getElem_append_right (Nat.le_of_not_lt hi2L)] at he2_t2
                have ho2_lt := hown_lt (i₂ - HL) hi2R
                have ho2_cov := hown_cov (i₂ - HL) hi2R ho2_lt
                have hv_c2 : children[own_c (i₂ - HL)].hasVert v = true :=
                  BagTree.hasVert_of_coversHyperedge H e₂ _ (ho2_cov e₂ he2_t2) v hi2
                have hne_own : own_c (i₁ - HL) ≠ own_c (i₂ - HL) :=
                  hown_inj (i₁ - HL) (i₂ - HL) hi1R hi2R (by omega)
                exact ((BagTree.localRI_node v bag children).mp (hri v)).2.2
                  _ _ ho1_lt ho2_lt hne_own hv_c1 hv_c2
            · have hv_u : (BagTree.node bag children).hasVert v = true := by
                rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                exact Or.inr ⟨children[own_c (i₁ - HL)], List.getElem_mem ho1_lt, hv_c1⟩
              exact habove v hv_u ⟨e₂, he2_av, hi2⟩
        exact Nat.le_trans (nodup_length_le_of_subset _ _ (canonSubset_nodup _ _) hA_bag) hbag_le
      have hcut_single : ∀ t ∈ ts, cutOrder H t.leaves ≤ M := by
        intro t ht
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
        have heq_set : ∀ e : Fin H.numE, e ∈ ts[k].leaves ↔
            e ∈ ((List.range ts.length).filter (fun i => decide (i = k))).flatMap
              fun i => (ts[i]?.map BTree.leaves).getD [] := by
          intro e
          simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · intro he
            refine ⟨k, ⟨hk, rfl⟩, ?_⟩
            rw [List.getElem?_eq_getElem hk]; exact he
          · rintro ⟨i, ⟨hi, rfl⟩, he⟩
            rw [List.getElem?_eq_getElem hi] at he; exact he
        rw [cutOrder_congr H heq_set]
        exact hcut_idx_disj (fun i => i = k)
      have hcut_suf : ∀ k : Nat, k < ts.length →
          cutOrder H ((ts.drop k).flatMap BTree.leaves) ≤ M := by
        intro k _
        have heq_set : ∀ e : Fin H.numE, e ∈ (ts.drop k).flatMap BTree.leaves ↔
            e ∈ ((List.range ts.length).filter (fun i => decide (k ≤ i))).flatMap
              fun i => (ts[i]?.map BTree.leaves).getD [] := by
          intro e
          simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨t, ht, he⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
            have hkj : k + j < ts.length := by rw [List.length_drop] at hj; omega
            refine ⟨k + j, ⟨hkj, by omega⟩, ?_⟩
            rw [List.getElem?_eq_getElem hkj, Option.map_some, Option.getD_some]
            rw [List.getElem_drop] at he
            exact he
          · rintro ⟨i, ⟨hi, hki⟩, he⟩
            rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at he
            refine ⟨ts[i], List.mem_iff_getElem.mpr ⟨i - k, by rw [List.length_drop]; omega, ?_⟩, he⟩
            simp only [List.getElem_drop, Nat.add_sub_cancel' hki]
        rw [cutOrder_congr H heq_set]
        exact hcut_idx_disj (fun i => k ≤ i)
      dsimp only [bagTreeToBTreeAux]
      change match mergeBTrees ts with
        | none => avail = []
        | some bt => bt.leaves.Nodup ∧ (∀ e, e ∈ bt.leaves ↔ e ∈ avail) ∧ bt.internalOrder H ≤ M
      cases hm : mergeBTrees ts with
      | none =>
          cases hts : ts with
          | nil =>
              by_contra hne
              cases avail with
              | nil => exact hne rfl
              | cons e₀ _ =>
                  obtain ⟨t, ht, _⟩ := (hts_cov_avail e₀).mp List.mem_cons_self
                  rw [hts] at ht; cases ht
          | cons t0 ts0 =>
              have hsome := (mergeBTrees_some_iff ts).mpr (hts ▸ List.cons_ne_nil _ _)
              rw [hm] at hsome; cases hsome
      | some bt =>
          obtain ⟨hnd_bt, hcov_bt, hord_bt⟩ :=
            mergeBTrees_spec H M ts hts_nd hts_disj hts_ord hcut_single hcut_suf bt hm
          exact ⟨hnd_bt, fun e => (hcov_bt e).trans (hts_cov_avail e).symm, hord_bt⟩
termination_by t _ => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem (List.getElem_mem hi)

/-- **Robertson–Seymour Theorem (Direction 1: `bw_le_tw_plus_one`):**
Every tree decomposition of width `k` constructively induces a branch decomposition of width
at most `k + 1` (`0` axioms beyond `[propext, Quot.sound]`). -/
theorem bw_le_tw_plus_one {H : FiniteHypergraph} {k : Nat}
    (htw : HasTreeWidth H k) : HasBranchWidth H (k + 1) := by
  obtain ⟨td, htd_w⟩ := htw
  have hmax_le : td.root.maxBagCard ≤ k + 1 := by
    dsimp only [TreeDecomp.width] at htd_w
    omega
  have hspec := bagTreeToBTreeAux_spec H (k + 1) td.root (List.finRange H.numE)
    (List.nodup_finRange H.numE) hmax_le td.running_intersection
    (fun e _ => td.edge_covered e)
    (fun _ _ ⟨e', he', _⟩ => False.elim (he' (List.mem_finRange e')))
  cases hbt : bagTreeToBTreeAux H td.root (List.finRange H.numE) with
  | none =>
      rw [hbt] at hspec
      have h0 : H.numE = 0 := by
        have := congrArg List.length hspec
        rwa [List.length_finRange, List.length_nil] at this
      refine ⟨{
        tree := none
        empty_iff := ⟨fun _ => h0, fun _ => rfl⟩
        leaves_nodup := trivial
        leaves_cover := trivial
      }, Nat.zero_le _⟩
  | some bt =>
      rw [hbt] at hspec
      obtain ⟨hnd, hcov, hord⟩ := hspec
      refine ⟨{
        tree := some bt
        empty_iff := Iff.intro
          (fun h => False.elim (Option.some_ne_none _ h))
          (fun h0 => by
            exfalso
            obtain ⟨e, _⟩ : ∃ e : Fin H.numE, e ∈ bt.leaves := by
              cases hls : bt.leaves with
              | nil => exact False.elim (bt.leaves_ne_nil hls)
              | cons e _ => exact ⟨e, List.mem_cons_self⟩
            exact Nat.not_lt_zero e.val (h0 ▸ e.isLt))
        leaves_nodup := hnd
        leaves_cover := fun e => (hcov e).mpr (List.mem_finRange e)
      }, hord⟩

/-! #### Direction 2 of Robertson–Seymour (`tw ≤ max (r - 1) (3 * bw / 2 - 1)`) -/

private def btreeToBagTreeAux (H : FiniteHypergraph) (isRoot : Bool) :
    BTree (Fin H.numE) → BagTree H.numV
  | .leaf e => .node (H.incVerts e) []
  | .node l r =>
      let b := if isRoot then [] else cutBoundary H (l.leaves ++ r.leaves)
      let bL := cutBoundary H l.leaves
      let bR := cutBoundary H r.leaves
      let bag := canonSubset H.numV (fun v => memBool v b || memBool v bL || memBool v bR)
      .node bag [btreeToBagTreeAux H false l, btreeToBagTreeAux H false r]

private theorem btreeToBagTreeAux_hasVert_iff (H : FiniteHypergraph) :
    ∀ (isRoot : Bool) (t : BTree (Fin H.numE)) (v : Fin H.numV),
      (btreeToBagTreeAux H isRoot t).hasVert v = true ↔ ∃ e ∈ t.leaves, H.inc e v = true
  | _, .leaf e, v => by
      dsimp only [btreeToBagTreeAux, BTree.leaves]
      rw [BagTree.hasVert_node, Bool.or_eq_true]
      simp only [List.any_nil, Bool.false_eq_true, or_false, memBool_iff,
        FiniteHypergraph.incVerts, mem_canonSubset, List.mem_singleton, exists_eq_left]
  | isRoot, .node l r, v => by
      dsimp only [btreeToBagTreeAux, BTree.leaves]
      rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_cons, List.any_cons, List.any_nil,
        Bool.or_false, Bool.or_eq_true]
      rw [btreeToBagTreeAux_hasVert_iff H false l v, btreeToBagTreeAux_hasVert_iff H false r v]
      constructor
      · rintro (hbag | (⟨e, he, hi⟩ | ⟨e, he, hi⟩))
        · rw [memBool_iff, mem_canonSubset, Bool.or_eq_true, Bool.or_eq_true,
            memBool_iff, memBool_iff, memBool_iff] at hbag
          rcases hbag with (hb | hbL) | hbR
          · cases isRoot
            · obtain ⟨⟨e, he, hi⟩, _⟩ := (mem_cutBoundary_iff H (l.leaves ++ r.leaves) v).mp hb
              exact ⟨e, he, hi⟩
            · cases hb
          · obtain ⟨⟨e, he, hi⟩, _⟩ := (mem_cutBoundary_iff H l.leaves v).mp hbL
            exact ⟨e, List.mem_append_left _ he, hi⟩
          · obtain ⟨⟨e, he, hi⟩, _⟩ := (mem_cutBoundary_iff H r.leaves v).mp hbR
            exact ⟨e, List.mem_append_right _ he, hi⟩
        · exact ⟨e, List.mem_append_left _ he, hi⟩
        · exact ⟨e, List.mem_append_right _ he, hi⟩
      · rintro ⟨e, he, hi⟩
        rcases List.mem_append.mp he with hl | hr
        · exact Or.inr (Or.inl ⟨e, hl, hi⟩)
        · exact Or.inr (Or.inr ⟨e, hr, hi⟩)

private theorem btreeToBagTreeAux_covers (H : FiniteHypergraph) :
    ∀ (isRoot : Bool) (t : BTree (Fin H.numE)) (e : Fin H.numE),
      e ∈ t.leaves → (btreeToBagTreeAux H isRoot t).coversHyperedge H e = true
  | _, .leaf e₀, e, he => by
      obtain rfl := List.mem_singleton.mp he
      dsimp only [btreeToBagTreeAux]
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true]
      exact Or.inl fun v hv => memBool_iff.mpr hv
  | isRoot, .node l r, e, he => by
      dsimp only [BTree.leaves] at he
      dsimp only [btreeToBagTreeAux]
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.any_cons, List.any_cons,
        List.any_nil, Bool.or_false, Bool.or_eq_true]
      rcases List.mem_append.mp he with hl | hr
      · exact Or.inr (Or.inl (btreeToBagTreeAux_covers H false l e hl))
      · exact Or.inr (Or.inr (btreeToBagTreeAux_covers H false r e hr))

private theorem btreeToBagTreeAux_localRI (H : FiniteHypergraph) (v : Fin H.numV) :
    ∀ (isRoot : Bool) (t : BTree (Fin H.numE)), t.leaves.Nodup →
      (btreeToBagTreeAux H isRoot t).LocalRI v
  | _, .leaf _, _ => by
      dsimp only [btreeToBagTreeAux]
      exact (BagTree.localRI_node _ _ _).mpr
        ⟨(fun _ h => False.elim (List.not_mem_nil h)),
         (fun _ h => False.elim (List.not_mem_nil h)),
         (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
  | isRoot, .node l r, hnd => by
      have hnd_app := List.nodup_append.mp hnd
      have hnd_L : l.leaves.Nodup := hnd_app.1
      have hnd_R : r.leaves.Nodup := hnd_app.2.1
      have hdisj : ∀ e, e ∈ l.leaves → e ∈ r.leaves → False :=
        fun e h1 h2 => hnd_app.2.2 e h1 e h2 rfl
      dsimp only [btreeToBagTreeAux]
      let b := if isRoot then [] else cutBoundary H (l.leaves ++ r.leaves)
      let bL := cutBoundary H l.leaves
      let bR := cutBoundary H r.leaves
      let bag := canonSubset H.numV (fun x => memBool x b || memBool x bL || memBool x bR)
      let cL := btreeToBagTreeAux H false l
      let cR := btreeToBagTreeAux H false r
      have hmem_cut : ∀ (s : BTree (Fin H.numE)),
          v ∈ cutBoundary H s.leaves → v ∈ (btreeToBagTreeAux H false s).bag := by
        intro s hvs
        cases s with
        | leaf e =>
            obtain ⟨⟨e', he', hi'⟩, _⟩ := (mem_cutBoundary_iff H (BTree.leaf e).leaves v).mp hvs
            obtain rfl := List.mem_singleton.mp he'
            exact mem_canonSubset.mpr hi'
        | node l1 r1 =>
            dsimp only [btreeToBagTreeAux, BagTree.bag]
            rw [mem_canonSubset, Bool.or_eq_true, Bool.or_eq_true, memBool_iff, memBool_iff]
            exact Or.inl (Or.inl hvs)
      rw [BagTree.localRI_node]
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact btreeToBagTreeAux_localRI H v false l hnd_L
        · obtain rfl := List.mem_singleton.mp hc'
          exact btreeToBagTreeAux_localRI H v false r hnd_R
      · intro c hc hv_bag hv_c
        have hv_mem : v ∈ b ∨ v ∈ bL ∨ v ∈ bR := by
          rw [mem_canonSubset, Bool.or_eq_true, Bool.or_eq_true,
            memBool_iff, memBool_iff, memBool_iff] at hv_bag
          rcases hv_bag with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        rcases List.mem_cons.mp hc with rfl | hc'
        · rw [btreeToBagTreeAux_hasVert_iff] at hv_c
          obtain ⟨e₁, he1, hi1⟩ := hv_c
          have hcutL : v ∈ bL := by
            rcases hv_mem with hb | hbL | hbR
            · cases isRoot
              · obtain ⟨_, ⟨e₂, he2, hi2⟩⟩ :=
                  (mem_cutBoundary_iff H (l.leaves ++ r.leaves) v).mp hb
                exact (mem_cutBoundary_iff H l.leaves v).mpr
                  ⟨⟨e₁, he1, hi1⟩, ⟨e₂, fun h => he2 (List.mem_append_left _ h), hi2⟩⟩
              · dsimp only [b] at hb; cases hb
            · exact hbL
            · obtain ⟨⟨e₂, he2, hi2⟩, _⟩ := (mem_cutBoundary_iff H r.leaves v).mp hbR
              exact (mem_cutBoundary_iff H l.leaves v).mpr
                ⟨⟨e₁, he1, hi1⟩, ⟨e₂, fun h => hdisj e₂ h he2, hi2⟩⟩
          exact hmem_cut l hcutL
        · obtain rfl := List.mem_singleton.mp hc'
          rw [btreeToBagTreeAux_hasVert_iff] at hv_c
          obtain ⟨e₁, he1, hi1⟩ := hv_c
          have hcutR : v ∈ bR := by
            rcases hv_mem with hb | hbL | hbR
            · cases isRoot
              · obtain ⟨_, ⟨e₂, he2, hi2⟩⟩ :=
                  (mem_cutBoundary_iff H (l.leaves ++ r.leaves) v).mp hb
                exact (mem_cutBoundary_iff H r.leaves v).mpr
                  ⟨⟨e₁, he1, hi1⟩, ⟨e₂, fun h => he2 (List.mem_append_right _ h), hi2⟩⟩
              · dsimp only [b] at hb; cases hb
            · obtain ⟨⟨e₂, he2, hi2⟩, _⟩ := (mem_cutBoundary_iff H l.leaves v).mp hbL
              exact (mem_cutBoundary_iff H r.leaves v).mpr
                ⟨⟨e₁, he1, hi1⟩, ⟨e₂, fun h => hdisj e₂ he2 h, hi2⟩⟩
            · exact hbR
          exact hmem_cut r hcutR
      · intro i j hi hj hne h1 h2
        dsimp only [List.length_cons, List.length_nil] at hi hj
        have hboth : cL.hasVert v = true ∧ cR.hasVert v = true := by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact False.elim (hne rfl)
          · exact ⟨h1, h2⟩
          · exact ⟨h2, h1⟩
          · exact False.elim (hne rfl)
        rw [btreeToBagTreeAux_hasVert_iff, btreeToBagTreeAux_hasVert_iff] at hboth
        obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := hboth
        have hv_bL : v ∈ bL := (mem_cutBoundary_iff H l.leaves v).mpr
          ⟨⟨e₁, he1, hi1⟩, ⟨e₂, fun h => hdisj e₂ h he2, hi2⟩⟩
        rw [mem_canonSubset, Bool.or_eq_true, Bool.or_eq_true, memBool_iff, memBool_iff]
        exact Or.inl (Or.inr hv_bL)

private theorem btreeToBagTreeAux_maxBagCard (H : FiniteHypergraph) (r w : Nat)
    (hr : H.HasMaxRank r) :
    ∀ (isRoot : Bool) (t : BTree (Fin H.numE)),
      t.leaves.Nodup →
      t.internalOrder H ≤ w →
      (if isRoot then (∀ e : Fin H.numE, e ∈ t.leaves) else cutOrder H t.leaves ≤ w) →
      (btreeToBagTreeAux H isRoot t).maxBagCard ≤ max r (3 * w / 2)
  | _, .leaf e, _, _, _ => by
      rw [btreeToBagTreeAux, BagTree.maxBagCard_node]
      dsimp only [bagCard]
      rw [List.foldl_nil, Nat.max_zero]
      have h1 : (dedupLits (H.incVerts e)).length ≤ (H.incVerts e).length :=
        length_dedupLits_le _
      exact Nat.le_trans h1 (Nat.le_trans (hr e) (Nat.le_max_left _ _))
  | isRoot, .node l r_t, hnd, hord, htop => by
      rw [BTree.internalOrder_le_iff] at hord
      obtain ⟨hord_L, hord_R, hrec_L, hrec_R⟩ := hord
      have hnd_app := List.nodup_append.mp hnd
      have hL_max := btreeToBagTreeAux_maxBagCard H r w hr false l hnd_app.1 hrec_L hord_L
      have hR_max := btreeToBagTreeAux_maxBagCard H r w hr false r_t hnd_app.2.1 hrec_R hord_R
      rw [btreeToBagTreeAux, BagTree.maxBagCard_node]
      dsimp only [bagCard]
      refine Nat.max_le.mpr ⟨?_, ?_⟩
      · have hlen_le : ∀ xs : List (Fin H.numV), (dedupLits xs).length ≤ xs.length :=
          length_dedupLits_le
        refine Nat.le_trans (hlen_le _) ?_
        cases isRoot with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htop
            have h3 := three_way_boundary_card_le H l.leaves r_t.leaves hnd
            have hsum_le : (cutBoundary H (l.leaves ++ r_t.leaves)).length +
                (cutBoundary H l.leaves).length + (cutBoundary H r_t.leaves).length ≤ 3 * w := by
              have h1 : (cutBoundary H (l.leaves ++ r_t.leaves)).length ≤ w := htop
              have h2 : (cutBoundary H l.leaves).length ≤ w := hord_L
              have h3' : (cutBoundary H r_t.leaves).length ≤ w := hord_R
              omega
            exact Nat.le_trans h3 (Nat.le_trans (Nat.div_le_div_right hsum_le) (Nat.le_max_right _ _))
        | true =>
            simp only [↓reduceIte] at htop
            have hcov_all : ∀ e : Fin H.numE, e ∈ l.leaves ∨ e ∈ r_t.leaves := fun e =>
              List.mem_append.mp (htop e)
            have hsub_bL : ∀ v ∈ canonSubset H.numV (fun v =>
                memBool v [] || memBool v (cutBoundary H l.leaves) ||
                  memBool v (cutBoundary H r_t.leaves)),
                v ∈ cutBoundary H l.leaves := by
              intro v hv
              rw [mem_canonSubset, Bool.or_eq_true, Bool.or_eq_true,
                memBool_iff, memBool_iff, memBool_iff] at hv
              rcases hv with (hnil | hbL) | hbR
              · cases hnil
              · exact hbL
              · obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_iff H r_t.leaves v).mp hbR
                have he1_nL : e₁ ∉ l.leaves := fun h => hnd_app.2.2 e₁ h e₁ he1 rfl
                have he2_L : e₂ ∈ l.leaves := (hcov_all e₂).elim id fun h => False.elim (he2 h)
                exact (mem_cutBoundary_iff H l.leaves v).mpr ⟨⟨e₂, he2_L, hi2⟩, ⟨e₁, he1_nL, hi1⟩⟩
            have hle_bL := nodup_length_le_of_subset _ _ (canonSubset_nodup _ _) hsub_bL
            have hw_le : (cutBoundary H l.leaves).length ≤ w := hord_L
            have h32 : w ≤ 3 * w / 2 := by omega
            exact Nat.le_trans hle_bL (Nat.le_trans hw_le (Nat.le_trans h32 (Nat.le_max_right _ _)))
      · refine foldl_max_le BagTree.maxBagCard (max r (3 * w / 2)) _ 0 (Nat.zero_le _) ?_
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hL_max
        · obtain rfl := List.mem_singleton.mp hc'
          exact hR_max

/-- **Robertson–Seymour Theorem (Direction 2: `tw_le_three_halves_bw`):**
For any finite hypergraph `H` of maximum rank `r` and branch-width `≤ w`, `H` admits a tree
decomposition of width at most `max (r - 1) (3 * w / 2 - 1)` (constructive, `[propext, Quot.sound]`). -/
theorem tw_le_three_halves_bw {H : FiniteHypergraph} {r w : Nat}
    (hr : H.HasMaxRank r) (hbw : HasBranchWidth H w) :
    HasTreeWidth H (max (r - 1) (3 * w / 2 - 1)) := by
  obtain ⟨bd, hbd_w⟩ := hbw
  let isoVerts : List (Fin H.numV) :=
    canonSubset H.numV (fun v => !(List.finRange H.numE).any fun e => H.inc e v)
  let isoLeaves : List (BagTree H.numV) := isoVerts.map fun v => .node [v] []
  have hiso_max : ∀ c ∈ isoLeaves, c.maxBagCard ≤ max r (3 * w / 2) ∨ c.maxBagCard = 1 := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    right
    rfl
  rcases bd with ⟨tr, hemp, hnd_bd, hcov_bd⟩
  cases tr with
  | none =>
      have h0 : H.numE = 0 := hemp.mp rfl
      cases hV : H.numV with
      | zero =>
          refine ⟨{
            root := .node [] []
            vert_covered := fun v => False.elim (Nat.not_lt_zero v.val (hV ▸ v.isLt))
            edge_covered := fun e => False.elim (Nat.not_lt_zero e.val (h0 ▸ e.isLt))
            running_intersection := fun v => False.elim (Nat.not_lt_zero v.val (hV ▸ v.isLt))
          }, Nat.zero_le _⟩
      | succ kV =>
          let v₀ : Fin H.numV := ⟨0, hV ▸ Nat.zero_lt_succ kV⟩
          let vs : List (Fin H.numV) :=
            (List.finRange kV).map fun i => ⟨i.val + 1, hV ▸ Nat.succ_lt_succ i.isLt⟩
          have hcovV : ∀ v : Fin H.numV, v ∈ v₀ :: vs := fun ⟨x, hx⟩ => by
            cases x with
            | zero => exact List.mem_cons_self
            | succ x' =>
                refine List.mem_cons_of_mem _ (List.mem_map.mpr
                  ⟨⟨x', by omega⟩, List.mem_finRange _, Fin.ext rfl⟩)
          have hndV : (v₀ :: vs).Nodup := by
            refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
            · obtain ⟨⟨i, hi⟩, _, heq⟩ := List.mem_map.mp h
              have hv := congrArg Fin.val heq
              dsimp only [v₀] at hv
              exact Nat.zero_ne_add_one i hv.symm
            · refine (List.nodup_map_iff_inj_on (List.nodup_finRange kV)).mpr ?_
              intro a _ b _ heq
              have hv := congrArg Fin.val heq
              dsimp only at hv
              exact Fin.ext (Nat.succ.inj hv)
          let rootTree : BagTree H.numV := .node [v₀] (vs.map fun v => .node [v] [])
          refine ⟨{
            root := rootTree
            vert_covered := fun v => by
              rw [BagTree.hasVert_node, Bool.or_eq_true]
              rcases List.mem_cons.mp (hcovV v) with rfl | hvs
              · exact Or.inl (memBool_iff.mpr List.mem_cons_self)
              · right
                rw [List.any_eq_true]
                refine ⟨.node [v] [], List.mem_map.mpr ⟨v, hvs, rfl⟩, ?_⟩
                rw [BagTree.hasVert_node, Bool.or_eq_true]
                exact Or.inl (memBool_iff.mpr List.mem_cons_self)
            edge_covered := fun e => False.elim (Nat.not_lt_zero e.val (h0 ▸ e.isLt))
            running_intersection := fun v => by
              dsimp only [rootTree]
              rw [BagTree.localRI_node]
              refine ⟨?_, ?_, ?_⟩
              · intro c hc
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
                exact (BagTree.localRI_node _ _ _).mpr
                  ⟨(fun _ h => False.elim (List.not_mem_nil h)),
                   (fun _ h => False.elim (List.not_mem_nil h)),
                   (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
              · intro c hc hvb hvc
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
                have hv0 : v = v₀ := List.mem_singleton.mp hvb
                rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                  memBool_iff, List.mem_singleton] at hvc
                subst hv0; subst hvc
                exfalso
                exact (List.nodup_cons.mp hndV).1 hu
              · intro i j hi hj hne h1 h2
                rw [List.length_map] at hi hj
                rw [List.getElem_map] at h1 h2
                rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                  memBool_iff, List.mem_singleton] at h1 h2
                have heq : vs[i] = vs[j] := h1.symm.trans h2
                exact False.elim (hne ((List.Nodup.getElem_inj_iff (List.nodup_cons.mp hndV).2).mp heq))
          }, ?_⟩
          dsimp only [TreeDecomp.width, rootTree]
          rw [BagTree.maxBagCard_node]
          have hch : (vs.map (fun v => BagTree.node [v] ([] : List (BagTree H.numV)))).foldl
              (fun m c => max m c.maxBagCard) 0 ≤ 1 := by
            refine foldl_max_le BagTree.maxBagCard 1 _ 0 (Nat.zero_le 1) fun c hc => ?_
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
            rw [BagTree.maxBagCard_node]
            exact Nat.le_refl 1
          have hb1 : bagCard [v₀] ≤ 1 := Nat.le_refl 1
          omega
  | some t =>
      have hnd_t : t.leaves.Nodup := by simpa using hnd_bd
      have hcov_t : ∀ e : Fin H.numE, e ∈ t.leaves := by simpa using hcov_bd
      have hord_t : t.internalOrder H ≤ w := by
        dsimp only [BranchDecomp.width] at hbd_w; exact hbd_w
      let base := btreeToBagTreeAux H true t
      let rootTree : BagTree H.numV := .node base.bag (base.children ++ isoLeaves)
      have hbase_has : ∀ v : Fin H.numV, base.hasVert v = true ↔ ∃ e : Fin H.numE, H.inc e v = true := by
        intro v
        rw [btreeToBagTreeAux_hasVert_iff]
        exact ⟨fun ⟨e, _, hi⟩ => ⟨e, hi⟩, fun ⟨e, hi⟩ => ⟨e, hcov_t e, hi⟩⟩
      have hbase_max : base.maxBagCard ≤ max r (3 * w / 2) :=
        btreeToBagTreeAux_maxBagCard H r w hr true t hnd_t hord_t hcov_t
      have hbase_ri : ∀ v : Fin H.numV, base.LocalRI v := fun v =>
        btreeToBagTreeAux_localRI H v true t hnd_t
      have hiso_iff : ∀ v : Fin H.numV, v ∈ isoVerts ↔ ¬ ∃ e : Fin H.numE, H.inc e v = true := by
        intro v
        dsimp only [isoVerts]
        rw [mem_canonSubset]
        constructor
        · intro h ⟨e, he⟩
          cases ha : (List.finRange H.numE).any fun e => H.inc e v with
          | true => rw [ha] at h; cases h
          | false =>
              rw [List.any_eq_false] at ha
              have hf := ha e (List.mem_finRange e)
              rw [he] at hf; exact False.elim (hf rfl)
        · intro h
          have hall : ((List.finRange H.numE).any fun e => H.inc e v) = false := by
            rw [List.any_eq_false]
            intro e _
            cases hev : H.inc e v
            · exact Bool.false_ne_true
            · exact False.elim (h ⟨e, hev⟩)
          rw [hall]; rfl
      refine ⟨{
        root := rootTree
        vert_covered := fun v => by
          rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
          by_cases hinc : ∃ e : Fin H.numE, H.inc e v = true
          · have hb := (hbase_has v).mpr hinc
            cases hbase : base with
            | node b cs =>
                rw [hbase] at hb
                rw [BagTree.hasVert_node, Bool.or_eq_true] at hb
                rcases hb with hmem | hch
                · exact Or.inl hmem
                · obtain ⟨c, hc, hvc⟩ := List.any_eq_true.mp hch
                  exact Or.inr ⟨c, List.mem_append_left _ hc, hvc⟩
          · have hmem : v ∈ isoVerts := (hiso_iff v).mpr hinc
            refine Or.inr ⟨.node [v] [], List.mem_append_right _ (List.mem_map.mpr ⟨v, hmem, rfl⟩), ?_⟩
            rw [BagTree.hasVert_node, Bool.or_eq_true]
            exact Or.inl (memBool_iff.mpr List.mem_cons_self)
        edge_covered := fun e => by
          have hcov := btreeToBagTreeAux_covers H true t e (hcov_t e)
          change base.coversHyperedge H e = true at hcov
          cases hbase : base with
          | node b cs =>
              rw [hbase] at hcov
              rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
              dsimp only [rootTree, BagTree.bag, BagTree.children]
              rw [hbase]
              dsimp only
              rw [BagTree.coversHyperedge_node, Bool.or_eq_true]
              rcases hcov with hbag | hch
              · exact Or.inl hbag
              · obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp hch
                exact Or.inr (List.any_eq_true.mpr ⟨c, List.mem_append_left _ hc, hcc⟩)
        running_intersection := fun v => by
          have hri := hbase_ri v
          cases hbase : base with
          | node b cs =>
              rw [hbase] at hri
              have hbase_has' : base.hasVert v = true ↔ ∃ e : Fin H.numE, H.inc e v = true := hbase_has v
              dsimp only [rootTree, BagTree.bag, BagTree.children]
              rw [hbase]
              rw [BagTree.localRI_node] at hri ⊢
              refine ⟨?_, ?_, ?_⟩
              · intro c hc
                rcases List.mem_append.mp hc with h1 | h2
                · exact hri.1 c h1
                · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2
                  exact (BagTree.localRI_node v [u] []).mpr
                    ⟨(fun _ h => False.elim (List.not_mem_nil h)),
                     (fun _ h => False.elim (List.not_mem_nil h)),
                     (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
              · intro c hc hv_b hv_c
                rcases List.mem_append.mp hc with h1 | h2
                · exact hri.2.1 c h1 hv_b hv_c
                · exfalso
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
                  rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                    memBool_iff, List.mem_singleton] at hv_c
                  subst hv_c
                  have hinc : base.hasVert v = true := by
                    rw [hbase, BagTree.hasVert_node, Bool.or_eq_true]
                    exact Or.inl (memBool_iff.mpr hv_b)
                  exact (hiso_iff v).mp hu (hbase_has'.mp hinc)
              · intro i j hi hj hne h1 h2
                dsimp only at hi hj h1 h2
                by_cases hiL : i < cs.length <;> by_cases hjL : j < cs.length
                · rw [List.getElem_append_left hiL] at h1
                  rw [List.getElem_append_left hjL] at h2
                  exact hri.2.2 i j hiL hjL hne h1 h2
                · exfalso
                  have hjR : j - cs.length < isoLeaves.length := by
                    rw [List.length_append] at hj; omega
                  rw [List.getElem_append_left hiL] at h1
                  rw [List.getElem_append_right (Nat.le_of_not_lt hjL), List.getElem_map] at h2
                  rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                    memBool_iff, List.mem_singleton] at h2
                  have hinc : base.hasVert v = true := by
                    rw [hbase, BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                    exact Or.inr ⟨cs[i], List.getElem_mem hiL, h1⟩
                  have hiso : v ∈ isoVerts := by
                    rw [h2]; exact List.getElem_mem (by simpa [isoLeaves] using hjR)
                  exact (hiso_iff v).mp hiso (hbase_has'.mp hinc)
                · exfalso
                  have hiR : i - cs.length < isoLeaves.length := by
                    rw [List.length_append] at hi; omega
                  rw [List.getElem_append_right (Nat.le_of_not_lt hiL), List.getElem_map] at h1
                  rw [List.getElem_append_left hjL] at h2
                  rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                    memBool_iff, List.mem_singleton] at h1
                  have hinc : base.hasVert v = true := by
                    rw [hbase, BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
                    exact Or.inr ⟨cs[j], List.getElem_mem hjL, h2⟩
                  have hiso : v ∈ isoVerts := by
                    rw [h1]; exact List.getElem_mem (by simpa [isoLeaves] using hiR)
                  exact (hiso_iff v).mp hiso (hbase_has'.mp hinc)
                · exfalso
                  have hiR : i - cs.length < isoLeaves.length := by
                    rw [List.length_append] at hi; omega
                  have hjR : j - cs.length < isoLeaves.length := by
                    rw [List.length_append] at hj; omega
                  have hiR' : i - cs.length < isoVerts.length := by simpa [isoLeaves] using hiR
                  have hjR' : j - cs.length < isoVerts.length := by simpa [isoLeaves] using hjR
                  rw [List.getElem_append_right (Nat.le_of_not_lt hiL), List.getElem_map] at h1
                  rw [List.getElem_append_right (Nat.le_of_not_lt hjL), List.getElem_map] at h2
                  rw [BagTree.hasVert_node, List.any_nil, Bool.or_false,
                    memBool_iff, List.mem_singleton] at h1 h2
                  have heq : isoVerts[i - cs.length] = isoVerts[j - cs.length] := h1.symm.trans h2
                  have hnd_iso : isoVerts.Nodup := canonSubset_nodup _ _
                  have hidx := (List.Nodup.getElem_inj_iff hnd_iso).mp heq
                  have hi_ge : cs.length ≤ i := Nat.le_of_not_lt hiL
                  have hj_ge : cs.length ≤ j := Nat.le_of_not_lt hjL
                  exact hne (by omega)
      }, ?_⟩
      dsimp only [TreeDecomp.width, rootTree]
      rw [BagTree.maxBagCard_node]
      have hroot_max : max (bagCard base.bag)
          ((base.children ++ isoLeaves).foldl (fun m c => max m c.maxBagCard) 0) ≤
          max 1 (max r (3 * w / 2)) := by
        refine Nat.max_le.mpr ⟨?_, ?_⟩
        · exact Nat.le_trans base.bagCard_root_le_maxBagCard
            (Nat.le_trans hbase_max (Nat.le_max_right _ _))
        · refine foldl_max_le BagTree.maxBagCard (max 1 (max r (3 * w / 2))) _ 0
            (Nat.zero_le _) fun c hc => ?_
          rcases List.mem_append.mp hc with h1 | h2
          · exact Nat.le_trans (base.child_maxBagCard_le h1)
              (Nat.le_trans hbase_max (Nat.le_max_right _ _))
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2
            rw [BagTree.maxBagCard_node]
            exact Nat.le_max_left _ _
      omega

/-- Graph specialization (`r = 2`) of Robertson–Seymour equivalence:
for every `TseitinGraph G`, `tw(G) ≤ max 1 (3 * bw(G) / 2 - 1)` (`tw(G) + 1 ≤ max 2 (3 * bw(G) / 2)`). -/
theorem graph_tw_le_three_halves_bw (G : TseitinGraph) {w : Nat}
    (hbw : HasBranchWidth (tseitinToHypergraph G) w) :
    HasTreeWidth (tseitinToHypergraph G) (max 1 (3 * w / 2 - 1)) := by
  have h := tw_le_three_halves_bw (tseitinToHypergraph_maxRank_two G) hbw
  simpa using h

/-! ## Section 4: Carving Decompositions & Edge/Vertex Width Equivalence (`bw ≤ cw ≤ Δ * max 1 bw`) -/

/-- Membership characterization for `incEdges G v`. -/
theorem incEdges_mem_iff (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  dsimp only [incEdges]
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and, Bool.or_eq_true, decide_eq_true_eq]

/-- `incEdges G v` is duplicate-free. -/
theorem incEdges_nodup (G : TseitinGraph) (v : Fin G.numV) : (incEdges G v).Nodup :=
  (List.nodup_finRange G.numE).filter _

/-- Membership characterization for `cutEdges G S`. -/
theorem cutEdges_mem_iff (G : TseitinGraph) (S : List (Fin G.numV)) (e : Fin G.numE) :
    e ∈ cutEdges G S ↔
      ((G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 ∉ S) ∨
      ((G.endpoints e).1 ∉ S ∧ (G.endpoints e).2 ∈ S) := by
  dsimp only [cutEdges]
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  cases hb1 : memBool (G.endpoints e).1 S <;> cases hb2 : memBool (G.endpoints e).2 S
  · have h1 := memBool_false_iff.mp hb1
    have h2 := memBool_false_iff.mp hb2
    constructor
    · intro h; cases h
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
  · have h1 := memBool_false_iff.mp hb1
    have h2 := memBool_iff.mp hb2
    constructor
    · intro _; exact Or.inr ⟨h1, h2⟩
    · intro _; rfl
  · have h1 := memBool_iff.mp hb1
    have h2 := memBool_false_iff.mp hb2
    constructor
    · intro _; exact Or.inl ⟨h1, h2⟩
    · intro _; rfl
  · have h1 := memBool_iff.mp hb1
    have h2 := memBool_iff.mp hb2
    constructor
    · intro h; cases h
    · rintro (⟨_, hn⟩ | ⟨hn, _⟩)
      · exact False.elim (hn h2)
      · exact False.elim (hn h1)

/-- `cutEdges G S` is duplicate-free. -/
theorem cutEdges_nodup (G : TseitinGraph) (S : List (Fin G.numV)) : (cutEdges G S).Nodup :=
  (List.nodup_finRange G.numE).filter _

/-- `(cutEdges G [v]).length = (incEdges G v).length` for every vertex `v`. -/
theorem cutEdges_singleton_length (G : TseitinGraph) (v : Fin G.numV) :
    (cutEdges G [v]).length = (incEdges G v).length := by
  have hiff : ∀ e : Fin G.numE, e ∈ cutEdges G [v] ↔ e ∈ incEdges G v := by
    intro e
    rw [cutEdges_mem_iff, incEdges_mem_iff]
    simp only [List.mem_singleton]
    have hnsl := G.no_self_loop e
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact Or.inl ⟨h1, fun he => hnsl (h1.trans he.symm)⟩
      · exact Or.inr ⟨fun he => hnsl (he.trans h2.symm), h2⟩
  exact Nat.le_antisymm
    (nodup_length_le_of_subset _ _ (cutEdges_nodup G [v]) fun e he => (hiff e).mp he)
    (nodup_length_le_of_subset _ _ (incEdges_nodup G v) fun e he => (hiff e).mpr he)

/-- Symmetry of graph cut size under complementation. -/
theorem cutEdges_compl_length (G : TseitinGraph) (S : List (Fin G.numV)) :
    (cutEdges G ((List.finRange G.numV).filter fun v => !memBool v S)).length =
      (cutEdges G S).length := by
  let S' := (List.finRange G.numV).filter fun v => !memBool v S
  have hS' : ∀ v : Fin G.numV, v ∈ S' ↔ v ∉ S := fun v => by
    dsimp only [S']
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and, Bool.not_eq_true', memBool_false_iff]
  have hiff : ∀ e : Fin G.numE, e ∈ cutEdges G S' ↔ e ∈ cutEdges G S := fun e => by
    rw [cutEdges_mem_iff, cutEdges_mem_iff, hS', hS']
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1, not_not.mp h2⟩)
        (fun ⟨h1, h2⟩ => Or.inl ⟨not_not.mp h1, h2⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨fun hn => hn h1, h2⟩)
        (fun ⟨h1, h2⟩ => Or.inl ⟨h1, fun hn => hn h2⟩)⟩
  exact Nat.le_antisymm
    (nodup_length_le_of_subset _ _ (cutEdges_nodup G S') fun e he => (hiff e).mp he)
    (nodup_length_le_of_subset _ _ (cutEdges_nodup G S) fun e he => (hiff e).mpr he)

/-- Maximum edge-cut size over all leaf cuts and subtree cuts in a vertex carving tree. -/
def BTree.carvingOrder (G : TseitinGraph) : BTree (Fin G.numV) → Nat
  | .leaf v => (cutEdges G [v]).length
  | .node l r =>
      max (max (cutEdges G l.leaves).length (cutEdges G r.leaves).length)
        (max (l.carvingOrder G) (r.carvingOrder G))

/-- Inductive characterization of `BTree.carvingOrder G t ≤ w`. -/
theorem BTree.carvingOrder_le_iff (G : TseitinGraph) (w : Nat) :
    ∀ t : BTree (Fin G.numV),
      t.carvingOrder G ≤ w ↔
        match t with
        | .leaf v => (cutEdges G [v]).length ≤ w
        | .node l r =>
            (cutEdges G l.leaves).length ≤ w ∧ (cutEdges G r.leaves).length ≤ w ∧
            l.carvingOrder G ≤ w ∧ r.carvingOrder G ≤ w
  | .leaf _ => Iff.rfl
  | .node l r => by
      dsimp only [BTree.carvingOrder]
      simp only [Nat.max_le, and_assoc]

/-- A **carving decomposition** of `TseitinGraph G`: empty iff `G.numV = 0`, and otherwise a
full binary tree `t : BTree (Fin G.numV)` whose leaves enumerate all vertices of `G`. -/
structure CarvingDecomp (G : TseitinGraph) where
  -- Underlying binary tree (`none` iff `G.numV = 0`).
  tree : Option (BTree (Fin G.numV))
  -- Emptiness equivalence `tree = none ↔ G.numV = 0`.
  empty_iff : tree = none ↔ G.numV = 0
  -- Every vertex appears at most once as a leaf.
  leaves_nodup : match tree with | none => True | some t => t.leaves.Nodup
  -- Every vertex `v : Fin G.numV` appears as a leaf.
  leaves_cover : match tree with | none => True | some t => ∀ v : Fin G.numV, v ∈ t.leaves

/-- Carving width of a `CarvingDecomp G` (`0` if `G.numV = 0`). -/
def CarvingDecomp.width {G : TseitinGraph} (cd : CarvingDecomp G) : Nat :=
  match cd.tree with
  | none => 0
  | some t => t.carvingOrder G

/-- Existence of a carving decomposition of `G` of width at most `w`. -/
def HasCarvingWidth (G : TseitinGraph) (w : Nat) : Prop :=
  ∃ cd : CarvingDecomp G, cd.width ≤ w

private def listToBTree? {α : Type} : List α → Option (BTree α)
  | [] => none
  | a :: xs => some (rightCombBTree a xs)

private theorem listToBTree?_none_iff {α : Type} (xs : List α) :
    listToBTree? xs = none ↔ xs = [] := by
  cases xs <;> simp [listToBTree?]

private theorem listToBTree?_leaves {α : Type} (xs : List α) (bt : BTree α)
    (h : listToBTree? xs = some bt) : bt.leaves = xs := by
  cases xs with
  | nil => cases h
  | cons a rest =>
      dsimp only [listToBTree?] at h
      injection h with heq; subst heq
      exact rightCombBTree_leaves a rest

private theorem listToBTree?_eq_rightComb {α : Type} {xs : List α} {bt : BTree α}
    (h : listToBTree? xs = some bt) :
    ∃ a rest, xs = a :: rest ∧ bt = rightCombBTree a rest := by
  cases xs with
  | nil => cases h
  | cons a rest =>
      dsimp only [listToBTree?] at h
      injection h with heq
      exact ⟨a, rest, rfl, heq.symm⟩

private theorem mem_of_head?_eq_some {α : Type} {xs : List α} {x : α}
    (h : xs.head? = some x) : x ∈ xs := by
  cases xs with
  | nil => cases h
  | cons a _ =>
      injection h with heq
      exact heq ▸ List.mem_cons_self

private def mergeOptionBTree {α : Type} : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.node l r)

private def trivialCarvingDecompAux (G : TseitinGraph) :
    ∀ (n : Nat), G.numV = n → CarvingDecomp G
  | 0, hV =>
      { tree := none
        empty_iff := Iff.intro (fun _ => hV) (fun _ => rfl)
        leaves_nodup := trivial
        leaves_cover := trivial }
  | k + 1, hV =>
      let v₀ : Fin G.numV := ⟨0, hV ▸ Nat.zero_lt_succ k⟩
      let vs : List (Fin G.numV) :=
        (List.finRange k).map fun i => ⟨i.val + 1, hV ▸ Nat.succ_lt_succ i.isLt⟩
      have hcov : ∀ v : Fin G.numV, v ∈ v₀ :: vs := fun ⟨x, hx⟩ => by
        cases x with
        | zero => exact List.mem_cons_self
        | succ x' =>
            have hx' : x' < k := by rw [hV] at hx; exact Nat.lt_of_succ_lt_succ hx
            exact List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨⟨x', hx'⟩, List.mem_finRange _, Fin.ext rfl⟩)
      have hnd : (v₀ :: vs).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
        · obtain ⟨⟨i, _⟩, _, heq⟩ := List.mem_map.mp h
          have hv := congrArg Fin.val heq
          cases hv
        · refine (List.nodup_map_iff_inj_on (List.nodup_finRange k)).mpr ?_
          intro a _ b _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (Nat.succ.inj hv)
      { tree := some (rightCombBTree v₀ vs)
        empty_iff := Iff.intro
          (fun h => False.elim (Option.some_ne_none _ h))
          (fun h0 => False.elim (Nat.succ_ne_zero k (hV.symm.trans h0)))
        leaves_nodup := by dsimp only; rw [rightCombBTree_leaves]; exact hnd
        leaves_cover := fun v => by rw [rightCombBTree_leaves]; exact hcov v }

/-- Trivial right-comb carving decomposition of width at most `G.numE`. -/
def trivialCarvingDecomp (G : TseitinGraph) : CarvingDecomp G :=
  trivialCarvingDecompAux G G.numV rfl

private theorem cutEdges_length_le_numE (G : TseitinGraph) (S : List (Fin G.numV)) :
    (cutEdges G S).length ≤ G.numE := by
  dsimp only [cutEdges]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])

private theorem carvingOrder_le_numE (G : TseitinGraph) (t : BTree (Fin G.numV)) :
    t.carvingOrder G ≤ G.numE := by
  induction t with
  | leaf v => exact cutEdges_length_le_numE G [v]
  | node l r ihl ihr =>
      rw [BTree.carvingOrder_le_iff]
      exact ⟨cutEdges_length_le_numE G l.leaves, cutEdges_length_le_numE G r.leaves, ihl, ihr⟩

/-- `trivialCarvingDecomp G` has width at most `G.numE`. -/
theorem trivialCarvingDecomp_width_le (G : TseitinGraph) :
    (trivialCarvingDecomp G).width ≤ G.numE := by
  dsimp only [CarvingDecomp.width, trivialCarvingDecomp]
  cases h : (trivialCarvingDecompAux G G.numV rfl).tree with
  | none => exact Nat.zero_le _
  | some t => exact carvingOrder_le_numE G t

/-- Intrinsic carving width `cw(G)` of a `TseitinGraph G`. -/
noncomputable def carvingWidth (G : TseitinGraph) : Nat := by
  classical
  exact Nat.find (⟨G.numE, trivialCarvingDecomp G, trivialCarvingDecomp_width_le G⟩ :
    ∃ w : Nat, HasCarvingWidth G w)

/-- `HasCarvingWidth G w` implies `carvingWidth G ≤ w`. -/
theorem carvingWidth_le_of_hasCarvingWidth {G : TseitinGraph} {w : Nat}
    (hcw : HasCarvingWidth G w) : carvingWidth G ≤ w := by
  classical
  exact Nat.find_min' _ hcw

private theorem mem_cutBoundary_tseitin (G : TseitinGraph) (A : List (Fin G.numE)) (v : Fin G.numV) :
    v ∈ cutBoundary (tseitinToHypergraph G) A ↔
      (∃ e₁ : Fin G.numE, e₁ ∈ A ∧ ((G.endpoints e₁).1 = v ∨ (G.endpoints e₁).2 = v)) ∧
      (∃ e₂ : Fin G.numE, e₂ ∉ A ∧ ((G.endpoints e₂).1 = v ∨ (G.endpoints e₂).2 = v)) := by
  refine (mem_cutBoundary_iff (tseitinToHypergraph G) A v).trans ?_
  constructor
  · rintro ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩
    exact ⟨⟨e₁, h1, by simpa [tseitinToHypergraph] using hi1⟩,
      ⟨e₂, h2, by simpa [tseitinToHypergraph] using hi2⟩⟩
  · rintro ⟨⟨e₁, h1, hi1⟩, ⟨e₂, h2, hi2⟩⟩
    exact ⟨⟨e₁, h1, by simpa [tseitinToHypergraph] using hi1⟩,
      ⟨e₂, h2, by simpa [tseitinToHypergraph] using hi2⟩⟩

private theorem list_sub_cutEdges_map_second (G : TseitinGraph) (S : List (Fin G.numV))
    (A : List (Fin G.numE)) (hA : ∀ e : Fin G.numE, e ∈ A ↔ (G.endpoints e).1 ∈ S) :
    cutOrder (tseitinToHypergraph G) A ≤ (cutEdges G S).length := by
  have hsub : ∀ v : Fin G.numV, v ∈ cutBoundary (tseitinToHypergraph G) A →
      v ∈ (cutEdges G S).map (fun e => (G.endpoints e).2) := by
    intro v hv
    obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_tseitin G A v).mp hv
    by_cases hvS : v ∈ S
    · have he2nS : (G.endpoints e₂).1 ∉ S := fun h => he2 ((hA e₂).mpr h)
      have he2_2 : (G.endpoints e₂).2 = v := hi2.elim (fun h1 => absurd (h1 ▸ hvS) he2nS) id
      have he2_cut : e₂ ∈ cutEdges G S :=
        (cutEdges_mem_iff G S e₂).mpr (Or.inr ⟨he2nS, he2_2.symm ▸ hvS⟩)
      exact List.mem_map.mpr ⟨e₂, he2_cut, he2_2⟩
    · have he1S : (G.endpoints e₁).1 ∈ S := (hA e₁).mp he1
      have he1_2 : (G.endpoints e₁).2 = v := hi1.elim (fun h1 => absurd (h1 ▸ he1S) hvS) id
      have he1_cut : e₁ ∈ cutEdges G S :=
        (cutEdges_mem_iff G S e₁).mpr (Or.inl ⟨he1S, he1_2.symm ▸ hvS⟩)
      exact List.mem_map.mpr ⟨e₁, he1_cut, he1_2⟩
  have hle : (cutBoundary (tseitinToHypergraph G) A).length ≤
      ((cutEdges G S).map (fun e => (G.endpoints e).2)).length :=
    nodup_length_le_of_subset (cutBoundary (tseitinToHypergraph G) A)
      ((cutEdges G S).map (fun e => (G.endpoints e).2)) (canonSubset_nodup _ _) hsub
  simpa only [cutOrder, List.length_map] using hle

private theorem leaf_comb_cutOrder_le (G : TseitinGraph) (v : Fin G.numV)
    (P : List (Fin G.numE)) (hP : ∀ e ∈ P, (G.endpoints e).1 = v) :
    cutOrder (tseitinToHypergraph G) P ≤ (incEdges G v).length := by
  let outPool : List (Fin G.numE) := (incEdges G v).filter fun e => !memBool e P
  let pick (w : Fin G.numV) : Option (Fin G.numE) :=
    if w = v then outPool.head?
    else (P.filter fun e => decide ((G.endpoints e).2 = w)).head?
  have hmem_some : ∀ w : Fin G.numV, w ∈ cutBoundary (tseitinToHypergraph G) P →
      ∃ e : Fin G.numE, pick w = some e ∧ e ∈ incEdges G v ∧
        ((w = v → e ∉ P) ∧ (w ≠ v → e ∈ P ∧ (G.endpoints e).2 = w)) := by
    intro w hw
    obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ := (mem_cutBoundary_tseitin G P w).mp hw
    by_cases hwv : w = v
    · subst hwv
      have he2_in : e₂ ∈ incEdges G w := (incEdges_mem_iff G w e₂).mpr hi2
      have he2_pool : e₂ ∈ outPool := by
        refine List.mem_filter.mpr ⟨he2_in, ?_⟩
        rw [Bool.not_eq_true', memBool_false_iff]; exact he2
      cases hhd : outPool.head? with
      | none =>
          have hnil := List.head?_eq_none_iff.mp hhd
          rw [hnil] at he2_pool; cases he2_pool
      | some e =>
          have he_mem : e ∈ outPool := mem_of_head?_eq_some hhd
          obtain ⟨he_inc, he_np⟩ := List.mem_filter.mp he_mem
          have he_notP : e ∉ P := memBool_false_iff.mp (by simpa only [Bool.not_eq_true'] using he_np)
          refine ⟨e, ?_, he_inc, ⟨fun _ => he_notP, fun hne => False.elim (hne rfl)⟩⟩
          dsimp only [pick]
          simp only [ite_true, hhd]
    · have he1_1 : (G.endpoints e₁).1 = v := hP e₁ he1
      have he1_2 : (G.endpoints e₁).2 = w := hi1.elim (fun h1 => absurd (h1.symm.trans he1_1) hwv) id
      let poolW := P.filter fun e => decide ((G.endpoints e).2 = w)
      have he1_pool : e₁ ∈ poolW := List.mem_filter.mpr ⟨he1, decide_eq_true he1_2⟩
      cases hhd : poolW.head? with
      | none =>
          have hnil := List.head?_eq_none_iff.mp hhd
          rw [hnil] at he1_pool; cases he1_pool
      | some e =>
          have he_mem : e ∈ poolW := mem_of_head?_eq_some hhd
          obtain ⟨he_P, he_2⟩ := List.mem_filter.mp he_mem
          have he_inc : e ∈ incEdges G v := (incEdges_mem_iff G v e).mpr (Or.inl (hP e he_P))
          refine ⟨e, ?_, he_inc, ⟨fun heq => False.elim (hwv heq), fun _ => ⟨he_P, of_decide_eq_true he_2⟩⟩⟩
          dsimp only [pick]
          simp only [eq_false hwv, ite_false, poolW, hhd]
  have hle : (cutBoundary (tseitinToHypergraph G) P).length ≤ ((incEdges G v).map some).length :=
    list_inj_length_le (cutBoundary (tseitinToHypergraph G) P) ((incEdges G v).map some)
      (canonSubset_nodup _ _) pick
      (fun w hw => by
        obtain ⟨e, hpk, he_inc, _⟩ := hmem_some w hw
        rw [hpk]
        exact List.mem_map.mpr ⟨e, he_inc, rfl⟩)
      (fun w₁ hw1 w₂ hw2 heq => by
        obtain ⟨e₁, hpk1, _, hs1a, hs1b⟩ := hmem_some w₁ hw1
        obtain ⟨e₂, hpk2, _, hs2a, hs2b⟩ := hmem_some w₂ hw2
        have he12 : e₁ = e₂ := Option.some.inj (hpk1.symm.trans (heq.trans hpk2))
        by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
        · exact h1.trans h2.symm
        · exact False.elim ((hs1a h1) (he12 ▸ (hs2b h2).1))
        · exact False.elim ((hs2a h2) (he12 ▸ (hs1b h1).1))
        · exact (hs1b h1).2.symm.trans (he12 ▸ (hs2b h2).2))
  simpa only [cutOrder, List.length_map] using hle

private theorem rightCombBTree_internalOrder_subset_left (G : TseitinGraph) (v : Fin G.numV)
    (a : Fin G.numE) (xs : List (Fin G.numE))
    (hsub : ∀ e ∈ a :: xs, (G.endpoints e).1 = v) :
    (rightCombBTree a xs).internalOrder (tseitinToHypergraph G) ≤ (incEdges G v).length := by
  induction xs generalizing a with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
      dsimp only [rightCombBTree]
      change max (cutOrder (tseitinToHypergraph G) (BTree.leaf a).leaves)
          (max (cutOrder (tseitinToHypergraph G) (rightCombBTree b bs).leaves)
            (max ((BTree.leaf a).internalOrder (tseitinToHypergraph G))
              ((rightCombBTree b bs).internalOrder (tseitinToHypergraph G)))) ≤ (incEdges G v).length
      refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨Nat.zero_le _, ?_⟩⟩⟩
      · exact leaf_comb_cutOrder_le G v [a] (fun e he => hsub e (List.mem_singleton.mp he ▸ List.mem_cons_self))
      · rw [rightCombBTree_leaves]
        exact leaf_comb_cutOrder_le G v (b :: bs)
          (fun e he => hsub e (List.mem_cons_of_mem a he))
      · exact ih b (fun e he => hsub e (List.mem_cons_of_mem a he))

private def carvingToBTreeAux (G : TseitinGraph) : BTree (Fin G.numV) → Option (BTree (Fin G.numE))
  | .leaf v => listToBTree? ((List.finRange G.numE).filter fun e => decide ((G.endpoints e).1 = v))
  | .node l r => mergeOptionBTree (carvingToBTreeAux G l) (carvingToBTreeAux G r)

private theorem carvingToBTreeAux_spec (G : TseitinGraph) (w : Nat) :
    ∀ s : BTree (Fin G.numV),
      s.leaves.Nodup →
      s.carvingOrder G ≤ w →
      match carvingToBTreeAux G s with
      | none => ∀ e : Fin G.numE, (G.endpoints e).1 ∉ s.leaves
      | some bt =>
          bt.leaves.Nodup ∧
          (∀ e : Fin G.numE, e ∈ bt.leaves ↔ (G.endpoints e).1 ∈ s.leaves) ∧
          bt.internalOrder (tseitinToHypergraph G) ≤ w
  | .leaf v, _, hord => by
      dsimp only [carvingToBTreeAux]
      let es := (List.finRange G.numE).filter fun e => decide ((G.endpoints e).1 = v)
      have hcov : ∀ e : Fin G.numE, e ∈ es ↔ (G.endpoints e).1 ∈ (BTree.leaf v).leaves := by
        intro e
        dsimp only [es, BTree.leaves]
        rw [List.mem_filter, List.mem_singleton]
        simp only [List.mem_finRange, true_and, decide_eq_true_eq]
      cases hbt : listToBTree? es with
      | none =>
          intro e he
          have hnil := (listToBTree?_none_iff es).mp hbt
          have hm := (hcov e).mpr he
          rw [hnil] at hm; cases hm
      | some bt =>
          have hls := listToBTree?_leaves es bt hbt
          have hnd : bt.leaves.Nodup := by
            rw [hls]; exact (List.nodup_finRange G.numE).filter _
          refine ⟨hnd, fun e => hls ▸ hcov e, ?_⟩
          obtain ⟨a, rest, hes_eq, rfl⟩ := listToBTree?_eq_rightComb hbt
          have hdeg : (incEdges G v).length ≤ w := by
            rw [← cutEdges_singleton_length]
            exact hord
          refine Nat.le_trans
            (rightCombBTree_internalOrder_subset_left G v a rest (fun e he => by
              have hm : e ∈ es := hes_eq ▸ he
              exact of_decide_eq_true (List.mem_filter.mp hm).2))
            hdeg
  | .node l r, hnd, hord => by
      have hnd_app := List.nodup_append.mp hnd
      rw [BTree.carvingOrder_le_iff] at hord
      obtain ⟨hcutL, hcutR, hordL, hordR⟩ := hord
      have hL := carvingToBTreeAux_spec G w l hnd_app.1 hordL
      have hR := carvingToBTreeAux_spec G w r hnd_app.2.1 hordR
      dsimp only [carvingToBTreeAux, mergeOptionBTree]
      cases hbl : carvingToBTreeAux G l with
      | none =>
          rw [hbl] at hL
          cases hbr : carvingToBTreeAux G r with
          | none =>
              rw [hbr] at hR
              intro e he
              rcases List.mem_append.mp he with hl | hr
              · exact hL e hl
              · exact hR e hr
          | some br =>
              rw [hbr] at hR
              obtain ⟨hnd_r, hcov_r, hord_r⟩ := hR
              refine ⟨hnd_r, fun e => (hcov_r e).trans ?_, hord_r⟩
              exact ⟨fun hr => List.mem_append_right _ hr,
                fun hlr => (List.mem_append.mp hlr).elim (fun hl => False.elim (hL e hl)) id⟩
      | some bl =>
          rw [hbl] at hL
          obtain ⟨hnd_l, hcov_l, hord_l⟩ := hL
          cases hbr : carvingToBTreeAux G r with
          | none =>
              rw [hbr] at hR
              refine ⟨hnd_l, fun e => (hcov_l e).trans ?_, hord_l⟩
              exact ⟨fun hl => List.mem_append_left _ hl,
                fun hlr => (List.mem_append.mp hlr).elim id (fun hr => False.elim (hR e hr))⟩
          | some br =>
              rw [hbr] at hR
              obtain ⟨hnd_r, hcov_r, hord_r⟩ := hR
              have hdisj : ∀ a ∈ l.leaves, ∀ b ∈ r.leaves, a ≠ b := hnd_app.2.2
              have hnode_nd : (BTree.node bl br).leaves.Nodup := by
                dsimp only [BTree.leaves]
                refine List.nodup_append.mpr ⟨hnd_l, hnd_r, fun e₁ h1 e₂ h2 heq => ?_⟩
                have he1 := (hcov_l e₁).mp h1
                have he2 := (hcov_r e₂).mp h2
                exact hdisj _ he1 _ he2 (congrArg (fun x => (G.endpoints x).1) heq)
              have hcut_bl : cutOrder (tseitinToHypergraph G) bl.leaves ≤ w :=
                Nat.le_trans (list_sub_cutEdges_map_second G l.leaves bl.leaves hcov_l) hcutL
              have hcut_br : cutOrder (tseitinToHypergraph G) br.leaves ≤ w :=
                Nat.le_trans (list_sub_cutEdges_map_second G r.leaves br.leaves hcov_r) hcutR
              refine ⟨hnode_nd, fun e => ?_, ?_⟩
              · dsimp only [BTree.leaves]
                rw [List.mem_append, hcov_l e, hcov_r e]
                exact List.mem_append.symm
              · change max (cutOrder (tseitinToHypergraph G) bl.leaves)
                    (max (cutOrder (tseitinToHypergraph G) br.leaves)
                      (max (bl.internalOrder (tseitinToHypergraph G))
                        (br.internalOrder (tseitinToHypergraph G)))) ≤ w
                exact Nat.max_le.mpr ⟨hcut_bl, Nat.max_le.mpr ⟨hcut_br, Nat.max_le.mpr ⟨hord_l, hord_r⟩⟩⟩

/-- **Carving-width bounds branch-width (`bw ≤ cw`):**
Every carving decomposition of `TseitinGraph G` of width `w` constructively yields a branch
decomposition of `tseitinToHypergraph G` of width at most `w`. -/
theorem bw_le_cw {G : TseitinGraph} {w : Nat}
    (hcw : HasCarvingWidth G w) : HasBranchWidth (tseitinToHypergraph G) w := by
  let H := tseitinToHypergraph G
  by_cases hE0 : G.numE = 0
  · refine ⟨trivialBranchDecomp H, ?_⟩
    dsimp only [BranchDecomp.width, trivialBranchDecomp]
    cases htr : (trivialBranchDecompAux H H.numE rfl).tree with
    | none => exact Nat.zero_le _
    | some _ =>
        have h0 : H.numE = 0 := hE0
        have := (trivialBranchDecompAux H H.numE rfl).empty_iff.mpr h0
        rw [htr] at this; cases this
  · obtain ⟨cd, hcd_w⟩ := hcw
    rcases cd with ⟨tr, hemp, hnd_cd, hcov_cd⟩
    cases tr with
    | none =>
        have hV0 : G.numV = 0 := hemp.mp rfl
        have hE_lt : 0 < G.numE := Nat.pos_of_ne_zero hE0
        have v := (G.endpoints ⟨0, hE_lt⟩).1
        exact False.elim (Nat.not_lt_zero v.val (hV0 ▸ v.isLt))
    | some t =>
        have hnd_t : t.leaves.Nodup := by simpa using hnd_cd
        have hcov_t : ∀ v : Fin G.numV, v ∈ t.leaves := by simpa using hcov_cd
        have hord_t : t.carvingOrder G ≤ w := by simpa [CarvingDecomp.width] using hcd_w
        have hspec := carvingToBTreeAux_spec G w t hnd_t hord_t
        cases hbt : carvingToBTreeAux G t with
        | none =>
            rw [hbt] at hspec
            have hE_lt : 0 < G.numE := Nat.pos_of_ne_zero hE0
            exact False.elim (hspec ⟨0, hE_lt⟩ (hcov_t _))
        | some bt =>
            rw [hbt] at hspec
            obtain ⟨hnd_bt, hcov_bt, hord_bt⟩ := hspec
            refine ⟨{
              tree := some bt
              empty_iff := Iff.intro
                (fun h => False.elim (Option.some_ne_none _ h))
                (fun h0 => False.elim (hE0 h0))
              leaves_nodup := hnd_bt
              leaves_cover := fun e => (hcov_bt e).mpr (hcov_t _)
            }, hord_bt⟩

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (Δ : Nat)
    (hf : ∀ a ∈ xs, (f a).length ≤ Δ) : (xs.flatMap f).length ≤ Δ * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hf x List.mem_cons_self
      have hxs := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
      rw [Nat.mul_succ]
      omega

private def repEdge? (G : TseitinGraph) (v : Fin G.numV) : Option (Fin G.numE) :=
  (incEdges G v).head?

private theorem cutEdges_length_le_deg_mul_cutOrder (G : TseitinGraph) (Δ : Nat)
    (hdeg : TseitinHasMaxDeg G Δ) (A : List (Fin G.numE)) (S : List (Fin G.numV))
    (hS : ∀ v : Fin G.numV, ∀ e : Fin G.numE, repEdge? G v = some e → (v ∈ S ↔ e ∈ A)) :
    (cutEdges G S).length ≤ Δ * cutOrder (tseitinToHypergraph G) A := by
  have hsub : ∀ e : Fin G.numE, e ∈ cutEdges G S →
      e ∈ (cutBoundary (tseitinToHypergraph G) A).flatMap (incEdges G) := by
    intro e he
    have he_cut := (cutEdges_mem_iff G S e).mp he
    by_cases heA : e ∈ A
    · have hy : ∃ y : Fin G.numV, ((G.endpoints e).1 = y ∨ (G.endpoints e).2 = y) ∧ y ∉ S := by
        rcases he_cut with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨(G.endpoints e).2, Or.inr rfl, h2⟩
        · exact ⟨(G.endpoints e).1, Or.inl rfl, h1⟩
      obtain ⟨y, hy_ep, hy_nS⟩ := hy
      have he_inc : e ∈ incEdges G y := (incEdges_mem_iff G y e).mpr hy_ep
      cases hrep : repEdge? G y with
      | none =>
          have hnil := List.head?_eq_none_iff.mp hrep
          rw [hnil] at he_inc; cases he_inc
      | some ey =>
          have hey_mem : ey ∈ incEdges G y := mem_of_head?_eq_some hrep
          have hey_nA : ey ∉ A := fun h => hy_nS ((hS y ey hrep).mpr h)
          have hiy_e : (tseitinToHypergraph G).inc e y = true := by
            dsimp only [tseitinToHypergraph]
            rw [incEdges_mem_iff] at he_inc
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using he_inc
          have hiy_ey : (tseitinToHypergraph G).inc ey y = true := by
            dsimp only [tseitinToHypergraph]
            rw [incEdges_mem_iff] at hey_mem
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using hey_mem
          have hy_bd : y ∈ cutBoundary (tseitinToHypergraph G) A :=
            (mem_cutBoundary_iff (tseitinToHypergraph G) A y).mpr ⟨⟨e, heA, hiy_e⟩, ⟨ey, hey_nA, hiy_ey⟩⟩
          exact List.mem_flatMap.mpr ⟨y, hy_bd, he_inc⟩
    · have hx : ∃ x : Fin G.numV, ((G.endpoints e).1 = x ∨ (G.endpoints e).2 = x) ∧ x ∈ S := by
        rcases he_cut with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨(G.endpoints e).1, Or.inl rfl, h1⟩
        · exact ⟨(G.endpoints e).2, Or.inr rfl, h2⟩
      obtain ⟨x, hx_ep, hx_S⟩ := hx
      have he_inc : e ∈ incEdges G x := (incEdges_mem_iff G x e).mpr hx_ep
      cases hrep : repEdge? G x with
      | none =>
          have hnil := List.head?_eq_none_iff.mp hrep
          rw [hnil] at he_inc; cases he_inc
      | some ex =>
          have hex_mem : ex ∈ incEdges G x := mem_of_head?_eq_some hrep
          have hex_A : ex ∈ A := (hS x ex hrep).mp hx_S
          have hix_ex : (tseitinToHypergraph G).inc ex x = true := by
            dsimp only [tseitinToHypergraph]
            rw [incEdges_mem_iff] at hex_mem
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using hex_mem
          have hix_e : (tseitinToHypergraph G).inc e x = true := by
            dsimp only [tseitinToHypergraph]
            rw [incEdges_mem_iff] at he_inc
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using he_inc
          have hx_bd : x ∈ cutBoundary (tseitinToHypergraph G) A :=
            (mem_cutBoundary_iff (tseitinToHypergraph G) A x).mpr ⟨⟨ex, hex_A, hix_ex⟩, ⟨e, heA, hix_e⟩⟩
          exact List.mem_flatMap.mpr ⟨x, hx_bd, he_inc⟩
  have hle1 : (cutEdges G S).length ≤ ((cutBoundary (tseitinToHypergraph G) A).flatMap (incEdges G)).length :=
    nodup_length_le_of_subset (cutEdges G S)
      ((cutBoundary (tseitinToHypergraph G) A).flatMap (incEdges G))
      (cutEdges_nodup G S) hsub
  have hle2 := length_flatMap_le (cutBoundary (tseitinToHypergraph G) A) (incEdges G) Δ (fun v _ => hdeg v)
  exact Nat.le_trans hle1 hle2

private def branchToCarvingAux (G : TseitinGraph) : BTree (Fin G.numE) → Option (BTree (Fin G.numV))
  | .leaf e => listToBTree? ((List.finRange G.numV).filter fun v => decide (repEdge? G v = some e))
  | .node l r => mergeOptionBTree (branchToCarvingAux G l) (branchToCarvingAux G r)

private theorem branchToCarvingAux_spec (G : TseitinGraph) (Δ w : Nat)
    (hdeg : TseitinHasMaxDeg G Δ) :
    ∀ s : BTree (Fin G.numE),
      s.leaves.Nodup →
      s.internalOrder (tseitinToHypergraph G) ≤ w →
      match branchToCarvingAux G s with
      | none => ∀ v : Fin G.numV, ∀ e ∈ s.leaves, repEdge? G v ≠ some e
      | some ct =>
          ct.leaves.Nodup ∧
          (∀ v : Fin G.numV, v ∈ ct.leaves ↔ ∃ e ∈ s.leaves, repEdge? G v = some e) ∧
          ct.carvingOrder G ≤ Δ * max 1 w
  | .leaf e, _, _ => by
      dsimp only [branchToCarvingAux]
      let vs := (List.finRange G.numV).filter fun v => decide (repEdge? G v = some e)
      have hcov : ∀ v : Fin G.numV, v ∈ vs ↔ ∃ e' ∈ (BTree.leaf e).leaves, repEdge? G v = some e' := by
        intro v
        dsimp only [vs, BTree.leaves]
        rw [List.mem_filter]
        simp only [List.mem_finRange, true_and, decide_eq_true_eq, List.mem_singleton, exists_eq_left]
      cases hct : listToBTree? vs with
      | none =>
          intro v e' he' hrep
          have hnil := (listToBTree?_none_iff vs).mp hct
          have hv := (hcov v).mpr ⟨e', he', hrep⟩
          rw [hnil] at hv; cases hv
      | some ct =>
          have hls := listToBTree?_leaves vs ct hct
          have hnd : ct.leaves.Nodup := by rw [hls]; exact (List.nodup_finRange G.numV).filter _
          have hvs_sub : ∀ v ∈ vs, v = (G.endpoints e).1 ∨ v = (G.endpoints e).2 := by
            intro v hv
            have hrep : repEdge? G v = some e := of_decide_eq_true (List.mem_filter.mp hv).2
            have hmem := mem_of_head?_eq_some hrep
            rw [incEdges_mem_iff] at hmem
            exact hmem.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
          have hvs_len : vs.length ≤ 2 := by
            have := nodup_length_le_of_subset vs [(G.endpoints e).1, (G.endpoints e).2]
              ((List.nodup_finRange G.numV).filter _) (fun v hv => by
                rcases hvs_sub v hv with h1 | h2
                · exact h1 ▸ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (h2 ▸ List.mem_cons_self))
            simpa using this
          have hdeg_le : ∀ v : Fin G.numV, (cutEdges G [v]).length ≤ Δ * max 1 w := fun v => by
            rw [cutEdges_singleton_length]
            have h1 : 1 ≤ max 1 w := Nat.le_max_left 1 w
            have hmul := Nat.mul_le_mul_left Δ h1
            exact Nat.le_trans (hdeg v) (by simpa using hmul)
          refine ⟨hnd, fun v => hls ▸ hcov v, ?_⟩
          obtain ⟨v₀, rest, hvs_eq, rfl⟩ := listToBTree?_eq_rightComb hct
          cases rest with
          | nil => exact hdeg_le v₀
          | cons v₁ rest2 =>
              cases rest2 with
              | nil =>
                  dsimp only [rightCombBTree]
                  rw [BTree.carvingOrder_le_iff]
                  exact ⟨hdeg_le v₀, hdeg_le v₁, hdeg_le v₀, hdeg_le v₁⟩
              | cons v₂ rest3 =>
                  rw [hvs_eq] at hvs_len
                  simp only [List.length_cons] at hvs_len
                  omega
  | .node l r, hnd, hord => by
      have hnd_app := List.nodup_append.mp hnd
      dsimp only [BTree.internalOrder] at hord
      have hcutL : cutOrder (tseitinToHypergraph G) l.leaves ≤ w :=
        Nat.le_trans (Nat.le_max_left _ _) hord
      have hord1 : max (cutOrder (tseitinToHypergraph G) r.leaves)
          (max (l.internalOrder (tseitinToHypergraph G))
            (r.internalOrder (tseitinToHypergraph G))) ≤ w :=
        Nat.le_trans (Nat.le_max_right _ _) hord
      have hcutR : cutOrder (tseitinToHypergraph G) r.leaves ≤ w :=
        Nat.le_trans (Nat.le_max_left _ _) hord1
      have hord2 : max (l.internalOrder (tseitinToHypergraph G))
          (r.internalOrder (tseitinToHypergraph G)) ≤ w :=
        Nat.le_trans (Nat.le_max_right _ _) hord1
      have hordL : l.internalOrder (tseitinToHypergraph G) ≤ w :=
        Nat.le_trans (Nat.le_max_left _ _) hord2
      have hordR : r.internalOrder (tseitinToHypergraph G) ≤ w :=
        Nat.le_trans (Nat.le_max_right _ _) hord2
      have hL := branchToCarvingAux_spec G Δ w hdeg l hnd_app.1 hordL
      have hR := branchToCarvingAux_spec G Δ w hdeg r hnd_app.2.1 hordR
      dsimp only [branchToCarvingAux, mergeOptionBTree]
      cases hcl : branchToCarvingAux G l with
      | none =>
          rw [hcl] at hL
          cases hcr : branchToCarvingAux G r with
          | none =>
              rw [hcr] at hR
              intro v e he hrep
              rcases List.mem_append.mp he with hl | hr
              · exact hL v e hl hrep
              · exact hR v e hr hrep
          | some ctR =>
              rw [hcr] at hR
              obtain ⟨hnd_r, hcov_r, hord_r⟩ := hR
              refine ⟨hnd_r, fun v => (hcov_r v).trans ?_, hord_r⟩
              exact ⟨fun ⟨e, he, hr⟩ => ⟨e, List.mem_append_right _ he, hr⟩,
                fun ⟨e, he, hr⟩ => (List.mem_append.mp he).elim
                  (fun hl => False.elim (hL v e hl hr)) (fun hr' => ⟨e, hr', hr⟩)⟩
      | some ctL =>
          rw [hcl] at hL
          obtain ⟨hnd_l, hcov_l, hord_l⟩ := hL
          cases hcr : branchToCarvingAux G r with
          | none =>
              rw [hcr] at hR
              refine ⟨hnd_l, fun v => (hcov_l v).trans ?_, hord_l⟩
              exact ⟨fun ⟨e, he, hr⟩ => ⟨e, List.mem_append_left _ he, hr⟩,
                fun ⟨e, he, hr⟩ => (List.mem_append.mp he).elim
                  (fun hl' => ⟨e, hl', hr⟩) (fun hr' => False.elim (hR v e hr' hr))⟩
          | some ctR =>
              rw [hcr] at hR
              obtain ⟨hnd_r, hcov_r, hord_r⟩ := hR
              have hdisj : ∀ v, v ∈ ctL.leaves → v ∈ ctR.leaves → False := by
                intro v h1 h2
                obtain ⟨e₁, he1, hrep1⟩ := (hcov_l v).mp h1
                obtain ⟨e₂, he2, hrep2⟩ := (hcov_r v).mp h2
                have heq : e₁ = e₂ := Option.some.inj (hrep1.symm.trans hrep2)
                exact hnd_app.2.2 e₁ he1 e₂ he2 heq
              have hnd_lr : (BTree.node ctL ctR).leaves.Nodup :=
                List.nodup_append.mpr ⟨hnd_l, hnd_r, fun v h1 u h2 heq => hdisj v h1 (heq ▸ h2)⟩
              have hS_l : ∀ v : Fin G.numV, ∀ e : Fin G.numE,
                  repEdge? G v = some e → (v ∈ ctL.leaves ↔ e ∈ l.leaves) := fun v e hrep => by
                rw [hcov_l v]
                refine ⟨fun ⟨e', he', hr'⟩ => ?_, fun he => ⟨e, he, hrep⟩⟩
                have := Option.some.inj (hrep.symm.trans hr')
                exact this ▸ he'
              have hS_r : ∀ v : Fin G.numV, ∀ e : Fin G.numE,
                  repEdge? G v = some e → (v ∈ ctR.leaves ↔ e ∈ r.leaves) := fun v e hrep => by
                rw [hcov_r v]
                refine ⟨fun ⟨e', he', hr'⟩ => ?_, fun he => ⟨e, he, hrep⟩⟩
                have := Option.some.inj (hrep.symm.trans hr')
                exact this ▸ he'
              have hcut_l : (cutEdges G ctL.leaves).length ≤ Δ * max 1 w :=
                Nat.le_trans (cutEdges_length_le_deg_mul_cutOrder G Δ hdeg l.leaves ctL.leaves hS_l)
                  (Nat.mul_le_mul_left Δ (Nat.le_trans hcutL (Nat.le_max_right 1 w)))
              have hcut_r : (cutEdges G ctR.leaves).length ≤ Δ * max 1 w :=
                Nat.le_trans (cutEdges_length_le_deg_mul_cutOrder G Δ hdeg r.leaves ctR.leaves hS_r)
                  (Nat.mul_le_mul_left Δ (Nat.le_trans hcutR (Nat.le_max_right 1 w)))
              refine ⟨hnd_lr, fun v => ?_, ?_⟩
              · dsimp only [BTree.leaves]
                rw [List.mem_append, hcov_l v, hcov_r v]
                exact ⟨fun h => h.elim (fun ⟨e, he, hr⟩ => ⟨e, List.mem_append_left _ he, hr⟩)
                    (fun ⟨e, he, hr⟩ => ⟨e, List.mem_append_right _ he, hr⟩),
                  fun ⟨e, he, hr⟩ => (List.mem_append.mp he).elim
                    (fun hl => Or.inl ⟨e, hl, hr⟩) (fun hr' => Or.inr ⟨e, hr', hr⟩)⟩
              · rw [BTree.carvingOrder_le_iff]
                exact ⟨hcut_l, hcut_r, hord_l, hord_r⟩

private theorem iso_subset_cutEdges_zero (G : TseitinGraph) (U : List (Fin G.numV))
    (hiso : ∀ v ∈ U, repEdge? G v = none) :
    (cutEdges G U).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  have hcut := (cutEdges_mem_iff G U e).mp he
  have hcheck : ∀ v ∈ U, (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v → False := by
    intro v hv hep
    have hnil := List.head?_eq_none_iff.mp (hiso v hv)
    have hinc := (incEdges_mem_iff G v e).mpr hep
    rw [hnil] at hinc; cases hinc
  rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hcheck _ h1 (Or.inl rfl)
  · exact hcheck _ h2 (Or.inr rfl)

private theorem iso_rightComb_carvingOrder_zero (G : TseitinGraph)
    (a : Fin G.numV) (xs : List (Fin G.numV))
    (hiso : ∀ v ∈ a :: xs, repEdge? G v = none) :
    (rightCombBTree a xs).carvingOrder G = 0 := by
  induction xs generalizing a with
  | nil =>
      dsimp only [rightCombBTree, BTree.carvingOrder]
      exact iso_subset_cutEdges_zero G [a] (fun v hv => hiso v (by simpa using hv))
  | cons b bs ih =>
      dsimp only [rightCombBTree, BTree.carvingOrder]
      have h1 : (cutEdges G (BTree.leaf a).leaves).length = 0 :=
        iso_subset_cutEdges_zero G (BTree.leaf a).leaves (fun v hv => by
          dsimp only [BTree.leaves] at hv
          exact hiso v ((List.mem_singleton.mp hv) ▸ List.mem_cons_self))
      have h2 : (cutEdges G (rightCombBTree b bs).leaves).length = 0 :=
        iso_subset_cutEdges_zero G (rightCombBTree b bs).leaves (fun v hv => by
          rw [rightCombBTree_leaves] at hv
          exact hiso v (List.mem_cons_of_mem a hv))
      have hL : (BTree.leaf a).carvingOrder G = 0 :=
        iso_subset_cutEdges_zero G [a] (fun v hv =>
          hiso v ((List.mem_singleton.mp hv) ▸ List.mem_cons_self))
      dsimp only [BTree.carvingOrder] at hL
      have hR := ih b (fun v hv => hiso v (List.mem_cons_of_mem a hv))
      rw [h1, h2, hL, hR]
      rfl

/-- **Degree × branch-width bounds carving-width (`cw ≤ Δ * max 1 bw`):**
Every graph of maximum degree `Δ` and branch-width `w` admits a carving decomposition of
width at most `Δ * max 1 w`. -/
theorem cw_le_deg_mul_bw {G : TseitinGraph} {Δ w : Nat}
    (hdeg : TseitinHasMaxDeg G Δ) (hbw : HasBranchWidth (tseitinToHypergraph G) w) :
    HasCarvingWidth G (Δ * max 1 w) := by
  by_cases hV0 : G.numV = 0
  · refine ⟨trivialCarvingDecomp G, ?_⟩
    dsimp only [CarvingDecomp.width, trivialCarvingDecomp]
    cases htr : (trivialCarvingDecompAux G G.numV rfl).tree with
    | none => exact Nat.zero_le _
    | some _ =>
        have := (trivialCarvingDecompAux G G.numV rfl).empty_iff.mpr hV0
        rw [htr] at this; cases this
  · obtain ⟨bd, hbd_w⟩ := hbw
    rcases bd with ⟨tr, hemp, hnd_bd, hcov_bd⟩
    cases tr with
    | none =>
        have hE0 : G.numE = 0 := hemp.mp rfl
        refine ⟨trivialCarvingDecomp G, ?_⟩
        exact Nat.le_trans (trivialCarvingDecomp_width_le G) (by rw [hE0]; exact Nat.zero_le _)
    | some bt =>
        let bt' : BTree (Fin G.numE) := bt
        have hnd_bt : bt'.leaves.Nodup := hnd_bd
        have hcov_bt : ∀ e : Fin G.numE, e ∈ bt'.leaves := fun e => hcov_bd e
        have hord_bt : bt'.internalOrder (tseitinToHypergraph G) ≤ w := hbd_w
        let isoV := (List.finRange G.numV).filter fun v => decide (repEdge? G v = none)
        have hiso_nd : isoV.Nodup := (List.nodup_finRange G.numV).filter _
        have hiso_iff : ∀ v : Fin G.numV, v ∈ isoV ↔ repEdge? G v = none := fun v => by
          dsimp only [isoV]
          rw [List.mem_filter]
          simp only [List.mem_finRange, true_and, decide_eq_true_eq]
        have hspec := branchToCarvingAux_spec G Δ w hdeg bt' hnd_bt hord_bt
        let optIso := listToBTree? isoV
        let optMain := branchToCarvingAux G bt'
        cases hmain : optMain with
        | none =>
            dsimp only [optMain] at hmain
            rw [hmain] at hspec
            have hall_iso : ∀ v : Fin G.numV, repEdge? G v = none := fun v => by
              cases hrep : repEdge? G v with
              | none => rfl
              | some e => exact False.elim (hspec v e (hcov_bt e) hrep)
            cases hiso : optIso with
            | none =>
                have hnil := (listToBTree?_none_iff isoV).mp hiso
                have hpos : 0 < G.numV := Nat.pos_of_ne_zero hV0
                have hv := (hiso_iff ⟨0, hpos⟩).mpr (hall_iso ⟨0, hpos⟩)
                rw [hnil] at hv; cases hv
            | some isoT =>
                have hls := listToBTree?_leaves isoV isoT hiso
                have hord_iso : isoT.carvingOrder G ≤ Δ * max 1 w := by
                  obtain ⟨a, xs, hiso_eq, rfl⟩ := listToBTree?_eq_rightComb hiso
                  rw [iso_rightComb_carvingOrder_zero G a xs
                    (fun v hv => (hiso_iff v).mp (hiso_eq ▸ hv))]
                  exact Nat.zero_le _
                refine ⟨{
                  tree := some isoT
                  empty_iff := Iff.intro
                    (fun h => False.elim (Option.some_ne_none _ h))
                    (fun h0 => False.elim (hV0 h0))
                  leaves_nodup := by dsimp only; rw [hls]; exact hiso_nd
                  leaves_cover := fun v => hls ▸ (hiso_iff v).mpr (hall_iso v)
                }, hord_iso⟩
        | some mainT =>
            dsimp only [optMain] at hmain
            rw [hmain] at hspec
            obtain ⟨hnd_m, hcov_m, hord_m⟩ := hspec
            have hmain_cov_noniso : ∀ v : Fin G.numV, repEdge? G v ≠ none → v ∈ mainT.leaves := by
              intro v hv
              cases hrep : repEdge? G v with
              | none => exact False.elim (hv hrep)
              | some e => exact (hcov_m v).mpr ⟨e, hcov_bt e, hrep⟩
            cases hiso : optIso with
            | none =>
                have hnil := (listToBTree?_none_iff isoV).mp hiso
                refine ⟨{
                  tree := some mainT
                  empty_iff := Iff.intro
                    (fun h => False.elim (Option.some_ne_none _ h))
                    (fun h0 => False.elim (hV0 h0))
                  leaves_nodup := hnd_m
                  leaves_cover := fun v => hmain_cov_noniso v fun hnone => by
                    have hv := (hiso_iff v).mpr hnone
                    rw [hnil] at hv; cases hv
                }, hord_m⟩
            | some isoT =>
                have hls := listToBTree?_leaves isoV isoT hiso
                have hord_iso : isoT.carvingOrder G ≤ Δ * max 1 w := by
                  obtain ⟨a, xs, hiso_eq, rfl⟩ := listToBTree?_eq_rightComb hiso
                  rw [iso_rightComb_carvingOrder_zero G a xs
                    (fun v hv => (hiso_iff v).mp (hiso_eq ▸ hv))]
                  exact Nat.zero_le _
                have hcut_iso : (cutEdges G isoT.leaves).length ≤ Δ * max 1 w := by
                  rw [hls, iso_subset_cutEdges_zero G isoV (fun v hv => (hiso_iff v).mp hv)]
                  exact Nat.zero_le _
                have hcut_main : (cutEdges G mainT.leaves).length ≤ Δ * max 1 w := by
                  have hcompl : ∀ e : Fin G.numE, e ∈ cutEdges G mainT.leaves → False := by
                    intro e he
                    have hc := (cutEdges_mem_iff G mainT.leaves e).mp he
                    have hmem1 : (G.endpoints e).1 ∈ mainT.leaves :=
                      hmain_cov_noniso _ fun hn => by
                        have hnil := List.head?_eq_none_iff.mp hn
                        have hinc := (incEdges_mem_iff G _ e).mpr (Or.inl rfl)
                        rw [hnil] at hinc; cases hinc
                    have hmem2 : (G.endpoints e).2 ∈ mainT.leaves :=
                      hmain_cov_noniso _ fun hn => by
                        have hnil := List.head?_eq_none_iff.mp hn
                        have hinc := (incEdges_mem_iff G _ e).mpr (Or.inr rfl)
                        rw [hnil] at hinc; cases hinc
                    rcases hc with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact h2 hmem2
                    · exact h1 hmem1
                  have hnil : cutEdges G mainT.leaves = [] :=
                    List.eq_nil_iff_forall_not_mem.mpr hcompl
                  rw [hnil, List.length_nil]
                  exact Nat.zero_le _
                have hdisj_im : ∀ v, v ∈ isoT.leaves → v ∈ mainT.leaves → False := by
                  intro v h1 h2
                  rw [hls] at h1
                  obtain ⟨e, _, hrep⟩ := (hcov_m v).mp h2
                  rw [(hiso_iff v).mp h1] at hrep; cases hrep
                refine ⟨{
                  tree := some (.node isoT mainT)
                  empty_iff := Iff.intro
                    (fun h => False.elim (Option.some_ne_none _ h))
                    (fun h0 => False.elim (hV0 h0))
                  leaves_nodup := List.nodup_append.mpr
                    ⟨by rw [hls]; exact hiso_nd, hnd_m, fun v h1 u h2 heq => hdisj_im v h1 (heq ▸ h2)⟩
                  leaves_cover := fun v => by
                    dsimp only [BTree.leaves]
                    rw [List.mem_append, hls]
                    by_cases hn : repEdge? G v = none
                    · exact Or.inl ((hiso_iff v).mpr hn)
                    · exact Or.inr (hmain_cov_noniso v hn)
                }, (BTree.carvingOrder_le_iff G (Δ * max 1 w) (.node isoT mainT)).mpr
                    ⟨hcut_iso, hcut_main, hord_iso, hord_m⟩⟩

/-- **Carving-width vs. branch-width sandwich:**
For every `TseitinGraph G` with maximum degree `Δ`, `bw(G) ≤ cw(G) ≤ Δ * max 1 (bw(G))`. -/
theorem bw_cw_sandwich (G : TseitinGraph) {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) :
    branchWidth (tseitinToHypergraph G) ≤ carvingWidth G ∧
    carvingWidth G ≤ Δ * max 1 (branchWidth (tseitinToHypergraph G)) := by
  classical
  have hcw : HasCarvingWidth G (carvingWidth G) :=
    Nat.find_spec (⟨G.numE, trivialCarvingDecomp G, trivialCarvingDecomp_width_le G⟩ :
      ∃ w : Nat, HasCarvingWidth G w)
  have hbw : HasBranchWidth (tseitinToHypergraph G) (branchWidth (tseitinToHypergraph G)) :=
    Nat.find_spec (⟨(tseitinToHypergraph G).numV, trivialBranchDecomp _,
      (trivialBranchDecomp _).width_le_numV⟩ : ∃ w : Nat, HasBranchWidth (tseitinToHypergraph G) w)
  exact ⟨branchWidth_le_of_hasBranchWidth (bw_le_cw hcw),
    carvingWidth_le_of_hasCarvingWidth (cw_le_deg_mul_bw hdeg hbw)⟩

end PNP.GraphBranchWidthAndTreeWidthCore


