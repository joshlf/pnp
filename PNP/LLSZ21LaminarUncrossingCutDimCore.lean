/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LLSZ '21 Module 1A: Laminar Uncrossing & Extremal Cut Dimension `2n - 3` Core

This module develops the graph-theoretic, laminar-combinatorial, and uncrossing foundations of
Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang, *On the Cut Dimension of a Graph*,
36th Computational Complexity Conference (CCC 2021), LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35
(`https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv preprint
`https://doi.org/10.48550/arXiv.2011.05085`):

1. **Weighted Undirected Graphs, Cuts, & Cut Dimension (`Section 1`):**
   - Represents unordered edge slots canonically via `EdgeSlot n := { p : Fin n × Fin n // p.1 < p.2 }`
     of cardinality `Nat.choose n 2`, defines `WeightedGraph n F` over any linearly ordered field
     `F`, cut weight `cutWeight`, minimum cut weight `minCutWeight`, characteristic vectors
     `cutSlotVec` / `cutEdgeVec`, cut dimension `cutDim`, and `α`-near-mincut dimension
     `nearMinCutDim`, proving exact equivalence between ambient edge-slot and support-edge spans.
2. **Overlap, Crossing, Laminarity, & Beach Representation (`Section 2`, `Claim 4`):**
   - Formalizes `SetsOverlap`, `SetsCross`, `IsLaminar`, `IsProperOn`, `IsComplementFreeOn`,
     `IsCrossFree`, and the vertex-`0`-avoiding beach map `beachShore` / `beach`, proving that the
     beach of any cross-free cut family is proper, complement-free, and laminar.
3. **Quadrangle Identity & Crossing Mincut Closure (`Section 3`, `Claim 5`, `Proposition 45`):**
   - Proves the exact edgewise quadrangle identity
     `cutSlotVec X + cutSlotVec Y = cutSlotVec (X ∩ Y) + cutSlotVec (X ∪ Y) + 2 • betweenSlotVec (X \ Y) (Y \ X)`,
     cut-function submodularity, closure of mincuts under crossing intersections/unions, and the
     Dinitz–Karzanov–Lomonosov quadrangle identity for crossing mincuts.
4. **Repaired Laminar Cardinality (`Section 4`, `Lemma 16`, `Remark 17`, `Corollary 18`):**
   - Proves `|𝒢| ≤ 2n - 2` for every proper laminar family on `n ≥ 1` elements (explicitly covering
     the `n = 1` base case needed by recursive sub-families) and `|𝒢| ≤ 2n - 3` when `𝒢` is also
     complement-free (explicitly covering the empty `m = 0` maximal-set branch), plus both `n = 6`
     saturators of Remark 17 and `Corollary 18`.
5. **Jain's Uncrossing Spanning Lemma & Main Upper Bound (`Section 5`, `Lemmas 46, 19`, `Theorem 1`):**
   - Proves strict overlap reduction (`Lemma 46`), maximal cross-free spanning of all mincut
     vectors (`Lemma 19`), and `Theorem 1`: `cutDim G hn ≤ 2 * n - 3` for every `n ≥ 2` and every
     weighted undirected graph `G`.

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21LaminarUncrossingCutDimCore

open scoped BigOperators

/-! ## Section 1: Edge Slots, Weighted Undirected Graphs, Cuts, & Cut Dimension -/

/-- Canonical unordered edge slot `{u, v}` on `Fin n`, represented by the strictly ordered pair
`(u, v)` with `u < v`. -/
abbrev EdgeSlot (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- Smart constructor mapping any pair of distinct vertices `u ≠ v` to its canonical `EdgeSlot n`. -/
def mkEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : EdgeSlot n :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- `mkEdge` is symmetric in its two distinct endpoints. -/
theorem mkEdge_symm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    mkEdge u v h = mkEdge v u h.symm := by
  unfold mkEdge
  by_cases hlt : u < v
  · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · have hlt2 : v < u := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [hlt, hlt2]

/-- Reconstructing an `EdgeSlot` from its two endpoints returns the original slot. -/
@[simp] theorem mkEdge_eta {n : ℕ} (e : EdgeSlot n) :
    mkEdge e.val.1 e.val.2 (ne_of_lt e.property) = e := by
  unfold mkEdge
  simp [e.property]

/-- Two `EdgeSlot`s are equal iff their unordered endpoint pairs coincide. -/
theorem mkEdge_eq_iff {n : ℕ} {u v a b : Fin n} (huv : u ≠ v) (hab : a ≠ b) :
    mkEdge u v huv = mkEdge a b hab ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  unfold mkEdge
  constructor
  · intro heq
    split_ifs at heq with h1 h2 h2
    · cases heq; exact Or.inl ⟨rfl, rfl⟩
    · cases heq; exact Or.inr ⟨rfl, rfl⟩
    · cases heq; exact Or.inr ⟨rfl, rfl⟩
    · cases heq; exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkEdge_symm u v huv

/-- Exact cardinality of `EdgeSlot n`: there are `Nat.choose n 2` unordered pairs of distinct
vertices in `Fin n`. -/
theorem card_edgeSlot (n : ℕ) : Fintype.card (EdgeSlot n) = Nat.choose n 2 := by
  induction n with
  | zero =>
      simp
  | succ k ih =>
      have hcard : Fintype.card (EdgeSlot (k + 1)) =
          Fintype.card (EdgeSlot k) + k := by
        let f : EdgeSlot k ⊕ Fin k → EdgeSlot (k + 1) :=
          Sum.elim
            (fun e => ⟨(e.val.1.castSucc, e.val.2.castSucc),
              Fin.castSucc_lt_castSucc_iff.mpr e.property⟩)
            (fun i => ⟨(i.castSucc, Fin.last k), Fin.castSucc_lt_last i⟩)
        let g : EdgeSlot (k + 1) → EdgeSlot k ⊕ Fin k := fun e =>
          if hlast : e.val.2 = Fin.last k then
            Sum.inr ⟨e.val.1.val, by
              have hlt : e.val.1.val < e.val.2.val := e.property
              rw [hlast] at hlt
              exact hlt⟩
          else
            let j : Fin k := ⟨e.val.2.val, Nat.lt_of_le_of_ne
              (Nat.le_of_lt_succ e.val.2.isLt) (fun heq => hlast (Fin.ext heq))⟩
            let i : Fin k := ⟨e.val.1.val, lt_trans e.property j.isLt⟩
            Sum.inl ⟨(i, j), e.property⟩
        have hfg : Function.LeftInverse g f := by
          intro x
          cases x with
          | inl e =>
              have hne : e.val.2.castSucc ≠ Fin.last k := Fin.castSucc_ne_last e.val.2
              simp [f, g, hne]
          | inr i =>
              simp [f, g]
        have hgf : Function.RightInverse g f := by
          intro e
          dsimp [g]
          by_cases hlast : e.val.2 = Fin.last k
          · simp only [hlast, ↓reduceDIte, Sum.elim_inr, f]
            apply Subtype.ext
            apply Prod.ext
            · apply Fin.ext; rfl
            · exact hlast.symm
          · simp only [hlast, ↓reduceDIte, Sum.elim_inl, f]
            apply Subtype.ext
            apply Prod.ext <;> apply Fin.ext <;> rfl
        have heq := Fintype.card_congr (Equiv.mk f g hfg hgf)
        simpa [Fintype.card_sum, Fintype.card_fin] using heq.symm
      rw [hcard, ih, show Nat.choose (k + 1) 2 = Nat.choose k 2 + k by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]]

/-- Predicate testing whether an edge slot `e` crosses the vertex subset `X` (exactly one endpoint
lies in `X`). -/
def edgeCrosses {n : ℕ} (X : Finset (Fin n)) (e : EdgeSlot n) : Prop :=
  (e.val.1 ∈ X) ≠ (e.val.2 ∈ X)

/-- Decidability instance for `edgeCrosses`. -/
instance instDecidableEdgeCrosses {n : ℕ} (X : Finset (Fin n)) (e : EdgeSlot n) :
    Decidable (edgeCrosses X e) :=
  inferInstanceAs (Decidable ((e.val.1 ∈ X) ≠ (e.val.2 ∈ X)))

/-- Taking the complement `univ \ X` leaves the set of crossing edge slots unchanged. -/
theorem edgeCrosses_sdiff_univ {n : ℕ} (X : Finset (Fin n)) (e : EdgeSlot n) :
    edgeCrosses (Finset.univ \ X) e ↔ edgeCrosses X e := by
  simp only [edgeCrosses, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- `mkEdge u v huv` crosses `X` iff `(u ∈ X) ≠ (v ∈ X)`. -/
theorem edgeCrosses_mkEdge {n : ℕ} (X : Finset (Fin n)) {u v : Fin n} (h : u ≠ v) :
    edgeCrosses X (mkEdge u v h) ↔ ((u ∈ X) ≠ (v ∈ X)) := by
  unfold edgeCrosses mkEdge
  split_ifs
  · rfl
  · exact ne_comm

/-- Predicate testing whether an edge slot `e` has one endpoint in `A` and the other in `B`. -/
def edgeBetween {n : ℕ} (A B : Finset (Fin n)) (e : EdgeSlot n) : Prop :=
  (e.val.1 ∈ A ∧ e.val.2 ∈ B) ∨ (e.val.1 ∈ B ∧ e.val.2 ∈ A)

/-- Decidability instance for `edgeBetween`. -/
instance instDecidableEdgeBetween {n : ℕ} (A B : Finset (Fin n)) (e : EdgeSlot n) :
    Decidable (edgeBetween A B e) :=
  inferInstanceAs (Decidable ((e.val.1 ∈ A ∧ e.val.2 ∈ B) ∨ (e.val.1 ∈ B ∧ e.val.2 ∈ A)))

/-- `mkEdge u v h` lies between `A` and `B` iff `(u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)`. -/
theorem edgeBetween_mkEdge {n : ℕ} (A B : Finset (Fin n)) {u v : Fin n} (h : u ≠ v) :
    edgeBetween A B (mkEdge u v h) ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  unfold edgeBetween mkEdge
  split_ifs
  · rfl
  · tauto

/-- Undirected weighted graph on vertex set `Fin n` with nonnegative edge weights in an ordered
field `F`. -/
structure WeightedGraph (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] where
  -- Nonnegative weight assigned to each unordered edge slot.
  w : EdgeSlot n → F
  -- Every edge-slot weight is nonnegative.
  w_nonneg : ∀ e : EdgeSlot n, 0 ≤ w e

/-- A weighted graph is simple (unweighted) if every edge slot has weight `0` or `1`. -/
def IsSimpleGraph {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : Prop :=
  ∀ e : EdgeSlot n, G.w e = 0 ∨ G.w e = 1

/-- A weighted graph is complete if every edge slot has strictly positive weight. -/
def IsCompleteWeighted {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : Prop :=
  ∀ e : EdgeSlot n, 0 < G.w e

/-- Support edge set `E(G) = {e : EdgeSlot n | 0 < G.w e}`. -/
def supportEdges {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : Finset (EdgeSlot n) :=
  Finset.univ.filter fun e => 0 < G.w e

/-- Membership characterization for `supportEdges`. -/
@[simp] theorem mem_supportEdges {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (e : EdgeSlot n) :
    e ∈ supportEdges G ↔ 0 < G.w e := by
  simp [supportEdges]

/-- A vertex subset `X ⊆ Fin n` is a nontrivial cut shore iff `∅ ≠ X ≠ Finset.univ`. -/
def IsNontrivialCut (n : ℕ) (X : Finset (Fin n)) : Prop :=
  X.Nonempty ∧ X ≠ Finset.univ

/-- Decidability instance for `IsNontrivialCut`. -/
instance instDecidableIsNontrivialCut (n : ℕ) (X : Finset (Fin n)) :
    Decidable (IsNontrivialCut n X) :=
  inferInstanceAs (Decidable (X.Nonempty ∧ X ≠ Finset.univ))

/-- Complement of a nontrivial cut shore is nontrivial. -/
theorem isNontrivialCut_sdiff_univ {n : ℕ} {X : Finset (Fin n)} (hX : IsNontrivialCut n X) :
    IsNontrivialCut n (Finset.univ \ X) := by
  constructor
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hX.2 (Finset.eq_univ_iff_forall.mpr fun v => hempty (Finset.mem_univ v))
  · intro heq
    obtain ⟨x, hx⟩ := hX.1
    have hmem : x ∈ Finset.univ \ X := by rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_sdiff.mp hmem).2 hx

/-- For `2 ≤ n`, every singleton `{v}` is a nontrivial cut shore. -/
theorem isNontrivialCut_singleton {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    IsNontrivialCut n {v} := by
  refine ⟨Finset.singleton_nonempty v, fun heq => ?_⟩
  have hc := congrArg Finset.card heq
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- A nontrivial cut shore `X` defines a star cut if `|X| = 1` or `|V \ X| = 1`. -/
def IsStarCut {n : ℕ} (X : Finset (Fin n)) : Prop :=
  X.card = 1 ∨ (Finset.univ \ X).card = 1

/-- Decidability instance for `IsStarCut`. -/
instance instDecidableIsStarCut {n : ℕ} (X : Finset (Fin n)) :
    Decidable (IsStarCut X) :=
  inferInstanceAs (Decidable (X.card = 1 ∨ (Finset.univ \ X).card = 1))

/-- A non-star cut shore is nontrivial and not a star cut (`2 ≤ |X| ≤ n - 2`). -/
def IsNonStarCut (n : ℕ) (X : Finset (Fin n)) : Prop :=
  IsNontrivialCut n X ∧ ¬IsStarCut X

/-- Decidability instance for `IsNonStarCut`. -/
instance instDecidableIsNonStarCut (n : ℕ) (X : Finset (Fin n)) :
    Decidable (IsNonStarCut n X) :=
  inferInstanceAs (Decidable (IsNontrivialCut n X ∧ ¬IsStarCut X))

/-- Every non-star cut shore satisfies `2 ≤ |X|` and `2 ≤ |V \ X|`. -/
theorem isNonStarCut_card_bounds {n : ℕ} {X : Finset (Fin n)} (hX : IsNonStarCut n X) :
    2 ≤ X.card ∧ 2 ≤ (Finset.univ \ X).card := by
  have h1 : 1 ≤ X.card := Finset.card_pos.mpr hX.1.1
  have h2 : 1 ≤ (Finset.univ \ X).card :=
    Finset.card_pos.mpr (isNontrivialCut_sdiff_univ hX.1).1
  have hne1 : X.card ≠ 1 := fun h => hX.2 (Or.inl h)
  have hne2 : (Finset.univ \ X).card ≠ 1 := fun h => hX.2 (Or.inr h)
  omega

/-- Total weight of edges crossing the cut defined by shore `X`. -/
def cutWeight {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (X : Finset (Fin n)) : F :=
  ∑ e : EdgeSlot n, if edgeCrosses X e then G.w e else 0

/-- Total weight of edges with one endpoint in `A` and the other in `B`. -/
def betweenWeight {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (A B : Finset (Fin n)) : F :=
  ∑ e : EdgeSlot n, if edgeBetween A B e then G.w e else 0

/-- Every cut weight is nonnegative. -/
theorem cutWeight_nonneg {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (X : Finset (Fin n)) : 0 ≤ cutWeight G X := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact G.w_nonneg e
  · exact le_rfl

/-- Every `betweenWeight` is nonnegative. -/
theorem betweenWeight_nonneg {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (A B : Finset (Fin n)) : 0 ≤ betweenWeight G A B := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact G.w_nonneg e
  · exact le_rfl

/-- Cut weight is symmetric under taking the complementary shore `univ \ X`. -/
theorem cutWeight_sdiff_univ {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (X : Finset (Fin n)) :
    cutWeight G (Finset.univ \ X) = cutWeight G X := by
  unfold cutWeight
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : edgeCrosses X e
  · have h' : edgeCrosses (Finset.univ \ X) e := (edgeCrosses_sdiff_univ X e).mpr h
    simp [h, h']
  · have h' : ¬edgeCrosses (Finset.univ \ X) e := fun hc => h ((edgeCrosses_sdiff_univ X e).mp hc)
    simp [h, h']

/-- The finite set of all nontrivial cut shores on `Fin n`. -/
def nontrivialCuts (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsNontrivialCut n)

/-- For `2 ≤ n`, `nontrivialCuts n` is nonempty (witnessed by `{0}`). -/
theorem nontrivialCuts_nonempty {n : ℕ} (hn : 2 ≤ n) : (nontrivialCuts n).Nonempty := by
  refine ⟨{⟨0, by omega⟩}, ?_⟩
  simp [nontrivialCuts, isNontrivialCut_singleton hn]

/-- Exact minimum cut weight `λ(G)` of a weighted graph on `n ≥ 2` vertices, defined as the
minimum over the nonempty finite set of nontrivial cut weights (requiring no Dedekind
completeness of `F`). -/
def minCutWeight {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) : F :=
  ((nontrivialCuts n).image (cutWeight G)).min'
    ((nontrivialCuts_nonempty hn).image (cutWeight G))

/-- Every nontrivial cut has weight at least `minCutWeight G hn`. -/
theorem minCutWeight_le {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) {X : Finset (Fin n)} (hX : IsNontrivialCut n X) :
    minCutWeight G hn ≤ cutWeight G X := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩, rfl⟩

/-- There exists a nontrivial cut achieving `minCutWeight G hn`. -/
theorem exists_minCut {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) :
    ∃ X : Finset (Fin n), IsNontrivialCut n X ∧ cutWeight G X = minCutWeight G hn := by
  have hmem := Finset.min'_mem ((nontrivialCuts n).image (cutWeight G))
    ((nontrivialCuts_nonempty hn).image (cutWeight G))
  obtain ⟨X, hX, hXw⟩ := Finset.mem_image.mp hmem
  exact ⟨X, (Finset.mem_filter.mp hX).2, hXw⟩

/-- `minCutWeight G hn` is nonnegative. -/
theorem minCutWeight_nonneg {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) : 0 ≤ minCutWeight G hn := by
  obtain ⟨X, _, hX⟩ := exists_minCut G hn
  rw [← hX]
  exact cutWeight_nonneg G X

/-- Predicate asserting that `X` is a minimum cut shore of `G`. -/
def IsMinCut {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) (X : Finset (Fin n)) : Prop :=
  IsNontrivialCut n X ∧ cutWeight G X = minCutWeight G hn

/-- Decidability instance for `IsMinCut`. -/
instance instDecidableIsMinCut {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) (X : Finset (Fin n)) :
    Decidable (IsMinCut G hn X) :=
  inferInstanceAs (Decidable (IsNontrivialCut n X ∧ cutWeight G X = minCutWeight G hn))

/-- Complement of a minimum cut shore is a minimum cut shore. -/
theorem isMinCut_sdiff_univ {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) {X : Finset (Fin n)} (hX : IsMinCut G hn X) :
    IsMinCut G hn (Finset.univ \ X) :=
  ⟨isNontrivialCut_sdiff_univ hX.1, by rw [cutWeight_sdiff_univ, hX.2]⟩

/-- Characteristic vector of cut `∆(X)` over all `Nat.choose n 2` edge slots `EdgeSlot n`. -/
def cutSlotVec {n : ℕ} {F : Type} [Field F] (X : Finset (Fin n)) : EdgeSlot n → F :=
  fun e => if edgeCrosses X e then 1 else 0

/-- Characteristic vector of edges between `A` and `B` over all edge slots `EdgeSlot n`. -/
def betweenSlotVec {n : ℕ} {F : Type} [Field F] (A B : Finset (Fin n)) : EdgeSlot n → F :=
  fun e => if edgeBetween A B e then 1 else 0

/-- Characteristic vector `χ(∆(X))` restricted to support edges `E(G) = {e | 0 < G.w e}`,
embedded cleanly into `EdgeSlot n → F` by zero-padding outside `E(G)`. -/
def cutEdgeVec {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (X : Finset (Fin n)) : EdgeSlot n → F :=
  fun e => if 0 < G.w e ∧ edgeCrosses X e then 1 else 0

/-- Direct support-restricted characteristic vector in `{ e : EdgeSlot n // 0 < G.w e } → F`. -/
def cutSupportVec {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (X : Finset (Fin n)) : { e : EdgeSlot n // 0 < G.w e } → F :=
  fun e => if edgeCrosses X e.val then 1 else 0

/-- `cutSlotVec` is unchanged by taking the complementary shore. -/
theorem cutSlotVec_sdiff_univ {n : ℕ} {F : Type} [Field F] (X : Finset (Fin n)) :
    (cutSlotVec (F := F) (Finset.univ \ X)) = cutSlotVec X := by
  funext e
  simp only [cutSlotVec, edgeCrosses_sdiff_univ]

/-- `cutEdgeVec` is unchanged by taking the complementary shore. -/
theorem cutEdgeVec_sdiff_univ {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (X : Finset (Fin n)) :
    cutEdgeVec G (Finset.univ \ X) = cutEdgeVec G X := by
  funext e
  simp only [cutEdgeVec, edgeCrosses_sdiff_univ]

/-- On a complete weighted graph (`∀ e, 0 < G.w e`), `cutEdgeVec G X = cutSlotVec X`. -/
theorem cutEdgeVec_eq_cutSlotVec_of_complete {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hc : IsCompleteWeighted G)
    (X : Finset (Fin n)) :
    cutEdgeVec G X = cutSlotVec X := by
  funext e
  simp [cutEdgeVec, cutSlotVec, hc e]

/-- Inner product `⟨cutSlotVec X, G.w⟩` equals `cutWeight G X`. -/
theorem dot_cutSlotVec_eq_cutWeight {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (X : Finset (Fin n)) :
    (∑ e : EdgeSlot n, cutSlotVec (F := F) X e * G.w e) = cutWeight G X := by
  unfold cutSlotVec cutWeight
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The finite set of all minimum cut shores of `G`. -/
def minCuts {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsMinCut G hn)

/-- The finite set of all `α`-near-mincut shores of `G` (`cutWeight G X ≤ α * λ(G)`). -/
def nearMinCuts {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) (α : F) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X => IsNontrivialCut n X ∧ cutWeight G X ≤ α * minCutWeight G hn

/-- Span of all minimum cut characteristic vectors of `G`. -/
noncomputable def minCutSpan {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) : Submodule F (EdgeSlot n → F) :=
  Submodule.span F ((minCuts G hn).image (cutEdgeVec G) : Set (EdgeSlot n → F))

/-- **Cut dimension `cdim(G)`** of a weighted graph `G` on `n ≥ 2` vertices: dimension of the
linear span of `{ χ(∆(X)) : X ∈ M(G) }`. -/
noncomputable def cutDim {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) : ℕ :=
  Module.finrank F (minCutSpan G hn)

/-- Span of all `α`-near-mincut characteristic vectors of `G`. -/
noncomputable def nearMinCutSpan {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) (α : F) :
    Submodule F (EdgeSlot n → F) :=
  Submodule.span F ((nearMinCuts G hn α).image (cutEdgeVec G) : Set (EdgeSlot n → F))

/-- **`α`-near-mincut dimension `cdim_α(G)`**: dimension of the linear span of all `α`-near-mincut
characteristic vectors of `G`. -/
noncomputable def nearMinCutDim {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) (α : F) : ℕ :=
  Module.finrank F (nearMinCutSpan G hn α)

/-- Zero-extension linear embedding from support-edge vectors `{ e // 0 < G.w e } → F` to ambient
edge-slot vectors `EdgeSlot n → F`. -/
def supportZeroExtend {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) : ({ e : EdgeSlot n // 0 < G.w e } → F) →ₗ[F] (EdgeSlot n → F) where
  toFun v e := if h : 0 < G.w e then v ⟨e, h⟩ else 0
  map_add' v w := by
    funext e
    by_cases h : 0 < G.w e <;> simp [h]
  map_smul' c v := by
    funext e
    by_cases h : 0 < G.w e <;> simp [h]

/-- `supportZeroExtend G` is injective. -/
theorem supportZeroExtend_injective {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) :
    Function.Injective (supportZeroExtend G) := by
  intro v w hvw
  funext ⟨e, he⟩
  have h := congrFun hvw e
  simpa [supportZeroExtend, he] using h

/-- `supportZeroExtend G` maps `cutSupportVec G X` identically to `cutEdgeVec G X`. -/
theorem supportZeroExtend_cutSupportVec {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (X : Finset (Fin n)) :
    supportZeroExtend G (cutSupportVec G X) = cutEdgeVec G X := by
  funext e
  by_cases h : 0 < G.w e <;> simp [supportZeroExtend, cutSupportVec, cutEdgeVec, h]

/-- **Representation Equivalence:** `cutDim G hn` computed inside `EdgeSlot n → F` equals the
`finrank` of the span of restricted vectors `cutSupportVec G X ∈ F^{E(G)}`. -/
theorem cutDim_eq_support_finrank {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    cutDim G hn =
      Module.finrank F
        (Submodule.span F ((minCuts G hn).image (cutSupportVec G) :
          Set ({ e : EdgeSlot n // 0 < G.w e } → F))) := by
  let S_sup : Submodule F ({ e : EdgeSlot n // 0 < G.w e } → F) :=
    Submodule.span F ((minCuts G hn).image (cutSupportVec G) :
      Set ({ e : EdgeSlot n // 0 < G.w e } → F))
  have hmap : S_sup.map (supportZeroExtend G) = minCutSpan G hn := by
    dsimp only [S_sup, minCutSpan]
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨X, hX, rfl⟩, rfl⟩
      exact ⟨X, hX, (supportZeroExtend_cutSupportVec G X).symm⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨cutSupportVec G X, ⟨X, hX, rfl⟩, supportZeroExtend_cutSupportVec G X⟩
  have hequiv : S_sup ≃ₗ[F] minCutSpan G hn := by
    rw [← hmap]
    exact LinearEquiv.ofInjective
      ((supportZeroExtend G).comp S_sup.subtype)
      ((supportZeroExtend_injective G).comp Subtype.val_injective) |>.trans
      (LinearEquiv.ofEq _ _ (by
        ext x
        simp [Submodule.mem_map, LinearMap.mem_range]))
  exact hequiv.finrank_eq.symm

/-- `cutDim G hn` is at most the number of support edges `|E(G)|`. -/
theorem cutDim_le_supportEdges_card {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) :
    cutDim G hn ≤ (supportEdges G).card := by
  rw [cutDim_eq_support_finrank]
  have h1 : Module.finrank F
      (Submodule.span F ((minCuts G hn).image (cutSupportVec G) :
        Set ({ e : EdgeSlot n // 0 < G.w e } → F))) ≤
      Module.finrank F ({ e : EdgeSlot n // 0 < G.w e } → F) :=
    Submodule.finrank_le _
  have h2 : Module.finrank F ({ e : EdgeSlot n // 0 < G.w e } → F) =
      Fintype.card { e : EdgeSlot n // 0 < G.w e } :=
    Module.finrank_fintype_fun_eq_card F
  have h3 : Fintype.card { e : EdgeSlot n // 0 < G.w e } = (supportEdges G).card := by
    rw [Fintype.card_subtype]
    rfl
  omega

/-- `nearMinCutDim G hn α` is at most `Nat.choose n 2`. -/
theorem nearMinCutDim_le_choose {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n) (α : F) :
    nearMinCutDim G hn α ≤ Nat.choose n 2 := by
  have h1 : nearMinCutDim G hn α ≤ Module.finrank F (EdgeSlot n → F) := Submodule.finrank_le _
  have h2 : Module.finrank F (EdgeSlot n → F) = Fintype.card (EdgeSlot n) :=
    Module.finrank_fintype_fun_eq_card F
  rw [h2, card_edgeSlot] at h1
  exact h1

/-! ## Section 2: Overlap, Crossing, Laminar Families, & Beach Representation (`Claim 4`) -/

/-- Two sets `X, Y` overlap iff `X ∩ Y`, `X \ Y`, and `Y \ X` are all nonempty. -/
def SetsOverlap {α : Type} [DecidableEq α] (X Y : Finset α) : Prop :=
  (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty

/-- Decidability instance for `SetsOverlap`. -/
instance instDecidableSetsOverlap {α : Type} [DecidableEq α] (X Y : Finset α) :
    Decidable (SetsOverlap X Y) :=
  inferInstanceAs (Decidable ((X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty))

/-- `SetsOverlap` is symmetric. -/
theorem setsOverlap_comm {α : Type} [DecidableEq α] {X Y : Finset α} :
    SetsOverlap X Y ↔ SetsOverlap Y X := by
  unfold SetsOverlap
  rw [Finset.inter_comm]
  tauto

/-- Non-overlapping sets are disjoint or comparable by inclusion. -/
theorem not_setsOverlap_iff {α : Type} [DecidableEq α] {X Y : Finset α} :
    ¬SetsOverlap X Y ↔ Disjoint X Y ∨ X ⊆ Y ∨ Y ⊆ X := by
  unfold SetsOverlap
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
    ← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty,
    ← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty]
  tauto

/-- Two vertex subsets `X, Y ⊆ Fin n` cross iff all four regions `X ∩ Y`, `X \ Y`, `Y \ X`, and
`(univ \ X) ∩ (univ \ Y)` are nonempty. -/
def SetsCross {n : ℕ} (X Y : Finset (Fin n)) : Prop :=
  SetsOverlap X Y ∧ ((Finset.univ \ X) ∩ (Finset.univ \ Y)).Nonempty

/-- Decidability instance for `SetsCross`. -/
instance instDecidableSetsCross {n : ℕ} (X Y : Finset (Fin n)) :
    Decidable (SetsCross X Y) :=
  inferInstanceAs (Decidable (SetsOverlap X Y ∧ ((Finset.univ \ X) ∩ (Finset.univ \ Y)).Nonempty))

/-- `SetsCross` is symmetric. -/
theorem setsCross_comm {n : ℕ} {X Y : Finset (Fin n)} :
    SetsCross X Y ↔ SetsCross Y X := by
  unfold SetsCross
  rw [setsOverlap_comm, Finset.inter_comm]

/-- Complementing the first shore preserves `SetsCross`. -/
theorem setsCross_sdiff_univ_left {n : ℕ} {X Y : Finset (Fin n)} :
    SetsCross (Finset.univ \ X) Y ↔ SetsCross X Y := by
  have h1 : (Finset.univ \ X) ∩ Y = Y \ X := by
    ext a; simp [and_comm]
  have h2 : (Finset.univ \ X) \ Y = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by
    ext a; simp
  have h3 : Y \ (Finset.univ \ X) = X ∩ Y := by
    ext a; simp [and_comm]
  have h4 : (Finset.univ \ (Finset.univ \ X)) ∩ (Finset.univ \ Y) = X \ Y := by
    ext a; simp
  unfold SetsCross SetsOverlap
  rw [h1, h2, h3, h4]
  tauto

/-- Complementing the second shore preserves `SetsCross`. -/
theorem setsCross_sdiff_univ_right {n : ℕ} {X Y : Finset (Fin n)} :
    SetsCross X (Finset.univ \ Y) ↔ SetsCross X Y := by
  rw [setsCross_comm, setsCross_sdiff_univ_left, setsCross_comm]

/-- A set family `𝒢` is laminar iff no two members overlap. -/
def IsLaminar {α : Type} [DecidableEq α] (𝒢 : Finset (Finset α)) : Prop :=
  ∀ X ∈ 𝒢, ∀ Y ∈ 𝒢, ¬SetsOverlap X Y

/-- Decidability instance for `IsLaminar`. -/
instance instDecidableIsLaminar {α : Type} [DecidableEq α] (𝒢 : Finset (Finset α)) :
    Decidable (IsLaminar 𝒢) :=
  inferInstanceAs (Decidable (∀ X ∈ 𝒢, ∀ Y ∈ 𝒢, ¬SetsOverlap X Y))

/-- A set family `𝒢` over ground set `U` is proper iff every `X ∈ 𝒢` satisfies `X ⊆ U`, `X ≠ ∅`,
and `X ≠ U`. -/
def IsProperOn {α : Type} [DecidableEq α] (U : Finset α) (𝒢 : Finset (Finset α)) : Prop :=
  ∀ X ∈ 𝒢, X ⊆ U ∧ X.Nonempty ∧ X ≠ U

/-- Decidability instance for `IsProperOn`. -/
instance instDecidableIsProperOn {α : Type} [DecidableEq α] (U : Finset α)
    (𝒢 : Finset (Finset α)) : Decidable (IsProperOn U 𝒢) :=
  inferInstanceAs (Decidable (∀ X ∈ 𝒢, X ⊆ U ∧ X.Nonempty ∧ X ≠ U))

/-- A set family `𝒢` over `U` is complement-free iff no `X ∈ 𝒢` has `U \ X ∈ 𝒢`. -/
def IsComplementFreeOn {α : Type} [DecidableEq α] (U : Finset α) (𝒢 : Finset (Finset α)) : Prop :=
  ∀ X ∈ 𝒢, U \ X ∉ 𝒢

/-- Decidability instance for `IsComplementFreeOn`. -/
instance instDecidableIsComplementFreeOn {α : Type} [DecidableEq α] (U : Finset α)
    (𝒢 : Finset (Finset α)) : Decidable (IsComplementFreeOn U 𝒢) :=
  inferInstanceAs (Decidable (∀ X ∈ 𝒢, U \ X ∉ 𝒢))

/-- A family of cuts (represented by shores) is cross-free iff no two shores cross. -/
def IsCrossFree {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ X ∈ ℱ, ∀ Y ∈ ℱ, ¬SetsCross X Y

/-- Canonical vertex-`0`-avoiding shore representative of a cut `∆(X)`. -/
def beachShore {n : ℕ} (hn : 0 < n) (X : Finset (Fin n)) : Finset (Fin n) :=
  if (⟨0, hn⟩ : Fin n) ∈ X then Finset.univ \ X else X

/-- Vertex `0` never belongs to `beachShore hn X`. -/
theorem zero_not_mem_beachShore {n : ℕ} (hn : 0 < n) (X : Finset (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∉ beachShore hn X := by
  unfold beachShore
  split_ifs with h
  · simp [h]
  · exact h

/-- `beachShore` preserves nontriviality. -/
theorem isNontrivialCut_beachShore {n : ℕ} (hn : 0 < n) {X : Finset (Fin n)}
    (hX : IsNontrivialCut n X) : IsNontrivialCut n (beachShore hn X) := by
  unfold beachShore
  split_ifs
  · exact isNontrivialCut_sdiff_univ hX
  · exact hX

/-- `beachShore` preserves `cutWeight`. -/
theorem cutWeight_beachShore {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 0 < n) (X : Finset (Fin n)) :
    cutWeight G (beachShore hn X) = cutWeight G X := by
  unfold beachShore
  split_ifs
  · exact cutWeight_sdiff_univ G X
  · rfl

/-- `beachShore` preserves `cutEdgeVec`. -/
theorem cutEdgeVec_beachShore {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 0 < n) (X : Finset (Fin n)) :
    cutEdgeVec G (beachShore hn X) = cutEdgeVec G X := by
  unfold beachShore
  split_ifs
  · exact cutEdgeVec_sdiff_univ G X
  · rfl

/-- `beachShore` preserves `cutSlotVec`. -/
theorem cutSlotVec_beachShore {n : ℕ} {F : Type} [Field F] (hn : 0 < n) (X : Finset (Fin n)) :
    cutSlotVec (F := F) (beachShore hn X) = cutSlotVec X := by
  unfold beachShore
  split_ifs
  · exact cutSlotVec_sdiff_univ X
  · rfl

/-- `beachShore` preserves `SetsCross`. -/
theorem setsCross_beachShore {n : ℕ} (hn : 0 < n) (X Y : Finset (Fin n)) :
    SetsCross (beachShore hn X) (beachShore hn Y) ↔ SetsCross X Y := by
  unfold beachShore
  split_ifs
  · rw [setsCross_sdiff_univ_left, setsCross_sdiff_univ_right]
  · rw [setsCross_sdiff_univ_left]
  · rw [setsCross_sdiff_univ_right]
  · rfl

/-- For two sets avoiding vertex `0`, `SetsCross X Y` is equivalent to `SetsOverlap X Y`. -/
theorem setsCross_iff_setsOverlap_of_not_mem_zero {n : ℕ} (hn : 0 < n) {X Y : Finset (Fin n)}
    (hX : (⟨0, hn⟩ : Fin n) ∉ X) (hY : (⟨0, hn⟩ : Fin n) ∉ Y) :
    SetsCross X Y ↔ SetsOverlap X Y := by
  unfold SetsCross
  constructor
  · exact And.left
  · intro ho
    refine ⟨ho, ⟨⟨0, hn⟩, ?_⟩⟩
    simp [hX, hY]

/-- The beach of a family of cut shores `ℱ`: the image of `ℱ` under `beachShore hn`. -/
def beach {n : ℕ} (hn : 0 < n) (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ℱ.image (beachShore hn)

/-- **Claim 4 (`beach_proper_complementFree_laminar`):** If `ℱ` is a cross-free family of nontrivial
cut shores on `Fin n`, then its beach `𝒢 = beach hn ℱ` is proper, complement-free, and laminar on
`Finset.univ`. -/
theorem claim4_beach_proper_complementFree_laminar {n : ℕ} (hn : 0 < n)
    {ℱ : Finset (Finset (Fin n))} (hnt : ∀ X ∈ ℱ, IsNontrivialCut n X)
    (hcf : IsCrossFree ℱ) :
    IsProperOn Finset.univ (beach hn ℱ) ∧
      IsComplementFreeOn Finset.univ (beach hn ℱ) ∧
      IsLaminar (beach hn ℱ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    have hnt' := isNontrivialCut_beachShore hn (hnt Y hY)
    exact ⟨Finset.subset_univ _, hnt'.1, hnt'.2⟩
  · intro X hX hcomp
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨Z, _, hZ⟩ := Finset.mem_image.mp hcomp
    have h0Y : (⟨0, hn⟩ : Fin n) ∉ beachShore hn Y := zero_not_mem_beachShore hn Y
    have h0Z : (⟨0, hn⟩ : Fin n) ∉ beachShore hn Z := zero_not_mem_beachShore hn Z
    rw [hZ] at h0Z
    exact h0Z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0Y⟩)
  · intro X hX Y hY hov
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    have hcr : SetsCross (beachShore hn A) (beachShore hn B) :=
      (setsCross_iff_setsOverlap_of_not_mem_zero hn
        (zero_not_mem_beachShore hn A) (zero_not_mem_beachShore hn B)).mpr hov
    exact hcf A hA B hB ((setsCross_beachShore hn A B).mp hcr)

/-! ## Section 3: Quadrangle Identity, Submodularity, & Crossing Mincuts (`Claim 5`, `Prop 45`) -/

/-- Exact edgewise quadrangle identity on characteristic slot vectors:
`cutSlotVec X + cutSlotVec Y = cutSlotVec (X ∩ Y) + cutSlotVec (X ∪ Y) + 2 • betweenSlotVec (X \ Y) (Y \ X)`. -/
theorem cut_quadrangle_slotVec {n : ℕ} {F : Type} [Field F] (X Y : Finset (Fin n)) :
    cutSlotVec (F := F) X + cutSlotVec Y =
      cutSlotVec (X ∩ Y) + cutSlotVec (X ∪ Y) + (2 : F) • betweenSlotVec (X \ Y) (Y \ X) := by
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cutSlotVec, betweenSlotVec,
    edgeCrosses, edgeBetween, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  by_cases h1X : e.val.1 ∈ X <;> by_cases h1Y : e.val.1 ∈ Y <;>
    by_cases h2X : e.val.2 ∈ X <;> by_cases h2Y : e.val.2 ∈ Y <;>
    simp [h1X, h1Y, h2X, h2Y] <;> ring

/-- Exact cut-weight quadrangle equality:
`cutWeight G (X ∩ Y) + cutWeight G (X ∪ Y) + 2 * betweenWeight G (X \ Y) (Y \ X) = cutWeight G X + cutWeight G Y`. -/
theorem cutWeight_quadrangle_eq {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (X Y : Finset (Fin n)) :
    cutWeight G (X ∩ Y) + cutWeight G (X ∪ Y) + 2 * betweenWeight G (X \ Y) (Y \ X) =
      cutWeight G X + cutWeight G Y := by
  have hq := cut_quadrangle_slotVec (F := F) X Y
  have hsum :
      (∑ e : EdgeSlot n, (cutSlotVec (F := F) X e + cutSlotVec Y e) * G.w e) =
      (∑ e : EdgeSlot n,
        (cutSlotVec (F := F) (X ∩ Y) e + cutSlotVec (X ∪ Y) e +
          2 * betweenSlotVec (X \ Y) (Y \ X) e) * G.w e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have he := congrFun hq e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    rw [he]
  have hL :
      (∑ e : EdgeSlot n, (cutSlotVec (F := F) X e + cutSlotVec Y e) * G.w e) =
      cutWeight G X + cutWeight G Y := by
    simp_rw [add_mul, Finset.sum_add_distrib, dot_cutSlotVec_eq_cutWeight]
  have hB :
      (∑ e : EdgeSlot n, betweenSlotVec (F := F) (X \ Y) (Y \ X) e * G.w e) =
      betweenWeight G (X \ Y) (Y \ X) := by
    unfold betweenSlotVec betweenWeight
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have hR :
      (∑ e : EdgeSlot n,
        (cutSlotVec (F := F) (X ∩ Y) e + cutSlotVec (X ∪ Y) e +
          2 * betweenSlotVec (X \ Y) (Y \ X) e) * G.w e) =
      cutWeight G (X ∩ Y) + cutWeight G (X ∪ Y) + 2 * betweenWeight G (X \ Y) (Y \ X) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      dot_cutSlotVec_eq_cutWeight, hB]
  linarith

/-- **Submodularity of Graph Cut Weight:** for any `X, Y ⊆ Fin n`,
`cutWeight G (X ∩ Y) + cutWeight G (X ∪ Y) ≤ cutWeight G X + cutWeight G Y`. -/
theorem cutWeight_submodular {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (X Y : Finset (Fin n)) :
    cutWeight G (X ∩ Y) + cutWeight G (X ∪ Y) ≤ cutWeight G X + cutWeight G Y := by
  have heq := cutWeight_quadrangle_eq G X Y
  have hbw := betweenWeight_nonneg G (X \ Y) (Y \ X)
  linarith

/-- If `X` and `Y` cross, then both `X ∩ Y` and `X ∪ Y` are nontrivial cut shores. -/
theorem isNontrivialCut_inter_union_of_cross {n : ℕ} {X Y : Finset (Fin n)} (hcr : SetsCross X Y) :
    IsNontrivialCut n (X ∩ Y) ∧ IsNontrivialCut n (X ∪ Y) := by
  obtain ⟨⟨hinter, hxmy, _⟩, hcomp⟩ := hcr
  obtain ⟨z, hz⟩ := hcomp
  have hzX : z ∉ X := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).2
  have hzY : z ∉ Y := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).2
  refine ⟨⟨hinter, fun heq => ?_⟩, ⟨?_, fun heq => ?_⟩⟩
  · have hmem : z ∈ X ∩ Y := by rw [heq]; exact Finset.mem_univ z
    exact hzX (Finset.mem_inter.mp hmem).1
  · obtain ⟨a, ha⟩ := hinter
    exact ⟨a, Finset.mem_union_left Y (Finset.mem_inter.mp ha).1⟩
  · have hmem : z ∈ X ∪ Y := by rw [heq]; exact Finset.mem_univ z
    rcases Finset.mem_union.mp hmem with h | h
    · exact hzX h
    · exact hzY h

/-- **Claim 5 (`claim5_crossing_mincuts_inter_union`):** If `X` and `Y` are crossing minimum cut
shores of `G`, then `X ∩ Y` and `X ∪ Y` are also minimum cut shores of `G`, and
`betweenWeight G (X \ Y) (Y \ X) = 0`. -/
theorem claim5_crossing_mincuts_inter_union {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n)
    {X Y : Finset (Fin n)} (hX : IsMinCut G hn X) (hY : IsMinCut G hn Y)
    (hcr : SetsCross X Y) :
    IsMinCut G hn (X ∩ Y) ∧ IsMinCut G hn (X ∪ Y) ∧ betweenWeight G (X \ Y) (Y \ X) = 0 := by
  obtain ⟨hntI, hntU⟩ := isNontrivialCut_inter_union_of_cross hcr
  have hleI := minCutWeight_le G hn hntI
  have hleU := minCutWeight_le G hn hntU
  have heq := cutWeight_quadrangle_eq G X Y
  have hbw := betweenWeight_nonneg G (X \ Y) (Y \ X)
  rw [hX.2, hY.2] at heq
  refine ⟨⟨hntI, by linarith⟩, ⟨hntU, by linarith⟩, by linarith⟩

/-- **Proposition 45 (DKL Quadrangle Identity, `prop45_dkl_quadrangle_identity`):** For any two
crossing minimum cut shores `X, Y` of `G`, no positive-weight edge connects `X \ Y` and `Y \ X`,
and the support-edge characteristic vectors satisfy
`cutEdgeVec G X + cutEdgeVec G Y = cutEdgeVec G (X ∩ Y) + cutEdgeVec G (X ∪ Y)`. -/
theorem prop45_dkl_quadrangle_identity {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n)
    {X Y : Finset (Fin n)} (hX : IsMinCut G hn X) (hY : IsMinCut G hn Y)
    (hcr : SetsCross X Y) :
    (∀ e : EdgeSlot n, edgeBetween (X \ Y) (Y \ X) e → G.w e = 0) ∧
      cutEdgeVec G X + cutEdgeVec G Y = cutEdgeVec G (X ∩ Y) + cutEdgeVec G (X ∪ Y) := by
  have hbw0 : betweenWeight G (X \ Y) (Y \ X) = 0 :=
    (claim5_crossing_mincuts_inter_union G hn hX hY hcr).2.2
  have hzero : ∀ e : EdgeSlot n, edgeBetween (X \ Y) (Y \ X) e → G.w e = 0 := by
    intro e he
    have hnonneg : ∀ e' ∈ (Finset.univ : Finset (EdgeSlot n)),
        0 ≤ (if edgeBetween (X \ Y) (Y \ X) e' then G.w e' else 0) := by
      intro e' _
      split_ifs
      · exact G.w_nonneg e'
      · exact le_rfl
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hbw0 e (Finset.mem_univ e)
    simpa [he] using hterm
  refine ⟨hzero, ?_⟩
  funext e
  have hq := congrFun (cut_quadrangle_slotVec (F := F) X Y) e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cutEdgeVec, cutSlotVec, betweenSlotVec] at hq ⊢
  by_cases hw : 0 < G.w e
  · have hnotb : ¬edgeBetween (X \ Y) (Y \ X) e := fun hb => (ne_of_gt hw) (hzero e hb)
    simp only [hw, true_and, hnotb, ↓reduceIte, mul_zero, add_zero] at hq ⊢
    exact hq
  · simp [hw]

/-! ## Section 4: Repaired Laminar Cardinality (`Lemma 16`, `Remark 17`, `Corollary 18`) -/

/-- Maximal elements of a finite set family `𝒢` under strict inclusion `⊂`. -/
def maximalSets {α : Type} [DecidableEq α] (𝒢 : Finset (Finset α)) : Finset (Finset α) :=
  𝒢.filter fun X => ∀ Y ∈ 𝒢, ¬(X ⊂ Y)

/-- Every element of a finite set family `𝒢` is contained in some maximal element of `𝒢`. -/
theorem exists_maximal_superset {α : Type} [DecidableEq α] (𝒢 : Finset (Finset α))
    {A : Finset α} (hA : A ∈ 𝒢) :
    ∃ X ∈ maximalSets 𝒢, A ⊆ X := by
  let S := 𝒢.filter fun B => A ⊆ B
  have hS : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.Subset.refl A⟩⟩
  obtain ⟨X, hXS, hXmax⟩ := Finset.exists_max_image S Finset.card hS
  have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hXS).1
  have hAX : A ⊆ X := (Finset.mem_filter.mp hXS).2
  refine ⟨X, Finset.mem_filter.mpr ⟨hXG, fun Y hYG hXY => ?_⟩, hAX⟩
  have hYS : Y ∈ S := Finset.mem_filter.mpr ⟨hYG, hAX.trans hXY.subset⟩
  have hle := hXmax Y hYS
  have hlt := Finset.card_lt_card hXY
  omega

/-- Distinct maximal elements of a laminar family are pairwise disjoint. -/
theorem maximalSets_pairwiseDisjoint {α : Type} [DecidableEq α] {𝒢 : Finset (Finset α)}
    (hlam : IsLaminar 𝒢) :
    (maximalSets 𝒢 : Set (Finset α)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hX).1
  have hXmax : ∀ Z ∈ 𝒢, ¬(X ⊂ Z) := (Finset.mem_filter.mp hX).2
  have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hY).1
  have hYmax : ∀ Z ∈ 𝒢, ¬(Y ⊂ Z) := (Finset.mem_filter.mp hY).2
  rcases not_setsOverlap_iff.mp (hlam X hXG Y hYG) with hdisj | hsub | hsub
  · exact hdisj
  · exact False.elim (hXmax Y hYG (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
  · exact False.elim (hYmax X hXG (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩))

/-- Every `A ∈ 𝒢` in a proper laminar family is contained in a unique maximal element of `𝒢`. -/
theorem maximal_superset_unique {α : Type} [DecidableEq α] {U : Finset α}
    {𝒢 : Finset (Finset α)} (hprop : IsProperOn U 𝒢) (hlam : IsLaminar 𝒢)
    {A X₁ X₂ : Finset α} (hA : A ∈ 𝒢) (hX₁ : X₁ ∈ maximalSets 𝒢) (hX₂ : X₂ ∈ maximalSets 𝒢)
    (h1 : A ⊆ X₁) (h2 : A ⊆ X₂) : X₁ = X₂ := by
  by_contra hne
  have hdisj := maximalSets_pairwiseDisjoint hlam hX₁ hX₂ hne
  obtain ⟨a, ha⟩ := (hprop A hA).2.1
  exact Finset.disjoint_left.mp hdisj (h1 ha) (h2 ha)

/-- Exact decomposition of a proper laminar family `𝒢` by its maximal sets:
`|𝒢| = ∑_{X ∈ maximalSets 𝒢} (1 + |{Y ∈ 𝒢 | Y ⊂ X}|)`. -/
theorem laminar_card_decomp_maximal {α : Type} [DecidableEq α] {U : Finset α}
    {𝒢 : Finset (Finset α)} (hprop : IsProperOn U 𝒢) (hlam : IsLaminar 𝒢) :
    𝒢.card = ∑ X ∈ maximalSets 𝒢, (1 + (𝒢.filter fun Y => Y ⊂ X).card) := by
  let bucket : Finset α → Finset (Finset α) := fun X => 𝒢.filter fun Y => Y ⊆ X
  have hbi : 𝒢 = (maximalSets 𝒢).biUnion bucket := by
    ext A
    simp only [Finset.mem_biUnion, bucket, Finset.mem_filter]
    constructor
    · intro hA
      obtain ⟨X, hX, hAX⟩ := exists_maximal_superset 𝒢 hA
      exact ⟨X, hX, hA, hAX⟩
    · rintro ⟨_, _, hA, _⟩
      exact hA
  have hdisj : (maximalSets 𝒢 : Set (Finset α)).PairwiseDisjoint bucket := by
    intro X₁ hX₁ X₂ hX₂ hne
    change Disjoint (bucket X₁) (bucket X₂)
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have hA1' := Finset.mem_filter.mp hA1
    have hA2' := Finset.mem_filter.mp hA2
    exact hne (maximal_superset_unique hprop hlam hA1'.1 hX₁ hX₂ hA1'.2 hA2'.2)
  conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun X hX => ?_
  have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hX).1
  have hsplit : bucket X = insert X (𝒢.filter fun Y => Y ⊂ X) := by
    ext Y
    simp only [bucket, Finset.mem_filter, Finset.mem_insert, Finset.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨hYG, hYX⟩
      by_cases heq : Y = X
      · exact Or.inl heq
      · exact Or.inr ⟨hYG, hYX, heq⟩
    · rintro (rfl | ⟨hYG, hYX, _⟩)
      · exact ⟨hXG, Finset.Subset.refl _⟩
      · exact ⟨hYG, hYX⟩
  have hnotmem : X ∉ 𝒢.filter (fun Y => Y ⊂ X) := by
    simp
  rw [hsplit, Finset.card_insert_of_notMem hnotmem]
  omega

/-- **Lemma 16(a) (Repaired with `n = 1` Base Case, `lemma16a_proper_laminar_card_le`):**
For every ground set `U` with `1 ≤ |U|` and every proper laminar family `𝒢` on `U`,
`|𝒢| ≤ 2 * |U| - 2`. -/
theorem lemma16a_proper_laminar_card_le {α : Type} [DecidableEq α] :
    ∀ (k : ℕ) (U : Finset α) (𝒢 : Finset (Finset α)),
      U.card = k → 1 ≤ k → IsProperOn U 𝒢 → IsLaminar 𝒢 → 𝒢.card ≤ 2 * k - 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro U 𝒢 hcard hk hprop hlam
      by_cases hk1 : k = 1
      · have hempty : 𝒢 = ∅ := by
          ext X
          simp only [Finset.notMem_empty, iff_false]
          intro hX
          obtain ⟨hsub, hne, hneU⟩ := hprop X hX
          have h1 : 1 ≤ X.card := Finset.card_pos.mpr hne
          have h2 : X.card < U.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneU⟩)
          omega
        simp [hempty, hk1]
      · rw [laminar_card_decomp_maximal hprop hlam]
        let M := maximalSets 𝒢
        have hbucket : ∀ X ∈ M, 1 + (𝒢.filter fun Y => Y ⊂ X).card ≤ 2 * X.card - 1 := by
          intro X hX
          have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hX).1
          obtain ⟨hXsub, hXne, hXneU⟩ := hprop X hXG
          have hXlt : X.card < k := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, hXneU⟩)
          have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
          have hsub_prop : IsProperOn X (𝒢.filter fun Y => Y ⊂ X) := by
            intro Y hY
            have hY' := Finset.mem_filter.mp hY
            exact ⟨hY'.2.subset, (hprop Y hY'.1).2.1, hY'.2.ne⟩
          have hsub_lam : IsLaminar (𝒢.filter fun Y => Y ⊂ X) :=
            fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
          have hrec := ih X.card hXlt X (𝒢.filter fun Y => Y ⊂ X) rfl hXpos hsub_prop hsub_lam
          omega
        have hsum_le :
            (∑ X ∈ M, (1 + (𝒢.filter fun Y => Y ⊂ X).card)) ≤ ∑ X ∈ M, (2 * X.card - 1) :=
          Finset.sum_le_sum hbucket
        have hsum_card : (∑ X ∈ M, X.card) ≤ k := by
          have hbi := Finset.card_biUnion (maximalSets_pairwiseDisjoint hlam)
          simp only [id_eq] at hbi
          rw [← hcard, ← hbi]
          apply Finset.card_le_card
          intro a ha
          obtain ⟨X, hX, haX⟩ := Finset.mem_biUnion.mp ha
          exact (hprop X (Finset.mem_filter.mp hX).1).1 haX
        have hpos_M : ∀ X ∈ M, 1 ≤ 2 * X.card := by
          intro X hX
          have := Finset.card_pos.mpr (hprop X (Finset.mem_filter.mp hX).1).2.1
          omega
        have hsum_sub : (∑ X ∈ M, (2 * X.card - 1)) + M.card = 2 * ∑ X ∈ M, X.card := by
          have h1 : ∑ X ∈ M, (2 * X.card - 1 + 1) = ∑ X ∈ M, (2 * X.card) :=
            Finset.sum_congr rfl fun X hX => Nat.sub_add_cancel (hpos_M X hX)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            ← Finset.mul_sum] at h1
          exact h1
        change (∑ X ∈ M, (1 + (𝒢.filter fun Y => Y ⊂ X).card)) ≤ 2 * k - 2
        by_cases hm0 : M.card = 0
        · have hMempty : M = ∅ := Finset.card_eq_zero.mp hm0
          simp [hMempty]
        · by_cases hm1 : M.card = 1
          · obtain ⟨X, hMX⟩ := Finset.card_eq_one.mp hm1
            have hXM : X ∈ M := by rw [hMX]; exact Finset.mem_singleton_self X
            have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hXM).1
            obtain ⟨hXsub, _, hXneU⟩ := hprop X hXG
            have hXlt : X.card < k := by
              rw [← hcard]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, hXneU⟩)
            have hstep := hbucket X hXM
            rw [hMX, Finset.sum_singleton]
            omega
          · have hm2 : 2 ≤ M.card := by omega
            omega

/-- **Lemma 16(b) (Repaired with Explicit `m = 0` Branch, `lemma16b_proper_complementFree_laminar_card_le`):**
For every ground set `U` with `2 ≤ |U|` and every proper, complement-free, laminar family `𝒢` on
`U`, `|𝒢| ≤ 2 * |U| - 3`. -/
theorem lemma16b_proper_complementFree_laminar_card_le {α : Type} [DecidableEq α]
    {U : Finset α} {𝒢 : Finset (Finset α)} (hU : 2 ≤ U.card)
    (hprop : IsProperOn U 𝒢) (hcf : IsComplementFreeOn U 𝒢) (hlam : IsLaminar 𝒢) :
    𝒢.card ≤ 2 * U.card - 3 := by
  rw [laminar_card_decomp_maximal hprop hlam]
  let M := maximalSets 𝒢
  have hbucket : ∀ X ∈ M, 1 + (𝒢.filter fun Y => Y ⊂ X).card ≤ 2 * X.card - 1 := by
    intro X hX
    have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hX).1
    have hXpos : 1 ≤ X.card := Finset.card_pos.mpr (hprop X hXG).2.1
    have hsub_prop : IsProperOn X (𝒢.filter fun Y => Y ⊂ X) := by
      intro Y hY
      have hY' := Finset.mem_filter.mp hY
      exact ⟨hY'.2.subset, (hprop Y hY'.1).2.1, hY'.2.ne⟩
    have hsub_lam : IsLaminar (𝒢.filter fun Y => Y ⊂ X) :=
      fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
    have hrec := lemma16a_proper_laminar_card_le X.card X (𝒢.filter fun Y => Y ⊂ X)
      rfl hXpos hsub_prop hsub_lam
    omega
  have hsum_le :
      (∑ X ∈ M, (1 + (𝒢.filter fun Y => Y ⊂ X).card)) ≤ ∑ X ∈ M, (2 * X.card - 1) :=
    Finset.sum_le_sum hbucket
  have hsum_card : (∑ X ∈ M, X.card) ≤ U.card := by
    have hbi := Finset.card_biUnion (maximalSets_pairwiseDisjoint hlam)
    simp only [id_eq] at hbi
    rw [← hbi]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨X, hX, haX⟩ := Finset.mem_biUnion.mp ha
    exact (hprop X (Finset.mem_filter.mp hX).1).1 haX
  have hpos_M : ∀ X ∈ M, 1 ≤ 2 * X.card := by
    intro X hX
    have := Finset.card_pos.mpr (hprop X (Finset.mem_filter.mp hX).1).2.1
    omega
  have hsum_sub : (∑ X ∈ M, (2 * X.card - 1)) + M.card = 2 * ∑ X ∈ M, X.card := by
    have h1 : ∑ X ∈ M, (2 * X.card - 1 + 1) = ∑ X ∈ M, (2 * X.card) :=
      Finset.sum_congr rfl fun X hX => Nat.sub_add_cancel (hpos_M X hX)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at h1
    exact h1
  change (∑ X ∈ M, (1 + (𝒢.filter fun Y => Y ⊂ X).card)) ≤ 2 * U.card - 3
  by_cases hm0 : M.card = 0
  · have hMempty : M = ∅ := Finset.card_eq_zero.mp hm0
    simp [hMempty]
  · by_cases hm1 : M.card = 1
    · obtain ⟨X, hMX⟩ := Finset.card_eq_one.mp hm1
      have hXM : X ∈ M := by rw [hMX]; exact Finset.mem_singleton_self X
      have hXG : X ∈ 𝒢 := (Finset.mem_filter.mp hXM).1
      obtain ⟨hXsub, _, hXneU⟩ := hprop X hXG
      have hXlt : X.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, hXneU⟩)
      have hstep := hbucket X hXM
      rw [hMX, Finset.sum_singleton]
      omega
    · by_cases hm2 : M.card = 2
      · obtain ⟨X₁, X₂, hne, hMpair⟩ := Finset.card_eq_two.mp hm2
        have hX₁M : X₁ ∈ M := by rw [hMpair]; simp
        have hX₂M : X₂ ∈ M := by rw [hMpair]; simp
        have hX₁G : X₁ ∈ 𝒢 := (Finset.mem_filter.mp hX₁M).1
        have hX₂G : X₂ ∈ 𝒢 := (Finset.mem_filter.mp hX₂M).1
        have hdisj : Disjoint X₁ X₂ := maximalSets_pairwiseDisjoint hlam hX₁M hX₂M hne
        have hsubU : X₁ ∪ X₂ ⊆ U := Finset.union_subset (hprop X₁ hX₁G).1 (hprop X₂ hX₂G).1
        have hneU : X₁ ∪ X₂ ≠ U := by
          intro heq
          have hcomp : U \ X₁ = X₂ := by
            ext a
            simp only [Finset.mem_sdiff, ← heq, Finset.mem_union]
            constructor
            · rintro ⟨ha1 | ha2, hna1⟩
              · exact False.elim (hna1 ha1)
              · exact ha2
            · intro ha2
              exact ⟨Or.inr ha2, fun ha1 => Finset.disjoint_left.mp hdisj ha1 ha2⟩
          exact hcf X₁ hX₁G (hcomp.symm ▸ hX₂G)
        have hltU : (X₁ ∪ X₂).card < U.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubU, hneU⟩)
        rw [Finset.card_union_of_disjoint hdisj] at hltU
        have hsum2 : (∑ X ∈ M, X.card) = X₁.card + X₂.card := by
          rw [show M = {X₁, X₂} from hMpair, Finset.sum_pair hne]
        omega
      · have hm3 : 3 ≤ M.card := by omega
        omega

/-- **Corollary 18 (`corollary18_crossFree_beach_card_le`):** For any `n ≥ 2` and any cross-free
family `ℱ` of nontrivial cut shores on `Fin n`, its beach (the set of distinct cuts represented by
`ℱ`) has cardinality at most `2 * n - 3`. -/
theorem corollary18_crossFree_beach_card_le {n : ℕ} (hn : 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hnt : ∀ X ∈ ℱ, IsNontrivialCut n X)
    (hcf : IsCrossFree ℱ) :
    (beach (by omega : 0 < n) ℱ).card ≤ 2 * n - 3 := by
  obtain ⟨hprop, hcf', hlam⟩ := claim4_beach_proper_complementFree_laminar (by omega) hnt hcf
  have hU : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  simpa using lemma16b_proper_complementFree_laminar_card_le hU hprop hcf' hlam

/-- **Remark 17 Saturators at `n = 6` (`remark17_saturators_n6`):** Both extremal configurations
(three maximal pairs partitioning `Fin 6`, and a single maximal set `{1,2,3,4,5}`) are proper,
complement-free, laminar families on `Fin 6` attaining exact cardinality `9 = 2 * 6 - 3`. -/
theorem remark17_saturators_n6 :
    ∃ 𝒢₁ 𝒢₂ : Finset (Finset (Fin 6)),
      IsProperOn Finset.univ 𝒢₁ ∧ IsComplementFreeOn Finset.univ 𝒢₁ ∧ IsLaminar 𝒢₁ ∧
        𝒢₁.card = 2 * 6 - 3 ∧ (maximalSets 𝒢₁).card = 3 ∧
      IsProperOn Finset.univ 𝒢₂ ∧ IsComplementFreeOn Finset.univ 𝒢₂ ∧ IsLaminar 𝒢₂ ∧
        𝒢₂.card = 2 * 6 - 3 ∧ (maximalSets 𝒢₂).card = 1 := by
  let 𝒢₁ : Finset (Finset (Fin 6)) :=
    {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {4, 5}}
  let 𝒢₂ : Finset (Finset (Fin 6)) :=
    {{1}, {2}, {3}, {4}, {5}, {1, 2}, {1, 2, 3}, {1, 2, 3, 4}, {1, 2, 3, 4, 5}}
  refine ⟨𝒢₁, 𝒢₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ## Section 5: Jain's Uncrossing Spanning Lemma (`Lemmas 46, 19`) & `Theorem 1` -/

/-- Set of elements in `𝒢` that overlap `X` (`Definition 28`). -/
def overlapSet {α : Type} [DecidableEq α] (𝒢 : Finset (Finset α)) (X : Finset α) :
    Finset (Finset α) :=
  𝒢.filter fun Y => SetsOverlap X Y

/-- **Lemma 46 (Jain's Overlap-Reduction Lemma, `lemma46_jain_overlap_strict_subset`):**
For any laminar family `𝒢`, any set `X`, and any `Y ∈ overlapSet 𝒢 X`, both
`overlapSet 𝒢 (X ∩ Y) ⊂ overlapSet 𝒢 X` and `overlapSet 𝒢 (X ∪ Y) ⊂ overlapSet 𝒢 X`. -/
theorem lemma46_jain_overlap_strict_subset {α : Type} [DecidableEq α]
    {𝒢 : Finset (Finset α)} (hlam : IsLaminar 𝒢) {X Y : Finset α}
    (hY : Y ∈ overlapSet 𝒢 X) :
    overlapSet 𝒢 (X ∩ Y) ⊂ overlapSet 𝒢 X ∧ overlapSet 𝒢 (X ∪ Y) ⊂ overlapSet 𝒢 X := by
  have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hY).1
  have hYov : SetsOverlap X Y := (Finset.mem_filter.mp hY).2
  constructor
  · rw [Finset.ssubset_iff_of_subset]
    · refine ⟨Y, hY, fun hmem => ?_⟩
      have hov := (Finset.mem_filter.mp hmem).2
      exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl Finset.inter_subset_right))) hov
    · intro W hW
      have hWG : W ∈ 𝒢 := (Finset.mem_filter.mp hW).1
      have hWov : SetsOverlap (X ∩ Y) W := (Finset.mem_filter.mp hW).2
      refine Finset.mem_filter.mpr ⟨hWG, ?_⟩
      by_contra hnot
      have hinter_ne : ((X ∩ Y) ∩ W).Nonempty := hWov.1
      have hXW_ne : (X ∩ W).Nonempty := by
        obtain ⟨a, ha⟩ := hinter_ne
        exact ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1,
          (Finset.mem_inter.mp ha).2⟩⟩
      have hYW_ne : (Y ∩ W).Nonempty := by
        obtain ⟨a, ha⟩ := hinter_ne
        exact ⟨a, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2,
          (Finset.mem_inter.mp ha).2⟩⟩
      rcases not_setsOverlap_iff.mp hnot with hXW_disj | hXsubW | hWsubX
      · exact Finset.not_disjoint_iff_nonempty_inter.mpr hXW_ne hXW_disj
      · rcases not_setsOverlap_iff.mp (hlam W hWG Y hYG) with hWY_disj | hWsubY | hYsubW
        · exact Finset.not_disjoint_iff_nonempty_inter.mpr hYW_ne hWY_disj.symm
        · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl (hXsubW.trans hWsubY)))) hYov
        · exact (not_setsOverlap_iff.mpr
            (Or.inr (Or.inl (Finset.inter_subset_left.trans hXsubW)))) hWov
      · rcases not_setsOverlap_iff.mp (hlam W hWG Y hYG) with hWY_disj | hWsubY | hYsubW
        · exact Finset.not_disjoint_iff_nonempty_inter.mpr hYW_ne hWY_disj.symm
        · exact (not_setsOverlap_iff.mpr
            (Or.inr (Or.inr (Finset.subset_inter hWsubX hWsubY)))) hWov
        · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inr (hYsubW.trans hWsubX)))) hYov
  · rw [Finset.ssubset_iff_of_subset]
    · refine ⟨Y, hY, fun hmem => ?_⟩
      have hov := (Finset.mem_filter.mp hmem).2
      exact (not_setsOverlap_iff.mpr (Or.inr (Or.inr Finset.subset_union_right))) hov
    · intro W hW
      have hWG : W ∈ 𝒢 := (Finset.mem_filter.mp hW).1
      have hWov : SetsOverlap (X ∪ Y) W := (Finset.mem_filter.mp hW).2
      refine Finset.mem_filter.mpr ⟨hWG, ?_⟩
      by_contra hnot
      rcases not_setsOverlap_iff.mp hnot with hXW_disj | hXsubW | hWsubX
      · rcases not_setsOverlap_iff.mp (hlam W hWG Y hYG) with hWY_disj | hWsubY | hYsubW
        · have hdisj : Disjoint (X ∪ Y) W :=
            Finset.disjoint_union_left.mpr ⟨hXW_disj, hWY_disj.symm⟩
          exact (not_setsOverlap_iff.mpr (Or.inl hdisj)) hWov
        · exact (not_setsOverlap_iff.mpr
            (Or.inr (Or.inr (hWsubY.trans Finset.subset_union_right)))) hWov
        · have hXY_disj : Disjoint X Y := Disjoint.mono_right hYsubW hXW_disj
          exact (not_setsOverlap_iff.mpr (Or.inl hXY_disj)) hYov
      · rcases not_setsOverlap_iff.mp (hlam W hWG Y hYG) with hWY_disj | hWsubY | hYsubW
        · have hXY_disj : Disjoint X Y := Disjoint.mono_left hXsubW hWY_disj
          exact (not_setsOverlap_iff.mpr (Or.inl hXY_disj)) hYov
        · exact (not_setsOverlap_iff.mpr
            (Or.inr (Or.inr (hWsubY.trans Finset.subset_union_right)))) hWov
        · exact (not_setsOverlap_iff.mpr
            (Or.inr (Or.inl (Finset.union_subset hXsubW hYsubW)))) hWov
      · exact (not_setsOverlap_iff.mpr
          (Or.inr (Or.inr (hWsubX.trans Finset.subset_union_left)))) hWov

/-- A laminar subset `𝒢 ⊆ ℱ` is maximal in `ℱ` iff every `X ∈ ℱ \ 𝒢` overlaps some `Y ∈ 𝒢`. -/
def IsMaximalLaminarIn {α : Type} [DecidableEq α] (ℱ 𝒢 : Finset (Finset α)) : Prop :=
  𝒢 ⊆ ℱ ∧ IsLaminar 𝒢 ∧ ∀ X ∈ ℱ, X ∉ 𝒢 → (overlapSet 𝒢 X).Nonempty

/-- Every finite family `ℱ` admits a maximal laminar subset `𝒢 ⊆ ℱ`. -/
theorem exists_maximalLaminarIn {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ∃ 𝒢 : Finset (Finset α), IsMaximalLaminarIn ℱ 𝒢 := by
  let Lams := ℱ.powerset.filter IsLaminar
  have hne : Lams.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset ℱ, fun _ h => by simp at h⟩⟩
  obtain ⟨𝒢, h𝒢, hmax⟩ := Finset.exists_max_image Lams Finset.card hne
  have hsub : 𝒢 ⊆ ℱ := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒢).1
  have hlam : IsLaminar 𝒢 := (Finset.mem_filter.mp h𝒢).2
  refine ⟨𝒢, hsub, hlam, fun X hXF hXG => ?_⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hlam' : IsLaminar (insert X 𝒢) := by
    intro A hA B hB hov
    rcases Finset.mem_insert.mp hA with rfl | hAG <;>
      rcases Finset.mem_insert.mp hB with rfl | hBG
    · exact (not_setsOverlap_iff.mpr (Or.inr (Or.inl (Finset.Subset.refl _)))) hov
    · have hmem : B ∈ overlapSet 𝒢 A := Finset.mem_filter.mpr ⟨hBG, hov⟩
      rw [hempty] at hmem; simp at hmem
    · have hmem : A ∈ overlapSet 𝒢 B := Finset.mem_filter.mpr ⟨hAG, setsOverlap_comm.mp hov⟩
      rw [hempty] at hmem; simp at hmem
    · exact hlam A hAG B hBG hov
  have hins : insert X 𝒢 ∈ Lams := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hXF hsub), hlam'⟩
  have hle := hmax (insert X 𝒢) hins
  rw [Finset.card_insert_of_notMem hXG] at hle
  omega

/-- The mincut beach `beach hn (minCuts G hn)` is closed under overlaps (`Claim 5` on beach). -/
theorem minCutBeach_closed_under_overlaps {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n)
    {X Y : Finset (Fin n)} (hX : X ∈ beach (by omega : 0 < n) (minCuts G hn))
    (hY : Y ∈ beach (by omega : 0 < n) (minCuts G hn)) (hov : SetsOverlap X Y) :
    X ∩ Y ∈ beach (by omega : 0 < n) (minCuts G hn) ∧
      X ∪ Y ∈ beach (by omega : 0 < n) (minCuts G hn) := by
  have hn0 : 0 < n := by omega
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
  have hA' : IsMinCut G hn (beachShore hn0 A) :=
    ⟨isNontrivialCut_beachShore hn0 (Finset.mem_filter.mp hA).2.1,
      by rw [cutWeight_beachShore, (Finset.mem_filter.mp hA).2.2]⟩
  have hB' : IsMinCut G hn (beachShore hn0 B) :=
    ⟨isNontrivialCut_beachShore hn0 (Finset.mem_filter.mp hB).2.1,
      by rw [cutWeight_beachShore, (Finset.mem_filter.mp hB).2.2]⟩
  have h0A := zero_not_mem_beachShore hn0 A
  have h0B := zero_not_mem_beachShore hn0 B
  have hcr : SetsCross (beachShore hn0 A) (beachShore hn0 B) :=
    (setsCross_iff_setsOverlap_of_not_mem_zero hn0 h0A h0B).mpr hov
  obtain ⟨hI, hU, _⟩ := claim5_crossing_mincuts_inter_union G hn hA' hB' hcr
  have h0I : (⟨0, hn0⟩ : Fin n) ∉ beachShore hn0 A ∩ beachShore hn0 B :=
    fun h => h0A (Finset.mem_inter.mp h).1
  have h0U : (⟨0, hn0⟩ : Fin n) ∉ beachShore hn0 A ∪ beachShore hn0 B :=
    fun h => (Finset.mem_union.mp h).elim h0A h0B
  constructor
  · refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, ?_⟩
    exact ite_eq_right_iff.mpr fun h => False.elim (h0I h)
  · refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, ?_⟩
    exact ite_eq_right_iff.mpr fun h => False.elim (h0U h)

/-- **Lemma 19 (Jain's Uncrossing Spanning Lemma, `lemma19_jain_maximal_crossFree_spans`):**
If `𝒢` is any maximal laminar subset of the mincut beach `ℱ = beach (minCuts G hn)`, then the
cut vectors `{ cutEdgeVec G X | X ∈ 𝒢 }` span the entire mincut subspace `minCutSpan G hn`. -/
theorem lemma19_jain_maximal_crossFree_spans {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph n F) (hn : 2 ≤ n)
    {𝒢 : Finset (Finset (Fin n))}
    (hmax : IsMaximalLaminarIn (beach (by omega : 0 < n) (minCuts G hn)) 𝒢) :
    Submodule.span F (𝒢.image (cutEdgeVec G) : Set (EdgeSlot n → F)) = minCutSpan G hn := by
  have hn0 : 0 < n := by omega
  let ℱ := beach hn0 (minCuts G hn)
  have hF_mc : ∀ X ∈ ℱ, IsMinCut G hn X ∧ (⟨0, hn0⟩ : Fin n) ∉ X := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    have hAmc := (Finset.mem_filter.mp hA).2
    exact ⟨⟨isNontrivialCut_beachShore hn0 hAmc.1, by rw [cutWeight_beachShore, hAmc.2]⟩,
      zero_not_mem_beachShore hn0 A⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    obtain ⟨X, hXG, rfl⟩ := Finset.mem_image.mp hv
    have hXmc := (hF_mc X (hmax.1 hXG)).1
    exact Submodule.subset_span
      (Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXmc⟩, rfl⟩)
  · have hmem_all : ∀ (k : ℕ) (X : Finset (Fin n)),
        X ∈ ℱ → (overlapSet 𝒢 X).card = k →
        cutEdgeVec G X ∈ Submodule.span F (𝒢.image (cutEdgeVec G) : Set (EdgeSlot n → F)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro X hXF hcard
          by_cases hXG : X ∈ 𝒢
          · exact Submodule.subset_span (Finset.mem_image.mpr ⟨X, hXG, rfl⟩)
          · obtain ⟨Y, hYov⟩ := hmax.2.2 X hXF hXG
            have hYG : Y ∈ 𝒢 := (Finset.mem_filter.mp hYov).1
            have hov : SetsOverlap X Y := (Finset.mem_filter.mp hYov).2
            have hYF : Y ∈ ℱ := hmax.1 hYG
            obtain ⟨hIF, hUF⟩ := minCutBeach_closed_under_overlaps G hn hXF hYF hov
            obtain ⟨hIsub, hUsub⟩ := lemma46_jain_overlap_strict_subset hmax.2.1 hYov
            have hIlt : (overlapSet 𝒢 (X ∩ Y)).card < k := hcard ▸ Finset.card_lt_card hIsub
            have hUlt : (overlapSet 𝒢 (X ∪ Y)).card < k := hcard ▸ Finset.card_lt_card hUsub
            have hIspan := ih _ hIlt (X ∩ Y) hIF rfl
            have hUspan := ih _ hUlt (X ∪ Y) hUF rfl
            have hYspan : cutEdgeVec G Y ∈
                Submodule.span F (𝒢.image (cutEdgeVec G) : Set (EdgeSlot n → F)) :=
              Submodule.subset_span (Finset.mem_image.mpr ⟨Y, hYG, rfl⟩)
            have hcr : SetsCross X Y :=
              (setsCross_iff_setsOverlap_of_not_mem_zero hn0 (hF_mc X hXF).2 (hF_mc Y hYF).2).mpr
                hov
            have hquad :=
              (prop45_dkl_quadrangle_identity G hn (hF_mc X hXF).1 (hF_mc Y hYF).1 hcr).2
            have hXeq : cutEdgeVec G X =
                cutEdgeVec G (X ∩ Y) + cutEdgeVec G (X ∪ Y) - cutEdgeVec G Y := by
              funext e
              have he := congrFun hquad e
              simp only [Pi.add_apply, Pi.sub_apply] at he ⊢
              linarith
            rw [hXeq]
            exact Submodule.sub_mem _ (Submodule.add_mem _ hIspan hUspan) hYspan
    rw [minCutSpan, Submodule.span_le]
    intro v hv
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
    rw [← cutEdgeVec_beachShore G hn0 A]
    have hAF : beachShore hn0 A ∈ ℱ := Finset.mem_image.mpr ⟨A, hA, rfl⟩
    exact hmem_all _ (beachShore hn0 A) hAF rfl

/-- **Theorem 1 (`theorem1_cutDim_le`):** For every integer `n ≥ 2` and every weighted undirected
graph `G` on `Fin n` over any linearly ordered field `F`, `cutDim G hn ≤ 2 * n - 3`. -/
theorem theorem1_cutDim_le {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) :
    cutDim G hn ≤ 2 * n - 3 := by
  have hn0 : 0 < n := by omega
  let ℱ := beach hn0 (minCuts G hn)
  obtain ⟨𝒢, hmax⟩ := exists_maximalLaminarIn ℱ
  have hspan := lemma19_jain_maximal_crossFree_spans G hn hmax
  have hfin_le : cutDim G hn ≤ 𝒢.card := by
    unfold cutDim
    rw [← hspan]
    calc Module.finrank F (Submodule.span F (𝒢.image (cutEdgeVec G) : Set (EdgeSlot n → F)))
        ≤ (𝒢.image (cutEdgeVec G)).card := by
          simpa using finrank_span_le_card (R := F) (𝒢.image (cutEdgeVec G) : Set (EdgeSlot n → F))
      _ ≤ 𝒢.card := Finset.card_image_le
  have hprop : IsProperOn Finset.univ 𝒢 := by
    intro X hXG
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hmax.1 hXG)
    have hnt := isNontrivialCut_beachShore hn0 (Finset.mem_filter.mp hA).2.1
    exact ⟨Finset.subset_univ _, hnt.1, hnt.2⟩
  have hcf : IsComplementFreeOn Finset.univ 𝒢 := by
    intro X hXG hcomp
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hmax.1 hXG)
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp (hmax.1 hcomp)
    have h0A := zero_not_mem_beachShore hn0 A
    have h0B := zero_not_mem_beachShore hn0 B
    rw [hB] at h0B
    exact h0B (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0A⟩)
  have hU : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  have hcard_le : 𝒢.card ≤ 2 * n - 3 := by
    simpa using lemma16b_proper_complementFree_laminar_card_le hU hprop hcf hmax.2.1
  omega

end PNP.LLSZ21LaminarUncrossingCutDimCore
