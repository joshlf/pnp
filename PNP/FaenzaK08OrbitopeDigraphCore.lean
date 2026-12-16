/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import Mathlib.Tactic.NormNum

/-!
# Orbitope Index Sets, Acyclic Digraph `D_{p,q}`, Unit Flows, and Cut Identities

This module formalizes Section 2 and the foundational digraph/flow infrastructure of Section 3.1
of Yuri Faenza and Volker Kaibel, *"Extended Formulations for Packing and Partitioning Orbitopes"*,
*Mathematics of Operations Research* **34**(3):686–697 (2009), `doi:10.1287/moor.1090.0392`,
`arXiv:0806.0233v1`, strictly over `ℚ`/`ℤ`/`ℕ` with zero real-analytic or measure-theoretic
dependencies:

1. **Lower-Triangular Index Set `I_{p,q}` and Layered Acyclic Digraph `D_{p,q}` (`Section 1`):**
   - Defines `Idx p q` (`I_{p,q} = {(i, j) ∈ [p] × [q] : i ≥ j}`), `GridNode p q`,
     `VertIdx p q`, `Vertex p q`, and `Arc p q`, proves exact cardinality
     `|I_{p,q}| = p * q - q * (q - 1) / 2`, proves `D_{p,q}` is strictly layered
     (`rank (head a) = rank (tail a) + 1`), and establishes the general cut-balance identity
     `sum_outArcs_sub_inArcs`.
2. **Packing and Partitioning Orbitopes `O^{\le}_{p,q}` and `O^{=}_{p,q}` (`Section 2`):**
   - Defines lexicographically decreasing column order `ColLexGe` on full `p × q` `0/1`-matrices,
     proves every such packing matrix vanishes above its main diagonal (`fullMatrix_above_diag_zero`),
     defines `PackingOrbitope p q` and `PartitioningOrbitope p q` over `ℚ`, proves the adjacent-column
     first-`1` characterization (`isPackingMatrix_iff_prevCol`), and proves that
     `PartitioningOrbitope p q` is the exact all-row-sum-`1` face of `PackingOrbitope p q`.
3. **Unit `s-t`-Flow Polytope `F_{p,q}` and Constructive Longest-Path DP (`Section 3`):**
   - Defines `IsUnitFlow`, `UnitFlowPolytope`, `STPath`, and `pathFlow`, proves row-sum and
     `[0, 1]` flow bounds, and provides a self-contained backwards dynamic program (`dpBestPath`)
     certifying optimality over `F_{p,q}` via node potentials without total-unimodularity black boxes.
4. **Directed Grid Paths `Γ`, Repaired Remark 1, Repaired Lemma 2, Remark 3, and Flow Elimination
   (`Section 4`):**
   - Defines `GridPath p q`, `V(Γ)`, `S(Γ)`, `T(Γ)`, proves both parts of repaired `Remark 1`
     (`in^↘(V(Γ)) = in^↘(S(Γ))` and the exact leaving-path identity matching `out^↓(T(Γ))`),
     proves `Lemma 2(1)` and repaired `Lemma 2(2)`
     (`1 + y(in^↘(S(Γ))) - y(out^↓(T(Γ))) = y(bar_{i,j})`), deduces `Remark 3`
     (`y(in^↘(col_{i,j})) = y(bar_{i,j})`), and establishes the vertical/sink arc elimination
     identities used in Section 3.3.
5. **Suffix-Sum Inequality (`Section 5`):**
   - Proves `Lemma 5` (`lemma5_suffix_sum`) by direct induction over `ℚ`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PNP.FaenzaK08OrbitopeDigraphCore

/-! ## Section 1: Lower-Triangular Index Set `I_{p,q}` and Layered Digraph `D_{p,q}` -/

section DigraphSetup

/-- **Row-capped column bound `q(i) = min(i, q)`.** Matches Section 2 of Faenza–Kaibel (2009). -/
def qBound (q i : ℕ) : ℕ := min i q

/-- **Lower-triangular index set `I_{p,q}`.** Pairs `(i, j)` with `1 ≤ j ≤ min(i, q)` and `i ≤ p`,
using 1-based row and column coordinates matching Faenza–Kaibel (2009). -/
@[ext]
structure Idx (p q : ℕ) where
  row : ℕ
  col : ℕ
  row_pos : 1 ≤ row
  row_le : row ≤ p
  col_pos : 1 ≤ col
  col_le_row : col ≤ row
  col_le_q : col ≤ q
  deriving DecidableEq

/-- **Grid nodes of `D_{p,q}` (`V_{p,q} \ {s, t}`).** Pairs `(i, j)` with `0 ≤ i ≤ p` and
`0 ≤ j ≤ min(i, q)`, combining `I_{p,q}` (columns `≥ 1`) and `[p]_0 × {0}` (column `0`). -/
@[ext]
structure GridNode (p q : ℕ) where
  row : ℕ
  col : ℕ
  row_le : row ≤ p
  col_le_row : col ≤ row
  col_le_q : col ≤ q
  deriving DecidableEq

/-- **Vertical-arc tail indices.** Grid nodes `(i, j)` with `i < p`, indexing vertical arcs
`(i, j)↓ = ((i, j), (i + 1, j))` in `A^↓_{p,q}`. -/
@[ext]
structure VertIdx (p q : ℕ) where
  row : ℕ
  col : ℕ
  row_lt : row < p
  col_le_row : col ≤ row
  col_le_q : col ≤ q
  deriving DecidableEq

/-- **Vertices `V_{p,q}` of the orbitope digraph `D_{p,q}`.** Consists of source `s`, grid nodes
`(i, j)` with `0 ≤ j ≤ min(i, q)` and `i ≤ p`, and sink `t`. -/
inductive Vertex (p q : ℕ) where
  | source : Vertex p q
  | grid : GridNode p q → Vertex p q
  | sink : Vertex p q
  deriving DecidableEq

/-- **Arcs `A_{p,q}` of the orbitope digraph `D_{p,q}`.** Consists of `(s, (0, 0))`, vertical arcs
`((i, j), (i + 1, j))`, diagonal arcs `((i - 1, j - 1), (i, j))` indexed by their head
`(i, j) ∈ I_{p,q}`, and sink arcs `((p, j), t)` for `j ∈ {0, ..., q}`. -/
inductive Arc (p q : ℕ) where
  | source : Arc p q
  | vert : VertIdx p q → Arc p q
  | diag : Idx p q → Arc p q
  | sink : Fin (q + 1) → Arc p q
  deriving DecidableEq

/-- Equivalence embedding `Idx p q` into a decidable subtype of `Fin (p + 1) × Fin (q + 1)`. -/
def idxSubtypeEquiv (p q : ℕ) :
    Idx p q ≃ {x : Fin (p + 1) × Fin (q + 1) // 1 ≤ x.1.val ∧ 1 ≤ x.2.val ∧ x.2.val ≤ x.1.val} where
  toFun e :=
    ⟨(⟨e.row, Nat.lt_succ_of_le e.row_le⟩, ⟨e.col, Nat.lt_succ_of_le e.col_le_q⟩),
      ⟨e.row_pos, e.col_pos, e.col_le_row⟩⟩
  invFun x :=
    ⟨x.1.1.val, x.1.2.val, x.2.1, Nat.le_of_lt_succ x.1.1.isLt, x.2.2.1, x.2.2.2,
      Nat.le_of_lt_succ x.1.2.isLt⟩
  left_inv e := by cases e; rfl
  right_inv x := by rcases x with ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, h⟩; rfl

/-- Constructive `Fintype` instance for `Idx p q`. -/
instance instFintypeIdx (p q : ℕ) : Fintype (Idx p q) :=
  Fintype.ofEquiv _ (idxSubtypeEquiv p q).symm

/-- Equivalence embedding `GridNode p q` into a decidable subtype of `Fin (p + 1) × Fin (q + 1)`. -/
def gridNodeSubtypeEquiv (p q : ℕ) :
    GridNode p q ≃ {x : Fin (p + 1) × Fin (q + 1) // x.2.val ≤ x.1.val} where
  toFun v :=
    ⟨(⟨v.row, Nat.lt_succ_of_le v.row_le⟩, ⟨v.col, Nat.lt_succ_of_le v.col_le_q⟩), v.col_le_row⟩
  invFun x :=
    ⟨x.1.1.val, x.1.2.val, Nat.le_of_lt_succ x.1.1.isLt, x.2, Nat.le_of_lt_succ x.1.2.isLt⟩
  left_inv v := by cases v; rfl
  right_inv x := by rcases x with ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, h⟩; rfl

/-- Constructive `Fintype` instance for `GridNode p q`. -/
instance instFintypeGridNode (p q : ℕ) : Fintype (GridNode p q) :=
  Fintype.ofEquiv _ (gridNodeSubtypeEquiv p q).symm

/-- Equivalence embedding `VertIdx p q` into a decidable subtype of `Fin p × Fin (q + 1)`. -/
def vertIdxSubtypeEquiv (p q : ℕ) :
    VertIdx p q ≃ {x : Fin p × Fin (q + 1) // x.2.val ≤ x.1.val} where
  toFun v :=
    ⟨(⟨v.row, v.row_lt⟩, ⟨v.col, Nat.lt_succ_of_le v.col_le_q⟩), v.col_le_row⟩
  invFun x :=
    ⟨x.1.1.val, x.1.2.val, x.1.1.isLt, x.2, Nat.le_of_lt_succ x.1.2.isLt⟩
  left_inv v := by cases v; rfl
  right_inv x := by rcases x with ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, h⟩; rfl

/-- Constructive `Fintype` instance for `VertIdx p q`. -/
instance instFintypeVertIdx (p q : ℕ) : Fintype (VertIdx p q) :=
  Fintype.ofEquiv _ (vertIdxSubtypeEquiv p q).symm

/-- Sum equivalence for `Vertex p q`. -/
def vertexSumEquiv (p q : ℕ) : Vertex p q ≃ Unit ⊕ GridNode p q ⊕ Unit where
  toFun
    | .source => Sum.inl ()
    | .grid v => Sum.inr (Sum.inl v)
    | .sink => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl v) => .grid v
    | Sum.inr (Sum.inr ()) => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | v | ⟨⟩ <;> rfl

/-- Constructive `Fintype` instance for `Vertex p q`. -/
instance instFintypeVertex (p q : ℕ) : Fintype (Vertex p q) :=
  Fintype.ofEquiv _ (vertexSumEquiv p q).symm

/-- Sum equivalence for `Arc p q`. -/
def arcSumEquiv (p q : ℕ) : Arc p q ≃ Unit ⊕ VertIdx p q ⊕ Idx p q ⊕ Fin (q + 1) where
  toFun
    | .source => Sum.inl ()
    | .vert v => Sum.inr (Sum.inl v)
    | .diag e => Sum.inr (Sum.inr (Sum.inl e))
    | .sink j => Sum.inr (Sum.inr (Sum.inr j))
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl v) => .vert v
    | Sum.inr (Sum.inr (Sum.inl e)) => .diag e
    | Sum.inr (Sum.inr (Sum.inr j)) => .sink j
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨⟩ | v | e | j <;> rfl

/-- Constructive `Fintype` instance for `Arc p q`. -/
instance instFintypeArc (p q : ℕ) : Fintype (Arc p q) :=
  Fintype.ofEquiv _ (arcSumEquiv p q).symm

/-- Embed an index `(i, j) ∈ I_{p,q}` as a grid node of `D_{p,q}`. -/
def Idx.toGridNode {p q : ℕ} (e : Idx p q) : GridNode p q :=
  ⟨e.row, e.col, e.row_le, e.col_le_row, e.col_le_q⟩

/-- Tail grid node `(i - 1, j - 1)` of the diagonal arc entering `e = (i, j) ∈ I_{p,q}`. -/
def Idx.diagTail {p q : ℕ} (e : Idx p q) : GridNode p q :=
  ⟨e.row - 1, e.col - 1, by have := e.row_le; omega,
    by have := e.col_le_row; have := e.col_pos; omega,
    by have := e.col_le_q; omega⟩

/-- Vertical-arc index corresponding to the tail `(i - 1, j - 1)` of `Arc.diag e`. -/
def Idx.diagTailVert {p q : ℕ} (e : Idx p q) : VertIdx p q :=
  ⟨e.row - 1, e.col - 1, by have := e.row_pos; have := e.row_le; omega,
    by have := e.col_le_row; have := e.col_pos; omega,
    by have := e.col_le_q; omega⟩

/-- Tail grid node `(i, j)` of a vertical arc `v ∈ A^↓_{p,q}`. -/
def VertIdx.tailGrid {p q : ℕ} (v : VertIdx p q) : GridNode p q :=
  ⟨v.row, v.col, le_of_lt v.row_lt, v.col_le_row, v.col_le_q⟩

/-- Head grid node `(i + 1, j)` of a vertical arc `v ∈ A^↓_{p,q}`. -/
def VertIdx.headGrid {p q : ℕ} (v : VertIdx p q) : GridNode p q :=
  ⟨v.row + 1, v.col, v.row_lt, Nat.le_succ_of_le v.col_le_row, v.col_le_q⟩

/-- The origin grid node `(0, 0) ∈ V_{p,q}`. -/
def GridNode.origin (p q : ℕ) : GridNode p q :=
  ⟨0, 0, Nat.zero_le p, le_rfl, Nat.zero_le q⟩

/-- Convert a grid node `(i, j)` with `1 ≤ j` into an element of `Idx p q`. -/
def GridNode.toIdx {p q : ℕ} (v : GridNode p q) (hc : 1 ≤ v.col) : Idx p q :=
  ⟨v.row, v.col, le_trans hc v.col_le_row, v.row_le, hc, v.col_le_row, v.col_le_q⟩

/-- Row subset `row_i = {(i, j) ∈ I_{p,q} : 1 ≤ j ≤ q(i)}`. -/
def rowSet (p q i : ℕ) : Finset (Idx p q) :=
  Finset.univ.filter fun e => e.row = i

/-- Bar subset `bar_{i,j} = {(i, ℓ) ∈ I_{p,q} : ℓ ≥ j}`. Automatically empty when `j > q(i)`. -/
def barSet (p q i j : ℕ) : Finset (Idx p q) :=
  Finset.univ.filter fun e => e.row = i ∧ j ≤ e.col

/-- Upper column subset `col_{i,j} = {(k, j) ∈ I_{p,q} : j ≤ k ≤ i}`. Automatically empty when
`j = 0` or `j > q(i)`. -/
def colSet (p q i j : ℕ) : Finset (Idx p q) :=
  Finset.univ.filter fun e => e.col = j ∧ e.row ≤ i

/-- Closed-form cardinality `|I_{p,q}| = p * q - q * (q - 1) / 2` for `q ≤ p`. -/
def idxCard (p q : ℕ) : ℕ :=
  p * q - q * (q - 1) / 2

/-- Membership in `rowSet p q i`. -/
theorem mem_rowSet {p q i : ℕ} {e : Idx p q} : e ∈ rowSet p q i ↔ e.row = i := by
  simp [rowSet]

/-- Membership in `barSet p q i j`. -/
theorem mem_barSet {p q i j : ℕ} {e : Idx p q} :
    e ∈ barSet p q i j ↔ e.row = i ∧ j ≤ e.col := by
  simp [barSet]

/-- Membership in `colSet p q i j`. -/
theorem mem_colSet {p q i j : ℕ} {e : Idx p q} :
    e ∈ colSet p q i j ↔ e.col = j ∧ e.row ≤ i := by
  simp [colSet]

/-- For `1 ≤ i ≤ p`, `bar_{i, 1} = row_i`. -/
theorem barSet_one_eq_rowSet (p q i : ℕ) : barSet p q i 1 = rowSet p q i := by
  ext e
  simp only [mem_barSet, mem_rowSet, and_iff_left_iff_imp]
  intro _
  exact e.col_pos

/-- `bar_{i, j}` is always a subset of `row_i`. -/
theorem barSet_subset_rowSet (p q i j : ℕ) : barSet p q i j ⊆ rowSet p q i := by
  intro e he
  exact mem_rowSet.mpr (mem_barSet.mp he).1

/-- Splitting `bar_{i, j}` at its leftmost entry `(i, j)` gives `insert e (bar_{i, j + 1})`. -/
theorem barSet_eq_insert_succ {p q : ℕ} (e : Idx p q) :
    barSet p q e.row e.col = insert e (barSet p q e.row (e.col + 1)) := by
  ext e'
  simp only [mem_barSet, Finset.mem_insert]
  constructor
  · rintro ⟨hr, hc⟩
    rcases eq_or_lt_of_le hc with heq | hlt
    · left; exact Idx.ext hr heq.symm
    · right; exact ⟨hr, hlt⟩
  · rintro (rfl | ⟨hr, hc⟩)
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨hr, Nat.le_of_succ_le hc⟩

/-- `(i, j)` does not belong to `bar_{i, j + 1}`. -/
theorem not_mem_barSet_succ {p q : ℕ} (e : Idx p q) : e ∉ barSet p q e.row (e.col + 1) := by
  simp only [mem_barSet, not_and]
  intro _; omega

/-- When `j > min i q`, `bar_{i, j}` is empty. -/
theorem barSet_eq_empty_of_gt {p q i j : ℕ} (h : qBound q i < j) : barSet p q i j = ∅ := by
  ext e
  simp only [mem_barSet, Finset.notMem_empty, iff_false, not_and]
  intro hr
  have h1 := e.col_le_row
  have h2 := e.col_le_q
  unfold qBound at h
  omega

/-- Cardinality of `rowSet p q i` is `min i q` when `1 ≤ i ≤ p`. -/
theorem card_rowSet {p q i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    (rowSet p q i).card = qBound q i := by
  let f : Fin (qBound q i) → Idx p q := fun k =>
    ⟨i, k.val + 1, hi1, hip, by omega,
      by have := k.isLt; unfold qBound at this; omega,
      by have := k.isLt; unfold qBound at this; omega⟩
  have hbij : rowSet p q i = Finset.univ.image f := by
    ext e
    simp only [mem_rowSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hr
      have hk : e.col - 1 < qBound q i := by
        unfold qBound; have := e.col_pos; have := e.col_le_row; have := e.col_le_q; omega
      refine ⟨⟨e.col - 1, hk⟩, ?_⟩
      ext
      · exact hr.symm
      · simp [f]; have := e.col_pos; omega
    · rintro ⟨k, rfl⟩; rfl
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hcol := congrArg Idx.col hab
    simp only [f] at hcol
    exact Fin.ext (by omega)

/-- Elementary triangular sum identity: `∑_{i ∈ Icc 1 n} i = n * (n + 1) / 2`. -/
private theorem sum_Icc_one_id (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have heven : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    rcases heven with ⟨t, ht⟩
    have h2 : (k + 1) * (k + 2) = 2 * (t + (k + 1)) := by
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    rw [ht, h2]
    omega

/-- Exact cardinality of `I_{p,q}`: `Fintype.card (Idx p q) = p * q - q * (q - 1) / 2`. -/
theorem card_idx_eq {p q : ℕ} (hpq : q ≤ p) : Fintype.card (Idx p q) = idxCard p q := by
  have huniv : (Finset.univ : Finset (Idx p q)) = (Finset.Icc 1 p).biUnion (rowSet p q) := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, mem_rowSet, true_iff]
    exact ⟨e.row, ⟨e.row_pos, e.row_le⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 p : Set ℕ) (rowSet p q) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun e ha hb =>
      hab ((mem_rowSet.mp ha).symm.trans (mem_rowSet.mp hb))
  change (Finset.univ : Finset (Idx p q)).card = idxCard p q
  rw [huniv, Finset.card_biUnion hdisj]
  have hsum : ∑ i ∈ Finset.Icc 1 p, (rowSet p q i).card = ∑ i ∈ Finset.Icc 1 p, min i q := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    exact card_rowSet hi.1 hi.2
  rw [hsum]
  have hsplit : Finset.Icc 1 p = Finset.Icc 1 q ∪ Finset.Icc (q + 1) p := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) p) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj2]
  have h1 : ∑ i ∈ Finset.Icc 1 q, min i q = ∑ i ∈ Finset.Icc 1 q, i :=
    Finset.sum_congr rfl fun i hi => min_eq_left (Finset.mem_Icc.mp hi).2
  have h2 : ∑ i ∈ Finset.Icc (q + 1) p, min i q = ∑ _i ∈ Finset.Icc (q + 1) p, q :=
    Finset.sum_congr rfl fun i hi => min_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)
  rw [h1, h2, sum_Icc_one_id q, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  unfold idxCard
  cases q with
  | zero => simp
  | succ q' =>
    have hev1 : 2 ∣ q' * (q' + 1) := by
      rcases Nat.even_or_odd q' with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    rcases hev1 with ⟨t, ht⟩
    have hmul1 : (q' + 1) * (q' + 1 + 1) = 2 * (t + q' + 1) := by
      have : (q' + 1) * (q' + 1 + 1) = q' * (q' + 1) + 2 * (q' + 1) := by ring
      omega
    have hmul2 : (q' + 1) * (q' + 1 - 1) = 2 * t := by
      have : q' + 1 - 1 = q' := by omega
      rw [this, mul_comm]; exact ht
    have hsub : p + 1 - (q' + 1 + 1) = p - (q' + 1) := by omega
    rw [hmul1, hmul2, hsub]
    have hdiv1 : 2 * (t + q' + 1) / 2 = t + q' + 1 := by omega
    have hdiv2 : 2 * t / 2 = t := by omega
    rw [hdiv1, hdiv2]
    have hprod : (p - (q' + 1)) * (q' + 1) + (q' + 1) * (q' + 1) = p * (q' + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpq]
    have hsq : (q' + 1) * (q' + 1) = q' * (q' + 1) + (q' + 1) := by ring
    have hle : t ≤ p * (q' + 1) := by
      have : 2 * t ≤ q' * (q' + 1) := by omega
      have : q' * (q' + 1) ≤ p * (q' + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega

/-- Upper bound `|I_{p,q}| ≤ p * q` for all `p, q`. -/
theorem idxCard_le_mul (p q : ℕ) : idxCard p q ≤ p * q :=
  Nat.sub_le _ _

/-- Tail vertex of an arc `a ∈ A_{p,q}` (given `q ≤ p`). -/
def Arc.tail {p q : ℕ} (hpq : q ≤ p) : Arc p q → Vertex p q
  | .source => .source
  | .vert v => .grid v.tailGrid
  | .diag e => .grid e.diagTail
  | .sink j => .grid ⟨p, j.val, le_rfl, le_trans (Nat.le_of_lt_succ j.isLt) hpq,
      Nat.le_of_lt_succ j.isLt⟩

/-- Head vertex of an arc `a ∈ A_{p,q}`. -/
def Arc.head {p q : ℕ} : Arc p q → Vertex p q
  | .source => .grid (GridNode.origin p q)
  | .vert v => .grid v.headGrid
  | .diag e => .grid e.toGridNode
  | .sink _ => .sink

/-- Topological layer rank of a vertex in `D_{p,q}`: `0` at `s`, `i + 1` at `(i, j)`, `p + 2` at
`t`. -/
def Vertex.rank {p q : ℕ} : Vertex p q → ℕ
  | .source => 0
  | .grid v => v.row + 1
  | .sink => p + 2

/-- Every arc of `D_{p,q}` advances the topological rank by exactly `+1`, certifying acyclicity. -/
theorem rank_head_eq_succ_tail {p q : ℕ} (hpq : q ≤ p) (a : Arc p q) :
    a.head.rank = (a.tail hpq).rank + 1 := by
  cases a with
  | source => rfl
  | vert v => rfl
  | diag e =>
    simp only [Arc.head, Arc.tail, Idx.toGridNode, Idx.diagTail, Vertex.rank]
    have := e.row_pos
    omega
  | sink j => rfl

/-- All arcs of `D_{p,q}` entering vertex `v`. -/
def inArcsV {p q : ℕ} (v : Vertex p q) : Finset (Arc p q) :=
  Finset.univ.filter fun a => a.head = v

/-- All arcs of `D_{p,q}` leaving vertex `v`. -/
def outArcsV {p q : ℕ} (hpq : q ≤ p) (v : Vertex p q) : Finset (Arc p q) :=
  Finset.univ.filter fun a => a.tail hpq = v

/-- Cut set `out(W) = {a ∈ A_{p,q} : tail(a) ∈ W ∧ head(a) ∉ W}`. -/
def outArcs {p q : ℕ} (hpq : q ≤ p) (W : Finset (Vertex p q)) : Finset (Arc p q) :=
  Finset.univ.filter fun a => a.tail hpq ∈ W ∧ a.head ∉ W

/-- Cut set `in(W) = {a ∈ A_{p,q} : head(a) ∈ W ∧ tail(a) ∉ W}`. -/
def inArcs {p q : ℕ} (hpq : q ≤ p) (W : Finset (Vertex p q)) : Finset (Arc p q) :=
  Finset.univ.filter fun a => a.head ∈ W ∧ a.tail hpq ∉ W

/-- Boolean test for vertical arcs `A^↓_{p,q}`. -/
def Arc.isVert {p q : ℕ} : Arc p q → Bool
  | .vert _ => true
  | _ => false

/-- Boolean test for diagonal arcs `A^↘_{p,q}`. -/
def Arc.isDiag {p q : ℕ} : Arc p q → Bool
  | .diag _ => true
  | _ => false

/-- Vertical cut set `out^↓(W) = {a ∈ A^↓_{p,q} : tail(a) ∈ W ∧ head(a) ∉ W}`. -/
def outVertArcs {p q : ℕ} (hpq : q ≤ p) (W : Finset (Vertex p q)) : Finset (Arc p q) :=
  (outArcs hpq W).filter fun a => a.isVert = true

/-- Diagonal cut set `in^↘(W) = {a ∈ A^↘_{p,q} : head(a) ∈ W ∧ tail(a) ∉ W}`. -/
def inDiagArcs {p q : ℕ} (hpq : q ≤ p) (W : Finset (Vertex p q)) : Finset (Arc p q) :=
  (inArcs hpq W).filter fun a => a.isDiag = true

/-- Membership characterization of `inArcsV`. -/
theorem mem_inArcsV {p q : ℕ} {v : Vertex p q} {a : Arc p q} :
    a ∈ inArcsV v ↔ a.head = v := by
  simp [inArcsV]

/-- Membership characterization of `outArcsV`. -/
theorem mem_outArcsV {p q : ℕ} {hpq : q ≤ p} {v : Vertex p q} {a : Arc p q} :
    a ∈ outArcsV hpq v ↔ a.tail hpq = v := by
  simp [outArcsV]

/-- Membership characterization of `outArcs`. -/
theorem mem_outArcs {p q : ℕ} {hpq : q ≤ p} {W : Finset (Vertex p q)} {a : Arc p q} :
    a ∈ outArcs hpq W ↔ a.tail hpq ∈ W ∧ a.head ∉ W := by
  simp [outArcs]

/-- Membership characterization of `inArcs`. -/
theorem mem_inArcs {p q : ℕ} {hpq : q ≤ p} {W : Finset (Vertex p q)} {a : Arc p q} :
    a ∈ inArcs hpq W ↔ a.head ∈ W ∧ a.tail hpq ∉ W := by
  simp [inArcs]

/-- Membership characterization of `outVertArcs`. -/
theorem mem_outVertArcs {p q : ℕ} {hpq : q ≤ p} {W : Finset (Vertex p q)} {a : Arc p q} :
    a ∈ outVertArcs hpq W ↔ a.tail hpq ∈ W ∧ a.head ∉ W ∧ a.isVert = true := by
  simp [outVertArcs, mem_outArcs, and_assoc]

/-- Membership characterization of `inDiagArcs`. -/
theorem mem_inDiagArcs {p q : ℕ} {hpq : q ≤ p} {W : Finset (Vertex p q)} {a : Arc p q} :
    a ∈ inDiagArcs hpq W ↔ a.head ∈ W ∧ a.tail hpq ∉ W ∧ a.isDiag = true := by
  simp [inDiagArcs, mem_inArcs, and_assoc]

/-- **Universal digraph cut-balance identity.** For any subset `W ⊆ V_{p,q}` and any arc valuation
`y : Arc p q → ℚ`, `y(out(W)) - y(in(W)) = ∑_{v ∈ W} (y(out(v)) - y(in(v)))`. -/
theorem sum_outArcs_sub_inArcs {p q : ℕ} (hpq : q ≤ p) (W : Finset (Vertex p q))
    (y : Arc p q → ℚ) :
    (∑ a ∈ outArcs hpq W, y a) - (∑ a ∈ inArcs hpq W, y a) =
      ∑ v ∈ W, ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) := by
  have hout : ∑ v ∈ W, ∑ a ∈ outArcsV hpq v, y a =
      ∑ a : Arc p q, if a.tail hpq ∈ W then y a else 0 := by
    calc ∑ v ∈ W, ∑ a ∈ outArcsV hpq v, y a
        = ∑ v ∈ W, ∑ a : Arc p q, if a.tail hpq = v then y a else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [outArcsV, Finset.sum_filter]
      _ = ∑ a : Arc p q, ∑ v ∈ W, if a.tail hpq = v then y a else 0 := Finset.sum_comm
      _ = ∑ a : Arc p q, if a.tail hpq ∈ W then y a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : a.tail hpq ∈ W
          · simp [h]
          · simp [h]
  have hin : ∑ v ∈ W, ∑ a ∈ inArcsV v, y a =
      ∑ a : Arc p q, if a.head ∈ W then y a else 0 := by
    calc ∑ v ∈ W, ∑ a ∈ inArcsV v, y a
        = ∑ v ∈ W, ∑ a : Arc p q, if a.head = v then y a else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [inArcsV, Finset.sum_filter]
      _ = ∑ a : Arc p q, ∑ v ∈ W, if a.head = v then y a else 0 := Finset.sum_comm
      _ = ∑ a : Arc p q, if a.head ∈ W then y a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : a.head ∈ W
          · simp [h]
          · simp [h]
  rw [Finset.sum_sub_distrib, hout, hin, ← Finset.sum_sub_distrib]
  rw [outArcs, inArcs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ht : a.tail hpq ∈ W <;> by_cases hh : a.head ∈ W <;> simp [ht, hh]

/-- **Universal potential telescoping identity.** For any vertex potential `π : Vertex p q → ℚ` and
arc valuation `y : Arc p q → ℚ`,
`∑_a (π(tail a) - π(head a)) * y a = ∑_v π v * (y(out(v)) - y(in(v)))`. -/
theorem sum_potential_diff_mul {p q : ℕ} (hpq : q ≤ p) (π : Vertex p q → ℚ) (y : Arc p q → ℚ) :
    (∑ a : Arc p q, (π (a.tail hpq) - π a.head) * y a) =
      ∑ v : Vertex p q, π v * ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) := by
  have h1 : ∑ a : Arc p q, π (a.tail hpq) * y a =
      ∑ v : Vertex p q, π v * ∑ a ∈ outArcsV hpq v, y a := by
    calc ∑ a : Arc p q, π (a.tail hpq) * y a
        = ∑ a : Arc p q, ∑ v : Vertex p q, if a.tail hpq = v then π v * y a else 0 := by
          refine Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ v : Vertex p q, ∑ a : Arc p q, if a.tail hpq = v then π v * y a else 0 :=
          Finset.sum_comm
      _ = ∑ v : Vertex p q, π v * ∑ a ∈ outArcsV hpq v, y a := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [outArcsV, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have h2 : ∑ a : Arc p q, π a.head * y a =
      ∑ v : Vertex p q, π v * ∑ a ∈ inArcsV v, y a := by
    calc ∑ a : Arc p q, π a.head * y a
        = ∑ a : Arc p q, ∑ v : Vertex p q, if a.head = v then π v * y a else 0 := by
          refine Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ v : Vertex p q, ∑ a : Arc p q, if a.head = v then π v * y a else 0 :=
          Finset.sum_comm
      _ = ∑ v : Vertex p q, π v * ∑ a ∈ inArcsV v, y a := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [inArcsV, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  calc (∑ a : Arc p q, (π (a.tail hpq) - π a.head) * y a)
      = (∑ a : Arc p q, π (a.tail hpq) * y a) - ∑ a : Arc p q, π a.head * y a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ v : Vertex p q, π v * ∑ a ∈ outArcsV hpq v, y a) -
        ∑ v : Vertex p q, π v * ∑ a ∈ inArcsV v, y a := by rw [h1, h2]
    _ = ∑ v : Vertex p q, π v * ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring

/-- No arc enters `Vertex.source`. -/
theorem inArcsV_source {p q : ℕ} : inArcsV (Vertex.source : Vertex p q) = ∅ := by
  ext a; rw [mem_inArcsV]; cases a <;> simp [Arc.head]

/-- `Arc.source` is the unique arc leaving `Vertex.source`. -/
theorem outArcsV_source {p q : ℕ} (hpq : q ≤ p) :
    outArcsV hpq (Vertex.source : Vertex p q) = {Arc.source} := by
  ext a; rw [mem_outArcsV]; cases a <;> simp [Arc.tail]

/-- No arc leaves `Vertex.sink`. -/
theorem outArcsV_sink {p q : ℕ} (hpq : q ≤ p) : outArcsV hpq (Vertex.sink : Vertex p q) = ∅ := by
  ext a; rw [mem_outArcsV]; cases a <;> simp [Arc.tail]

/-- The arcs entering `Vertex.sink` are exactly the `q + 1` sink arcs. -/
theorem inArcsV_sink {p q : ℕ} :
    inArcsV (Vertex.sink : Vertex p q) = Finset.univ.image Arc.sink := by
  ext a; rw [mem_inArcsV]; cases a <;> simp [Arc.head]

/-- `Arc.source` is the unique arc entering `(0, 0)`. -/
theorem inArcsV_origin {p q : ℕ} :
    inArcsV (Vertex.grid (GridNode.origin p q)) = {Arc.source} := by
  ext a
  rw [mem_inArcsV]
  cases a with
  | source => simp [Arc.head]
  | vert v =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, GridNode.ext_iff,
      VertIdx.headGrid, GridNode.origin, reduceCtorEq, iff_false]
    rintro ⟨h, _⟩; omega
  | diag e =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, GridNode.ext_iff,
      Idx.toGridNode, GridNode.origin, reduceCtorEq, iff_false]
    have := e.row_pos
    rintro ⟨h, _⟩; omega
  | sink j => simp [Arc.head]

/-- Explicit incoming-arc sum at a grid node `(r, c)` with `1 ≤ r` and `c = 0`. -/
theorem inArcsV_grid_col0 {p q : ℕ} {v : GridNode p q} (hr : 1 ≤ v.row) (hc : v.col = 0) :
    inArcsV (Vertex.grid v) =
      {Arc.vert ⟨v.row - 1, 0, by have := v.row_le; omega, Nat.zero_le _, Nat.zero_le q⟩} := by
  ext a
  rw [mem_inArcsV]
  cases a with
  | source =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, GridNode.ext_iff,
      GridNode.origin, reduceCtorEq, iff_false]
    rintro ⟨h, _⟩; omega
  | vert u =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, Arc.vert.injEq,
      GridNode.ext_iff, VertIdx.ext_iff, VertIdx.headGrid]
    omega
  | diag e =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, GridNode.ext_iff,
      Idx.toGridNode, reduceCtorEq, iff_false]
    have := e.col_pos
    rintro ⟨_, h⟩; omega
  | sink j => simp [Arc.head]

/-- Explicit incoming arcs at a diagonal index `(i, i) ∈ I_{p,q}`: only `Arc.diag e`. -/
theorem inArcsV_idx_diag {p q : ℕ} (e : Idx p q) (hdiag : e.col = e.row) :
    inArcsV (Vertex.grid e.toGridNode) = {Arc.diag e} := by
  ext a
  rw [mem_inArcsV]
  cases a with
  | source =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, GridNode.ext_iff,
      GridNode.origin, Idx.toGridNode, reduceCtorEq, iff_false]
    have := e.row_pos
    rintro ⟨h, _⟩; omega
  | vert u =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, GridNode.ext_iff,
      VertIdx.headGrid, Idx.toGridNode, reduceCtorEq, iff_false]
    have := u.col_le_row
    rintro ⟨h1, h2⟩; omega
  | diag e' =>
    simp only [Finset.mem_singleton, Arc.head, Vertex.grid.injEq, Arc.diag.injEq,
      GridNode.ext_iff, Idx.ext_iff, Idx.toGridNode]
  | sink j => simp [Arc.head]

/-- Explicit incoming arcs at a strictly below-diagonal index `(i, j) ∈ I_{p,q}` (`j < i`):
exactly `{Arc.diag e, Arc.vert ⟨i - 1, j, ...⟩}`. -/
theorem inArcsV_idx_below_diag {p q : ℕ} (e : Idx p q) (hlt : e.col < e.row) :
    inArcsV (Vertex.grid e.toGridNode) =
      {Arc.diag e,
        Arc.vert ⟨e.row - 1, e.col, by have := e.row_le; omega, by omega, e.col_le_q⟩} := by
  ext a
  rw [mem_inArcsV]
  cases a with
  | source =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Arc.head, Vertex.grid.injEq,
      GridNode.ext_iff, GridNode.origin, Idx.toGridNode, reduceCtorEq, or_self, iff_false]
    have := e.row_pos
    rintro ⟨h, _⟩; omega
  | vert u =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Arc.head, Vertex.grid.injEq,
      Arc.vert.injEq, GridNode.ext_iff, VertIdx.ext_iff, VertIdx.headGrid, Idx.toGridNode,
      reduceCtorEq, false_or]
    have := e.row_pos
    omega
  | diag e' =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Arc.head, Vertex.grid.injEq,
      Arc.diag.injEq, GridNode.ext_iff, Idx.ext_iff, Idx.toGridNode, reduceCtorEq, or_false]
  | sink j => simp [Arc.head]

/-- Explicit outgoing arcs at a bottom-row grid node `(p, c)`: only `Arc.sink ⟨c, ...⟩`. -/
theorem outArcsV_grid_row_p {p q : ℕ} (hpq : q ≤ p) {v : GridNode p q} (hp : v.row = p) :
    outArcsV hpq (Vertex.grid v) = {Arc.sink ⟨v.col, Nat.lt_succ_of_le v.col_le_q⟩} := by
  ext a
  rw [mem_outArcsV]
  cases a with
  | source => simp [Arc.tail]
  | vert u =>
    simp only [Finset.mem_singleton, Arc.tail, Vertex.grid.injEq, GridNode.ext_iff,
      VertIdx.tailGrid, reduceCtorEq, iff_false]
    have := u.row_lt
    rintro ⟨h, _⟩; omega
  | diag e =>
    simp only [Finset.mem_singleton, Arc.tail, Vertex.grid.injEq, GridNode.ext_iff,
      Idx.diagTail, reduceCtorEq, iff_false]
    have := e.row_pos
    have := e.row_le
    rintro ⟨h, _⟩; omega
  | sink j =>
    simp only [Finset.mem_singleton, Arc.tail, Vertex.grid.injEq, Arc.sink.injEq,
      GridNode.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨_, hc⟩; exact hc
    · intro hc; exact ⟨hp.symm, hc⟩

/-- Explicit outgoing arcs at a non-bottom grid node `(r, q)` (`r < p`, `c = q`): only vertical. -/
theorem outArcsV_grid_col_q {p q : ℕ} (hpq : q ≤ p) {v : GridNode p q}
    (hr : v.row < p) (hc : v.col = q) :
    outArcsV hpq (Vertex.grid v) = {Arc.vert ⟨v.row, v.col, hr, v.col_le_row, v.col_le_q⟩} := by
  ext a
  rw [mem_outArcsV]
  cases a with
  | source => simp [Arc.tail]
  | vert u =>
    simp only [Finset.mem_singleton, Arc.tail, Vertex.grid.injEq, Arc.vert.injEq,
      GridNode.ext_iff, VertIdx.ext_iff, VertIdx.tailGrid]
  | diag e =>
    simp only [Finset.mem_singleton, Arc.tail, Vertex.grid.injEq, GridNode.ext_iff,
      Idx.diagTail, reduceCtorEq, iff_false]
    have := e.col_pos
    have := e.col_le_q
    rintro ⟨_, h⟩; omega
  | sink j =>
    simp only [Finset.mem_singleton, Arc.tail, Vertex.grid.injEq, GridNode.ext_iff,
      reduceCtorEq, iff_false]
    rintro ⟨h, _⟩; omega

/-- Explicit outgoing arcs at an interior grid node `(r, c)` (`r < p`, `c < q`): vertical + diag. -/
theorem outArcsV_grid_interior {p q : ℕ} (hpq : q ≤ p) {v : GridNode p q}
    (hr : v.row < p) (hc : v.col < q) :
    outArcsV hpq (Vertex.grid v) =
      {Arc.vert ⟨v.row, v.col, hr, v.col_le_row, v.col_le_q⟩,
        Arc.diag ⟨v.row + 1, v.col + 1, by omega, hr, by omega,
          Nat.add_le_add_right v.col_le_row 1, hc⟩} := by
  ext a
  rw [mem_outArcsV]
  cases a with
  | source => simp [Arc.tail]
  | vert u =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Arc.tail, Vertex.grid.injEq,
      Arc.vert.injEq, GridNode.ext_iff, VertIdx.ext_iff, VertIdx.tailGrid, reduceCtorEq, or_false]
  | diag e =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Arc.tail, Vertex.grid.injEq,
      Arc.diag.injEq, GridNode.ext_iff, Idx.ext_iff, Idx.diagTail, reduceCtorEq, false_or]
    have := e.row_pos
    have := e.col_pos
    omega
  | sink j =>
    simp only [Finset.mem_insert, Finset.mem_singleton, Arc.tail, Vertex.grid.injEq,
      GridNode.ext_iff, reduceCtorEq, or_self, iff_false]
    rintro ⟨h, _⟩; omega

/-- Upper bound `|V_{p,q}| ≤ (p + 1) * (q + 1) + 2`. -/
theorem card_vertex_le (p q : ℕ) : Fintype.card (Vertex p q) ≤ (p + 1) * (q + 1) + 2 := by
  rw [Fintype.card_congr (vertexSumEquiv p q)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  have hgrid : Fintype.card (GridNode p q) ≤ (p + 1) * (q + 1) := by
    rw [Fintype.card_congr (gridNodeSubtypeEquiv p q)]
    calc Fintype.card {x : Fin (p + 1) × Fin (q + 1) // x.2.val ≤ x.1.val}
        ≤ Fintype.card (Fin (p + 1) × Fin (q + 1)) := Fintype.card_subtype_le _
      _ = (p + 1) * (q + 1) := by simp
  omega

/-- Upper bound `|A_{p,q}| ≤ 2 * p * q + p + q + 2`. -/
theorem card_arc_le {p q : ℕ} (hpq : q ≤ p) :
    Fintype.card (Arc p q) ≤ 2 * p * q + p + q + 2 := by
  rw [Fintype.card_congr (arcSumEquiv p q)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have hvert : Fintype.card (VertIdx p q) ≤ p * (q + 1) := by
    rw [Fintype.card_congr (vertIdxSubtypeEquiv p q)]
    calc Fintype.card {x : Fin p × Fin (q + 1) // x.2.val ≤ x.1.val}
        ≤ Fintype.card (Fin p × Fin (q + 1)) := Fintype.card_subtype_le _
      _ = p * (q + 1) := by simp
  have hidx : Fintype.card (Idx p q) ≤ p * q := by
    rw [card_idx_eq hpq]
    exact idxCard_le_mul p q
  have hmul : p * (q + 1) = p * q + p := by ring
  have hmul2 : 2 * p * q = p * q + p * q := by ring
  omega

end DigraphSetup

/-! ## Section 2: Packing and Partitioning Orbitopes `O^{\le}_{p,q}` and `O^{=}_{p,q}` -/

section Orbitopes

/-- Lexicographic `≥` order between columns `j₁` and `j₂` of a `p`-row matrix `M` (1-indexed rows). -/
def ColLexGe (p : ℕ) (M : ℕ → ℕ → ℚ) (j₁ j₂ : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ p → M i j₁ = M i j₂) ∨
    ∃ i, 1 ≤ i ∧ i ≤ p ∧ (∀ i', 1 ≤ i' → i' < i → M i' j₁ = M i' j₂) ∧ M i j₂ < M i j₁

/-- Embed a vector `x : Idx p q → ℚ` into a full `ℕ → ℕ → ℚ` matrix by setting entries outside
`I_{p,q}` (in particular strictly above the main diagonal) to `0`. -/
def embedFullMatrix {p q : ℕ} (x : Idx p q → ℚ) (i j : ℕ) : ℚ :=
  if h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j ∧ j ≤ i ∧ j ≤ q then
    x ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else 0

/-- Evaluating `embedFullMatrix x` at any `(e.row, e.col)` recovers `x e`. -/
theorem embedFullMatrix_eq {p q : ℕ} (x : Idx p q → ℚ) (e : Idx p q) :
    embedFullMatrix x e.row e.col = x e := by
  unfold embedFullMatrix
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨e.row_pos, e.row_le, e.col_pos, e.col_le_row, e.col_le_q⟩)

/-- **Above-diagonal vanishing (Section 1 justification).** Any full `p × q` `0/1`-matrix with at
most one `1`-entry per row and lexicographically decreasing columns has zero entries strictly above
the main diagonal (`j > i`). -/
theorem fullMatrix_above_diag_zero {p q : ℕ} (M : ℕ → ℕ → ℚ)
    (hbin : ∀ i j, 1 ≤ i → i ≤ p → 1 ≤ j → j ≤ q → M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, 1 ≤ i → i ≤ p → ∑ j ∈ Finset.Icc 1 q, M i j ≤ 1)
    (hlex : ∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ q → ColLexGe p M j₁ j₂) :
    ∀ j, 1 ≤ j → j ≤ q → ∀ i, 1 ≤ i → i ≤ p → i < j → M i j = 0 := by
  have hprev : ∀ j, 2 ≤ j → j ≤ q → ∀ i, 1 ≤ i → i ≤ p → M i j = 1 →
      ∃ i', 1 ≤ i' ∧ i' < i ∧ M i' (j - 1) = 1 := by
    intro j hj2 hjq i hi1 hip hij1
    have hge := hlex (j - 1) j (by omega) (by omega) hjq
    have hrow_zero : ∀ k, 1 ≤ k → k ≤ q → k ≠ j → M i k = 0 := by
      intro k hk1 hkq hkj
      have hnonneg : ∀ t ∈ Finset.Icc 1 q, 0 ≤ M i t := by
        intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨ht1, htq⟩
        rcases hbin i t hi1 hip ht1 htq with h0 | h1 <;> linarith
      have hjmem : j ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, hjq⟩
      have hkmem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨hk1, hkq⟩
      have hpair : M i j + M i k ≤ ∑ t ∈ Finset.Icc 1 q, M i t := by
        have hsub : ({j, k} : Finset ℕ) ⊆ Finset.Icc 1 q := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        calc M i j + M i k
            = ∑ t ∈ ({j, k} : Finset ℕ), M i t := by
              rw [Finset.sum_pair (Ne.symm hkj)]
          _ ≤ ∑ t ∈ Finset.Icc 1 q, M i t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ => hnonneg t ht
      have hle := hrow i hi1 hip
      have hk0 := hnonneg k hkmem
      linarith
    have hprev_i0 : M i (j - 1) = 0 := hrow_zero (j - 1) (by omega) (by omega) (by omega)
    rcases hge with hall | ⟨i0, hi01, hi0p, hpref, hlt⟩
    · have := hall i hi1 hip; linarith
    · by_cases hlt_i : i0 < i
      · refine ⟨i0, hi01, hlt_i, ?_⟩
        rcases hbin i0 (j - 1) hi01 hi0p (by omega) (by omega) with h0 | h1
        · rcases hbin i0 j hi01 hi0p (by omega) hjq with h0' | h1' <;> linarith
        · exact h1
      · by_cases heq_i : i0 = i
        · subst heq_i; linarith
        · have hi_lt : i < i0 := by omega
          have := hpref i hi1 hi_lt
          linarith
  intro j
  induction j with
  | zero => intro h; omega
  | succ k ih =>
    intro hk1 hkq i hi1 hip hil
    rcases hbin i (k + 1) hi1 hip hk1 hkq with h0 | h1
    · exact h0
    · exfalso
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hk2 : 2 ≤ k + 1 := by omega
        obtain ⟨i', hi'1, hi'lt, h1'⟩ := hprev (k + 1) hk2 hkq i hi1 hip h1
        simp only [Nat.add_sub_cancel] at h1'
        have hzero := ih (by omega) (by omega) i' hi'1 (by omega) (by omega)
        linarith

/-- **Packing orbitope vertex predicate (`IsPackingMatrix`).** A `0/1`-vector `x : Idx p q → ℚ`
with at most one `1`-entry per row whose columns (embedded into `p × q` with zeros above the
main diagonal) are in lexicographically decreasing order. -/
def IsPackingMatrix (p q : ℕ) (x : Idx p q → ℚ) : Prop :=
  (∀ e : Idx p q, x e = 0 ∨ x e = 1) ∧
  (∀ i : ℕ, ∑ e ∈ rowSet p q i, x e ≤ 1) ∧
  (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ q → ColLexGe p (embedFullMatrix x) j₁ j₂)

/-- **Partitioning orbitope vertex predicate (`IsPartitioningMatrix`).** A packing matrix with
row sum equal to `1` in every row `i ∈ {1, ..., p}`. -/
def IsPartitioningMatrix (p q : ℕ) (x : Idx p q → ℚ) : Prop :=
  IsPackingMatrix p q x ∧ ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1

/-- **Packing orbitope `O^{\le}_{p,q}`.** Rational convex hull of all packing matrices in
`ℚ^{I_{p,q}}`. -/
def PackingOrbitope (p q : ℕ) : Set (Idx p q → ℚ) :=
  convexHull ℚ {x : Idx p q → ℚ | IsPackingMatrix p q x}

/-- **Partitioning orbitope `O^{=}_{p,q}`.** Rational convex hull of all partitioning matrices in
`ℚ^{I_{p,q}}`. -/
def PartitioningOrbitope (p q : ℕ) : Set (Idx p q → ℚ) :=
  convexHull ℚ {x : Idx p q → ℚ | IsPartitioningMatrix p q x}

/-- Helper: every packing matrix satisfies `0 ≤ x e ≤ 1`. -/
theorem isPackingMatrix_bounds {p q : ℕ} {x : Idx p q → ℚ} (hx : IsPackingMatrix p q x)
    (e : Idx p q) : 0 ≤ x e ∧ x e ≤ 1 := by
  rcases hx.1 e with h0 | h1 <;> constructor <;> linarith

/-- Helper: in a `0/1`-matrix with row sum `≤ 1`, a `1` at `e` forces all other entries in
`e.row` to be `0`. -/
theorem row_unique_one {p q : ℕ} {x : Idx p q → ℚ}
    (hbin : ∀ e, x e = 0 ∨ x e = 1) (hrow : ∀ i, ∑ e ∈ rowSet p q i, x e ≤ 1)
    {e₁ e₂ : Idx p q} (hr : e₁.row = e₂.row) (hne : e₁ ≠ e₂) (h1 : x e₁ = 1) : x e₂ = 0 := by
  have hnonneg : ∀ e : Idx p q, 0 ≤ x e := fun e => by rcases hbin e with h | h <;> linarith
  have hsub : ({e₁, e₂} : Finset (Idx p q)) ⊆ rowSet p q e₁.row := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_rowSet.mpr rfl
    · exact mem_rowSet.mpr hr.symm
  have hsum : x e₁ + x e₂ ≤ ∑ e ∈ rowSet p q e₁.row, x e := by
    calc x e₁ + x e₂ = ∑ e ∈ ({e₁, e₂} : Finset (Idx p q)), x e := (Finset.sum_pair hne).symm
      _ ≤ ∑ e ∈ rowSet p q e₁.row, x e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hnonneg e
  have hle := hrow e₁.row
  have h2nn := hnonneg e₂
  linarith

/-- **Adjacent-column first-`1` characterization of `IsPackingMatrix`.** A `0/1`-matrix with at
most one `1` per row has lexicographically decreasing columns iff every `1` in column `j ≥ 2` is
preceded by a `1` in column `j - 1` at some strictly smaller row. -/
theorem isPackingMatrix_iff_prevCol {p q : ℕ} (x : Idx p q → ℚ) :
    IsPackingMatrix p q x ↔
      (∀ e : Idx p q, x e = 0 ∨ x e = 1) ∧
      (∀ i : ℕ, ∑ e ∈ rowSet p q i, x e ≤ 1) ∧
      (∀ e : Idx p q, 2 ≤ e.col → x e = 1 →
        ∃ e' : Idx p q, e'.col = e.col - 1 ∧ e'.row < e.row ∧ x e' = 1) := by
  constructor
  · rintro ⟨hbin, hrow, hlex⟩
    refine ⟨hbin, hrow, fun e hc2 he1 => ?_⟩
    have hge := hlex (e.col - 1) e.col (by omega) (by omega) e.col_le_q
    have hprev_e : embedFullMatrix x e.row (e.col - 1) = 0 := by
      let he_prev : Idx p q := ⟨e.row, e.col - 1, e.row_pos, e.row_le, by omega,
        by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩
      have hne : e ≠ he_prev := by
        intro heq; have := congrArg Idx.col heq; simp only [he_prev] at this; omega
      have h0 := row_unique_one hbin hrow (e₁ := e) (e₂ := he_prev) rfl hne he1
      exact (embedFullMatrix_eq x he_prev).trans h0
    have he_val : embedFullMatrix x e.row e.col = 1 :=
      (embedFullMatrix_eq x e).trans he1
    rcases hge with hall | ⟨i0, hi01, hi0p, hpref, hlt⟩
    · have := hall e.row e.row_pos e.row_le; linarith
    · have hi0_lt : i0 < e.row := by
        by_contra hnot
        by_cases heq : i0 = e.row
        · subst heq; linarith
        · have := hpref e.row e.row_pos (by omega); linarith
      have hfull_bin : ∀ r c, embedFullMatrix x r c = 0 ∨ embedFullMatrix x r c = 1 := by
        intro r c
        unfold embedFullMatrix
        split_ifs with h
        · exact hbin _
        · left; rfl
      have hval1 : embedFullMatrix x i0 (e.col - 1) = 1 := by
        rcases hfull_bin i0 (e.col - 1) with h0 | h1
        · rcases hfull_bin i0 e.col with h0' | h1' <;> linarith
        · exact h1
      have hcond : 1 ≤ i0 ∧ i0 ≤ p ∧ 1 ≤ e.col - 1 ∧ e.col - 1 ≤ i0 ∧ e.col - 1 ≤ q := by
        by_contra hnot
        simp only [embedFullMatrix, hnot, ↓reduceDIte] at hval1
        linarith
      let e_wit : Idx p q :=
        ⟨i0, e.col - 1, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩
      refine ⟨e_wit, rfl, hi0_lt, ?_⟩
      exact (embedFullMatrix_eq x e_wit).symm.trans hval1
  · rintro ⟨hbin, hrow, hstep⟩
    refine ⟨hbin, hrow, ?_⟩
    have hchain : ∀ d j₁, 1 ≤ j₁ → j₁ + d ≤ q → ∀ e : Idx p q, e.col = j₁ + d → x e = 1 →
        ∀ j, j₁ ≤ j → j < j₁ + d →
          ∃ e' : Idx p q, e'.col = j ∧ e'.row < e.row ∧ x e' = 1 := by
      intro d
      induction d with
      | zero => intro _ _ _ _ _ _ j hj1 hj2; omega
      | succ k ih =>
        intro j₁ hj1 hle e hec he1 j hj1_le hj_lt
        have hc2 : 2 ≤ e.col := by omega
        obtain ⟨e₁, he₁c, he₁r, he₁1⟩ := hstep e hc2 he1
        have he₁c' : e₁.col = j₁ + k := by omega
        by_cases hj_eq : j = j₁ + k
        · exact ⟨e₁, by omega, he₁r, he₁1⟩
        · obtain ⟨e', he'c, he'r, he'1⟩ := ih j₁ hj1 (by omega) e₁ he₁c' he₁1 j hj1_le (by omega)
          exact ⟨e', he'c, lt_trans he'r he₁r, he'1⟩
    intro j₁ j₂ hj1 hj12 hj2q
    by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ p ∧ embedFullMatrix x i j₁ ≠ embedFullMatrix x i j₂
    · right
      let S : Finset ℕ := (Finset.Icc 1 p).filter fun i =>
        embedFullMatrix x i j₁ ≠ embedFullMatrix x i j₂
      have hSne : S.Nonempty := by
        rcases hex with ⟨i, hi1, hip, hne⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hip⟩, hne⟩⟩
      let i0 := S.min' hSne
      have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
      have hi0_icc := (Finset.mem_filter.mp hi0_mem).1
      have hi0_ne := (Finset.mem_filter.mp hi0_mem).2
      have hi01 : 1 ≤ i0 := (Finset.mem_Icc.mp hi0_icc).1
      have hi0p : i0 ≤ p := (Finset.mem_Icc.mp hi0_icc).2
      have hpref : ∀ i', 1 ≤ i' → i' < i0 →
          embedFullMatrix x i' j₁ = embedFullMatrix x i' j₂ := by
        intro i' hi'1 hi'lt
        by_contra hne
        have hm : i' ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi'1, by omega⟩, hne⟩
        have hle := Finset.min'_le S i' hm
        omega
      have hfull_bin : ∀ r c, embedFullMatrix x r c = 0 ∨ embedFullMatrix x r c = 1 := by
        intro r c; unfold embedFullMatrix; split_ifs with h
        · exact hbin _
        · left; rfl
      refine ⟨i0, hi01, hi0p, hpref, ?_⟩
      rcases hfull_bin i0 j₁ with h1_0 | h1_1 <;> rcases hfull_bin i0 j₂ with h2_0 | h2_1
      · exfalso; exact hi0_ne (h1_0.trans h2_0.symm)
      · exfalso
        have hcond : 1 ≤ i0 ∧ i0 ≤ p ∧ 1 ≤ j₂ ∧ j₂ ≤ i0 ∧ j₂ ≤ q := by
          by_contra hnot; simp only [embedFullMatrix, hnot, ↓reduceDIte] at h2_1; linarith
        let e2 : Idx p q := ⟨i0, j₂, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩
        have he2_1 : x e2 = 1 := (embedFullMatrix_eq x e2).symm.trans h2_1
        obtain ⟨e1, he1c, he1r, he1_1⟩ :=
          hchain (j₂ - j₁) j₁ hj1 (by omega) e2 (by simp [e2]; omega) he2_1 j₁ le_rfl (by omega)
        have h1_at_e1 : embedFullMatrix x e1.row j₁ = 1 := by
          rw [← he1c, embedFullMatrix_eq x e1]
          exact he1_1
        have h2_at_e1 : embedFullMatrix x e1.row j₂ = 0 := by
          unfold embedFullMatrix
          split_ifs with hcond2
          · let e2' : Idx p q :=
              ⟨e1.row, j₂, hcond2.1, hcond2.2.1, hcond2.2.2.1, hcond2.2.2.2.1, hcond2.2.2.2.2⟩
            have hne' : e1 ≠ e2' := by
              intro h; have := congrArg Idx.col h; simp only [e2'] at this; omega
            exact row_unique_one hbin hrow (e₁ := e1) (e₂ := e2') rfl hne' he1_1
          · rfl
        have heq_prev := hpref e1.row e1.row_pos he1r
        linarith
      · linarith
      · exfalso; exact hi0_ne (h1_1.trans h2_1.symm)
    · left
      intro i hi1 hip
      by_contra hne
      exact hex ⟨i, hi1, hip, hne⟩

/-- Adding a `1` in column `1` of an all-zero row preserves `IsPackingMatrix`. -/
theorem isPackingMatrix_set_col1 {p q : ℕ} {x : Idx p q → ℚ} (hx : IsPackingMatrix p q x)
    (e1 : Idx p q) (hc1 : e1.col = 1) (hzero : ∑ e ∈ rowSet p q e1.row, x e = 0) :
    IsPackingMatrix p q (Function.update x e1 1) := by
  have hx' := (isPackingMatrix_iff_prevCol x).mp hx
  rw [isPackingMatrix_iff_prevCol]
  have hrow0 : ∀ e ∈ rowSet p q e1.row, x e = 0 := by
    intro e he
    have hnn : ∀ u ∈ rowSet p q e1.row, 0 ≤ x u := fun u _ => (isPackingMatrix_bounds hx u).1
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero e he
  refine ⟨?_, ?_, ?_⟩
  · intro e
    by_cases h : e = e1
    · subst h; right; simp
    · rw [Function.update_of_ne h]; exact hx'.1 e
  · intro i
    by_cases hi : i = e1.row
    · subst hi
      have he1mem : e1 ∈ rowSet p q e1.row := mem_rowSet.mpr rfl
      have hsum : ∑ e ∈ rowSet p q e1.row, Function.update x e1 1 e = 1 := by
        rw [← Finset.add_sum_erase _ _ he1mem, Function.update_self]
        have hrest : ∑ e ∈ (rowSet p q e1.row).erase e1, Function.update x e1 1 e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          rw [Finset.mem_erase] at he
          rw [Function.update_of_ne he.1]
          exact hrow0 e he.2
        linarith
      linarith
    · have hsum : ∑ e ∈ rowSet p q i, Function.update x e1 1 e = ∑ e ∈ rowSet p q i, x e := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hne : e ≠ e1 := by intro h; subst h; exact hi (mem_rowSet.mp he).symm
        exact Function.update_of_ne hne _ _
      rw [hsum]; exact hx'.2.1 i
  · intro e hc2 he1_val
    have hne : e ≠ e1 := by intro h; subst h; omega
    rw [Function.update_of_ne hne] at he1_val
    obtain ⟨e', he'c, he'r, he'1⟩ := hx'.2.2 e hc2 he1_val
    refine ⟨e', he'c, he'r, ?_⟩
    by_cases h : e' = e1
    · subst h; simp
    · rw [Function.update_of_ne h]; exact he'1

/-- Every point of `PackingOrbitope p q` satisfies `0 ≤ x e ≤ 1` and `x(row_i) ≤ 1`. -/
theorem packingOrbitope_bounds {p q : ℕ} {x : Idx p q → ℚ} (hx : x ∈ PackingOrbitope p q) :
    (∀ e : Idx p q, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ i : ℕ, ∑ e ∈ rowSet p q i, x e ≤ 1) := by
  let S : Set (Idx p q → ℚ) :=
    {z | (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ (∀ i, ∑ e ∈ rowSet p q i, z e ≤ 1)}
  have hconv : Convex ℚ S := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun e => ⟨?_, ?_⟩, fun i => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hu.1 e).1, (hv.1 e).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hu.1 e).2, (hv.1 e).2]
    · calc ∑ e ∈ rowSet p q i, (a • u + b • v) e
          = a * (∑ e ∈ rowSet p q i, u e) + b * (∑ e ∈ rowSet p q i, v e) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := by
            nlinarith [hu.2 i, hv.2 i]
        _ = 1 := by linarith
  have hsub : {z : Idx p q → ℚ | IsPackingMatrix p q z} ⊆ S :=
    fun z hz => ⟨isPackingMatrix_bounds hz, hz.2.1⟩
  exact convexHull_min hsub hconv hx

/-- **Partitioning orbitope as face of packing orbitope (Section 1 & Section 3.2).**
`O^{=}_{p,q} = {x ∈ O^{\le}_{p,q} : ∀ i ∈ [p], x(row_i) = 1}`. -/
theorem partitioningOrbitope_eq_face (p q : ℕ) :
    PartitioningOrbitope p q =
      {x ∈ PackingOrbitope p q | ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1} := by
  ext x
  constructor
  · intro hx
    let F : Set (Idx p q → ℚ) :=
      {z ∈ PackingOrbitope p q | ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, z e = 1}
    have hFconv : Convex ℚ F := by
      intro u hu v hv a b ha hb hab
      refine ⟨convex_convexHull ℚ _ hu.1 hv.1 ha hb hab, fun i hi1 hip => ?_⟩
      calc ∑ e ∈ rowSet p q i, (a • u + b • v) e
          = a * (∑ e ∈ rowSet p q i, u e) + b * (∑ e ∈ rowSet p q i, v e) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
        _ = a * 1 + b * 1 := by rw [hu.2 i hi1 hip, hv.2 i hi1 hip]
        _ = 1 := by linarith
    have hsub : {z : Idx p q → ℚ | IsPartitioningMatrix p q z} ⊆ F :=
      fun z hz => ⟨subset_convexHull ℚ _ hz.1, hz.2⟩
    exact convexHull_min hsub hFconv hx
  · rintro ⟨hx, hrows⟩
    rw [PackingOrbitope, convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw, hwsum, hz, rfl⟩
    let tPos := t.filter fun k => 0 < w k
    have hpart : ∀ k ∈ tPos, IsPartitioningMatrix p q (z k) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨hz k hk.1, fun i hi1 hip => ?_⟩
      have hrow_le : ∀ m ∈ t, ∑ e ∈ rowSet p q i, z m e ≤ 1 := fun m hm => (hz m hm).2.1 i
      have htot : ∑ m ∈ t, w m * (1 - ∑ e ∈ rowSet p q i, z m e) = 0 := by
        have hcm : ∑ e ∈ rowSet p q i, t.centerMass w z e =
            ∑ m ∈ t, w m * ∑ e ∈ rowSet p q i, z m e := by
          simp only [Finset.centerMass, hwsum, inv_one, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        calc ∑ m ∈ t, w m * (1 - ∑ e ∈ rowSet p q i, z m e)
            = (∑ m ∈ t, w m) - ∑ m ∈ t, w m * ∑ e ∈ rowSet p q i, z m e := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun m _ => by ring
          _ = 1 - ∑ e ∈ rowSet p q i, t.centerMass w z e := by rw [hwsum, hcm]
          _ = 0 := by rw [hrows i hi1 hip]; ring
      have hterm_nn : ∀ m ∈ t, 0 ≤ w m * (1 - ∑ e ∈ rowSet p q i, z m e) :=
        fun m hm => mul_nonneg (hw m hm) (by linarith [hrow_le m hm])
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp htot k hk.1
      have hdiff0 : 1 - ∑ e ∈ rowSet p q i, z k e = 0 :=
        (mul_eq_zero.mp hk0).resolve_left (ne_of_gt hk.2)
      linarith
    have hwsum_pos : ∑ k ∈ tPos, w k = 1 := by
      rw [← hwsum]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun k hk hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnn := hw k hk
      have hle : ¬ 0 < w k := fun hpos => hnot ⟨hk, hpos⟩
      linarith
    have hcm_eq : t.centerMass w z = tPos.centerMass w z := by
      simp only [Finset.centerMass, hwsum, hwsum_pos, inv_one, one_smul]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ t) fun k hk hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnn := hw k hk
      have hle : ¬ 0 < w k := fun hpos => hnot ⟨hk, hpos⟩
      have hw0 : w k = 0 := by linarith
      rw [hw0, zero_smul]
    rw [hcm_eq]
    exact Finset.centerMass_mem_convexHull tPos (fun k hk => hw k (Finset.mem_filter.mp hk).1)
      (by linarith [hwsum_pos]) (fun k hk => hpart k hk)

end Orbitopes

/-! ## Section 3: Unit `s-t`-Flow Polytope `F_{p,q}` and Constructive Longest-Path DP -/

section UnitFlows

/-- **Unit `s-t`-flow predicate (`IsUnitFlow`).** Nonnegative arc weights in `D_{p,q}` sending
flow `1` out of `s` and conserving flow at every grid node `v ∈ V_{p,q} \ {s, t}`. -/
def IsUnitFlow {p q : ℕ} (hpq : q ≤ p) (y : Arc p q → ℚ) : Prop :=
  (∀ a : Arc p q, 0 ≤ y a) ∧
  y Arc.source = 1 ∧
  (∀ v : GridNode p q, ∑ a ∈ inArcsV (Vertex.grid v), y a = ∑ a ∈ outArcsV hpq (Vertex.grid v), y a)

/-- **Unit `s-t`-flow polytope `F_{p,q}`.** Set of all unit `s-t`-flows in `D_{p,q}`. -/
def UnitFlowPolytope {p q : ℕ} (hpq : q ≤ p) : Set (Arc p q → ℚ) :=
  {y : Arc p q → ℚ | IsUnitFlow hpq y}

/-- Total flow `y(i, j)` entering grid node `v = (i, j)`. -/
def flowAtNode {p q : ℕ} (y : Arc p q → ℚ) (v : GridNode p q) : ℚ :=
  ∑ a ∈ inArcsV (Vertex.grid v), y a

/-- For `y ∈ F_{p,q}`, flow entering `v` equals flow leaving `v`. -/
theorem flowAtNode_eq_out {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (v : GridNode p q) : flowAtNode y v = ∑ a ∈ outArcsV hpq (Vertex.grid v), y a :=
  hy.2.2 v

/-- Total flow `y(B)` passing through a subset `B ⊆ I_{p,q}` (typically in a single row). -/
def flowOnSubset {p q : ℕ} (y : Arc p q → ℚ) (B : Finset (Idx p q)) : ℚ :=
  ∑ e ∈ B, flowAtNode y e.toGridNode

/-- For any `y ∈ F_{p,q}`, the total flow passing through every grid row `r ≤ p` equals `1`. -/
theorem unitFlow_row_sum_eq_one {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (r : ℕ) (hr : r ≤ p) :
    ∑ v ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = r), flowAtNode y v = 1 := by
  let W : Finset (Vertex p q) :=
    insert Vertex.source
      (((Finset.univ : Finset (GridNode p q)).filter fun u => u.row < r).image Vertex.grid)
  have hbal := sum_outArcs_sub_inArcs hpq W y
  have hrhs : ∑ v ∈ W, ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) = 1 := by
    have hnot : Vertex.source ∉
        (((Finset.univ : Finset (GridNode p q)).filter fun u => u.row < r).image Vertex.grid) := by
      simp
    rw [Finset.sum_insert hnot, outArcsV_source, inArcsV_source, Finset.sum_singleton,
      Finset.sum_empty, hy.2.1, sub_zero]
    have hzero : ∑ v ∈ (((Finset.univ : Finset (GridNode p q)).filter fun u => u.row < r).image
        Vertex.grid), ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      rw [hy.2.2 u, sub_self]
    linarith
  have hinW : inArcs hpq W = ∅ := by
    ext a
    rw [mem_inArcs]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hh ht
    apply ht
    cases a with
    | source => simp [W, Arc.tail]
    | vert u =>
      simp only [W, Arc.head, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hh
      rcases hh with h0 | ⟨w, hw, hwEq⟩
      · cases h0
      · injection hwEq with hwEq'
        have hlt : u.row < r := by rw [hwEq'] at hw; simp [VertIdx.headGrid] at hw; omega
        simp only [W, Arc.tail, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨u.tailGrid, hlt, rfl⟩
    | diag e =>
      simp only [W, Arc.head, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hh
      rcases hh with h0 | ⟨w, hw, hwEq⟩
      · cases h0
      · injection hwEq with hwEq'
        have hlt : e.row - 1 < r := by rw [hwEq'] at hw; simp [Idx.toGridNode] at hw; omega
        simp only [W, Arc.tail, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨e.diagTail, hlt, rfl⟩
    | sink j =>
      simp [W, Arc.head] at hh
  have houtW : outArcs hpq W =
      Finset.univ.filter fun a => ∃ v : GridNode p q, v.row = r ∧ a.head = Vertex.grid v := by
    ext a
    rw [mem_outArcs, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    cases a with
    | source =>
      simp only [W, Arc.tail, Arc.head, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, true_or, reduceCtorEq, not_or, not_exists, not_and,
        Vertex.grid.injEq, not_false_eq_true, true_and]
      constructor
      · intro hno
        refine ⟨GridNode.origin p q, ?_, rfl⟩
        by_contra hne
        have hr0 : 0 < r := by simp [GridNode.origin] at hne; omega
        exact hno (GridNode.origin p q) hr0 rfl
      · rintro ⟨v, hvr, hvEq⟩
        subst hvEq
        intro u hu huEq
        subst huEq
        simp only [GridNode.origin] at hvr hu
        omega
    | vert u =>
      simp only [W, Arc.tail, Arc.head, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Vertex.grid.injEq, reduceCtorEq, false_or, not_exists,
        not_and]
      constructor
      · rintro ⟨⟨w, hwr, hwEq⟩, hno⟩
        have hur : u.row < r := by rw [hwEq] at hwr; exact hwr
        have hge : r ≤ u.row + 1 := by
          by_contra hlt
          exact hno u.headGrid (by simp [VertIdx.headGrid]; omega) rfl
        exact ⟨u.headGrid, by simp [VertIdx.headGrid]; omega, rfl⟩
      · rintro ⟨v, hvr, hvEq⟩
        subst hvEq
        have hur : u.row + 1 = r := hvr
        refine ⟨⟨u.tailGrid, by simp [VertIdx.tailGrid]; omega, rfl⟩, fun w hw hwEq => ?_⟩
        rw [hwEq] at hw
        simp [VertIdx.headGrid] at hw
        omega
    | diag e =>
      simp only [W, Arc.tail, Arc.head, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Vertex.grid.injEq, reduceCtorEq, false_or, not_exists,
        not_and]
      constructor
      · rintro ⟨⟨w, hwr, hwEq⟩, hno⟩
        have her : e.row - 1 < r := by rw [hwEq] at hwr; exact hwr
        have hge : r ≤ e.row := by
          by_contra hlt
          exact hno e.toGridNode (by simp [Idx.toGridNode]; omega) rfl
        have := e.row_pos
        exact ⟨e.toGridNode, by simp [Idx.toGridNode]; omega, rfl⟩
      · rintro ⟨v, hvr, hvEq⟩
        subst hvEq
        have her : e.row = r := hvr
        have := e.row_pos
        refine ⟨⟨e.diagTail, by simp [Idx.diagTail]; omega, rfl⟩, fun w hw hwEq => ?_⟩
        rw [hwEq] at hw
        simp [Idx.toGridNode] at hw
        omega
    | sink j =>
      simp only [W, Arc.tail, Arc.head, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Vertex.grid.injEq, reduceCtorEq, false_or, and_false,
        exists_false, iff_false, not_and]
      rintro ⟨w, hwr, hwEq⟩ _
      have : p < r := by rw [hwEq] at hwr; exact hwr
      omega
  have hsum_out : ∑ a ∈ outArcs hpq W, y a =
      ∑ v ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = r), flowAtNode y v := by
    rw [houtW]
    have hbi : (Finset.univ.filter fun a : Arc p q =>
        ∃ v : GridNode p q, v.row = r ∧ a.head = Vertex.grid v) =
        ((Finset.univ : Finset (GridNode p q)).filter fun u => u.row = r).biUnion
          (fun v => inArcsV (Vertex.grid v)) := by
      ext a
      simp [mem_inArcsV]
    have hdisj : Set.PairwiseDisjoint
        (((Finset.univ : Finset (GridNode p q)).filter fun u => u.row = r) : Set (GridNode p q))
        (fun v => inArcsV (Vertex.grid v)) := by
      intro u _ v _ huv
      refine Finset.disjoint_left.mpr fun a hau hav => ?_
      rw [mem_inArcsV] at hau hav
      have heq := hau.symm.trans hav
      injection heq with hgv
      exact huv hgv
    rw [hbi, Finset.sum_biUnion hdisj]
    rfl
  rw [hrhs, hinW, Finset.sum_empty, sub_zero, hsum_out] at hbal
  exact hbal

/-- Flow conservation at the sink: for any `y ∈ F_{p,q}`, `∑_j y(sink j) = 1`. -/
theorem unitFlow_sink_sum_eq_one {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y) :
    ∑ j : Fin (q + 1), y (Arc.sink j) = 1 := by
  have hrow := unitFlow_row_sum_eq_one hy p le_rfl
  have hbij : ((Finset.univ : Finset (GridNode p q)).filter fun u => u.row = p) =
      Finset.univ.image fun j : Fin (q + 1) =>
        (⟨p, j.val, le_rfl, le_trans (Nat.le_of_lt_succ j.isLt) hpq,
          Nat.le_of_lt_succ j.isLt⟩ : GridNode p q) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      refine ⟨⟨v.col, Nat.lt_succ_of_le v.col_le_q⟩, ?_⟩
      ext
      · exact hp.symm
      · rfl
    · rintro ⟨j, rfl⟩; rfl
  rw [hbij, Finset.sum_image] at hrow
  · rw [← hrow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [flowAtNode_eq_out hy, outArcsV_grid_row_p hpq rfl, Finset.sum_singleton]
  · intro a _ b _ hab
    have := congrArg GridNode.col hab
    exact Fin.ext this

/-- Nonnegativity of `flowAtNode` for `y ∈ F_{p,q}`. -/
theorem flowAtNode_nonneg {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (v : GridNode p q) : 0 ≤ flowAtNode y v :=
  Finset.sum_nonneg fun a _ => hy.1 a

/-- Upper bound `flowAtNode y v ≤ 1` for `y ∈ F_{p,q}`. -/
theorem flowAtNode_le_one {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (v : GridNode p q) : flowAtNode y v ≤ 1 := by
  have hrow := unitFlow_row_sum_eq_one hy v.row v.row_le
  have hmem : v ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = v.row) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
  calc flowAtNode y v
      ≤ ∑ u ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = v.row),
          flowAtNode y u :=
        Finset.single_le_sum (fun u _ => flowAtNode_nonneg hy u) hmem
    _ = 1 := hrow

/-- Upper bound `y a ≤ 1` for every arc `a ∈ A_{p,q}` and every `y ∈ F_{p,q}`. -/
theorem unitFlow_le_one {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (a : Arc p q) : y a ≤ 1 := by
  cases a with
  | source => linarith [hy.2.1]
  | vert v =>
    have hmem : Arc.vert v ∈ inArcsV (Vertex.grid v.headGrid) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    calc y (Arc.vert v)
        ≤ flowAtNode y v.headGrid := Finset.single_le_sum (fun b _ => hy.1 b) hmem
      _ ≤ 1 := flowAtNode_le_one hy v.headGrid
  | diag e =>
    have hmem : Arc.diag e ∈ inArcsV (Vertex.grid e.toGridNode) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    calc y (Arc.diag e)
        ≤ flowAtNode y e.toGridNode := Finset.single_le_sum (fun b _ => hy.1 b) hmem
      _ ≤ 1 := flowAtNode_le_one hy e.toGridNode
  | sink j =>
    calc y (Arc.sink j)
        ≤ ∑ k : Fin (q + 1), y (Arc.sink k) :=
          Finset.single_le_sum (fun k _ => hy.1 (Arc.sink k)) (Finset.mem_univ j)
      _ = 1 := unitFlow_sink_sum_eq_one hy

/-- Upper bound `y(bar_{i,j}) ≤ 1` for every `y ∈ F_{p,q}` and all `i, j`. -/
theorem flowOnBar_le_one {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (i j : ℕ) : flowOnSubset y (barSet p q i j) ≤ 1 := by
  by_cases hip : i ≤ p
  · have hrow := unitFlow_row_sum_eq_one hy i hip
    have hinj : Function.Injective (Idx.toGridNode : Idx p q → GridNode p q) := by
      intro a b hab
      exact Idx.ext (congrArg GridNode.row hab) (congrArg GridNode.col hab)
    have hsub : (barSet p q i j).image Idx.toGridNode ⊆
        (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = i) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_barSet.mp he).1⟩
    calc flowOnSubset y (barSet p q i j)
        = ∑ u ∈ (barSet p q i j).image Idx.toGridNode, flowAtNode y u :=
          (Finset.sum_image fun a _ b _ h => hinj h).symm
      _ ≤ ∑ u ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = i),
            flowAtNode y u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => flowAtNode_nonneg hy u
      _ = 1 := hrow
  · have hemp : barSet p q i j = ∅ := by
      ext e; simp only [mem_barSet, Finset.notMem_empty, iff_false, not_and]
      intro hr; have := e.row_le; omega
    simp [flowOnSubset, hemp]

/-- **Directed `s-t`-path in `D_{p,q}`.** Encoded by its column sequence `col(0), ..., col(p)` with
`col(0) = 0`, `col(r) ≤ q`, and `col(r + 1) ∈ {col(r), col(r) + 1}` for each `0 ≤ r < p`. -/
structure STPath (p q : ℕ) where
  col : Fin (p + 1) → ℕ
  col_zero : col ⟨0, Nat.zero_lt_succ p⟩ = 0
  col_le_q : ∀ r : Fin (p + 1), col r ≤ q
  step : ∀ r : Fin p,
    col ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ = col ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ∨
    col ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ = col ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ + 1

/-- Along any `s-t`-path `P`, `col(r) ≤ r` for all `r`. -/
theorem STPath.col_le_row {p q : ℕ} (P : STPath p q) :
    ∀ r : Fin (p + 1), P.col r ≤ r.val := by
  intro ⟨r, hr⟩
  induction r with
  | zero => rw [P.col_zero]
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hr)
    have hst := P.step ⟨k, Nat.lt_of_succ_lt_succ hr⟩
    dsimp only at hst hprev ⊢
    rcases hst with heq | hinc <;> omega

/-- Incidence vector `pathFlow P ∈ {0, 1}^{A_{p,q}}` of a directed `s-t`-path `P` in `D_{p,q}`. -/
def pathFlow {p q : ℕ} (P : STPath p q) : Arc p q → ℚ
  | .source => 1
  | .vert v =>
      if P.col ⟨v.row, Nat.lt_succ_of_lt v.row_lt⟩ = v.col ∧
         P.col ⟨v.row + 1, Nat.succ_lt_succ v.row_lt⟩ = v.col
      then 1 else 0
  | .diag e =>
      if P.col ⟨e.row - 1, by have := e.row_le; omega⟩ = e.col - 1 ∧
         P.col ⟨e.row, Nat.lt_succ_of_le e.row_le⟩ = e.col
      then 1 else 0
  | .sink j =>
      if P.col ⟨p, Nat.lt_succ_self p⟩ = j.val then 1 else 0

/-- Every `pathFlow P` is `{0, 1}`-valued. -/
theorem pathFlow_zero_or_one {p q : ℕ} (P : STPath p q) (a : Arc p q) :
    pathFlow P a = 0 ∨ pathFlow P a = 1 := by
  cases a with
  | source => right; rfl
  | vert _ => simp only [pathFlow]; split_ifs <;> simp
  | diag _ => simp only [pathFlow]; split_ifs <;> simp
  | sink _ => simp only [pathFlow]; split_ifs <;> simp

/-- Every `pathFlow P` is nonnegative. -/
theorem pathFlow_nonneg {p q : ℕ} (P : STPath p q) (a : Arc p q) : 0 ≤ pathFlow P a := by
  rcases pathFlow_zero_or_one P a with h | h <;> linarith

/-- Explicit incoming flow of `pathFlow P` at grid node `v`: `1` iff `P` visits `v`, else `0`. -/
theorem pathFlow_in_eq {p q : ℕ} (P : STPath p q) (v : GridNode p q) :
    flowAtNode (pathFlow P) v =
      if P.col ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ = v.col then 1 else 0 := by
  unfold flowAtNode
  rcases Nat.eq_zero_or_pos v.row with hr0 | hrpos
  · have hv0 : v = GridNode.origin p q := by
      ext
      · exact hr0
      · have := v.col_le_row; simp only [GridNode.origin]; omega
    subst hv0
    rw [inArcsV_origin, Finset.sum_singleton]
    have hcz : P.col ⟨0, Nat.zero_lt_succ p⟩ = 0 := P.col_zero
    simp only [pathFlow, GridNode.origin, hcz, ↓reduceIte]
  · rcases Nat.eq_zero_or_pos v.col with hc0 | hcpos
    · rw [inArcsV_grid_col0 hrpos hc0, Finset.sum_singleton]
      simp only [pathFlow]
      have hst := P.step ⟨v.row - 1, by have := v.row_le; omega⟩
      dsimp only at hst
      have hroweq : (⟨v.row - 1 + 1, Nat.succ_lt_succ (by have := v.row_le; omega)⟩ : Fin (p + 1)) =
          ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ := Fin.ext (by change v.row - 1 + 1 = v.row; omega)
      rw [hroweq] at hst ⊢
      by_cases hcur : P.col ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ = v.col
      · have hprev0 : P.col ⟨v.row - 1, by have := v.row_le; omega⟩ = 0 := by
          rcases hst with heq | hinc <;> omega
        simp [hcur, hc0, hprev0]
      · have hne0 : P.col ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ ≠ 0 := by omega
        simp [hcur, hne0]
    · let e : Idx p q := v.toIdx hcpos
      have hv_eq : v = e.toGridNode := by ext <;> rfl
      rw [hv_eq]
      by_cases hdiag : e.col = e.row
      · rw [inArcsV_idx_diag e hdiag, Finset.sum_singleton]
        simp only [pathFlow, Idx.toGridNode]
        have hprev_le : P.col ⟨e.row - 1, by have := e.row_le; omega⟩ ≤ e.row - 1 :=
          P.col_le_row ⟨e.row - 1, by have := e.row_le; omega⟩
        have hst := P.step ⟨e.row - 1, by have := e.row_pos; have := e.row_le; omega⟩
        dsimp only at hst
        have hroweq : (⟨e.row - 1 + 1,
            Nat.succ_lt_succ (by have := e.row_pos; have := e.row_le; omega)⟩ : Fin (p + 1)) =
            ⟨e.row, Nat.lt_succ_of_le e.row_le⟩ :=
          Fin.ext (by change e.row - 1 + 1 = e.row; have := e.row_pos; omega)
        rw [hroweq] at hst
        by_cases hcur : P.col ⟨e.row, Nat.lt_succ_of_le e.row_le⟩ = e.col
        · have hprev : P.col ⟨e.row - 1, by have := e.row_le; omega⟩ = e.col - 1 := by
            rcases hst with heq | hinc <;> omega
          simp [hcur, hprev]
        · simp [hcur]
      · have hlt : e.col < e.row := lt_of_le_of_ne e.col_le_row hdiag
        rw [inArcsV_idx_below_diag e hlt, Finset.sum_pair (by intro h; cases h)]
        simp only [pathFlow, Idx.toGridNode]
        have hst := P.step ⟨e.row - 1, by have := e.row_pos; have := e.row_le; omega⟩
        dsimp only at hst
        have hroweq : (⟨e.row - 1 + 1,
            Nat.succ_lt_succ (by have := e.row_pos; have := e.row_le; omega)⟩ : Fin (p + 1)) =
            ⟨e.row, Nat.lt_succ_of_le e.row_le⟩ :=
          Fin.ext (by change e.row - 1 + 1 = e.row; have := e.row_pos; omega)
        rw [hroweq] at hst ⊢
        have hcolpos := e.col_pos
        by_cases hcur : P.col ⟨e.row, Nat.lt_succ_of_le e.row_le⟩ = e.col
        · simp only [hcur, ↓reduceIte, and_true]
          rcases hst with heq | hinc
          · have h1 : P.col ⟨e.row - 1, by have := e.row_le; omega⟩ = e.col := by omega
            have hne : ¬ (e.col = e.col - 1) := by omega
            simp [h1, hne]
          · have h1 : P.col ⟨e.row - 1, by have := e.row_le; omega⟩ = e.col - 1 := by omega
            have hne : ¬ (e.col - 1 = e.col) := by omega
            simp [h1, hne]
        · simp [hcur]

/-- Explicit outgoing flow of `pathFlow P` at grid node `v`: `1` iff `P` visits `v`, else `0`. -/
theorem pathFlow_out_eq {p q : ℕ} (hpq : q ≤ p) (P : STPath p q) (v : GridNode p q) :
    ∑ a ∈ outArcsV hpq (Vertex.grid v), pathFlow P a =
      if P.col ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ = v.col then 1 else 0 := by
  by_cases hrp : v.row = p
  · rw [outArcsV_grid_row_p hpq hrp, Finset.sum_singleton]
    simp only [pathFlow]
    have hfin : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) = ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ :=
      Fin.ext hrp.symm
    rw [hfin]
  · have hrl : v.row < p := lt_of_le_of_ne v.row_le hrp
    have hst := P.step ⟨v.row, hrl⟩
    dsimp only at hst
    by_cases hcq : v.col = q
    · rw [outArcsV_grid_col_q hpq hrl hcq, Finset.sum_singleton]
      simp only [pathFlow]
      have hle_next := P.col_le_q ⟨v.row + 1, Nat.succ_lt_succ hrl⟩
      by_cases hcur : P.col ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ = v.col
      · have hnext : P.col ⟨v.row + 1, Nat.succ_lt_succ hrl⟩ = v.col := by
          rcases hst with heq | hinc <;> omega
        simp [hcur, hnext]
      · simp [hcur]
    · have hcl : v.col < q := lt_of_le_of_ne v.col_le_q hcq
      rw [outArcsV_grid_interior hpq hrl hcl, Finset.sum_pair (by intro h; cases h)]
      simp only [pathFlow]
      have hsub1 : (⟨v.row + 1 - 1, by omega⟩ : Fin (p + 1)) =
          ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ := Fin.ext (by simp)
      have hsub2 : v.col + 1 - 1 = v.col := by omega
      rw [hsub1, hsub2]
      by_cases hcur : P.col ⟨v.row, Nat.lt_succ_of_le v.row_le⟩ = v.col
      · simp only [hcur, true_and, ↓reduceIte]
        rcases hst with heq | hinc
        · have h1 : P.col ⟨v.row + 1, Nat.succ_lt_succ hrl⟩ = v.col := by omega
          simp [h1]
        · have h1 : P.col ⟨v.row + 1, Nat.succ_lt_succ hrl⟩ = v.col + 1 := by omega
          simp [h1]
      · simp [hcur]

/-- Every `s-t`-path incidence vector `pathFlow P` lies in `F_{p,q}`. -/
theorem pathFlow_isUnitFlow {p q : ℕ} (hpq : q ≤ p) (P : STPath p q) :
    IsUnitFlow hpq (pathFlow P) := by
  refine ⟨pathFlow_nonneg P, rfl, fun v => ?_⟩
  rw [← flowAtNode, pathFlow_in_eq P v, pathFlow_out_eq hpq P v]

/-- Flow of `pathFlow P` across `bar_{i, j}` is `1` iff `j ≤ P.col i` (when `1 ≤ i ≤ p`), else `0`. -/
theorem pathFlow_on_bar {p q : ℕ} (P : STPath p q) {i j : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p)
    (hj1 : 1 ≤ j) :
    flowOnSubset (pathFlow P) (barSet p q i j) =
      if j ≤ P.col ⟨i, Nat.lt_succ_of_le hip⟩ then 1 else 0 := by
  unfold flowOnSubset
  have hcongr : ∑ e ∈ barSet p q i j, flowAtNode (pathFlow P) e.toGridNode =
      ∑ e ∈ barSet p q i j,
        if P.col ⟨i, Nat.lt_succ_of_le hip⟩ = e.col then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [pathFlow_in_eq]
    have hr := (mem_barSet.mp he).1
    have hfin : (⟨e.row, Nat.lt_succ_of_le e.row_le⟩ : Fin (p + 1)) =
        ⟨i, Nat.lt_succ_of_le hip⟩ := Fin.ext hr
    simp only [Idx.toGridNode, hfin]
  rw [hcongr]
  by_cases hle : j ≤ P.col ⟨i, Nat.lt_succ_of_le hip⟩
  · simp only [hle, ↓reduceIte]
    let eStar : Idx p q :=
      ⟨i, P.col ⟨i, Nat.lt_succ_of_le hip⟩, hi1, hip, le_trans hj1 hle,
        P.col_le_row ⟨i, Nat.lt_succ_of_le hip⟩, P.col_le_q ⟨i, Nat.lt_succ_of_le hip⟩⟩
    have hmem : eStar ∈ barSet p q i j := mem_barSet.mpr ⟨rfl, hle⟩
    rw [Finset.sum_eq_single eStar]
    · simp [eStar]
    · intro e he hne
      have hne_col : P.col ⟨i, Nat.lt_succ_of_le hip⟩ ≠ e.col := by
        intro hc
        exact hne (Idx.ext (mem_barSet.mp he).1 hc.symm)
      simp [hne_col]
    · intro hnot; exact False.elim (hnot hmem)
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : P.col ⟨i, Nat.lt_succ_of_le hip⟩ ≠ e.col := by
      have := (mem_barSet.mp he).2; omega
    simp [hne]

/-- Backwards dynamic-programming distance from `(p - rem, c)` to `t` for arbitrary arc weights
`w : Arc p q → ℚ`. Recursion runs on `rem = p - r ∈ {0, ..., p}`. -/
def dpDist {p q : ℕ} (w : Arc p q → ℚ) : ℕ → ℕ → ℚ
  | 0, c =>
      if h : c ≤ q then w (Arc.sink ⟨c, Nat.lt_succ_of_le h⟩) else 0
  | rem + 1, c =>
      let r := p - (rem + 1)
      if h : r < p ∧ c ≤ r ∧ c ≤ q then
        let vertVal := w (Arc.vert ⟨r, c, h.1, h.2.1, h.2.2⟩) + dpDist w rem c
        if hcq : c < q then
          let diagVal :=
            w (Arc.diag ⟨r + 1, c + 1, by omega, h.1, by omega, by omega, hcq⟩) +
              dpDist w rem (c + 1)
          max vertVal diagVal
        else vertVal
      else 0

/-- Equation lemma for `dpDist` at the bottom row (`rem = 0`). -/
theorem dpDist_zero {p q : ℕ} (w : Arc p q → ℚ) {c : ℕ} (hcq : c ≤ q) :
    dpDist w 0 c = w (Arc.sink ⟨c, Nat.lt_succ_of_le hcq⟩) := by
  simp [dpDist, hcq]

/-- Equation lemma for `dpDist` at a vertical-arc tail `v = (r, c)` (`r < p`). -/
theorem dpDist_vert {p q : ℕ} (w : Arc p q → ℚ) (v : VertIdx p q) :
    dpDist w (p - v.row) v.col =
      if hcq : v.col < q then
        max (w (Arc.vert v) + dpDist w (p - (v.row + 1)) v.col)
          (w (Arc.diag ⟨v.row + 1, v.col + 1, by omega, v.row_lt, by omega,
            Nat.add_le_add_right v.col_le_row 1, hcq⟩) +
            dpDist w (p - (v.row + 1)) (v.col + 1))
      else w (Arc.vert v) + dpDist w (p - (v.row + 1)) v.col := by
  have hrem : p - v.row = (p - (v.row + 1)) + 1 := by have := v.row_lt; omega
  have hrback : p - ((p - (v.row + 1)) + 1) = v.row := by have := v.row_lt; omega
  rw [hrem]
  dsimp only [dpDist]
  simp only [hrback, v.row_lt, v.col_le_row, v.col_le_q, and_self, ↓reduceDIte]

/-- Forward greedy step choosing the optimal successor column from `(r, c)` (`r < p`). -/
def dpNextCol {p q : ℕ} (w : Arc p q → ℚ) (r c : ℕ)
    (hr : r < p) (hcr : c ≤ r) (hcq : c ≤ q) : ℕ :=
  if hlt : c < q then
    let rem := p - r - 1
    let vertVal := w (Arc.vert ⟨r, c, hr, hcr, hcq⟩) + dpDist w rem c
    let diagVal :=
      w (Arc.diag ⟨r + 1, c + 1, by omega, hr, by omega, by omega, hlt⟩) + dpDist w rem (c + 1)
    if vertVal < diagVal then c + 1 else c
  else c

/-- Recursive column trajectory of the DP-optimal `s-t`-path. -/
def dpPathColAux {p q : ℕ} (w : Arc p q → ℚ) :
    (r : ℕ) → r ≤ p → {c : ℕ // c ≤ r ∧ c ≤ q}
  | 0, _ => ⟨0, le_rfl, Nat.zero_le q⟩
  | r + 1, hr =>
      let prev := dpPathColAux w r (Nat.le_of_succ_le hr)
      let c := prev.val
      let nxt := dpNextCol w r c hr prev.2.1 prev.2.2
      ⟨nxt,
        by
          dsimp only [nxt, dpNextCol, c]
          split_ifs
          · have := prev.2.1; omega
          · have := prev.2.1; omega
          · have := prev.2.1; omega,
        by
          dsimp only [nxt, dpNextCol, c]
          split_ifs with hlt
          · omega
          · exact prev.2.2
          · exact prev.2.2⟩

/-- **Constructive longest `s-t`-path `dpBestPath`.** Computes an optimal `s-t`-path in `D_{p,q}`
for any rational arc weight vector `w : Arc p q → ℚ` via backwards DAG dynamic programming. -/
def dpBestPath {p q : ℕ} (w : Arc p q → ℚ) : STPath p q where
  col r := (dpPathColAux w r.val (Nat.le_of_lt_succ r.isLt)).val
  col_zero := rfl
  col_le_q r := (dpPathColAux w r.val (Nat.le_of_lt_succ r.isLt)).2.2
  step r := by
    change dpNextCol w r.val _ _ _ _ = _ ∨ dpNextCol w r.val _ _ _ _ = _ + 1
    dsimp only [dpNextCol]
    split_ifs <;> simp

/-- Node potential `π_w(v)` induced by `dpDist w`: `0` at `t`, `dpDist w (p - r) c` at `(r, c)`,
and `w(source) + dpDist w p 0` at `s`. -/
def dpPotential {p q : ℕ} (w : Arc p q → ℚ) : Vertex p q → ℚ
  | .source => w Arc.source + dpDist w p 0
  | .grid v => dpDist w (p - v.row) v.col
  | .sink => 0

/-- Every arc `a ∈ A_{p,q}` satisfies the reduced-cost inequality `w a ≤ π(tail a) - π(head a)`. -/
theorem dpPotential_arc_le {p q : ℕ} (hpq : q ≤ p) (w : Arc p q → ℚ) (a : Arc p q) :
    w a ≤ dpPotential w (a.tail hpq) - dpPotential w a.head := by
  cases a with
  | source =>
    simp [dpPotential, Arc.tail, Arc.head, GridNode.origin]
  | vert v =>
    simp only [dpPotential, Arc.tail, Arc.head, VertIdx.tailGrid, VertIdx.headGrid]
    rw [dpDist_vert w v]
    split_ifs with hlt
    · have hle := le_max_left
        (w (Arc.vert v) + dpDist w (p - (v.row + 1)) v.col)
        (w (Arc.diag ⟨v.row + 1, v.col + 1, by omega, v.row_lt, by omega,
          Nat.add_le_add_right v.col_le_row 1, hlt⟩) +
          dpDist w (p - (v.row + 1)) (v.col + 1))
      linarith
    · linarith
  | diag e =>
    let v : VertIdx p q := e.diagTailVert
    have hclt : v.col < q := by simp only [v, Idx.diagTailVert]; have := e.col_pos; have := e.col_le_q; omega
    have hrow : v.row + 1 = e.row := by simp only [v, Idx.diagTailVert]; have := e.row_pos; omega
    have hcol : v.col + 1 = e.col := by simp only [v, Idx.diagTailVert]; have := e.col_pos; omega
    have heq : (⟨v.row + 1, v.col + 1, by omega, v.row_lt, by omega,
        Nat.add_le_add_right v.col_le_row 1, hclt⟩ : Idx p q) = e := Idx.ext hrow hcol
    simp only [dpPotential, Arc.tail, Arc.head, Idx.diagTail, Idx.toGridNode]
    change w (Arc.diag e) ≤ dpDist w (p - v.row) v.col - dpDist w (p - e.row) e.col
    rw [dpDist_vert w v]
    simp only [hclt, ↓reduceDIte, hrow, hcol]
    have hle := le_max_right
      (w (Arc.vert v) + dpDist w (p - e.row) v.col)
      (w (Arc.diag e) + dpDist w (p - e.row) e.col)
    linarith
  | sink j =>
    simp only [dpPotential, Arc.tail, Arc.head, Nat.sub_self, sub_zero]
    rw [dpDist_zero w (Nat.le_of_lt_succ j.isLt)]

/-- Complementary slackness: every arc used by `dpBestPath w` achieves equality in the reduced-cost
inequality `w a = π(tail a) - π(head a)`. -/
theorem dpBestPath_arc_tight {p q : ℕ} (hpq : q ≤ p) (w : Arc p q → ℚ) (a : Arc p q)
    (hused : pathFlow (dpBestPath w) a ≠ 0) :
    w a = dpPotential w (a.tail hpq) - dpPotential w a.head := by
  cases a with
  | source =>
    simp [dpPotential, Arc.tail, Arc.head, GridNode.origin]
  | vert v =>
    simp only [pathFlow, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hused
    rcases hused with ⟨hcur, hnxt⟩
    change (dpPathColAux w v.row (le_of_lt v.row_lt)).val = v.col at hcur
    change dpNextCol w v.row (dpPathColAux w v.row (le_of_lt v.row_lt)).val v.row_lt
      (dpPathColAux w v.row (le_of_lt v.row_lt)).2.1
      (dpPathColAux w v.row (le_of_lt v.row_lt)).2.2 = v.col at hnxt
    have hrem2 : p - v.row - 1 = p - (v.row + 1) := by omega
    simp only [dpPotential, Arc.tail, Arc.head, VertIdx.tailGrid, VertIdx.headGrid]
    rw [dpDist_vert w v]
    dsimp only [dpNextCol] at hnxt
    simp only [hcur, hrem2] at hnxt
    split_ifs at hnxt with hlt hcmp
    · exfalso; omega
    · simp only [hlt, ↓reduceDIte]
      rw [max_eq_left (not_lt.mp hcmp)]
      ring
    · simp only [hlt, ↓reduceDIte]
      ring
  | diag e =>
    simp only [pathFlow, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hused
    rcases hused with ⟨hcur, hnxt⟩
    let v : VertIdx p q := e.diagTailVert
    have hclt : v.col < q := by simp only [v, Idx.diagTailVert]; have := e.col_pos; have := e.col_le_q; omega
    have hrow : v.row + 1 = e.row := by simp only [v, Idx.diagTailVert]; have := e.row_pos; omega
    have hcol : v.col + 1 = e.col := by simp only [v, Idx.diagTailVert]; have := e.col_pos; omega
    have hrem2 : p - v.row - 1 = p - e.row := by omega
    have heq : (⟨v.row + 1, v.col + 1, by omega, v.row_lt, by omega,
        Nat.add_le_add_right v.col_le_row 1, hclt⟩ : Idx p q) = e := Idx.ext hrow hcol
    change (dpPathColAux w v.row (le_of_lt v.row_lt)).val = v.col at hcur
    have hnxt' : dpNextCol w v.row (dpPathColAux w v.row (le_of_lt v.row_lt)).val v.row_lt
        (dpPathColAux w v.row (le_of_lt v.row_lt)).2.1
        (dpPathColAux w v.row (le_of_lt v.row_lt)).2.2 = e.col := by
      have hfin : (⟨e.row, Nat.lt_succ_of_le e.row_le⟩ : Fin (p + 1)) =
          ⟨v.row + 1, Nat.succ_lt_succ v.row_lt⟩ := Fin.ext hrow.symm
      rw [hfin] at hnxt
      exact hnxt
    simp only [dpPotential, Arc.tail, Arc.head, Idx.diagTail, Idx.toGridNode]
    change w (Arc.diag e) = dpDist w (p - v.row) v.col - dpDist w (p - e.row) e.col
    rw [dpDist_vert w v]
    simp only [hclt, ↓reduceDIte, hrow, hcol]
    dsimp only [dpNextCol] at hnxt'
    simp only [hcur, hclt, hrem2, hrow, hcol, ↓reduceDIte] at hnxt'
    split_ifs at hnxt' with hcmp
    · have hcmp' : w (Arc.vert v) + dpDist w (p - e.row) v.col <
          w (Arc.diag e) + dpDist w (p - e.row) e.col := by
        have h1 : (⟨v.row, v.col, v.row_lt, v.col_le_row, v.col_le_q⟩ : VertIdx p q) = v := rfl
        have h2 : (⟨e.row, e.col, e.row_pos, e.row_le, e.col_pos, e.col_le_row, e.col_le_q⟩ :
            Idx p q) = e := Idx.ext rfl rfl
        simpa only [h1, h2] using hcmp
      rw [max_eq_right (le_of_lt hcmp')]
      ring
    · exfalso; omega
  | sink j =>
    simp only [dpPotential, Arc.tail, Arc.head, Nat.sub_self, sub_zero]
    rw [dpDist_zero w (Nat.le_of_lt_succ j.isLt)]

/-- Potential evaluation for any unit `s-t`-flow `y ∈ F_{p,q}`:
`∑_a (π(tail a) - π(head a)) * y a = w(source) + dpDist w p 0`. -/
theorem sum_dpPotential_unitFlow {p q : ℕ} {hpq : q ≤ p} (w : Arc p q → ℚ) {y : Arc p q → ℚ}
    (hy : IsUnitFlow hpq y) :
    (∑ a : Arc p q, (dpPotential w (a.tail hpq) - dpPotential w a.head) * y a) =
      w Arc.source + dpDist w p 0 := by
  rw [sum_potential_diff_mul hpq (dpPotential w) y]
  rw [Finset.sum_eq_single Vertex.source]
  · rw [outArcsV_source, inArcsV_source, Finset.sum_singleton, Finset.sum_empty, hy.2.1]
    simp [dpPotential]
  · intro v _ hv
    cases v with
    | source => exact False.elim (hv rfl)
    | grid u => rw [hy.2.2 u]; ring
    | sink => simp [dpPotential]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact objective value of `dpBestPath w` equals `w(source) + dpDist w p 0`. -/
theorem dpBestPath_weight_eq {p q : ℕ} (hpq : q ≤ p) (w : Arc p q → ℚ) :
    (∑ a : Arc p q, w a * pathFlow (dpBestPath w) a) = w Arc.source + dpDist w p 0 := by
  rw [← sum_dpPotential_unitFlow w (pathFlow_isUnitFlow hpq (dpBestPath w))]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : pathFlow (dpBestPath w) a = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [dpBestPath_arc_tight hpq w a h0]

/-- **Constructive optimality of `dpBestPath` over `F_{p,q}` (zero TU black box).**
For every rational arc weight vector `w` and every unit `s-t`-flow `y ∈ F_{p,q}`,
`⟨w, y⟩ ≤ ⟨w, pathFlow (dpBestPath w)⟩`. -/
theorem dpBestPath_is_optimal {p q : ℕ} (hpq : q ≤ p) (w : Arc p q → ℚ) {y : Arc p q → ℚ}
    (hy : IsUnitFlow hpq y) :
    (∑ a : Arc p q, w a * y a) ≤ ∑ a : Arc p q, w a * pathFlow (dpBestPath w) a := by
  rw [dpBestPath_weight_eq hpq w, ← sum_dpPotential_unitFlow w hy]
  refine Finset.sum_le_sum fun a _ => ?_
  exact mul_le_mul_of_nonneg_right (dpPotential_arc_le hpq w a) (hy.1 a)

end UnitFlows

/-! ## Section 4: Grid Paths `Γ`, Repaired Remark 1, Repaired Lemma 2, and Remark 3 -/

section GridPathsAndCutIdentities

/-- **Directed grid path `Γ` in `D_{p,q}`.** A directed path from `(startRow, col(startRow))` to
`(endRow, col(endRow))` moving down one row per step (`col` increases by `0` or `1`). -/
structure GridPath (p q : ℕ) where
  startRow : ℕ
  endRow : ℕ
  start_le_end : startRow ≤ endRow
  end_le_p : endRow ≤ p
  col : (r : ℕ) → startRow ≤ r → r ≤ endRow → ℕ
  col_le_row : ∀ r h1 h2, col r h1 h2 ≤ r
  col_le_q : ∀ r h1 h2, col r h1 h2 ≤ q
  step : ∀ r h1 (h2 : r < endRow),
    col (r + 1) (by omega) h2 = col r h1 (by omega) ∨
    col (r + 1) (by omega) h2 = col r h1 (by omega) + 1

/-- Start node `(k, ℓ)` of a grid path `Γ`. -/
def GridPath.startNode {p q : ℕ} (Γ : GridPath p q) : GridNode p q :=
  ⟨Γ.startRow, Γ.col Γ.startRow le_rfl Γ.start_le_end,
    le_trans Γ.start_le_end Γ.end_le_p,
    Γ.col_le_row _ _ _, Γ.col_le_q _ _ _⟩

/-- End node `(i, j)` of a grid path `Γ`. -/
def GridPath.endNode {p q : ℕ} (Γ : GridPath p q) : GridNode p q :=
  ⟨Γ.endRow, Γ.col Γ.endRow Γ.start_le_end le_rfl,
    Γ.end_le_p, Γ.col_le_row _ _ _, Γ.col_le_q _ _ _⟩

/-- Monotonicity of `Γ.col`: `r₁ ≤ r₂ → Γ.col r₁ ≤ Γ.col r₂`. -/
theorem GridPath.col_mono {p q : ℕ} (Γ : GridPath p q) :
    ∀ {r₁ r₂ : ℕ} (h1 : Γ.startRow ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ Γ.endRow),
      Γ.col r₁ h1 (le_trans h12 h2) ≤ Γ.col r₂ (le_trans h1 h12) h2 := by
  intro r₁ r₂ h1 h12 h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    have hprev := ih (Nat.le_add_right r₁ k) (by omega)
    have hst := Γ.step (r₁ + k) (by omega) (by omega)
    have heq_idx : Γ.col (r₁ + (k + 1)) (le_trans h1 h12) h2 =
        Γ.col (r₁ + k + 1) (by omega) (by omega) := by
      congr 1
    rw [heq_idx]
    rcases hst with heq | hinc <;> omega

/-- Intermediate value property of `Γ.col`: every column `b` between `startNode.col` and
`endNode.col` is visited by `Γ`, and its last row on `Γ` exists. -/
theorem GridPath.exists_col_eq {p q : ℕ} (Γ : GridPath p q) {b : ℕ}
    (hb1 : Γ.startNode.col ≤ b) (hb2 : b ≤ Γ.endNode.col) :
    ∃ (r : ℕ) (h1 : Γ.startRow ≤ r) (h2 : r ≤ Γ.endRow), Γ.col r h1 h2 = b := by
  have hex : ∀ r (h1 : Γ.startRow ≤ r) (h2 : r ≤ Γ.endRow),
      b ≤ Γ.col r h1 h2 →
      ∃ (r' : ℕ) (h1' : Γ.startRow ≤ r') (h2' : r' ≤ r),
        Γ.col r' h1' (le_trans h2' h2) = b := by
    intro r
    induction r with
    | zero =>
      intro h1 h2 hble
      have hsr : Γ.startRow = 0 := by omega
      have hcol0 : Γ.col 0 h1 h2 = Γ.startNode.col := by
        unfold GridPath.startNode; dsimp; congr 1; exact hsr.symm
      exact ⟨0, h1, le_rfl, by omega⟩
    | succ k ih =>
      intro h1 h2 hble
      by_cases heq : Γ.col (k + 1) h1 h2 = b
      · exact ⟨k + 1, h1, le_rfl, heq⟩
      · have hsr_le : Γ.startRow ≤ k := by
          by_contra hgt
          have hsr : Γ.startRow = k + 1 := by omega
          have : Γ.col (k + 1) h1 h2 = Γ.startNode.col := by
            unfold GridPath.startNode; dsimp; congr 1; exact hsr.symm
          omega
        have hst := Γ.step k hsr_le h2
        have hble' : b ≤ Γ.col k hsr_le (le_of_lt h2) := by
          rcases hst with h | h <;> omega
        obtain ⟨r', h1', h2', hr'eq⟩ := ih hsr_le (le_of_lt h2) hble'
        exact ⟨r', h1', Nat.le_succ_of_le h2', hr'eq⟩
  obtain ⟨r', h1', h2', heq⟩ := hex Γ.endRow Γ.start_le_end le_rfl hb2
  exact ⟨r', h1', h2', heq⟩

/-- Node set `V(Γ) ⊆ GridNode p q` of a grid path `Γ`. -/
def GridPath.vertSet {p q : ℕ} (Γ : GridPath p q) : Finset (GridNode p q) :=
  Finset.univ.filter fun v =>
    ∃ (h1 : Γ.startRow ≤ v.row) (h2 : v.row ≤ Γ.endRow), v.col = Γ.col v.row h1 h2

/-- Set `S(Γ) ⊆ V(Γ)` of nodes on `Γ` not entered by `Γ` via a diagonal arc. -/
def GridPath.sSet {p q : ℕ} (Γ : GridPath p q) : Finset (GridNode p q) :=
  Finset.univ.filter fun v =>
    ∃ (h1 : Γ.startRow ≤ v.row) (h2 : v.row ≤ Γ.endRow),
      v.col = Γ.col v.row h1 h2 ∧
      (v.row = Γ.startRow ∨
        ∃ (hprev : Γ.startRow ≤ v.row - 1), Γ.col (v.row - 1) hprev (by omega) = v.col)

/-- Index-set restriction `S(Γ) ∩ I_{p,q}` (all nodes of `S(Γ)` with `col ≥ 1`). -/
def GridPath.sIdxSet {p q : ℕ} (Γ : GridPath p q) : Finset (Idx p q) :=
  Finset.univ.filter fun e => e.toGridNode ∈ Γ.sSet

/-- Set `T(Γ) ⊆ V(Γ)` of nodes on `Γ` left by `Γ` via a diagonal arc. -/
def GridPath.tSet {p q : ℕ} (Γ : GridPath p q) : Finset (GridNode p q) :=
  Finset.univ.filter fun v =>
    ∃ (h1 : Γ.startRow ≤ v.row) (h2 : v.row < Γ.endRow),
      v.col = Γ.col v.row h1 (le_of_lt h2) ∧
      Γ.col (v.row + 1) (by omega) h2 = v.col + 1

/-- Vertical arcs `out^↓(T(Γ))` represented as a `Finset (VertIdx p q)`. -/
def GridPath.tVertSet {p q : ℕ} (Γ : GridPath p q) : Finset (VertIdx p q) :=
  Finset.univ.filter fun v => v.tailGrid ∈ Γ.tSet

/-- `S(Γ) ⊆ V(Γ)`. -/
theorem GridPath.sSet_subset_vertSet {p q : ℕ} (Γ : GridPath p q) : Γ.sSet ⊆ Γ.vertSet := by
  intro v hv
  simp only [GridPath.sSet, GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨h1, h2, hcol, _⟩
  exact ⟨h1, h2, hcol⟩

/-- `T(Γ) ⊆ V(Γ)`. -/
theorem GridPath.tSet_subset_vertSet {p q : ℕ} (Γ : GridPath p q) : Γ.tSet ⊆ Γ.vertSet := by
  intro v hv
  simp only [GridPath.tSet, GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨h1, h2, hcol, _⟩
  exact ⟨h1, le_of_lt h2, hcol⟩

/-- Every diagonal arc entering `S(Γ)` comes from outside `V(Γ)`. -/
theorem GridPath.diagTail_not_mem_vertSet_of_sIdx {p q : ℕ} (Γ : GridPath p q) {e : Idx p q}
    (he : e ∈ Γ.sIdxSet) : e.diagTail ∉ Γ.vertSet := by
  simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Idx.toGridNode] at he
  rcases he with ⟨h1, h2, hcol, hstart | ⟨hprev, hprev_eq⟩⟩
  · simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and, Idx.diagTail,
      not_exists]
    intro h1' _ _
    have := e.row_pos
    omega
  · simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and, Idx.diagTail,
      not_exists]
    intro h1' h2' hcol'
    have := e.col_pos
    omega

/-- **Remark 1 (Part 1, exact):** `in^↘(V(Γ)) = in^↘(S(Γ)) = Arc.diag '' (S(Γ) ∩ I_{p,q})`. -/
theorem remark1_inDiag {p q : ℕ} (hpq : q ≤ p) (Γ : GridPath p q) :
    inDiagArcs hpq (Γ.vertSet.image Vertex.grid) = Γ.sIdxSet.image Arc.diag ∧
    inDiagArcs hpq (Γ.sSet.image Vertex.grid) = Γ.sIdxSet.image Arc.diag := by
  have hinV : inDiagArcs hpq (Γ.vertSet.image Vertex.grid) = Γ.sIdxSet.image Arc.diag := by
    ext a
    rw [mem_inDiagArcs]
    cases a with
    | source => simp [Arc.isDiag]
    | vert v => simp [Arc.isDiag]
    | sink j => simp [Arc.isDiag]
    | diag e =>
      simp only [Arc.isDiag, and_true, Finset.mem_image, Arc.head, Arc.tail, Vertex.grid.injEq,
        Arc.diag.injEq, exists_eq_right]
      constructor
      · rintro ⟨hu, hnot⟩
        simp only [GridPath.sIdxSet, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Idx.toGridNode] at hu
        rcases hu with ⟨h1, h2, hcol⟩
        simp only [GridPath.sSet, Finset.mem_filter, Finset.mem_univ, true_and, Idx.toGridNode]
        refine ⟨h1, h2, hcol, ?_⟩
        by_cases hsr : e.row = Γ.startRow
        · exact Or.inl hsr
        · right
          have hprev : Γ.startRow ≤ e.row - 1 := by omega
          refine ⟨hprev, ?_⟩
          have hst := Γ.step (e.row - 1) hprev (by omega)
          have hneq : Γ.col (e.row - 1) hprev (by omega) ≠ e.col - 1 := by
            intro heq
            apply hnot
            simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Idx.diagTail]
            exact ⟨hprev, by omega, heq.symm⟩
          have hcol' : Γ.col ((e.row - 1) + 1) (by omega) (by omega) = e.col := by
            rw [hcol]; congr 1; have := e.row_pos; omega
          rcases hst with heq | hinc
          · omega
          · exfalso; have := e.col_pos; omega
      · intro he
        refine ⟨Γ.sSet_subset_vertSet (Finset.mem_filter.mp he).2,
          Γ.diagTail_not_mem_vertSet_of_sIdx he⟩
  have hinS : inDiagArcs hpq (Γ.sSet.image Vertex.grid) = Γ.sIdxSet.image Arc.diag := by
    ext a
    rw [mem_inDiagArcs]
    cases a with
    | source => simp [Arc.isDiag]
    | vert v => simp [Arc.isDiag]
    | sink j => simp [Arc.isDiag]
    | diag e =>
      simp only [Arc.isDiag, and_true, Finset.mem_image, Arc.head, Arc.tail, Vertex.grid.injEq,
        Arc.diag.injEq, exists_eq_right]
      constructor
      · rintro ⟨hu, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hu⟩
      · intro he
        refine ⟨(Finset.mem_filter.mp he).2, fun hmem =>
          Γ.diagTail_not_mem_vertSet_of_sIdx he (Γ.sSet_subset_vertSet hmem)⟩
  exact ⟨hinV, hinS⟩

/-- Boolean predicate for vertical arcs leaving `V(Γ) \ {end(Γ)}` whose head lies outside `V(Γ)`. -/
def GridPath.isLeavingVertArc {p q : ℕ} (Γ : GridPath p q) : Arc p q → Bool
  | .vert v => decide (v.tailGrid ∈ Γ.vertSet.erase Γ.endNode ∧ v.headGrid ∉ Γ.vertSet)
  | _ => false

/-- **Remark 1 (Part 2, repaired — `[FaenzaK08-E6]`):** The set of vertical arcs leaving
`V(Γ) \ {end(Γ)}` whose head lies outside `V(Γ)` equals `out^↓(T(Γ)) = Arc.vert '' T_vert(Γ)`. -/
theorem remark1_outVert_repaired {p q : ℕ} (hpq : q ≤ p) (Γ : GridPath p q) :
    (Finset.univ.filter fun a : Arc p q => Γ.isLeavingVertArc a = true) =
      Γ.tVertSet.image Arc.vert ∧
    outVertArcs hpq (Γ.tSet.image Vertex.grid) = Γ.tVertSet.image Arc.vert := by
  have h1 : (Finset.univ.filter fun a : Arc p q => Γ.isLeavingVertArc a = true) =
      Γ.tVertSet.image Arc.vert := by
    ext a
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    cases a with
    | source => simp [GridPath.isLeavingVertArc]
    | diag e => simp [GridPath.isLeavingVertArc]
    | sink j => simp [GridPath.isLeavingVertArc]
    | vert v =>
      simp only [GridPath.isLeavingVertArc, decide_eq_true_eq, Finset.mem_image, Arc.vert.injEq,
        exists_eq_right, GridPath.tVertSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, htail⟩, hhead⟩
        simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
          VertIdx.tailGrid] at htail
        rcases htail with ⟨h1, h2, hcol⟩
        have hlt : v.row < Γ.endRow := by
          by_contra hge
          have hreq : v.row = Γ.endRow := by omega
          apply hne
          ext
          · exact hreq
          · simp only [VertIdx.tailGrid, GridPath.endNode]
            rw [hcol]; congr 1
        simp only [GridPath.tSet, Finset.mem_filter, Finset.mem_univ, true_and, VertIdx.tailGrid]
        refine ⟨h1, hlt, hcol, ?_⟩
        rcases Γ.step v.row h1 hlt with heq | hinc
        · exfalso
          apply hhead
          simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
            VertIdx.headGrid]
          exact ⟨by omega, hlt, by omega⟩
        · omega
      · intro ht
        simp only [GridPath.tSet, Finset.mem_filter, Finset.mem_univ, true_and,
          VertIdx.tailGrid] at ht
        rcases ht with ⟨h1, hlt, hcol, hinc⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro heq
          have := congrArg GridNode.row heq
          simp only [VertIdx.tailGrid, GridPath.endNode] at this
          omega
        · simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
            VertIdx.tailGrid]
          exact ⟨h1, le_of_lt hlt, hcol⟩
        · simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
            VertIdx.headGrid, not_exists]
          intro _ _ hcol'
          omega
  have h2 : outVertArcs hpq (Γ.tSet.image Vertex.grid) = Γ.tVertSet.image Arc.vert := by
    ext a
    rw [mem_outVertArcs]
    cases a with
    | source => simp [Arc.isVert]
    | diag e => simp [Arc.isVert]
    | sink j => simp [Arc.isVert]
    | vert v =>
      simp only [Arc.isVert, and_true, Finset.mem_image, Arc.tail, Arc.head, Vertex.grid.injEq,
        Arc.vert.injEq, exists_eq_right, GridPath.tVertSet, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hu, _⟩
        exact hu
      · intro ht
        refine ⟨ht, fun hmem => ?_⟩
        have hvhead : v.headGrid ∈ Γ.vertSet := Γ.tSet_subset_vertSet hmem
        simp only [GridPath.tSet, Finset.mem_filter, Finset.mem_univ, true_and,
          VertIdx.tailGrid] at ht
        simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and,
          VertIdx.headGrid] at hvhead
        rcases ht with ⟨h1, hlt, hcol, hinc⟩
        rcases hvhead with ⟨_, _, hcol'⟩
        omega
  exact ⟨h1, h2⟩

/-- The upper cut set `W(Γ)` from Lemma 2 (p. 7): all grid nodes in or above `V(Γ) ∪ bar_{i,j}`. -/
def GridPath.upperCut {p q : ℕ} (Γ : GridPath p q) : Finset (GridNode p q) :=
  Finset.univ.filter fun u =>
    (∃ v ∈ Γ.vertSet, u.col = v.col ∧ u.row ≤ v.row) ∨
    (Γ.endNode.col ≤ u.col ∧ u.row ≤ Γ.endNode.row)

/-- Column-wise characterization of `W(Γ)` for a node `u = (a', b)`. -/
theorem GridPath.mem_upperCut_iff {p q : ℕ} (Γ : GridPath p q) (u : GridNode p q) :
    u ∈ Γ.upperCut ↔
      (Γ.startNode.col ≤ u.col ∧ u.col < Γ.endNode.col ∧
        ∃ (r : ℕ) (h1 : Γ.startRow ≤ r) (h2 : r ≤ Γ.endRow), u.col = Γ.col r h1 h2 ∧ u.row ≤ r) ∨
      (Γ.endNode.col ≤ u.col ∧ u.row ≤ Γ.endNode.row) := by
  simp only [GridPath.upperCut, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨v, hv, hcol, hrow⟩ | hright)
    · simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨h1, h2, hvcol⟩
      by_cases hlt : u.col < Γ.endNode.col
      · left
        have hge : Γ.startNode.col ≤ u.col := by
          rw [hcol, hvcol]
          exact Γ.col_mono le_rfl h1 h2
        exact ⟨hge, hlt, v.row, h1, h2, by rw [hcol, hvcol], hrow⟩
      · right
        exact ⟨by omega, le_trans hrow h2⟩
    · exact Or.inr hright
  · rintro (⟨_, _, r, h1, h2, hcol, hrow⟩ | hright)
    · left
      refine ⟨⟨r, Γ.col r h1 h2, le_trans h2 Γ.end_le_p, Γ.col_le_row _ _ _, Γ.col_le_q _ _ _⟩,
        ?_, hcol, hrow⟩
      simp only [GridPath.vertSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2, trivial⟩
    · exact Or.inr hright

/-- Exact characterization of `out(W(Γ))`: disjoint union of `out^↓(T(Γ))` and all arcs leaving
`bar_{i, j}` (when `1 ≤ j`). -/
theorem GridPath.outArcs_upperCut {p q : ℕ} (hpq : q ≤ p) (Γ : GridPath p q)
    (hj1 : 1 ≤ Γ.endNode.col) :
    outArcs hpq (Γ.upperCut.image Vertex.grid) =
      (Γ.tVertSet.image Arc.vert) ∪
      (barSet p q Γ.endNode.row Γ.endNode.col).biUnion
        (fun e => outArcsV hpq (Vertex.grid e.toGridNode)) ∧
    Disjoint (Γ.tVertSet.image Arc.vert)
      ((barSet p q Γ.endNode.row Γ.endNode.col).biUnion
        (fun e => outArcsV hpq (Vertex.grid e.toGridNode))) := by
  have hdisj : Disjoint (Γ.tVertSet.image Arc.vert)
      ((barSet p q Γ.endNode.row Γ.endNode.col).biUnion
        (fun e => outArcsV hpq (Vertex.grid e.toGridNode))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    rcases Finset.mem_biUnion.mp hb with ⟨e, he, haout⟩
    rw [mem_outArcsV] at haout
    simp only [Arc.tail, Vertex.grid.injEq, GridNode.ext_iff, VertIdx.tailGrid,
      Idx.toGridNode] at haout
    simp only [GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ, true_and,
      VertIdx.tailGrid] at hv
    rcases hv with ⟨_, hlt, _, _⟩
    have her : e.row = Γ.endRow := (mem_barSet.mp he).1
    omega
  refine ⟨?_, hdisj⟩
  ext a
  rw [mem_outArcs]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, mem_outArcsV]
  cases a with
  | source =>
    simp [Arc.tail]
  | sink k =>
    simp only [Arc.tail, Arc.head, Vertex.grid.injEq, reduceCtorEq, and_false, exists_false,
      not_false_eq_true, and_true, false_or, exists_eq_right]
    constructor
    · intro hu
      rw [Γ.mem_upperCut_iff] at hu
      dsimp only [GridPath.endNode] at hu
      rcases hu with ⟨_, hlt, r, h1, h2, hcol, hrow⟩ | ⟨hge, hle⟩
      · exfalso
        have hrp : r = p := by have := Γ.end_le_p; omega
        have hendp : Γ.endRow = p := by have := Γ.end_le_p; omega
        have : k.val = Γ.col Γ.endRow Γ.start_le_end le_rfl := by
          rw [hcol]; congr 1; omega
        omega
      · have hendp : Γ.endRow = p := by have := Γ.end_le_p; omega
        have hkpos : 1 ≤ k.val := by
          have : 1 ≤ Γ.col Γ.endRow Γ.start_le_end le_rfl := hj1
          omega
        let e : Idx p q := ⟨p, k.val, by omega, le_rfl, hkpos,
          le_trans (Nat.le_of_lt_succ k.isLt) hpq, Nat.le_of_lt_succ k.isLt⟩
        refine ⟨e, mem_barSet.mpr ⟨hendp.symm, hge⟩, by ext <;> rfl⟩
    · rintro ⟨e, he, heEq⟩
      rcases mem_barSet.mp he with ⟨her, hec⟩
      have heq_node : (⟨p, k.val, le_rfl, le_trans (Nat.le_of_lt_succ k.isLt) hpq,
          Nat.le_of_lt_succ k.isLt⟩ : GridNode p q) = e.toGridNode := heEq
      rw [heq_node, Γ.mem_upperCut_iff]
      exact Or.inr ⟨hec, le_of_eq her⟩
  | diag e =>
    simp only [Arc.tail, Arc.head, Vertex.grid.injEq, reduceCtorEq, and_false, exists_false,
      false_or, exists_eq_right]
    constructor
    · rintro ⟨hu, hnot⟩
      rw [Γ.mem_upperCut_iff] at hu
      dsimp only [Idx.diagTail] at hu
      rcases hu with ⟨hsle, hlt, r, h1, h2, hcol, hrow⟩ | ⟨hge, hle⟩
      · exfalso
        apply hnot
        let R : Finset ℕ := (Finset.Icc Γ.startRow Γ.endRow).filter fun t =>
          ∃ (h1' : Γ.startRow ≤ t) (h2' : t ≤ Γ.endRow), Γ.col t h1' h2' = e.col - 1
        have hRne : R.Nonempty :=
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h1, h2, hcol.symm⟩⟩
        let rMax := R.max' hRne
        have hrMax_mem := Finset.mem_filter.mp (Finset.max'_mem R hRne)
        rcases hrMax_mem.2 with ⟨hm1, hm2, hmcol⟩
        have hmcol' : Γ.col rMax hm1 hm2 = e.col - 1 := hmcol
        have hr_le_max : r ≤ rMax :=
          Finset.le_max' R r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h1, h2, hcol.symm⟩)
        have hlt_end : rMax < Γ.endRow := by
          by_contra hge'
          have hreq : rMax = Γ.endRow := by omega
          have : Γ.col rMax hm1 hm2 = Γ.endNode.col := by
            unfold GridPath.endNode; dsimp; congr 1
          omega
        have hnext_col : Γ.col (rMax + 1) (by omega) hlt_end = e.col := by
          rcases Γ.step rMax hm1 hlt_end with heq | hinc
          · exfalso
            have hm' : rMax + 1 ∈ R := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hlt_end⟩, by omega, hlt_end, heq.trans hmcol'⟩
            have := Finset.le_max' R (rMax + 1) hm'
            change rMax + 1 ≤ rMax at this
            omega
          · have := e.col_pos; omega
        rw [Γ.mem_upperCut_iff]
        dsimp only [Idx.toGridNode]
        by_cases he_lt : e.col < Γ.endNode.col
        · left
          refine ⟨by omega, he_lt, rMax + 1, by omega, hlt_end, hnext_col.symm, ?_⟩
          have := e.row_pos
          omega
        · right
          refine ⟨by omega, ?_⟩
          have := e.row_pos
          change e.row ≤ Γ.endRow
          omega
      · have hrow_eq : e.diagTail.row = Γ.endNode.row := by
          by_contra hne
          have hlt' : e.row ≤ Γ.endNode.row := by
            dsimp only [Idx.diagTail, GridPath.endNode] at hle hne ⊢
            have := e.row_pos; omega
          apply hnot
          rw [Γ.mem_upperCut_iff]
          exact Or.inr ⟨by simp only [Idx.toGridNode]; omega, hlt'⟩
        have hcol_pos : 1 ≤ e.diagTail.col := by
          simp only [Idx.diagTail]; omega
        refine ⟨e.diagTail.toIdx hcol_pos,
          mem_barSet.mpr ⟨hrow_eq, hge⟩, by ext <;> rfl⟩
    · rintro ⟨e', he', heEq⟩
      rcases mem_barSet.mp he' with ⟨her, hec⟩
      refine ⟨?_, ?_⟩
      · rw [heEq, Γ.mem_upperCut_iff]; exact Or.inr ⟨hec, le_of_eq her⟩
      · intro hu
        rw [Γ.mem_upperCut_iff] at hu
        have hrow_u : e.toGridNode.row = Γ.endNode.row + 1 := by
          have h1 := congrArg GridNode.row heEq
          simp only [Idx.diagTail, Idx.toGridNode] at h1 ⊢
          have := e.row_pos
          omega
        rcases hu with ⟨_, _, r, _, h2, _, hrow⟩ | ⟨_, hle⟩
        · dsimp only [Idx.toGridNode, GridPath.endNode] at hrow_u hrow
          omega
        · dsimp only [Idx.toGridNode, GridPath.endNode] at hrow_u hle
          omega
  | vert v =>
    simp only [Arc.tail, Arc.head, Vertex.grid.injEq, Arc.vert.injEq, exists_eq_right]
    constructor
    · rintro ⟨hu, hnot⟩
      rw [Γ.mem_upperCut_iff] at hu
      dsimp only [VertIdx.tailGrid] at hu
      rcases hu with ⟨hsle, hlt, r, h1, h2, hcol, hrow⟩ | ⟨hge, hle⟩
      · left
        simp only [GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ, true_and,
          VertIdx.tailGrid]
        have hr_eq : v.row = r := by
          by_contra hne
          apply hnot
          rw [Γ.mem_upperCut_iff]
          exact Or.inl ⟨hsle, hlt, r, h1, h2, hcol, by dsimp only [VertIdx.headGrid]; omega⟩
        have hlt_end : v.row < Γ.endRow := by
          by_contra hge'
          have hreq : v.row = Γ.endRow := by omega
          have : v.col = Γ.endNode.col := by
            rw [hcol]; unfold GridPath.endNode; dsimp; congr 1; omega
          omega
        have hv1 : Γ.startRow ≤ v.row := by omega
        have hvcol : v.col = Γ.col v.row hv1 (le_of_lt hlt_end) := by
          rw [hcol]; congr 1; exact hr_eq.symm
        refine ⟨hv1, hlt_end, hvcol, ?_⟩
        rcases Γ.step v.row hv1 hlt_end with heq | hinc
        · exfalso
          apply hnot
          rw [Γ.mem_upperCut_iff]
          exact Or.inl ⟨hsle, hlt, v.row + 1, by omega, hlt_end,
            by dsimp only [VertIdx.headGrid]; omega, le_rfl⟩
        · omega
      · right
        have hrow_eq : v.row = Γ.endNode.row := by
          by_contra hne
          apply hnot
          rw [Γ.mem_upperCut_iff]
          exact Or.inr ⟨hge, by dsimp only [VertIdx.headGrid]; omega⟩
        have hcol_pos : 1 ≤ v.col := by omega
        refine ⟨v.tailGrid.toIdx hcol_pos,
          mem_barSet.mpr ⟨hrow_eq, hge⟩, by ext <;> rfl⟩
    · rintro (ht | ⟨e', he', heEq⟩)
      · simp only [GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ, true_and,
          VertIdx.tailGrid] at ht
        rcases ht with ⟨h1, hlt, hcol, hinc⟩
        have hlt_col : v.col < Γ.endNode.col := by
          have hm := Γ.col_mono (by omega : Γ.startRow ≤ v.row + 1) hlt le_rfl
          change v.col < Γ.col Γ.endRow _ _
          omega
        refine ⟨?_, ?_⟩
        · rw [Γ.mem_upperCut_iff]
          have hsle : Γ.startNode.col ≤ v.col := by
            rw [hcol]; exact Γ.col_mono le_rfl h1 (le_of_lt hlt)
          exact Or.inl ⟨hsle, hlt_col, v.row, h1, le_of_lt hlt, hcol, le_rfl⟩
        · intro hu
          rw [Γ.mem_upperCut_iff] at hu
          rcases hu with ⟨_, _, r, h1', h2', hcol', hrow'⟩ | ⟨hge', _⟩
          · have hm := Γ.col_mono (by omega : Γ.startRow ≤ v.row + 1)
              (by simp [VertIdx.headGrid] at hrow'; omega : v.row + 1 ≤ r) h2'
            simp only [VertIdx.headGrid] at hcol'
            omega
          · simp only [VertIdx.headGrid] at hge'; omega
      · rcases mem_barSet.mp he' with ⟨her, hec⟩
        refine ⟨?_, ?_⟩
        · rw [heEq, Γ.mem_upperCut_iff]; exact Or.inr ⟨hec, le_of_eq her⟩
        · intro hu
          rw [Γ.mem_upperCut_iff] at hu
          have hrow_u : v.headGrid.row = Γ.endNode.row + 1 := by
            have h1 := congrArg GridNode.row heEq
            simp only [VertIdx.tailGrid, VertIdx.headGrid, Idx.toGridNode] at h1 ⊢
            omega
          rcases hu with ⟨_, _, r, _, h2, _, hrow⟩ | ⟨_, hle⟩
          · dsimp only [VertIdx.headGrid, GridPath.endNode] at hrow_u hrow
            omega
          · dsimp only [VertIdx.headGrid, GridPath.endNode] at hrow_u hle
            omega

/-- Exact characterization of diagonal arcs entering `W(Γ)` when `k = ℓ ≥ 1` OR `ℓ = 0`:
they are ALWAYS exactly `Arc.diag '' (S(Γ) ∩ I_{p,q})`, and no vertical or sink arc enters `W(Γ)`. -/
theorem GridPath.inArcs_upperCut_notsource {p q : ℕ} (hpq : q ≤ p) (Γ : GridPath p q)
    (hstart : (Γ.startNode.row = Γ.startNode.col ∧ 1 ≤ Γ.startNode.col) ∨ Γ.startNode.col = 0) :
    (inArcs hpq (Γ.upperCut.image Vertex.grid)).filter (fun a => a ≠ Arc.source) =
      Γ.sIdxSet.image Arc.diag := by
  ext a
  rw [Finset.mem_filter, mem_inArcs]
  cases a with
  | source => simp
  | sink j => simp [Arc.head]
  | vert v =>
    simp only [ne_eq, not_false_eq_true, reduceCtorEq, and_true, Finset.mem_image, and_false,
      exists_false, iff_false, not_and, not_not, Arc.head, Arc.tail, Vertex.grid.injEq,
      exists_eq_right]
    intro hu
    rw [Γ.mem_upperCut_iff] at hu ⊢
    rcases hu with ⟨h1, h2, r, hr1, hr2, hcol, hrow⟩ | ⟨hge, hle⟩
    · exact Or.inl ⟨h1, h2, r, hr1, hr2, hcol, by simp [VertIdx.headGrid, VertIdx.tailGrid] at hrow ⊢; omega⟩
    · exact Or.inr ⟨hge, by simp [VertIdx.headGrid, VertIdx.tailGrid] at hle ⊢; omega⟩
  | diag e =>
    simp only [ne_eq, not_false_eq_true, reduceCtorEq, and_true, Finset.mem_image, Arc.head,
      Arc.tail, Vertex.grid.injEq, Arc.diag.injEq, exists_eq_right]
    constructor
    · rintro ⟨hu, hnot⟩
      rw [Γ.mem_upperCut_iff] at hu
      dsimp only [Idx.toGridNode] at hu
      simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Idx.toGridNode]
      have he_le_end : e.row ≤ Γ.endRow := by
        rcases hu with ⟨_, _, r, _, h2, _, hrow⟩ | ⟨_, hle⟩
        · exact le_trans hrow h2
        · exact hle
      have hcol_le_end : e.col ≤ Γ.endNode.col := by
        by_contra hgt
        apply hnot
        rw [Γ.mem_upperCut_iff]
        exact Or.inr ⟨by simp only [Idx.diagTail]; omega,
          by simp only [Idx.diagTail]; change e.row - 1 ≤ Γ.endRow; omega⟩
      have hsle : Γ.startNode.col ≤ e.col := by
        rcases hu with ⟨h1, _⟩ | ⟨hge, _⟩
        · exact h1
        · exact le_trans (Γ.col_mono le_rfl Γ.start_le_end le_rfl) hge
      by_cases hceq : e.col = Γ.startNode.col
      · -- Only possible in the `k = ℓ ≥ 1` case since `e.col ≥ 1`.
        rcases hstart with ⟨hdiag, _⟩ | h0
        · have hge_sr : Γ.startRow ≤ e.row := by
            have := e.col_le_row; change Γ.startRow = Γ.startNode.col at hdiag; omega
          have hcol_at_r : Γ.col e.row hge_sr he_le_end = e.col := by
            by_cases hlt_end : e.col < Γ.endNode.col
            · rcases hu with ⟨_, _, r, h1, h2, hcol, hrow⟩ | ⟨hge, _⟩
              · have h1' : Γ.startNode.col ≤ Γ.col e.row hge_sr he_le_end :=
                  Γ.col_mono le_rfl hge_sr he_le_end
                have h2' := Γ.col_mono hge_sr hrow h2
                omega
              · omega
            · have h1' : Γ.startNode.col ≤ Γ.col e.row hge_sr he_le_end :=
                Γ.col_mono le_rfl hge_sr he_le_end
              have h2' : Γ.col e.row hge_sr he_le_end ≤ Γ.endNode.col :=
                Γ.col_mono hge_sr he_le_end le_rfl
              omega
          refine ⟨hge_sr, he_le_end, hcol_at_r.symm, ?_⟩
          by_cases hsr : e.row = Γ.startRow
          · exact Or.inl hsr
          · right
            have hprev : Γ.startRow ≤ e.row - 1 := by omega
            refine ⟨hprev, ?_⟩
            have h1' : Γ.startNode.col ≤ Γ.col (e.row - 1) hprev (by omega) :=
              Γ.col_mono le_rfl hprev (by omega)
            have h2' := Γ.col_mono hprev (by omega : e.row - 1 ≤ e.row) he_le_end
            omega
        · have := e.col_pos; omega
      · -- `Γ.startNode.col < e.col ≤ Γ.endNode.col`.
        have hcol_gt : Γ.startNode.col < e.col := by omega
        -- Find the maximal row `rPrev` where `Γ` is in column `e.col - 1`.
        have hge_prev : Γ.startNode.col ≤ e.col - 1 := by omega
        have hle_prev : e.col - 1 ≤ Γ.endNode.col := by omega
        obtain ⟨r0, hr01, hr02, hr0eq⟩ := Γ.exists_col_eq hge_prev hle_prev
        let R : Finset ℕ := (Finset.Icc Γ.startRow Γ.endRow).filter fun t =>
          ∃ (h1' : Γ.startRow ≤ t) (h2' : t ≤ Γ.endRow), Γ.col t h1' h2' = e.col - 1
        have hRne : R.Nonempty :=
          ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr01, hr02⟩, hr01, hr02, hr0eq⟩⟩
        let rPrev := R.max' hRne
        have hrP_mem := Finset.mem_filter.mp (Finset.max'_mem R hRne)
        rcases hrP_mem.2 with ⟨hp1, hp2, hpcol⟩
        have hpcol' : Γ.col rPrev hp1 hp2 = e.col - 1 := hpcol
        have hlt_tail : rPrev < e.row - 1 := by
          by_contra hge'
          apply hnot
          rw [Γ.mem_upperCut_iff]
          exact Or.inl ⟨by simp only [Idx.diagTail]; exact hge_prev,
            by simp only [Idx.diagTail]; omega, rPrev, hp1, hp2,
            by simp only [Idx.diagTail]; exact hpcol'.symm,
            by simp only [Idx.diagTail]; omega⟩
        have hlt_end : rPrev < Γ.endRow := by omega
        have hnext_col : Γ.col (rPrev + 1) (by omega) hlt_end = e.col := by
          rcases Γ.step rPrev hp1 hlt_end with heq | hinc
          · exfalso
            have hm' : rPrev + 1 ∈ R := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hlt_end⟩, by omega, hlt_end, heq.trans hpcol'⟩
            have := Finset.le_max' R (rPrev + 1) hm'
            change rPrev + 1 ≤ rPrev at this
            omega
          · have := e.col_pos; omega
        have hprev_ge : Γ.startRow ≤ e.row - 1 := by omega
        have hge_sr : Γ.startRow ≤ e.row := by omega
        have hcol_le_e : Γ.col e.row hge_sr he_le_end ≤ e.col := by
          rcases hu with ⟨_, _, r, h1, h2, hcol, hrow⟩ | ⟨hge, _⟩
          · have hm := Γ.col_mono hge_sr hrow h2
            omega
          · have hm : Γ.col e.row hge_sr he_le_end ≤ Γ.endNode.col :=
              Γ.col_mono hge_sr he_le_end le_rfl
            omega
        have hcol_prev_ge : e.col ≤ Γ.col (e.row - 1) hprev_ge (by omega) := by
          have hm := Γ.col_mono (by omega : Γ.startRow ≤ rPrev + 1)
            (by omega : rPrev + 1 ≤ e.row - 1) (by omega)
          omega
        have hcol_ge_e : e.col ≤ Γ.col e.row hge_sr he_le_end := by
          have hm := Γ.col_mono hprev_ge (by omega : e.row - 1 ≤ e.row) he_le_end
          omega
        refine ⟨hge_sr, he_le_end, by omega, Or.inr ⟨hprev_ge, ?_⟩⟩
        have hm := Γ.col_mono hprev_ge (by omega : e.row - 1 ≤ e.row) he_le_end
        omega
    · intro he
      have hmemV := Γ.sSet_subset_vertSet (Finset.mem_filter.mp he).2
      refine ⟨?_, ?_⟩
      · simp only [GridPath.upperCut, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨e.toGridNode, hmemV, rfl, le_rfl⟩
      · intro hu
        rw [Γ.mem_upperCut_iff] at hu
        simp only [GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Idx.toGridNode] at he
        rcases he with ⟨h1, h2, hcol, hsr | ⟨hprev, hprev_eq⟩⟩
        · have hscol : Γ.startNode.col = e.col := by
            rw [hcol]; unfold GridPath.startNode; dsimp; congr 1; exact hsr.symm
          rcases hstart with ⟨hdiag, _⟩ | h0
          · rcases hu with ⟨hsle, _, _⟩ | ⟨hge, _⟩
            · simp only [Idx.diagTail] at hsle
              have := e.col_pos
              omega
            · simp only [Idx.diagTail] at hge
              have hm : Γ.startNode.col ≤ Γ.endNode.col := Γ.col_mono le_rfl Γ.start_le_end le_rfl
              have := e.col_pos
              omega
          · have := e.col_pos
            omega
        · rcases hu with ⟨_, _, r, hr1, hr2, hrcol, hrrow⟩ | ⟨hge, _⟩
          · have hm := Γ.col_mono hprev (by simp [Idx.diagTail] at hrrow; omega : e.row - 1 ≤ r) hr2
            simp only [Idx.diagTail] at hrcol
            have := e.col_pos
            omega
          · have hm := Γ.col_mono h1 h2 le_rfl
            simp only [Idx.diagTail] at hge
            change _ ≤ Γ.endNode.col at hm
            have := e.col_pos
            omega

/-- Whether `Arc.source` enters `W(Γ)` is equivalent to `Γ.startNode.col = 0`. -/
theorem GridPath.origin_mem_upperCut_iff {p q : ℕ} (Γ : GridPath p q) :
    GridNode.origin p q ∈ Γ.upperCut ↔ Γ.startNode.col = 0 := by
  rw [Γ.mem_upperCut_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨hge, _⟩)
    · simp only [GridNode.origin] at h1; omega
    · simp only [GridNode.origin] at hge
      have := Γ.col_mono le_rfl Γ.start_le_end le_rfl
      change Γ.startNode.col ≤ Γ.endNode.col at this
      omega
  · intro h0
    by_cases he0 : Γ.endNode.col = 0
    · exact Or.inr ⟨by simp [GridNode.origin, he0], Nat.zero_le _⟩
    · exact Or.inl ⟨by simp [GridNode.origin, h0], by simp [GridNode.origin]; omega,
        Γ.startRow, le_rfl, Γ.start_le_end, h0.symm, Nat.zero_le _⟩

/-- **Lemma 2, Part (1) (exact):** For a directed `(k, ℓ)-(i, j)`-path `Γ` with `k = ℓ ≥ 1` and
`(i, j) ∈ I_{p,q}`, every unit `s-t`-flow `y ∈ F_{p,q}` satisfies
`y(in^↘(S(Γ))) - y(out^↓(T(Γ))) = y(bar_{i,j})`. -/
theorem lemma2_part1 {p q : ℕ} {hpq : q ≤ p} (Γ : GridPath p q)
    (hdiag : Γ.startNode.row = Γ.startNode.col) (hpos : 1 ≤ Γ.startNode.col)
    (hj1 : 1 ≤ Γ.endNode.col) {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y) :
    (∑ e ∈ Γ.sIdxSet, y (Arc.diag e)) - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) =
      flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col) := by
  let W : Finset (Vertex p q) := Γ.upperCut.image Vertex.grid
  have hbal := sum_outArcs_sub_inArcs hpq W y
  have hrhs : ∑ v ∈ W, ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    rw [hy.2.2 u, sub_self]
  have hno_src : Arc.source ∉ inArcs hpq W := by
    rw [mem_inArcs]
    simp only [W, Finset.mem_image, Arc.head, Vertex.grid.injEq, not_and]
    rintro ⟨u, hu, huEq⟩ _
    have h0 := Γ.origin_mem_upperCut_iff.mp (huEq ▸ hu)
    omega
  have hin_eq : inArcs hpq W = Γ.sIdxSet.image Arc.diag := by
    have hf := Γ.inArcs_upperCut_notsource hpq (Or.inl ⟨hdiag, hpos⟩)
    have hsame : (inArcs hpq W).filter (fun a => a ≠ Arc.source) = inArcs hpq W := by
      rw [Finset.filter_true_of_mem]
      intro a ha hsrc; subst hsrc; exact hno_src ha
    exact hsame.symm.trans hf
  obtain ⟨hout_eq, hdisj⟩ := Γ.outArcs_upperCut hpq hj1
  have hin_sum : ∑ a ∈ inArcs hpq W, y a = ∑ e ∈ Γ.sIdxSet, y (Arc.diag e) := by
    rw [hin_eq, Finset.sum_image (fun a _ b _ h => Arc.diag.inj h)]
  have hbar_disj : Set.PairwiseDisjoint
      (barSet p q Γ.endNode.row Γ.endNode.col : Set (Idx p q))
      (fun e => outArcsV hpq (Vertex.grid e.toGridNode)) := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    rw [mem_outArcsV] at ha1 ha2
    have hEq := ha1.symm.trans ha2
    injection hEq with hgEq
    exact hne (Idx.ext (congrArg GridNode.row hgEq) (congrArg GridNode.col hgEq))
  have hout_sum : ∑ a ∈ outArcs hpq W, y a =
      (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) +
        flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col) := by
    rw [hout_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Arc.vert.inj h),
      Finset.sum_biUnion hbar_disj]
    congr 1
    refine Finset.sum_congr rfl fun e _ => (flowAtNode_eq_out hy e.toGridNode).symm
  rw [hrhs, hin_sum, hout_sum] at hbal
  linarith

/-- **Lemma 2, Part (2) (repaired — `[FaenzaK08-E7]`):** For a directed `(k, 0)-(i, j)`-path `Γ`
with `(i, j) ∈ I_{p,q}`, every unit `s-t`-flow `y ∈ F_{p,q}` satisfies the exact cut balance
`1 + y(in^↘(S(Γ))) - y(out^↓(T(Γ))) = y(bar_{i,j})`. -/
theorem lemma2_part2_repaired {p q : ℕ} {hpq : q ≤ p} (Γ : GridPath p q)
    (hcol0 : Γ.startNode.col = 0) (hj1 : 1 ≤ Γ.endNode.col)
    {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y) :
    1 + (∑ e ∈ Γ.sIdxSet, y (Arc.diag e)) - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) =
      flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col) := by
  let Wg : Finset (Vertex p q) := Γ.upperCut.image Vertex.grid
  let Ws : Finset (Vertex p q) := insert Vertex.source Wg
  have hbal := sum_outArcs_sub_inArcs hpq Ws y
  have hsrc_not_Wg : Vertex.source ∉ Wg := by simp [Wg]
  have hrhs : ∑ v ∈ Ws, ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) = 1 := by
    rw [Finset.sum_insert hsrc_not_Wg, outArcsV_source, inArcsV_source, Finset.sum_singleton,
      Finset.sum_empty, hy.2.1, sub_zero]
    have hzero : ∑ v ∈ Wg, ((∑ a ∈ outArcsV hpq v, y a) - (∑ a ∈ inArcsV v, y a)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      rw [hy.2.2 u, sub_self]
    linarith
  have horig : GridNode.origin p q ∈ Γ.upperCut := Γ.origin_mem_upperCut_iff.mpr hcol0
  have hout_same : outArcs hpq Ws = outArcs hpq Wg := by
    ext a
    rw [mem_outArcs, mem_outArcs]
    simp only [Ws, Finset.mem_insert, not_or]
    cases a with
    | source =>
      have : Vertex.grid (GridNode.origin p q) ∈ Wg := Finset.mem_image_of_mem _ horig
      simp [Arc.tail, Arc.head, this]
    | vert v => simp [Arc.tail, Arc.head]
    | diag e => simp [Arc.tail, Arc.head]
    | sink j => simp [Arc.tail, Arc.head]
  have hin_same : inArcs hpq Ws = (inArcs hpq Wg).filter (fun a => a ≠ Arc.source) := by
    ext a
    rw [Finset.mem_filter, mem_inArcs, mem_inArcs]
    simp only [Ws, Finset.mem_insert, not_or]
    cases a with
    | source => simp [Arc.tail, Arc.head]
    | vert v => simp [Arc.tail, Arc.head]
    | diag e => simp [Arc.tail, Arc.head]
    | sink j => simp [Arc.tail, Arc.head]
  have hin_eq : inArcs hpq Ws = Γ.sIdxSet.image Arc.diag :=
    hin_same.trans (Γ.inArcs_upperCut_notsource hpq (Or.inr hcol0))
  obtain ⟨hout_eq, hdisj⟩ := Γ.outArcs_upperCut hpq hj1
  have hin_sum : ∑ a ∈ inArcs hpq Ws, y a = ∑ e ∈ Γ.sIdxSet, y (Arc.diag e) := by
    rw [hin_eq, Finset.sum_image (fun a _ b _ h => Arc.diag.inj h)]
  have hbar_disj : Set.PairwiseDisjoint
      (barSet p q Γ.endNode.row Γ.endNode.col : Set (Idx p q))
      (fun e => outArcsV hpq (Vertex.grid e.toGridNode)) := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    rw [mem_outArcsV] at ha1 ha2
    have hEq := ha1.symm.trans ha2
    injection hEq with hgEq
    exact hne (Idx.ext (congrArg GridNode.row hgEq) (congrArg GridNode.col hgEq))
  have hout_sum : ∑ a ∈ outArcs hpq Ws, y a =
      (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) +
        flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col) := by
    rw [hout_same, hout_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Arc.vert.inj h),
      Finset.sum_biUnion hbar_disj]
    congr 1
    refine Finset.sum_congr rfl fun e _ => (flowAtNode_eq_out hy e.toGridNode).symm
  rw [hrhs, hin_sum, hout_sum] at hbal
  linarith

/-- Vertical column path from `(e.col, e.col)` down to `e = (e.row, e.col)`. -/
def colPath {p q : ℕ} (e : Idx p q) : GridPath p q where
  startRow := e.col
  endRow := e.row
  start_le_end := e.col_le_row
  end_le_p := e.row_le
  col _ _ _ := e.col
  col_le_row _ h1 _ := h1
  col_le_q _ _ _ := e.col_le_q
  step _ _ _ := Or.inl rfl

/-- **Remark 3 (exact):** For every `y ∈ F_{p,q}` and `(i, j) ∈ I_{p,q}`,
`y(in^↘(col_{i,j})) = y(bar_{i,j})`. -/
theorem remark3_col_eq_bar {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (e : Idx p q) :
    (∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e')) =
      flowOnSubset y (barSet p q e.row e.col) := by
  let Γ := colPath e
  have h1 := lemma2_part1 Γ rfl e.col_pos e.col_pos hy
  have hs : Γ.sIdxSet = colSet p q e.row e.col := by
    ext e'
    simp only [Γ, colPath, GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Idx.toGridNode, mem_colSet]
    constructor
    · rintro ⟨_, h2, hc, _⟩; exact ⟨hc, h2⟩
    · rintro ⟨hc, h2⟩
      refine ⟨by have := e'.col_le_row; omega, h2, hc, ?_⟩
      by_cases hsr : e'.row = e.col
      · exact Or.inl hsr
      · exact Or.inr ⟨by have := e'.col_le_row; omega, hc.symm⟩
  have ht : Γ.tVertSet = ∅ := by
    ext v
    simp only [Γ, colPath, GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false, not_exists]
    intro _ _ hc
    omega
  rw [hs, ht, Finset.sum_empty, sub_zero] at h1
  exact h1

/-- **Section 3.3 vertical-arc elimination (columns `j ≥ 1`):** For any `y ∈ F_{p,q}` and
`v = (i, j) ∈ A^↓_{p,q}` with `1 ≤ j`,
`y(v) = y(bar_{i, j}) - y(bar_{i + 1, j + 1})`. -/
theorem unitFlow_vert_eq_bar_sub {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (v : VertIdx p q) (hc : 1 ≤ v.col) :
    y (Arc.vert v) =
      flowOnSubset y (barSet p q v.row v.col) -
        flowOnSubset y (barSet p q (v.row + 1) (v.col + 1)) := by
  by_cases hcq : v.col < q
  · let Γ : GridPath p q :=
      { startRow := v.col
        endRow := v.row + 1
        start_le_end := Nat.le_succ_of_le v.col_le_row
        end_le_p := v.row_lt
        col := fun r _ _ => if r = v.row + 1 then v.col + 1 else v.col
        col_le_row := fun r h1 _ => by have := v.col_le_row; split_ifs <;> omega
        col_le_q := fun r _ _ => by split_ifs <;> omega
        step := fun r _ h2 => by
          by_cases hr : r = v.row
          · right; simp [hr]
          · left
            have hne2 : r ≠ v.row + 1 := by omega
            simp [hr, hne2] }
    have hdiag : Γ.startNode.row = Γ.startNode.col := by
      simp only [Γ, GridPath.startNode]
      have hne : v.col ≠ v.row + 1 := by have := v.col_le_row; omega
      simp [hne]
    have hpos : 1 ≤ Γ.startNode.col := by
      simp only [Γ, GridPath.startNode]
      have hne : v.col ≠ v.row + 1 := by have := v.col_le_row; omega
      simp [hne, hc]
    have hj1 : 1 ≤ Γ.endNode.col := by simp [Γ, GridPath.endNode]
    have hlem := lemma2_part1 Γ hdiag hpos hj1 hy
    have hrem3 := remark3_col_eq_bar hy (v.tailGrid.toIdx hc)
    have hs : Γ.sIdxSet = colSet p q v.row v.col := by
      ext e
      simp only [Γ, GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Idx.toGridNode, mem_colSet]
      constructor
      · rintro ⟨h1, h2, hcol, hsr | ⟨hprev, hprev_eq⟩⟩
        · have hne : e.row ≠ v.row + 1 := by have := v.col_le_row; omega
          have : e.col = v.col := by simp [hne] at hcol; exact hcol
          exact ⟨this, by have := v.col_le_row; omega⟩
        · by_cases her : e.row = v.row + 1
          · exfalso
            have hne1 : e.row - 1 ≠ v.row + 1 := by omega
            simp only [her, ↓reduceIte] at hcol
            simp only [hne1, ↓reduceIte] at hprev_eq
            omega
          · simp only [her, ↓reduceIte] at hcol
            exact ⟨hcol, by omega⟩
      · rintro ⟨hec, her⟩
        have hne : e.row ≠ v.row + 1 := by omega
        refine ⟨by have := e.col_le_row; omega, by omega, by simp [hne, hec], ?_⟩
        by_cases hsr : e.row = v.col
        · exact Or.inl hsr
        · right
          refine ⟨by have := e.col_le_row; omega, ?_⟩
          have hne1 : e.row - 1 ≠ v.row + 1 := by omega
          simp [hne1, hec]
    have ht : Γ.tVertSet = {v} := by
      ext u
      simp only [Γ, GridPath.tVertSet, GridPath.tSet, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, VertIdx.tailGrid, VertIdx.ext_iff]
      constructor
      · rintro ⟨h1, hlt, hcol, hinc⟩
        have hne : u.row ≠ v.row + 1 := by omega
        simp only [hne, ↓reduceIte] at hcol
        by_cases hur : u.row = v.row
        · exact ⟨hur, hcol⟩
        · exfalso
          have hne2 : u.row + 1 ≠ v.row + 1 := by omega
          simp only [hne2, ↓reduceIte] at hinc
          omega
      · rintro ⟨hr, hcu⟩
        have hne : u.row ≠ v.row + 1 := by omega
        refine ⟨by have := v.col_le_row; omega, by omega, by simp [hne, hcu], ?_⟩
        simp [hr, hcu]
    rw [hs, ht, Finset.sum_singleton] at hlem
    simp only [Γ, GridPath.endNode, ↓reduceIte] at hlem
    simp only [VertIdx.tailGrid, GridNode.toIdx] at hrem3
    linarith
  · have hqeq : v.col = q := le_antisymm v.col_le_q (not_lt.mp hcq)
    have hemp : barSet p q (v.row + 1) (v.col + 1) = ∅ := by
      apply barSet_eq_empty_of_gt
      unfold qBound; omega
    have hsing : barSet p q v.row v.col = {v.tailGrid.toIdx hc} := by
      ext e
      simp only [mem_barSet, Finset.mem_singleton, Idx.ext_iff, VertIdx.tailGrid, GridNode.toIdx]
      constructor
      · rintro ⟨hr, hge⟩
        have := e.col_le_q
        exact ⟨hr, by omega⟩
      · rintro ⟨hr, hce⟩
        exact ⟨hr, by omega⟩
    rw [hemp, hsing]
    unfold flowOnSubset
    rw [Finset.sum_empty, sub_zero, Finset.sum_singleton]
    have hnode : (v.tailGrid.toIdx hc).toGridNode = v.tailGrid := by ext <;> rfl
    rw [hnode, flowAtNode_eq_out hy, outArcsV_grid_col_q hpq v.row_lt hqeq, Finset.sum_singleton]
    rfl

/-- **Section 3.3 vertical-arc elimination (column `0`):** For any `y ∈ F_{p,q}` and
`v = (i, 0) ∈ A^↓_{p,q}`, `y(v) = 1 - y(bar_{i + 1, 1})`. -/
theorem unitFlow_vert_col0_eq {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (v : VertIdx p q) (hc : v.col = 0) :
    y (Arc.vert v) = 1 - flowOnSubset y (barSet p q (v.row + 1) 1) := by
  have hrow := unitFlow_row_sum_eq_one hy (v.row + 1) v.row_lt
  let g0 : GridNode p q := ⟨v.row + 1, 0, v.row_lt, Nat.zero_le _, Nat.zero_le _⟩
  have hg0_mem : g0 ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = v.row + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [← Finset.add_sum_erase _ _ hg0_mem] at hrow
  have hg0_val : flowAtNode y g0 = y (Arc.vert v) := by
    unfold flowAtNode
    rw [inArcsV_grid_col0 (by simp [g0]) rfl, Finset.sum_singleton]
    congr 2; ext <;> simp [g0, hc]
  have hrest : ∑ u ∈ ((Finset.univ : Finset (GridNode p q)).filter
      (fun u => u.row = v.row + 1)).erase g0, flowAtNode y u =
      flowOnSubset y (barSet p q (v.row + 1) 1) := by
    unfold flowOnSubset
    have hinj : Function.Injective (Idx.toGridNode : Idx p q → GridNode p q) := fun a b h =>
      Idx.ext (congrArg GridNode.row h) (congrArg GridNode.col h)
    have hbij : ((Finset.univ : Finset (GridNode p q)).filter
        (fun u => u.row = v.row + 1)).erase g0 =
        (barSet p q (v.row + 1) 1).image Idx.toGridNode := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, mem_barSet]
      constructor
      · rintro ⟨hne, hru⟩
        have hcpos : 1 ≤ u.col := by
          by_contra h0
          apply hne; ext <;> simp [g0]; omega; omega
        exact ⟨u.toIdx hcpos, ⟨hru, hcpos⟩, rfl⟩
      · rintro ⟨e, ⟨her, hec⟩, rfl⟩
        refine ⟨?_, her⟩
        intro heq
        have := congrArg GridNode.col heq
        simp [g0, Idx.toGridNode] at this
        omega
    rw [hbij, Finset.sum_image fun a _ b _ h => hinj h]
  linarith

/-- **Section 3.3 sink-arc elimination:** For any `y ∈ F_{p,q}` and `j ∈ {0, ..., q}`:
`y(sink 0) = 1 - y(bar_{p, 1})` and for `j ≥ 1`, `y(sink j) = y(bar_{p, j}) - y(bar_{p, j + 1})`. -/
theorem unitFlow_sink_eq {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ} (hy : IsUnitFlow hpq y)
    (j : Fin (q + 1)) :
    y (Arc.sink j) =
      if j.val = 0 then 1 - flowOnSubset y (barSet p q p 1)
      else flowOnSubset y (barSet p q p j.val) - flowOnSubset y (barSet p q p (j.val + 1)) := by
  split_ifs with hj0
  · have hrow := unitFlow_row_sum_eq_one hy p le_rfl
    let g0 : GridNode p q := ⟨p, 0, le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    have hg0_mem : g0 ∈ (Finset.univ : Finset (GridNode p q)).filter (fun u => u.row = p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← Finset.add_sum_erase _ _ hg0_mem] at hrow
    have hg0_val : flowAtNode y g0 = y (Arc.sink j) := by
      rw [flowAtNode_eq_out hy, outArcsV_grid_row_p hpq rfl, Finset.sum_singleton]
      congr 2; exact Fin.ext (show (0 : ℕ) = j.val from hj0.symm)
    have hrest : ∑ u ∈ ((Finset.univ : Finset (GridNode p q)).filter
        (fun u => u.row = p)).erase g0, flowAtNode y u = flowOnSubset y (barSet p q p 1) := by
      unfold flowOnSubset
      have hinj : Function.Injective (Idx.toGridNode : Idx p q → GridNode p q) := fun a b h =>
        Idx.ext (congrArg GridNode.row h) (congrArg GridNode.col h)
      have hbij : ((Finset.univ : Finset (GridNode p q)).filter
          (fun u => u.row = p)).erase g0 = (barSet p q p 1).image Idx.toGridNode := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, mem_barSet]
        constructor
        · rintro ⟨hne, hru⟩
          have hcpos : 1 ≤ u.col := by
            by_contra h0
            apply hne; ext <;> simp [g0] <;> omega
          exact ⟨u.toIdx hcpos, ⟨hru, hcpos⟩, rfl⟩
        · rintro ⟨e, ⟨her, hec⟩, rfl⟩
          refine ⟨?_, her⟩
          intro heq
          have := congrArg GridNode.col heq
          simp [g0, Idx.toGridNode] at this
          omega
      rw [hbij, Finset.sum_image fun a _ b _ h => hinj h]
    linarith
  · have hj1 : 1 ≤ j.val := by omega
    have hjp : j.val ≤ p := le_trans (Nat.le_of_lt_succ j.isLt) hpq
    have hjq : j.val ≤ q := Nat.le_of_lt_succ j.isLt
    let e : Idx p q := ⟨p, j.val, le_trans hj1 hjp, le_rfl, hj1, hjp, hjq⟩
    have hbar := barSet_eq_insert_succ e
    unfold flowOnSubset
    change y (Arc.sink j) =
      (∑ u ∈ barSet p q e.row e.col, flowAtNode y u.toGridNode) -
      (∑ u ∈ barSet p q e.row (e.col + 1), flowAtNode y u.toGridNode)
    rw [hbar, Finset.sum_insert (not_mem_barSet_succ e)]
    have heval : flowAtNode y e.toGridNode = y (Arc.sink j) := by
      rw [flowAtNode_eq_out hy, outArcsV_grid_row_p hpq rfl, Finset.sum_singleton]
      rfl
    linarith

end GridPathsAndCutIdentities

/-! ## Section 5: Lemma 5 (Pure-`ℚ` Suffix-Sum Inequality) -/

section Lemma5

/-- **Lemma 5 (Faenza–Kaibel 2009, pp. 8–9).** If `x_ℓ ≥ 0`, `∑_{ℓ ≥ j} x_ℓ ≤ ∑_{ℓ ≥ j} y_ℓ`
for all `j`, `0 ≤ β_1 ≤ ... ≤ β_n`, and `α_j ≤ β_j` for all `j`, then
`∑_j α_j x_j ≤ ∑_j β_j y_j`. -/
theorem lemma5_suffix_sum :
    ∀ {n : ℕ} (x y α β : Fin n → ℚ),
      (∀ i, 0 ≤ x i) →
      (∀ j : Fin n,
        ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), x ℓ ≤
        ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), y ℓ) →
      (∀ i, 0 ≤ β i) →
      (∀ i j : Fin n, i ≤ j → β i ≤ β j) →
      (∀ i, α i ≤ β i) →
      ∑ i : Fin n, α i * x i ≤ ∑ i : Fin n, β i * y i := by
  intro n
  induction n with
  | zero =>
    intro x y α β _ _ _ _ _
    simp
  | succ k ih =>
    intro x y α β hx hpref hβnn hβmono hαβ
    let b0 : ℚ := β 0
    let x' : Fin k → ℚ := fun i => x i.succ
    let y' : Fin k → ℚ := fun i => y i.succ
    let α' : Fin k → ℚ := fun i => α i.succ - b0
    let β' : Fin k → ℚ := fun i => β i.succ - b0
    have hpref' : ∀ j : Fin k,
        ∑ ℓ ∈ Finset.univ.filter (fun m : Fin k => j ≤ m), x' ℓ ≤
        ∑ ℓ ∈ Finset.univ.filter (fun m : Fin k => j ≤ m), y' ℓ := by
      intro j
      have h := hpref j.succ
      have hfilt : ∀ f : Fin (k + 1) → ℚ,
          ∑ ℓ ∈ Finset.univ.filter (fun m : Fin (k + 1) => j.succ ≤ m), f ℓ =
          ∑ ℓ ∈ Finset.univ.filter (fun m : Fin k => j ≤ m), f ℓ.succ := by
        intro f
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
        have h0 : ¬ (j.succ ≤ (0 : Fin (k + 1))) := by
          intro hle; have := Fin.le_iff_val_le_val.mp hle; simp at this
        simp only [h0, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Fin.succ_le_succ_iff]
      rw [hfilt x, hfilt y] at h
      exact h
    have hih := ih x' y' α' β'
      (fun i => hx i.succ)
      hpref'
      (fun i => sub_nonneg.mpr (hβmono 0 i.succ (Fin.zero_le _)))
      (fun i j hij => sub_le_sub_right (hβmono i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)) b0)
      (fun i => sub_le_sub_right (hαβ i.succ) b0)
    have hhead : (α 0 - b0) * x 0 ≤ (β 0 - b0) * y 0 := by
      have h1 : (α 0 - b0) * x 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hαβ 0)) (hx 0)
      have h2 : (β 0 - b0) * y 0 = 0 := by simp [b0]
      linarith
    have hshift : ∑ i : Fin (k + 1), (α i - b0) * x i ≤ ∑ i : Fin (k + 1), (β i - b0) * y i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      exact add_le_add hhead hih
    have htot : ∑ i : Fin (k + 1), x i ≤ ∑ i : Fin (k + 1), y i := by
      have h0 := hpref 0
      have hall : Finset.univ.filter (fun m : Fin (k + 1) => (0 : Fin (k + 1)) ≤ m) =
          Finset.univ := by
        ext m; simp
      rw [hall] at h0
      exact h0
    have hlhs : ∑ i : Fin (k + 1), (α i - b0) * x i =
        (∑ i : Fin (k + 1), α i * x i) - b0 * ∑ i : Fin (k + 1), x i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrhs : ∑ i : Fin (k + 1), (β i - b0) * y i =
        (∑ i : Fin (k + 1), β i * y i) - b0 * ∑ i : Fin (k + 1), y i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hrhs] at hshift
    have hb0_mul : b0 * ∑ i : Fin (k + 1), x i ≤ b0 * ∑ i : Fin (k + 1), y i :=
      mul_le_mul_of_nonneg_left htot (hβnn 0)
    linarith

end Lemma5

end PNP.FaenzaK08OrbitopeDigraphCore
