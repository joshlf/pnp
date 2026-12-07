/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Indegree Computation DAGs, Black Pebbling, and Block-Respecting Turing Machines

This module establishes the foundational graph-theoretic, pebble-game, and Turing-machine
machinery for the formalization of John Hopcroft, Wolfgang Paul, and Leslie Valiant,
*On Time Versus Space*, *Journal of the ACM* **24**(2):332–337 (1977),
`doi:10.1145/322003.322015` (preliminary version in *16th Annual Symposium on Foundations of
Computer Science (FOCS 1975)*, pp. 57–64, `doi:10.1109/sfcs.1975.23`).

The module is organized into three sections:

1. **Bounded-indegree acyclic computation graphs (`BoundedDAG n d`):** Topologically ordered
   directed acyclic graphs on `Fin n` with in-degree at most `d`, together with edge counts,
   topological cut decompositions (`lowerSubDAG`, `upperSubDAG`, `crossEdges`, `cutBoundary`),
   discrete intermediate-value balanced cuts (`exists_balanced_topo_cut`), longest-path vertex
   depth (`dagDepth`), and light-level pigeonhole bounds (`exists_light_level`).
2. **Standard Black Pebble Game (`PebbleConfig`, `PebbleMove`, `PebbleTrace`):** Executable
   pebble move sequences (`place v` when `G.preds v ⊆ S`; `remove v` unconditionally),
   exact peak pebble accounting (`peakPebbles`, `maxPebbles`), compositional trace combinators
   (concatenation, pinning, cleanup), baseline active-vertex (`≤ |E| + 1`) and DFS depth
   (`≤ d · depth(v) + 1`) pebbling upper bounds, and sound pebbled DAG evaluation
   (`dagEval`, `evalAlongMoves`).
3. **Block-respecting multi-tape Turing machines (`BlockTM`):** Deterministic `k`-tape machines
   partitioned into `B` time phases of length at most `b` and spatial tape blocks of `b` cells.
   We formalize compact relative-shift head-motion tables (`RelativeShiftTable k B`) using at
   most `2 * k * B` bits (without a `log B` factor!), prove that every true run admits a valid
   relative-shift table (`trueShiftTable`), compile any candidate shift table into a
   `BoundedDAG B (2 * k + 1)` (`compDAGOfShift`), and prove local determinism and
   self-verifying soundness of phase-summary evaluation (`phaseGate_trueShift_exact`,
   `phaseGate_valid_implies_true_run`).
-/

namespace PNP.HPV77ComputationDAGPebbleCore

/-! ## Section 1: Bounded-Indegree Computation DAGs and Separators -/

/-- A directed acyclic graph on vertices `Fin n` in topological order (`u < v` for every edge
`u → v`) with maximum in-degree at most `d`. -/
structure BoundedDAG (n d : ℕ) where
  -- Set of immediate predecessors of each vertex.
  preds : Fin n → Finset (Fin n)
  -- Acyclicity via strict topological ordering: every predecessor has a smaller index.
  acyclic : ∀ (v u : Fin n), u ∈ preds v → u.val < v.val
  -- Every vertex has in-degree at most `d`.
  indeg_le : ∀ v : Fin n, (preds v).card ≤ d

namespace BoundedDAG

variable {n d : ℕ}

/-- The set of directed edges `(u, v)` of a `BoundedDAG`. -/
def edges (G : BoundedDAG n d) : Finset (Fin n × Fin n) :=
  Finset.univ.biUnion fun v => (G.preds v).image fun u => (u, v)

/-- Membership characterization for `BoundedDAG.edges`. -/
@[simp] theorem mem_edges_iff (G : BoundedDAG n d) (e : Fin n × Fin n) :
    e ∈ G.edges ↔ e.1 ∈ G.preds e.2 := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨v, u, hu, hEq⟩
    cases hEq
    exact hu
  · intro h
    exact ⟨e.2, e.1, h, by cases e; rfl⟩

/-- Total number of directed edges in `G`. -/
def edgeCount (G : BoundedDAG n d) : ℕ := G.edges.card

/-- `edgeCount G` equals the sum of in-degrees over all vertices. -/
theorem edgeCount_eq_sum_indeg (G : BoundedDAG n d) :
    G.edgeCount = ∑ v : Fin n, (G.preds v).card := by
  unfold edgeCount edges
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).2.symm

/-- Every `BoundedDAG n d` has at most `d * n` edges. -/
theorem edgeCount_le_mul (G : BoundedDAG n d) : G.edgeCount ≤ d * n := by
  rw [G.edgeCount_eq_sum_indeg]
  calc ∑ v : Fin n, (G.preds v).card
      ≤ ∑ _v : Fin n, d := Finset.sum_le_sum fun v _ => G.indeg_le v
    _ = n * d := by simp
    _ = d * n := Nat.mul_comm n d

/-- Vertices of `G` that have at least one outgoing edge. -/
def activeSources (G : BoundedDAG n d) : Finset (Fin n) :=
  G.edges.image Prod.fst

/-- Membership characterization for `activeSources`. -/
theorem mem_activeSources_iff (G : BoundedDAG n d) (u : Fin n) :
    u ∈ G.activeSources ↔ ∃ v : Fin n, u ∈ G.preds v := by
  simp only [activeSources, Finset.mem_image, mem_edges_iff]
  constructor
  · rintro ⟨⟨u', v⟩, huv, rfl⟩
    exact ⟨v, huv⟩
  · rintro ⟨v, huv⟩
    exact ⟨(u, v), huv, rfl⟩

/-- The number of vertices with nonzero out-degree is at most `G.edgeCount`. -/
theorem activeSources_card_le (G : BoundedDAG n d) : G.activeSources.card ≤ G.edgeCount :=
  Finset.card_image_le

/-- Embedding of `Fin k` into `Fin n` for a topological cut `k ≤ n`. -/
def liftLower {k : ℕ} (hk : k ≤ n) (u : Fin k) : Fin n :=
  ⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩

/-- Embedding of `Fin (n - k)` into `Fin n` by shifting by `k`. -/
def liftUpper {k : ℕ} (hk : k ≤ n) (u : Fin (n - k)) : Fin n :=
  ⟨k + u.val, by omega⟩

/-- `liftLower` is injective. -/
theorem liftLower_injective {k : ℕ} (hk : k ≤ n) : Function.Injective (liftLower hk) := by
  intro a b h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

/-- `liftUpper` is injective. -/
theorem liftUpper_injective {k : ℕ} (hk : k ≤ n) : Function.Injective (liftUpper hk) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [liftUpper] at hv
  exact Fin.ext (by omega)

/-- The lower induced sub-DAG on vertices `{0, ..., k - 1}`. -/
def lowerSubDAG (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n) : BoundedDAG k d where
  preds v := (G.preds (liftLower hk v)).attach.image fun u =>
    ⟨u.val.val, Nat.lt_trans (G.acyclic (liftLower hk v) u.val u.property) v.isLt⟩
  acyclic v u hu := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hu
    rcases hu with ⟨w, hw, rfl⟩
    exact G.acyclic (liftLower hk v) w hw
  indeg_le v := by
    calc ((G.preds (liftLower hk v)).attach.image _).card
        ≤ (G.preds (liftLower hk v)).attach.card := Finset.card_image_le
      _ = (G.preds (liftLower hk v)).card := Finset.card_attach
      _ ≤ d := G.indeg_le _

/-- Membership in `preds` of `lowerSubDAG`. -/
@[simp] theorem mem_lowerSubDAG_preds (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n)
    (v u : Fin k) : u ∈ (G.lowerSubDAG k hk).preds v ↔ liftLower hk u ∈ G.preds (liftLower hk v) := by
  simp only [lowerSubDAG, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, hEq⟩
    have hv : liftLower hk u = w := Fin.ext (congrArg Fin.val hEq).symm
    rw [hv]
    exact hw
  · intro h
    exact ⟨liftLower hk u, h, Fin.ext rfl⟩

/-- Every vertex in `lowerSubDAG k` has the exact same in-degree as in `G`. -/
theorem lowerSubDAG_indeg_eq (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n) (v : Fin k) :
    ((G.lowerSubDAG k hk).preds v).card = (G.preds (liftLower hk v)).card := by
  unfold lowerSubDAG
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  have hv := congrArg Fin.val h
  exact Subtype.ext (Fin.ext hv)

/-- The upper induced sub-DAG on vertices `{k, ..., n - 1}` (re-indexed as `Fin (n - k)`),
retaining only internal edges whose tails also lie in `{k, ..., n - 1}`. -/
def upperSubDAG (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n) : BoundedDAG (n - k) d where
  preds v := ((G.preds (liftUpper hk v)).filter fun u => k ≤ u.val).attach.image fun u =>
    ⟨u.val.val - k, by
      have hu := (Finset.mem_filter.mp u.property).2
      have hlt := G.acyclic (liftUpper hk v) u.val (Finset.mem_filter.mp u.property).1
      simp only [liftUpper] at hlt
      omega⟩
  acyclic v u hu := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hu
    rcases hu with ⟨w, hw, rfl⟩
    have hmem := Finset.mem_filter.mp hw
    have hwk := hmem.2
    have hlt := G.acyclic (liftUpper hk v) w hmem.1
    simp only [liftUpper] at hlt
    dsimp only
    omega
  indeg_le v := by
    calc (((G.preds (liftUpper hk v)).filter _).attach.image _).card
        ≤ ((G.preds (liftUpper hk v)).filter _).attach.card := Finset.card_image_le
      _ = ((G.preds (liftUpper hk v)).filter _).card := Finset.card_attach
      _ ≤ (G.preds (liftUpper hk v)).card := Finset.card_filter_le _ _
      _ ≤ d := G.indeg_le _

/-- Membership in `preds` of `upperSubDAG`. -/
@[simp] theorem mem_upperSubDAG_preds (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n)
    (v u : Fin (n - k)) :
    u ∈ (G.upperSubDAG k hk).preds v ↔ liftUpper hk u ∈ G.preds (liftUpper hk v) := by
  simp only [upperSubDAG, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, hwk⟩, hEq⟩
    have hval := congrArg Fin.val hEq
    simp only at hval
    have hwEq : liftUpper hk u = w := Fin.ext (by simp only [liftUpper]; omega)
    rw [hwEq]
    exact hw
  · intro h
    refine ⟨liftUpper hk u, ⟨h, by simp [liftUpper]⟩, Fin.ext ?_⟩
    simp [liftUpper]

/-- In-degree of a vertex in `upperSubDAG k` equals the number of its predecessors `≥ k`. -/
theorem upperSubDAG_indeg_eq (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n) (v : Fin (n - k)) :
    ((G.upperSubDAG k hk).preds v).card =
      ((G.preds (liftUpper hk v)).filter fun u => k ≤ u.val).card := by
  unfold upperSubDAG
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  have ha := (Finset.mem_filter.mp a.property).2
  have hb := (Finset.mem_filter.mp b.property).2
  have hval := congrArg Fin.val h
  simp only at hval
  exact Subtype.ext (Fin.ext (by omega))

/-- Edges crossing from `{0, ..., k - 1}` into `{k, ..., n - 1}`. -/
def crossEdges (G : BoundedDAG n d) (k : ℕ) : Finset (Fin n × Fin n) :=
  G.edges.filter fun e => e.1.val < k ∧ k ≤ e.2.val

/-- Lower-half vertices having at least one edge into `{k, ..., n - 1}`. -/
def cutBoundary (G : BoundedDAG n d) (k : ℕ) : Finset (Fin k) :=
  (G.crossEdges k).attach.image fun e =>
    ⟨e.val.1.val, (Finset.mem_filter.mp e.property).2.1⟩

/-- Membership characterization for `cutBoundary`. -/
theorem mem_cutBoundary_iff (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n) (u : Fin k) :
    u ∈ G.cutBoundary k ↔
      ∃ v : Fin (n - k), liftLower hk u ∈ G.preds (liftUpper hk v) := by
  simp only [cutBoundary, crossEdges, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_filter, mem_edges_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, _, hbk⟩, hEq⟩
    simp only at hab hbk
    have ha : liftLower hk u = a := Fin.ext (congrArg Fin.val hEq).symm
    have hblt := b.isLt
    refine ⟨⟨b.val - k, by omega⟩, ?_⟩
    have hb : liftUpper hk ⟨b.val - k, by omega⟩ = b := Fin.ext (by simp [liftUpper]; omega)
    rw [ha, hb]
    exact hab
  · rintro ⟨v, hv⟩
    exact ⟨(liftLower hk u, liftUpper hk v), ⟨hv, u.isLt, by simp [liftUpper]⟩, Fin.ext rfl⟩

/-- The boundary vertex set has cardinality at most the number of crossing edges. -/
theorem cutBoundary_card_le_crossEdges (G : BoundedDAG n d) (k : ℕ) :
    (G.cutBoundary k).card ≤ (G.crossEdges k).card := by
  unfold cutBoundary
  calc ((G.crossEdges k).attach.image _).card
      ≤ (G.crossEdges k).attach.card := Finset.card_image_le
    _ = (G.crossEdges k).card := Finset.card_attach

/-- Exact edge decomposition along any topological cut `k ≤ n`:
`edgeCount (lowerSubDAG k) + edgeCount (upperSubDAG k) + (crossEdges k).card = edgeCount G`. -/
theorem edgeCount_split (G : BoundedDAG n d) (k : ℕ) (hk : k ≤ n) :
    (G.lowerSubDAG k hk).edgeCount + (G.upperSubDAG k hk).edgeCount +
      (G.crossEdges k).card = G.edgeCount := by
  have hL : (G.lowerSubDAG k hk).edgeCount =
      (G.edges.filter fun e => e.2.val < k).card := by
    rw [edgeCount_eq_sum_indeg]
    have h1 : (G.edges.filter fun e => e.2.val < k) =
        Finset.univ.biUnion fun v : Fin k =>
          (G.preds (liftLower hk v)).image fun u => (u, liftLower hk v) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_edges_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hab, hbk⟩
        exact ⟨⟨b.val, hbk⟩, a, hab, by simp [liftLower]⟩
      · rintro ⟨v, u, hu, hEq⟩
        cases hEq
        exact ⟨hu, v.isLt⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [G.lowerSubDAG_indeg_eq k hk v, Finset.card_image_of_injective]
      intro a b h; exact (Prod.mk.inj h).1
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_image] at he₁ he₂
      rcases he₁ with ⟨_, _, rfl⟩
      rcases he₂ with ⟨_, _, hEq⟩
      exact hne (liftLower_injective hk (Prod.mk.inj hEq).2.symm)
  have hU : (G.upperSubDAG k hk).edgeCount =
      (G.edges.filter fun e => k ≤ e.1.val ∧ k ≤ e.2.val).card := by
    rw [edgeCount_eq_sum_indeg]
    have h1 : (G.edges.filter fun e => k ≤ e.1.val ∧ k ≤ e.2.val) =
        Finset.univ.biUnion fun v : Fin (n - k) =>
          ((G.preds (liftUpper hk v)).filter fun u => k ≤ u.val).image fun u =>
            (u, liftUpper hk v) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_edges_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hab, hak, hbk⟩
        have hblt := b.isLt
        refine ⟨⟨b.val - k, by omega⟩, a, ⟨?_, hak⟩, ?_⟩
        · have hb : liftUpper hk ⟨b.val - k, by omega⟩ = b := Fin.ext (by simp [liftUpper]; omega)
          rw [hb]; exact hab
        · exact Prod.ext rfl (Fin.ext (by simp [liftUpper]; omega))
      · rintro ⟨v, u, ⟨hu, huk⟩, hEq⟩
        cases hEq
        exact ⟨hu, huk, by simp [liftUpper]⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [G.upperSubDAG_indeg_eq k hk v, Finset.card_image_of_injective]
      intro a b h; exact (Prod.mk.inj h).1
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_image] at he₁ he₂
      rcases he₁ with ⟨_, _, rfl⟩
      rcases he₂ with ⟨_, _, hEq⟩
      exact hne (liftUpper_injective hk (Prod.mk.inj hEq).2.symm)
  rw [hL, hU]
  unfold crossEdges edgeCount
  have hdisj1 : Disjoint (G.edges.filter fun e => k ≤ e.1.val ∧ k ≤ e.2.val)
      (G.edges.filter fun e => e.1.val < k ∧ k ≤ e.2.val) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion1 : (G.edges.filter fun e => k ≤ e.1.val ∧ k ≤ e.2.val) ∪
      (G.edges.filter fun e => e.1.val < k ∧ k ≤ e.2.val) =
      G.edges.filter fun e => k ≤ e.2.val := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _, h2⟩ | ⟨he, _, h2⟩) <;> exact ⟨he, h2⟩
    · rintro ⟨he, h2⟩
      by_cases h1 : k ≤ e.1.val
      · exact Or.inl ⟨he, h1, h2⟩
      · exact Or.inr ⟨he, by omega, h2⟩
  have hdisj2 : Disjoint (G.edges.filter fun e => e.2.val < k)
      (G.edges.filter fun e => k ≤ e.2.val) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion2 : (G.edges.filter fun e => e.2.val < k) ∪
      (G.edges.filter fun e => k ≤ e.2.val) = G.edges := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      by_cases h2 : e.2.val < k
      · exact Or.inl ⟨he, h2⟩
      · exact Or.inr ⟨he, by omega⟩
  calc (G.edges.filter fun e => e.2.val < k).card +
        (G.edges.filter fun e => k ≤ e.1.val ∧ k ≤ e.2.val).card +
        (G.edges.filter fun e => e.1.val < k ∧ k ≤ e.2.val).card
      = (G.edges.filter fun e => e.2.val < k).card +
          ((G.edges.filter fun e => k ≤ e.1.val ∧ k ≤ e.2.val) ∪
            (G.edges.filter fun e => e.1.val < k ∧ k ≤ e.2.val)).card := by
        rw [Nat.add_assoc, Finset.card_union_of_disjoint hdisj1]
    _ = (G.edges.filter fun e => e.2.val < k).card +
          (G.edges.filter fun e => k ≤ e.2.val).card := by rw [hunion1]
    _ = ((G.edges.filter fun e => e.2.val < k) ∪
          (G.edges.filter fun e => k ≤ e.2.val)).card :=
        (Finset.card_union_of_disjoint hdisj2).symm
    _ = G.edges.card := by rw [hunion2]

/-- Edge count of the empty prefix `k = 0` is `0`. -/
theorem edgeCount_lowerSubDAG_zero (G : BoundedDAG n d) :
    (G.lowerSubDAG 0 (Nat.zero_le n)).edgeCount = 0 := by
  rw [edgeCount_eq_sum_indeg]
  simp

/-- Edge count of the full prefix `k = n` equals `G.edgeCount`. -/
theorem edgeCount_lowerSubDAG_full (G : BoundedDAG n d) :
    (G.lowerSubDAG n le_rfl).edgeCount = G.edgeCount := by
  rw [edgeCount_eq_sum_indeg, edgeCount_eq_sum_indeg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [G.lowerSubDAG_indeg_eq n le_rfl v]
  rfl

/-- Adding vertex `k` to the lower prefix increases the lower edge count by exactly `indeg(k)`. -/
theorem edgeCount_lowerSubDAG_succ (G : BoundedDAG n d) (k : ℕ) (hk : k + 1 ≤ n) :
    (G.lowerSubDAG (k + 1) hk).edgeCount =
      (G.lowerSubDAG k (Nat.le_of_succ_le hk)).edgeCount + (G.preds ⟨k, hk⟩).card := by
  rw [edgeCount_eq_sum_indeg, edgeCount_eq_sum_indeg, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [G.lowerSubDAG_indeg_eq (k + 1) hk v.castSucc,
        G.lowerSubDAG_indeg_eq k (Nat.le_of_succ_le hk) v]
    rfl
  · rw [G.lowerSubDAG_indeg_eq (k + 1) hk (Fin.last k)]
    rfl

/-- Adding vertex `k` increases the lower edge count by at most `d`. -/
theorem edgeCount_lowerSubDAG_step_le (G : BoundedDAG n d) (k : ℕ) (hk : k + 1 ≤ n) :
    (G.lowerSubDAG (k + 1) hk).edgeCount ≤
      (G.lowerSubDAG k (Nat.le_of_succ_le hk)).edgeCount + d := by
  rw [G.edgeCount_lowerSubDAG_succ k hk]
  exact Nat.add_le_add_left (G.indeg_le ⟨k, hk⟩) _

/-- Discrete intermediate-value theorem for topological cuts: for any target `M ≤ G.edgeCount`,
there exists a cut `k ≤ n` such that `M ≤ (G.lowerSubDAG k hk).edgeCount + d` and
`(G.lowerSubDAG k hk).edgeCount ≤ M`. -/
theorem exists_balanced_topo_cut (G : BoundedDAG n d) (M : ℕ) (hM : M ≤ G.edgeCount) :
    ∃ (k : ℕ) (hk : k ≤ n),
      (G.lowerSubDAG k hk).edgeCount ≤ M ∧ M ≤ (G.lowerSubDAG k hk).edgeCount + d := by
  suffices h : ∀ m (hm : m ≤ n),
      M ≤ (G.lowerSubDAG m hm).edgeCount →
      ∃ (k : ℕ) (hk : k ≤ n),
        (G.lowerSubDAG k hk).edgeCount ≤ M ∧ M ≤ (G.lowerSubDAG k hk).edgeCount + d by
    exact h n le_rfl (by rw [G.edgeCount_lowerSubDAG_full]; exact hM)
  intro m
  induction m with
  | zero =>
    intro hm hge
    rw [G.edgeCount_lowerSubDAG_zero] at hge
    exact ⟨0, hm, by rw [G.edgeCount_lowerSubDAG_zero]; omega, by omega⟩
  | succ m ih =>
    intro hm hge
    by_cases hprev : M ≤ (G.lowerSubDAG m (Nat.le_of_succ_le hm)).edgeCount
    · exact ih (Nat.le_of_succ_le hm) hprev
    · refine ⟨m, Nat.le_of_succ_le hm, by omega, ?_⟩
      have hstep := G.edgeCount_lowerSubDAG_step_le m hm
      omega

/-- Auxiliary well-founded recursion for `dagDepth`. -/
def dagDepthAux (G : BoundedDAG n d) (i : ℕ) (hi : i < n) : ℕ :=
  let ps := G.preds ⟨i, hi⟩
  if hne : ps.Nonempty then
    1 + (ps.attach.image fun (u : {x : Fin n // x ∈ ps}) =>
      have : u.val.val < i := G.acyclic ⟨i, hi⟩ u.val u.property
      dagDepthAux G u.val.val u.val.isLt).max' (hne.attach.image _)
  else 0
termination_by i

/-- Longest-path depth of vertex `v` in `G` (sources have depth `0`; internal vertices have
depth `1 + max_{u ∈ preds v} depth u`). -/
def dagDepth (G : BoundedDAG n d) (v : Fin n) : ℕ :=
  G.dagDepthAux v.val v.isLt

/-- Unfolding equation for `dagDepth`: every predecessor has strictly smaller depth. -/
theorem dagDepth_lt_of_mem_preds (G : BoundedDAG n d) {v u : Fin n} (hu : u ∈ G.preds v) :
    G.dagDepth u < G.dagDepth v := by
  rcases v with ⟨iv, hiv⟩
  unfold dagDepth
  conv_rhs => unfold dagDepthAux
  dsimp only
  have hne : (G.preds ⟨iv, hiv⟩).Nonempty := ⟨u, hu⟩
  split_ifs with h
  · have hmem : G.dagDepthAux u.val u.isLt ∈
        ((G.preds ⟨iv, hiv⟩).attach.image fun x => G.dagDepthAux x.val.val x.val.isLt) :=
      Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
    have hle := Finset.le_max' _ _ hmem
    omega
  · exact absurd hne h

/-- Vertices at depth `i` in `G`. -/
def dagLevel (G : BoundedDAG n d) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => G.dagDepth v = i

/-- Every vertex has depth strictly below `n` (when `n ≥ 1`), and at most `v.val`. -/
theorem dagDepth_le_val (G : BoundedDAG n d) : ∀ v : Fin n, G.dagDepth v ≤ v.val := by
  intro ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    unfold dagDepth
    unfold dagDepthAux
    dsimp only
    split_ifs with hne
    · have hmax :
          ((G.preds ⟨i, hi⟩).attach.image fun u =>
            G.dagDepthAux u.val.val u.val.isLt).max' (hne.attach.image _) < i := by
        rw [Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨u, hu⟩, _, rfl⟩
        have hlt := G.acyclic ⟨i, hi⟩ u hu
        have hub := ih u.val hlt u.isLt
        exact Nat.lt_of_le_of_lt hub hlt
      omega
    · omega

/-- Light-level pigeonhole lemma: if every vertex has depth `≤ h`, there exists a level
`i ≤ h` containing at most `n / (h + 1)` vertices (expressed cleanly as
`(G.dagLevel i).card * (h + 1) ≤ n`). -/
theorem exists_light_level (G : BoundedDAG n d) (h : ℕ)
    (hbound : ∀ v : Fin n, G.dagDepth v ≤ h) :
    ∃ i ∈ Finset.range (h + 1), (G.dagLevel i).card * (h + 1) ≤ n := by
  have hsum : ∑ i ∈ Finset.range (h + 1), (G.dagLevel i).card = n := by
    have hbi : (Finset.range (h + 1)).biUnion G.dagLevel = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, dagLevel, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact ⟨G.dagDepth v, Nat.lt_succ_of_le (hbound v), rfl⟩
    rw [← Finset.card_biUnion]
    · rw [hbi, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [dagLevel, Finset.mem_filter] at h1 h2
      exact hij (h1.2.symm.trans h2.2)
  by_contra hnone
  push Not at hnone
  have hgt : ∑ _i ∈ Finset.range (h + 1), n <
      ∑ i ∈ Finset.range (h + 1), (G.dagLevel i).card * (h + 1) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos h)⟩ fun i hi => ?_
    exact hnone i hi
  have hlhs : ∑ _i ∈ Finset.range (h + 1), n = (h + 1) * n := by simp
  rw [hlhs, ← Finset.sum_mul, hsum, Nat.mul_comm] at hgt
  exact Nat.lt_irrefl _ hgt

end BoundedDAG

/-! ## Section 2: Standard Black Pebble Game and Pebbled DAG Evaluation -/

/-- A black pebble configuration on `Fin n`: the set of currently pebbled vertices. -/
abbrev PebbleConfig (n : ℕ) := Finset (Fin n)

/-- A single move of the standard black pebble game: place a pebble on `v` or remove a pebble
from `v`. -/
inductive PebbleMove (n : ℕ) where
  -- Place a black pebble on vertex `v`.
  | place (v : Fin n)
  -- Remove a black pebble from vertex `v`.
  | remove (v : Fin n)
  deriving DecidableEq

/-- Transition function applying one `PebbleMove` to a configuration. -/
def applyMove {n : ℕ} (S : PebbleConfig n) : PebbleMove n → PebbleConfig n
  | .place v => insert v S
  | .remove v => S.erase v

/-- Validity predicate for a single `PebbleMove` on `G`: placing on `v` requires all
predecessors of `v` to be currently pebbled; removal is always valid. -/
def validMove {n d : ℕ} (G : BoundedDAG n d) (S : PebbleConfig n) : PebbleMove n → Prop
  | .place v => G.preds v ⊆ S
  | .remove _ => True

/-- Execute a list of pebble moves starting from `S`. -/
def runMoves {n : ℕ} : PebbleConfig n → List (PebbleMove n) → PebbleConfig n
  | S, [] => S
  | S, m :: ms => runMoves (applyMove S m) ms

/-- Inductive validity of a move sequence on `G` starting from `S`. -/
def validMoves {n d : ℕ} (G : BoundedDAG n d) : PebbleConfig n → List (PebbleMove n) → Prop
  | _, [] => True
  | S, m :: ms => validMove G S m ∧ validMoves G (applyMove S m) ms

/-- Maximum number of black pebbles present at any configuration along a move sequence starting
from `S` (including both the initial configuration `S` and all subsequent configurations). -/
def peakPebbles {n : ℕ} : PebbleConfig n → List (PebbleMove n) → ℕ
  | S, [] => S.card
  | S, m :: ms => max S.card (peakPebbles (applyMove S m) ms)

/-- Concatenation law for `runMoves`. -/
theorem runMoves_append {n : ℕ} (S : PebbleConfig n) (ms₁ ms₂ : List (PebbleMove n)) :
    runMoves S (ms₁ ++ ms₂) = runMoves (runMoves S ms₁) ms₂ := by
  induction ms₁ generalizing S with
  | nil => rfl
  | cons m ms ih => exact ih (applyMove S m)

/-- Concatenation law for `validMoves`. -/
theorem validMoves_append {n d : ℕ} (G : BoundedDAG n d) (S : PebbleConfig n)
    (ms₁ ms₂ : List (PebbleMove n)) :
    validMoves G S (ms₁ ++ ms₂) ↔ validMoves G S ms₁ ∧ validMoves G (runMoves S ms₁) ms₂ := by
  induction ms₁ generalizing S with
  | nil => simp [validMoves, runMoves]
  | cons m ms ih =>
    simp only [List.cons_append, validMoves, runMoves, ih, and_assoc]

/-- Concatenation law for `peakPebbles`. -/
theorem peakPebbles_append {n : ℕ} (S : PebbleConfig n) (ms₁ ms₂ : List (PebbleMove n)) :
    peakPebbles S (ms₁ ++ ms₂) = max (peakPebbles S ms₁) (peakPebbles (runMoves S ms₁) ms₂) := by
  induction ms₁ generalizing S with
  | nil =>
    simp only [List.nil_append, peakPebbles, runMoves]
    cases ms₂ with
    | nil => simp [peakPebbles]
    | cons m ms =>
      simp only [peakPebbles]
      omega
  | cons m ms ih =>
    simp only [List.cons_append, peakPebbles, runMoves, ih, max_assoc]

/-- Initial configuration cardinality is at most `peakPebbles`. -/
theorem card_le_peakPebbles {n : ℕ} (S : PebbleConfig n) (ms : List (PebbleMove n)) :
    S.card ≤ peakPebbles S ms := by
  cases ms with
  | nil => exact le_rfl
  | cons m ms => exact Nat.le_max_left _ _

/-- Final configuration cardinality is at most `peakPebbles`. -/
theorem runMoves_card_le_peakPebbles {n : ℕ} (S : PebbleConfig n) (ms : List (PebbleMove n)) :
    (runMoves S ms).card ≤ peakPebbles S ms := by
  induction ms generalizing S with
  | nil => exact le_rfl
  | cons m ms ih =>
    exact le_trans (ih (applyMove S m)) (Nat.le_max_right _ _)

/-- A black pebbling trace for vertex `v` in `G`: a valid move sequence starting from the empty
configuration `∅` and ending at `{v}`. -/
structure PebbleTrace {n d : ℕ} (G : BoundedDAG n d) (v : Fin n) where
  -- Sequence of place/remove moves.
  moves : List (PebbleMove n)
  -- Every move respects the predecessor rule of `G`.
  valid : validMoves G ∅ moves
  -- The final configuration is `{v}` (so `v` is pebbled and all scratch pebbles are cleared).
  final_eq : runMoves ∅ moves = {v}

/-- Peak pebble count of a `PebbleTrace`. -/
def PebbleTrace.maxPebbles {n d : ℕ} {G : BoundedDAG n d} {v : Fin n}
    (tr : PebbleTrace G v) : ℕ :=
  peakPebbles ∅ tr.moves

/-- Remove a list of vertices one by one. -/
def removeList {n : ℕ} (vs : List (Fin n)) : List (PebbleMove n) :=
  vs.map PebbleMove.remove

/-- Executing `removeList vs` removes every vertex in `vs`. -/
theorem runMoves_removeList {n : ℕ} (S : PebbleConfig n) (vs : List (Fin n)) :
    runMoves S (removeList vs) = S \ vs.toFinset := by
  induction vs generalizing S with
  | nil => simp [removeList, runMoves]
  | cons v vs ih =>
    simp only [removeList, List.map_cons, runMoves, applyMove, List.toFinset_cons]
    change runMoves (S.erase v) (removeList vs) = S \ insert v vs.toFinset
    rw [ih]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, ne_eq]
    tauto

/-- `removeList` is always valid on any DAG. -/
theorem validMoves_removeList {n d : ℕ} (G : BoundedDAG n d) (S : PebbleConfig n)
    (vs : List (Fin n)) : validMoves G S (removeList vs) := by
  induction vs generalizing S with
  | nil => trivial
  | cons v vs ih => exact ⟨trivial, ih (S.erase v)⟩

/-- `removeList` never increases the pebble count above `S.card`. -/
theorem peakPebbles_removeList_le {n : ℕ} (S : PebbleConfig n) (vs : List (Fin n)) :
    peakPebbles S (removeList vs) ≤ S.card := by
  induction vs generalizing S with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [removeList, List.map_cons, peakPebbles, applyMove]
    exact max_le le_rfl (le_trans (ih (S.erase v)) (Finset.card_erase_le))

/-- Move sequence that removes every vertex in `S \ keep`, leaving `S ∩ keep`. -/
def clearExcept {n : ℕ} (S keep : PebbleConfig n) : List (PebbleMove n) :=
  removeList ((S \ keep).sort (· ≤ ·))

/-- `clearExcept S keep` produces `S ∩ keep`. -/
theorem runMoves_clearExcept {n : ℕ} (S keep : PebbleConfig n) :
    runMoves S (clearExcept S keep) = S ∩ keep := by
  unfold clearExcept
  rw [runMoves_removeList]
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_sort, Finset.mem_inter]
  tauto

/-- `clearExcept` is always valid. -/
theorem validMoves_clearExcept {n d : ℕ} (G : BoundedDAG n d) (S keep : PebbleConfig n) :
    validMoves G S (clearExcept S keep) :=
  validMoves_removeList G S _

/-- `clearExcept` never exceeds `S.card` pebbles. -/
theorem peakPebbles_clearExcept_le {n : ℕ} (S keep : PebbleConfig n) :
    peakPebbles S (clearExcept S keep) ≤ S.card :=
  peakPebbles_removeList_le S _

/-- Pin a set `P` during a move sequence by filtering out removals of vertices in `P`. -/
def pinMoves {n : ℕ} (P : PebbleConfig n) : List (PebbleMove n) → List (PebbleMove n)
  | [] => []
  | .place v :: ms => .place v :: pinMoves P ms
  | .remove v :: ms => if v ∈ P then pinMoves P ms else .remove v :: pinMoves P ms

/-- Running `pinMoves P ms` from `S ∪ P` ends at `runMoves S ms ∪ P`. -/
theorem runMoves_pinMoves {n : ℕ} (P S : PebbleConfig n) (ms : List (PebbleMove n)) :
    runMoves (S ∪ P) (pinMoves P ms) = runMoves S ms ∪ P := by
  induction ms generalizing S with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | place v =>
      simp only [pinMoves, runMoves, applyMove]
      have h : insert v (S ∪ P) = insert v S ∪ P := (Finset.insert_union v S P).symm
      rw [h, ih]
    | remove v =>
      simp only [pinMoves, runMoves, applyMove]
      by_cases hv : v ∈ P
      · simp only [hv, ite_true]
        have h : S ∪ P = S.erase v ∪ P := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [h, ih]
      · simp only [hv, ite_false, runMoves, applyMove]
        have h : (S ∪ P).erase v = S.erase v ∪ P := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union]
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [h, ih]

/-- Pinning a valid move sequence preserves validity. -/
theorem validMoves_pinMoves {n d : ℕ} (G : BoundedDAG n d) (P S : PebbleConfig n)
    (ms : List (PebbleMove n)) (hval : validMoves G S ms) :
    validMoves G (S ∪ P) (pinMoves P ms) := by
  induction ms generalizing S with
  | nil => trivial
  | cons m ms ih =>
    cases m with
    | place v =>
      rcases hval with ⟨hpre, hrest⟩
      refine ⟨Finset.Subset.trans hpre Finset.subset_union_left, ?_⟩
      have h : insert v (S ∪ P) = insert v S ∪ P := (Finset.insert_union v S P).symm
      simpa only [applyMove, h] using ih (insert v S) hrest
    | remove v =>
      rcases hval with ⟨_, hrest⟩
      simp only [pinMoves]
      by_cases hv : v ∈ P
      · simp only [hv, ite_true]
        have h : S ∪ P = S.erase v ∪ P := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [h]
        exact ih (S.erase v) hrest
      · simp only [hv, ite_false, validMoves, validMove, true_and, applyMove]
        have h : (S ∪ P).erase v = S.erase v ∪ P := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union]
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [h]
        exact ih (S.erase v) hrest

/-- Pinning a set `P` increases peak pebbles by at most `P.card`. -/
theorem peakPebbles_pinMoves_le {n : ℕ} (P S : PebbleConfig n) (ms : List (PebbleMove n)) :
    peakPebbles (S ∪ P) (pinMoves P ms) ≤ P.card + peakPebbles S ms := by
  induction ms generalizing S with
  | nil =>
    simp only [pinMoves, peakPebbles]
    calc (S ∪ P).card ≤ S.card + P.card := Finset.card_union_le S P
      _ = P.card + S.card := Nat.add_comm _ _
  | cons m ms ih =>
    cases m with
    | place v =>
      simp only [pinMoves, peakPebbles, applyMove]
      have h : insert v (S ∪ P) = insert v S ∪ P := (Finset.insert_union v S P).symm
      rw [h]
      have h1 : (S ∪ P).card ≤ P.card + S.card := by
        calc (S ∪ P).card ≤ S.card + P.card := Finset.card_union_le S P
          _ = P.card + S.card := Nat.add_comm _ _
      have h2 := ih (insert v S)
      omega
    | remove v =>
      simp only [pinMoves, peakPebbles, applyMove]
      by_cases hv : v ∈ P
      · simp only [hv, ite_true]
        have h : S ∪ P = S.erase v ∪ P := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [h]
        have h2 := ih (S.erase v)
        omega
      · simp only [hv, ite_false, peakPebbles, applyMove]
        have h : (S ∪ P).erase v = S.erase v ∪ P := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union]
          by_cases hx : x = v
          · subst hx; simp [hv]
          · simp [hx]
        rw [h]
        have h1 : (S ∪ P).card ≤ P.card + S.card := by
          calc (S ∪ P).card ≤ S.card + P.card := Finset.card_union_le S P
            _ = P.card + S.card := Nat.add_comm _ _
        have h2 := ih (S.erase v)
        omega

/-- Baseline active-vertex pebbling: every vertex `v` in `G` has a valid `PebbleTrace` using
at most `G.edgeCount + 1` pebbles (by pebbling all vertices with outgoing edges in topological
order, then placing `v`, then clearing). -/
theorem pebble_by_active_vertices {n d : ℕ} (G : BoundedDAG n d) (v : Fin n) :
    ∃ tr : PebbleTrace G v, tr.maxPebbles ≤ G.edgeCount + 1 := by
  let A := G.activeSources
  let ordA : List (Fin n) := A.sort (· ≤ ·)
  let placeA : List (PebbleMove n) := ordA.map PebbleMove.place
  have hplace_run : ∀ (S : PebbleConfig n) (L : List (Fin n)),
      runMoves S (L.map PebbleMove.place) = S ∪ L.toFinset := by
    intro S L
    induction L generalizing S with
    | nil => simp [runMoves]
    | cons x xs ih =>
      simp only [List.map_cons, runMoves, applyMove, ih, List.toFinset_cons]
      ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hplace_peak : ∀ (S : PebbleConfig n) (L : List (Fin n)),
      peakPebbles S (L.map PebbleMove.place) ≤ (S ∪ L.toFinset).card := by
    intro S L
    induction L generalizing S with
    | nil => simp [peakPebbles]
    | cons x xs ih =>
      simp only [List.map_cons, peakPebbles, applyMove]
      have hsub : S ⊆ S ∪ (x :: xs).toFinset := Finset.subset_union_left
      have heq : insert x S ∪ xs.toFinset = S ∪ (x :: xs).toFinset := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
      exact max_le (Finset.card_le_card hsub) (by simpa only [heq] using ih (insert x S))
  have hplace_valid : ∀ (S : PebbleConfig n) (L : List (Fin n)),
      L.Pairwise (· ≤ ·) →
      (∀ w ∈ L, ∀ u ∈ G.preds w, u ∈ S ∨ u ∈ L) →
      validMoves G S (L.map PebbleMove.place) := by
    intro S L hpw hclosed
    induction L generalizing S with
    | nil => trivial
    | cons x xs ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hxle, hpw'⟩
      refine ⟨?_, ?_⟩
      · intro u hu
        have hlt := G.acyclic x u hu
        rcases hclosed x (List.mem_cons_self ..) u hu with hS | hL
        · exact hS
        · rcases List.mem_cons.mp hL with rfl | hxs
          · exact absurd hlt (Nat.lt_irrefl _)
          · have hle := hxle u hxs
            exact absurd hlt (Nat.not_lt.mpr hle)
      · apply ih (insert x S) hpw'
        intro w hw u hu
        rcases hclosed w (List.mem_cons_of_mem x hw) u hu with hS | hL
        · exact Or.inl (Finset.mem_insert_of_mem hS)
        · rcases List.mem_cons.mp hL with rfl | hxs
          · exact Or.inl (Finset.mem_insert_self ..)
          · exact Or.inr hxs
  have hordA_toFinset : ordA.toFinset = A := by
    ext x; simp [ordA]
  have hvalidA : validMoves G ∅ placeA := by
    apply hplace_valid ∅ ordA (Finset.pairwise_sort A (· ≤ ·))
    intro w _ u hu
    right
    rw [Finset.mem_sort]
    exact (G.mem_activeSources_iff u).mpr ⟨w, hu⟩
  have hrunA : runMoves ∅ placeA = A := by
    rw [hplace_run, Finset.empty_union, hordA_toFinset]
  let ms := placeA ++ [.place v] ++ clearExcept (insert v A) {v}
  have hvalid : validMoves G ∅ ms := by
    rw [validMoves_append, validMoves_append]
    refine ⟨⟨hvalidA, ?_⟩, ?_⟩
    · rw [hrunA]
      refine ⟨?_, trivial⟩
      intro u hu
      exact (G.mem_activeSources_iff u).mpr ⟨v, hu⟩
    · rw [runMoves_append, hrunA]
      exact validMoves_clearExcept G _ _
  have hfinal : runMoves ∅ ms = {v} := by
    rw [runMoves_append, runMoves_append, hrunA]
    simp only [runMoves, applyMove]
    rw [runMoves_clearExcept]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨⟨ms, hvalid, hfinal⟩, ?_⟩
  unfold PebbleTrace.maxPebbles
  rw [peakPebbles_append, peakPebbles_append, runMoves_append, hrunA]
  have hp1 : peakPebbles ∅ placeA ≤ A.card := by
    have := hplace_peak ∅ ordA
    simpa only [Finset.empty_union, hordA_toFinset] using this
  have hp2 : peakPebbles A [.place v] ≤ A.card + 1 := by
    simp only [peakPebbles, applyMove]
    exact max_le (Nat.le_succ _) (Finset.card_insert_le v A)
  have hp3 : peakPebbles (insert v A) (clearExcept (insert v A) {v}) ≤ A.card + 1 :=
    le_trans (peakPebbles_clearExcept_le _ _) (Finset.card_insert_le v A)
  have hAcard : A.card ≤ G.edgeCount := G.activeSources_card_le
  simp only [runMoves, applyMove]
  omega

/-- Baseline depth-first pebbling bound: every vertex `v` in `G` has a valid `PebbleTrace`
using at most `d * G.dagDepth v + 1` pebbles. -/
theorem pebble_by_dfs_depth {n d : ℕ} (G : BoundedDAG n d) :
    ∀ (v : Fin n), ∃ tr : PebbleTrace G v, tr.maxPebbles ≤ d * G.dagDepth v + 1 := by
  intro v
  suffices h : ∀ (D : ℕ) (w : Fin n), G.dagDepth w ≤ D →
      ∃ tr : PebbleTrace G w, tr.maxPebbles ≤ d * D + 1 by
    exact h (G.dagDepth v) v le_rfl
  intro D
  induction D with
  | zero =>
    intro w hD
    have hpreds : G.preds w = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hlt := G.dagDepth_lt_of_mem_preds hu
      omega
    refine ⟨⟨[.place w], ⟨by simp [validMove, hpreds], trivial⟩, by simp [runMoves, applyMove]⟩, ?_⟩
    simp [PebbleTrace.maxPebbles, peakPebbles, applyMove]
  | succ D ih =>
    intro w hD
    let ps := (G.preds w).sort (· ≤ ·)
    have hps_nodup : ps.Nodup := Finset.sort_nodup _ _
    have hps_len : ps.length ≤ d := by
      have : ps.length = (G.preds w).card := Finset.length_sort _
      rw [this]; exact G.indeg_le w
    have hps_sub : ∀ u ∈ ps, u ∈ G.preds w := fun u hu => (Finset.mem_sort (· ≤ ·)).mp hu
    have hbuild : ∀ (L : List (Fin n)), (∀ u ∈ L, u ∈ G.preds w) →
        ∃ ms : List (PebbleMove n),
          validMoves G ∅ ms ∧ runMoves ∅ ms = L.toFinset ∧
          peakPebbles ∅ ms ≤ (L.toFinset.card - 1) + (d * D + 1) := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨[], trivial, rfl, by simp [peakPebbles]⟩
      | cons u us ihL =>
        intro hL
        obtain ⟨ms₀, hval₀, hrun₀, hpk₀⟩ := ihL fun x hx => hL x (List.mem_cons_of_mem u hx)
        by_cases huIn : u ∈ us.toFinset
        · refine ⟨ms₀, hval₀, ?_, ?_⟩
          · rw [hrun₀, List.toFinset_cons, Finset.insert_eq_of_mem huIn]
          · rw [List.toFinset_cons, Finset.insert_eq_of_mem huIn]; exact hpk₀
        · have huD : G.dagDepth u ≤ D := by
            have hlt := G.dagDepth_lt_of_mem_preds (hL u (List.mem_cons_self ..))
            omega
          obtain ⟨tru, htru⟩ := ih u huD
          let P := us.toFinset
          let ms := ms₀ ++ pinMoves P tru.moves
          have hval : validMoves G ∅ ms := by
            rw [validMoves_append]
            refine ⟨hval₀, ?_⟩
            rw [hrun₀]
            have hvpin := validMoves_pinMoves G P ∅ tru.moves tru.valid
            simpa only [Finset.empty_union] using hvpin
          have hrun : runMoves ∅ ms = (u :: us).toFinset := by
            rw [runMoves_append, hrun₀]
            have hrpin := runMoves_pinMoves P ∅ tru.moves
            rw [Finset.empty_union, tru.final_eq] at hrpin
            rw [hrpin, List.toFinset_cons]
            ext x; simp [P]
          have hpk : peakPebbles ∅ ms ≤ ((u :: us).toFinset.card - 1) + (d * D + 1) := by
            rw [peakPebbles_append, hrun₀]
            have hcard : (u :: us).toFinset.card = P.card + 1 := by
              rw [List.toFinset_cons, Finset.card_insert_of_notMem huIn]
            have hp2 : peakPebbles P (pinMoves P tru.moves) ≤ P.card + peakPebbles ∅ tru.moves := by
              have h := peakPebbles_pinMoves_le P ∅ tru.moves
              simpa only [Finset.empty_union] using h
            rw [hcard]
            have hpk₀' : peakPebbles ∅ ms₀ ≤ (P.card - 1) + (d * D + 1) := hpk₀
            have htru' : peakPebbles ∅ tru.moves ≤ d * D + 1 := htru
            refine max_le (by omega) ?_
            change peakPebbles P (pinMoves P tru.moves) ≤ (P.card + 1 - 1) + (d * D + 1)
            omega
          exact ⟨ms, hval, hrun, hpk⟩
    obtain ⟨ms₀, hval₀, hrun₀, hpk₀⟩ := hbuild ps hps_sub
    have hps_eq : ps.toFinset = G.preds w := by
      ext x; simp [ps]
    let ms := ms₀ ++ [.place w] ++ clearExcept (insert w (G.preds w)) {w}
    have hval : validMoves G ∅ ms := by
      rw [validMoves_append, validMoves_append]
      refine ⟨⟨hval₀, ?_⟩, ?_⟩
      · rw [hrun₀, hps_eq]
        exact ⟨Finset.Subset.refl _, trivial⟩
      · rw [runMoves_append, hrun₀, hps_eq]
        exact validMoves_clearExcept G _ _
    have hfinal : runMoves ∅ ms = {w} := by
      rw [runMoves_append, runMoves_append, hrun₀, hps_eq]
      simp only [runMoves, applyMove]
      rw [runMoves_clearExcept]
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; tauto
    refine ⟨⟨ms, hval, hfinal⟩, ?_⟩
    unfold PebbleTrace.maxPebbles
    rw [peakPebbles_append, peakPebbles_append, runMoves_append, hrun₀, hps_eq]
    simp only [runMoves, applyMove]
    have hcard_ps : (G.preds w).card ≤ d := G.indeg_le w
    have hp1 : peakPebbles ∅ ms₀ ≤ d * (D + 1) + 1 := by
      rw [hps_eq] at hpk₀
      have : d * (D + 1) = d * D + d := Nat.mul_succ d D
      omega
    have hp2 : peakPebbles (G.preds w) [.place w] ≤ d * (D + 1) + 1 := by
      simp only [peakPebbles, applyMove]
      have h1 : (insert w (G.preds w)).card ≤ (G.preds w).card + 1 := Finset.card_insert_le _ _
      have : d * (D + 1) = d * D + d := Nat.mul_succ d D
      omega
    have hp3 : peakPebbles (insert w (G.preds w))
        (clearExcept (insert w (G.preds w)) {w}) ≤ d * (D + 1) + 1 := by
      have h0 := peakPebbles_clearExcept_le (insert w (G.preds w)) {w}
      have h1 : (insert w (G.preds w)).card ≤ (G.preds w).card + 1 := Finset.card_insert_le _ _
      have : d * (D + 1) = d * D + d := Nat.mul_succ d D
      omega
    exact max_le (max_le hp1 hp2) hp3

/-- Auxiliary well-founded recursion for `dagEval`. -/
def dagEvalAux {n d : ℕ} {Val : Type*} (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val)
    (i : ℕ) (hi : i < n) : Val :=
  f ⟨i, hi⟩ fun u hu =>
    have : u.val < i := G.acyclic ⟨i, hi⟩ u hu
    dagEvalAux G f u.val u.isLt
termination_by i

/-- Exact bottom-up evaluation of a `BoundedDAG n d` given a local node semantics `f` that
reads the values of immediate predecessors. -/
def dagEval {n d : ℕ} {Val : Type*} (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val) (v : Fin n) : Val :=
  dagEvalAux G f v.val v.isLt

/-- Unfolding equation for `dagEval`. -/
theorem dagEval_eq {n d : ℕ} {Val : Type*} (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val) (v : Fin n) :
    dagEval G f v = f v (fun u _ => dagEval G f u) := by
  unfold dagEval
  conv_lhs => unfold dagEvalAux

/-- Pebbled memory state: maps pebbled vertices to their cached `Val`, and unpebbled vertices
to `none`. -/
abbrev PebbleMem (n : ℕ) (Val : Type*) := Fin n → Option Val

/-- The empty pebble memory (zero stored entries). -/
def emptyMem (n : ℕ) (Val : Type*) : PebbleMem n Val := fun _ => none

/-- The set of vertices currently stored in pebble memory. -/
def memDomain {n : ℕ} {Val : Type*} (mem : PebbleMem n Val) : PebbleConfig n :=
  Finset.univ.filter fun u => (mem u).isSome

/-- Execute a single pebble move in pebble memory, computing `f v` only from currently stored
predecessor entries on `.place v` and erasing `v` on `.remove v`. -/
def evalOneMove {n d : ℕ} {Val : Type*} (defaultVal : Val) (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val)
    (mem : PebbleMem n Val) : PebbleMove n → PebbleMem n Val
  | .place v =>
    let val := f v fun u _ => (mem u).getD defaultVal
    fun w => if w = v then some val else mem w
  | .remove v =>
    fun w => if w = v then none else mem w

/-- Execute a sequence of pebble moves in pebble memory. -/
def evalAlongMoves {n d : ℕ} {Val : Type*} (defaultVal : Val) (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val) :
    PebbleMem n Val → List (PebbleMove n) → PebbleMem n Val
  | mem, [] => mem
  | mem, m :: ms => evalAlongMoves defaultVal G f (evalOneMove defaultVal G f mem m) ms

/-- Maximum number of live stored entries in `mem` during execution of `ms`. -/
def peakMemEntries {n d : ℕ} {Val : Type*} (defaultVal : Val) (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val) :
    PebbleMem n Val → List (PebbleMove n) → ℕ
  | mem, [] => (memDomain mem).card
  | mem, m :: ms =>
    max (memDomain mem).card (peakMemEntries defaultVal G f (evalOneMove defaultVal G f mem m) ms)

/-- Invariant asserting that `mem` stores `some (dagEval G f u)` for `u ∈ S` and `none` outside
`S`. -/
def MemMatches {n d : ℕ} {Val : Type*} (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val)
    (S : PebbleConfig n) (mem : PebbleMem n Val) : Prop :=
  ∀ u : Fin n, mem u = if u ∈ S then some (dagEval G f u) else none

/-- If `MemMatches G f S mem`, then `memDomain mem = S`. -/
theorem memDomain_of_memMatches {n d : ℕ} {Val : Type*} (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val)
    {S : PebbleConfig n} {mem : PebbleMem n Val} (h : MemMatches G f S mem) :
    memDomain mem = S := by
  ext u
  simp only [memDomain, Finset.mem_filter, Finset.mem_univ, true_and, h u]
  by_cases hu : u ∈ S <;> simp [hu]

/-- Soundness and exact memory-entry bound of `evalAlongMoves`. -/
theorem evalAlongMoves_sound {n d : ℕ} {Val : Type*} (defaultVal : Val) (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val)
    (S : PebbleConfig n) (mem : PebbleMem n Val) (ms : List (PebbleMove n))
    (hmatch : MemMatches G f S mem) (hval : validMoves G S ms) :
    MemMatches G f (runMoves S ms) (evalAlongMoves defaultVal G f mem ms) ∧
    peakMemEntries defaultVal G f mem ms = peakPebbles S ms := by
  induction ms generalizing S mem with
  | nil =>
    exact ⟨hmatch, by simp [peakMemEntries, peakPebbles, memDomain_of_memMatches G f hmatch]⟩
  | cons m ms ih =>
    rcases hval with ⟨hm, hrest⟩
    have hstep : MemMatches G f (applyMove S m) (evalOneMove defaultVal G f mem m) := by
      cases m with
      | place v =>
        intro w
        simp only [evalOneMove, applyMove, Finset.mem_insert]
        by_cases hw : w = v
        · subst hw
          simp only [ite_true, true_or]
          congr 1
          rw [dagEval_eq]
          congr 1
          funext u hu
          have huS : u ∈ S := hm hu
          rw [hmatch u]
          simp [huS]
        · simp only [hw, ite_false, false_or]
          exact hmatch w
      | remove v =>
        intro w
        simp only [evalOneMove, applyMove, Finset.mem_erase]
        by_cases hw : w = v
        · subst hw; simp
        · simp only [hw, ite_false, ne_eq, not_false_eq_true, true_and]
          exact hmatch w
    obtain ⟨hfinal, hpk⟩ := ih (applyMove S m) (evalOneMove defaultVal G f mem m) hstep hrest
    refine ⟨hfinal, ?_⟩
    simp only [peakMemEntries, peakPebbles, memDomain_of_memMatches G f hmatch, hpk]

/-- Corollary: executing a `PebbleTrace G v` from `emptyMem` computes `some (dagEval G f v)`
while never storing more than `tr.maxPebbles` entries in memory. -/
theorem evalAlongTrace_sound {n d : ℕ} {Val : Type*} (defaultVal : Val) (G : BoundedDAG n d)
    (f : (v : Fin n) → ((u : Fin n) → u ∈ G.preds v → Val) → Val)
    {v : Fin n} (tr : PebbleTrace G v) :
    evalAlongMoves defaultVal G f (emptyMem n Val) tr.moves v = some (dagEval G f v) ∧
    peakMemEntries defaultVal G f (emptyMem n Val) tr.moves = tr.maxPebbles := by
  have h0 : MemMatches G f ∅ (emptyMem n Val) := fun u => by simp [emptyMem]
  obtain ⟨hmatch, hpk⟩ := evalAlongMoves_sound defaultVal G f ∅ (emptyMem n Val) tr.moves h0 tr.valid
  refine ⟨?_, hpk⟩
  rw [hmatch v, tr.final_eq]
  simp

/-! ## Section 3: Block-Respecting Multi-Tape Turing Machines and Computation Graphs -/

/-- Head movement of a multi-tape Turing machine: left, stay, or right. -/
inductive Move where
  -- Move head left by one cell.
  | left
  -- Leave head unchanged.
  | stay
  -- Move head right by one cell.
  | right
  deriving DecidableEq

/-- Signed displacement of a head move, in `{-1, 0, 1}`. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Every head move changes position by at most `1`. -/
theorem Move.delta_bounds (mv : Move) : -1 ≤ mv.delta ∧ mv.delta ≤ 1 := by
  cases mv <;> decide

/-- A deterministic `k`-tape Turing machine with finite state set `Q` and tape alphabet `Γ`. -/
structure BlockTM (k : ℕ) (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Blank tape symbol.
  blank : Γ
  -- Transition function reading `k` symbols and outputting next state, writes, and moves.
  δ : Q → (Fin k → Γ) → Q × (Fin k → Γ) × (Fin k → Move)

/-- Configuration of a `k`-tape `BlockTM`. -/
structure TMConfig (k : ℕ) (Q Γ : Type) where
  -- Current control state.
  state : Q
  -- Head position on each tape.
  head : Fin k → ℤ
  -- Contents of each bi-infinite tape.
  tape : Fin k → ℤ → Γ

namespace BlockTM

variable {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)

/-- Transition output of `M` on configuration `c`. -/
def stepOut (c : TMConfig k Q Γ) : Q × (Fin k → Γ) × (Fin k → Move) :=
  M.δ c.state (fun r => c.tape r (c.head r))

/-- One deterministic step of `M`. -/
def step (c : TMConfig k Q Γ) : TMConfig k Q Γ where
  state := (M.stepOut c).1
  head r := c.head r + ((M.stepOut c).2.2 r).delta
  tape r p := if p = c.head r then (M.stepOut c).2.1 r else c.tape r p

/-- Execute `M` for `t` steps from configuration `c`. -/
def run (c : TMConfig k Q Γ) (t : ℕ) : TMConfig k Q Γ := M.step^[t] c

/-- Standard initial configuration on input word `x`: placed on tape `0` at cells `0, 1, ...`,
all other cells blank, all heads at `0`. -/
def initConfig (x : List Γ) : TMConfig k Q Γ where
  state := M.start
  head _ := 0
  tape r p := if r.val = 0 ∧ 0 ≤ p then x.getD p.toNat M.blank else M.blank

/-- Final control state of `M` on input `x` after exact time `T`. -/
def evalTM (x : List Γ) (T : ℕ) : Q := (M.run (M.initConfig x) T).state

/-- `run` for `0` steps is the identity. -/
@[simp] theorem run_zero (c : TMConfig k Q Γ) : M.run c 0 = c := rfl

/-- `run` for `t + 1` steps takes one step after `t` steps. -/
theorem run_succ (c : TMConfig k Q Γ) (t : ℕ) : M.run c (t + 1) = M.step (M.run c t) :=
  Function.iterate_succ_apply' _ _ _

/-- `run` composes additively. -/
theorem run_add (c : TMConfig k Q Γ) (a t : ℕ) : M.run c (a + t) = M.run (M.run c a) t := by
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Each step moves every head by at most `1` cell. -/
theorem head_step_close (c : TMConfig k Q Γ) (r : Fin k) :
    c.head r - 1 ≤ (M.step c).head r ∧ (M.step c).head r ≤ c.head r + 1 := by
  have h := Move.delta_bounds ((M.stepOut c).2.2 r)
  simp only [step]; omega

/-- Over `t` steps, every head moves by at most `t` cells. -/
theorem head_run_close (c : TMConfig k Q Γ) (r : Fin k) :
    ∀ t : ℕ, c.head r - t ≤ (M.run c t).head r ∧ (M.run c t).head r ≤ c.head r + t
  | 0 => by simp
  | t + 1 => by
    have ih := head_run_close c r t
    have hs := M.head_step_close (M.run c t) r
    rw [run_succ]; push_cast; omega

/-- Between times `s ≤ t`, each head moves by at most `t - s` cells. -/
theorem head_run_between (c : TMConfig k Q Γ) (r : Fin k) {s t : ℕ} (hst : s ≤ t) :
    (M.run c s).head r - (t - s : ℕ) ≤ (M.run c t).head r ∧
    (M.run c t).head r ≤ (M.run c s).head r + (t - s : ℕ) := by
  have h := M.head_run_close (M.run c s) r (t - s)
  rw [← M.run_add, Nat.add_sub_of_le hst] at h
  exact h

/-- A cell never visited by head `r` during `t` steps retains its initial symbol. -/
theorem tape_run_frame (c : TMConfig k Q Γ) (r : Fin k) (p : ℤ) :
    ∀ t : ℕ, (∀ s < t, (M.run c s).head r ≠ p) → (M.run c t).tape r p = c.tape r p
  | 0, _ => rfl
  | t + 1, h => by
    rw [run_succ]
    simp only [step]
    rw [ite_eq_right_iff.mpr fun hEq => absurd hEq.symm (h t (Nat.lt_succ_self t))]
    exact tape_run_frame c r p t fun s hs => h s (Nat.lt_succ_of_lt hs)

/-- Two configurations agree on window `W` if they share state, heads, and all tape cells in `W`. -/
def AgreeOn (W : Fin k → ℤ → Prop) (c₁ c₂ : TMConfig k Q Γ) : Prop :=
  c₁.state = c₂.state ∧ c₁.head = c₂.head ∧ ∀ r p, W r p → c₁.tape r p = c₂.tape r p

/-- Local determinism: if two configurations agree on `W` and all heads stay inside `W` for `t`
steps, then the configurations continue agreeing on `W` after `t` steps. -/
theorem agreeOn_run {W : Fin k → ℤ → Prop} {c₁ c₂ : TMConfig k Q Γ}
    (h0 : AgreeOn W c₁ c₂) :
    ∀ t : ℕ, (∀ s < t, ∀ r, W r ((M.run c₁ s).head r)) →
      AgreeOn W (M.run c₁ t) (M.run c₂ t)
  | 0, _ => h0
  | t + 1, hW => by
    have ih := agreeOn_run h0 t fun s hs => hW s (Nat.lt_succ_of_lt hs)
    rcases ih with ⟨hst, hhd, htp⟩
    have hstepOut : M.stepOut (M.run c₁ t) = M.stepOut (M.run c₂ t) := by
      unfold stepOut
      rw [hst]
      congr 1
      funext r
      have hr : (M.run c₁ t).head r = (M.run c₂ t).head r := congrFun hhd r
      rw [← hr]
      exact htp r ((M.run c₁ t).head r) (hW t (Nat.lt_succ_self t) r)
    rw [run_succ, run_succ]
    refine ⟨?_, ?_, ?_⟩
    · simp only [step, hstepOut]
    · funext r
      simp only [step, hstepOut, congrFun hhd r]
    · intro r p hp
      simp only [step, hstepOut, congrFun hhd r]
      split_ifs with hEq
      · rfl
      · exact htp r p hp

/-- Spatial block index `⌊p / b⌋` of cell `p : ℤ` for block size `b ≥ 1`. -/
def blockIdx (b : ℕ) (p : ℤ) : ℤ := p / (b : ℤ)

/-- Every head stays within two adjacent spatial blocks during any window of length `≤ b`. -/
theorem block_respecting_two_adj (c : TMConfig k Q Γ) {b : ℕ} (hb : 0 < b)
    (t₀ : ℕ) (r : Fin k) {s s' : ℕ} (hs : s ≤ b) (hs' : s' ≤ b) :
    blockIdx b ((M.run c (t₀ + s)).head r) ≤ blockIdx b ((M.run c (t₀ + s')).head r) + 1 := by
  have hdiff : (M.run c (t₀ + s)).head r ≤ (M.run c (t₀ + s')).head r + b := by
    by_cases hle : s ≤ s'
    · have h := M.head_run_between c r (Nat.add_le_add_left hle t₀)
      omega
    · have h := M.head_run_between c r (Nat.add_le_add_left (Nat.le_of_not_ge hle) t₀)
      omega
  unfold blockIdx
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have hq : ((M.run c (t₀ + s')).head r + (b : ℤ)) / (b : ℤ) =
      (M.run c (t₀ + s')).head r / (b : ℤ) + 1 :=
    Int.add_ediv_of_dvd_right (dvd_refl (b : ℤ)) |> fun h => by
      simpa [Int.ediv_self (ne_of_gt hbZ)] using h
  rw [← hq]
  exact Int.ediv_le_ediv hbZ hdiff

/-- Phase length of phase `j` in a `T`-step run divided into blocks of size `b`:
`min b (T - j * b)`. -/
def phaseLen (T b j : ℕ) : ℕ := min b (T - j * b)

/-- Start time `j * b` of phase `j` (clamped at `T` via `min T (j * b)`). -/
def phaseStart (T b j : ℕ) : ℕ := min T (j * b)

/-- End time `min T ((j + 1) * b)` of phase `j`. -/
def phaseEnd (T b j : ℕ) : ℕ := min T ((j + 1) * b)

/-- `phaseEnd T b j = phaseStart T b j + phaseLen T b j`. -/
theorem phaseEnd_eq_start_add_len (T b j : ℕ) :
    phaseEnd T b j = phaseStart T b j + phaseLen T b j := by
  unfold phaseEnd phaseStart phaseLen
  have : (j + 1) * b = j * b + b := Nat.succ_mul j b
  omega

/-- `phaseStart T b (j + 1) = phaseEnd T b j`. -/
theorem phaseStart_succ (T b j : ℕ) : phaseStart T b (j + 1) = phaseEnd T b j := rfl

/-- `phaseLen T b j ≤ b`. -/
theorem phaseLen_le (T b j : ℕ) : phaseLen T b j ≤ b := Nat.min_le_left _ _

/-- If `T ≤ B * b`, then the last phase `B - 1` ends at exact time `T`. -/
theorem phaseEnd_last (T b B : ℕ) (hB : 1 ≤ B) (hTB : T ≤ B * b) :
    phaseEnd T b (B - 1) = T := by
  unfold phaseEnd
  have : B - 1 + 1 = B := Nat.sub_add_cancel hB
  rw [this]
  exact Nat.min_eq_left hTB

/-- Exact spatial block window `[m * b, (m + 2) * b)` of two adjacent blocks `m` and `m + 1`. -/
def inWindow (b : ℕ) (m : ℤ) (p : ℤ) : Prop :=
  m * (b : ℤ) ≤ p ∧ p < (m + 2) * (b : ℤ)

/-- Decidability of `inWindow`. -/
instance (b : ℕ) (m p : ℤ) : Decidable (inWindow b m p) := by
  unfold inWindow; infer_instance

/-- Cell `p` lies in window `[m * b, (m + 2) * b)` iff `blockIdx b p ∈ {m, m + 1}`. -/
theorem inWindow_iff_blockIdx {b : ℕ} (hb : 0 < b) (m p : ℤ) :
    inWindow b m p ↔ blockIdx b p = m ∨ blockIdx b p = m + 1 := by
  unfold inWindow blockIdx
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  have h1 : m * (b : ℤ) ≤ p ↔ m ≤ p / (b : ℤ) := by
    rw [Int.le_ediv_iff_mul_le hbZ]
  have h2 : p < (m + 2) * (b : ℤ) ↔ p / (b : ℤ) < m + 2 := by
    rw [Int.ediv_lt_iff_lt_mul hbZ]
  rw [h1, h2]
  omega

/-- A phase `j` respects base block table `base` if every head stays inside `[base j r, base j r + 1]`
throughout `[phaseStart T b j, phaseEnd T b j]`. -/
def PhaseOK (c₀ : TMConfig k Q Γ) (T b : ℕ) (base : ℕ → Fin k → ℤ) (j : ℕ) : Prop :=
  ∀ (r : Fin k) (s : ℕ), s ≤ phaseLen T b j →
    inWindow b (base j r) ((M.run c₀ (phaseStart T b j + s)).head r)

/-- Minimum block index visited by head `r` during phase `j`. -/
def trueBase (c₀ : TMConfig k Q Γ) (T b : ℕ) (j : ℕ) (r : Fin k) : ℤ :=
  ((Finset.range (phaseLen T b j + 1)).image fun s =>
    blockIdx b ((M.run c₀ (phaseStart T b j + s)).head r)).min'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ _)

/-- `trueBase` is a lower bound on the block index at every step of phase `j`. -/
theorem trueBase_le (c₀ : TMConfig k Q Γ) (T b j : ℕ) (r : Fin k) {s : ℕ}
    (hs : s ≤ phaseLen T b j) :
    M.trueBase c₀ T b j r ≤ blockIdx b ((M.run c₀ (phaseStart T b j + s)).head r) := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hs), rfl⟩

/-- `trueBase` is attained at some step `s ≤ phaseLen T b j`. -/
theorem exists_step_eq_trueBase (c₀ : TMConfig k Q Γ) (T b j : ℕ) (r : Fin k) :
    ∃ s ≤ phaseLen T b j,
      blockIdx b ((M.run c₀ (phaseStart T b j + s)).head r) = M.trueBase c₀ T b j r := by
  have hmem := Finset.min'_mem
    ((Finset.range (phaseLen T b j + 1)).image fun s =>
      blockIdx b ((M.run c₀ (phaseStart T b j + s)).head r))
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ _)
  rcases Finset.mem_image.mp hmem with ⟨s, hs, hEq⟩
  exact ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hEq⟩

/-- Every phase respects `trueBase`. -/
theorem phaseOK_trueBase (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b) (j : ℕ) :
    M.PhaseOK c₀ T b (M.trueBase c₀ T b) j := by
  intro r s hs
  rw [inWindow_iff_blockIdx hb]
  obtain ⟨s', hs', hEq⟩ := M.exists_step_eq_trueBase c₀ T b j r
  have hlo := M.trueBase_le c₀ T b j r hs
  have hhi := M.block_respecting_two_adj c₀ hb (phaseStart T b j) r
    (le_trans hs (phaseLen_le T b j)) (le_trans hs' (phaseLen_le T b j))
  rw [hEq] at hhi
  omega

/-- At phase `0`, if all heads start at cell `0`, then `trueBase 0 r ∈ {-1, 0}`. -/
theorem trueBase_zero_bounds (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b)
    (hc₀ : ∀ r, c₀.head r = 0) (r : Fin k) :
    M.trueBase c₀ T b 0 r = -1 ∨ M.trueBase c₀ T b 0 r = 0 := by
  have h0 : M.trueBase c₀ T b 0 r ≤ 0 := by
    have h := M.trueBase_le c₀ T b 0 r (Nat.zero_le _)
    simpa [phaseStart, blockIdx, hc₀ r] using h
  have hok := M.phaseOK_trueBase c₀ T hb 0 r 0 (Nat.zero_le _)
  rw [inWindow_iff_blockIdx hb] at hok
  simp only [phaseStart, Nat.zero_mul, Nat.min_eq_right (Nat.zero_le T), Nat.add_zero,
    run_zero, hc₀ r, blockIdx, Int.zero_ediv] at hok
  omega

/-- **HPV77 relative-shift property:** Between any consecutive phases `j` and `j + 1`,
`trueBase` changes by at most `1` (`|trueBase (j + 1) r - trueBase j r| ≤ 1`). -/
theorem trueBase_step_diff (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b)
    (j : ℕ) (r : Fin k) :
    M.trueBase c₀ T b j r - 1 ≤ M.trueBase c₀ T b (j + 1) r ∧
    M.trueBase c₀ T b (j + 1) r ≤ M.trueBase c₀ T b j r + 1 := by
  have h1 := M.phaseOK_trueBase c₀ T hb j r (phaseLen T b j) le_rfl
  have h2 := M.phaseOK_trueBase c₀ T hb (j + 1) r 0 (Nat.zero_le _)
  rw [inWindow_iff_blockIdx hb] at h1 h2
  rw [← phaseEnd_eq_start_add_len] at h1
  simp only [phaseStart_succ, Nat.add_zero] at h2
  omega

end BlockTM

/-- Ternary relative block shift `{-1, 0, +1}` between consecutive phases. -/
inductive Shift3 where
  -- Shift base block down by 1.
  | down
  -- Keep base block unchanged.
  | same
  -- Shift base block up by 1.
  | up
  deriving DecidableEq

/-- Finite enumeration of `Shift3` (cardinality `3 ≤ 2^2`). -/
instance : Fintype Shift3 where
  elems := {.down, .same, .up}
  complete x := by cases x <;> simp

/-- Cardinality of `Shift3` is `3`. -/
theorem card_shift3 : Fintype.card Shift3 = 3 := by decide

/-- Integer displacement of a `Shift3`. -/
def Shift3.delta : Shift3 → ℤ
  | .down => -1
  | .same => 0
  | .up => 1

/-- Compact relative head-motion table for `k` tapes and `B` phases: records for each tape
whether `base(0, r)` is `-1` or `0` (`initNeg`) and each step shift `base(j+1, r) - base(j, r) ∈ {-1, 0, 1}`.
Total state space is at most `2 ^ (2 * k * B)` (just `2 * k * B` bits — NO `log B` factor!). -/
structure RelativeShiftTable (k B : ℕ) where
  -- Initial base block flag: `true` means `-1`, `false` means `0`.
  initNeg : Fin k → Bool
  -- Relative base block shift from phase `j` to phase `j + 1`.
  stepShift : Fin (B - 1) → Fin k → Shift3
  deriving DecidableEq

/-- `Fintype` instance on `RelativeShiftTable k B` via equivalence to product of functions. -/
instance (k B : ℕ) : Fintype (RelativeShiftTable k B) :=
  Fintype.ofEquiv ((Fin k → Bool) × (Fin (B - 1) → Fin k → Shift3))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun t => (t.initNeg, t.stepShift)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Exact bit-space bound for `RelativeShiftTable k B`: for every `B ≥ 1`,
`Fintype.card (RelativeShiftTable k B) ≤ 2 ^ (2 * k * B)`. -/
theorem card_relativeShiftTable_le (k B : ℕ) (hB : 1 ≤ B) :
    Fintype.card (RelativeShiftTable k B) ≤ 2 ^ (2 * k * B) := by
  have heq : Fintype.card (RelativeShiftTable k B) =
      2 ^ k * (3 ^ k) ^ (B - 1) := by
    have hcard : Fintype.card (RelativeShiftTable k B) =
        Fintype.card ((Fin k → Bool) × (Fin (B - 1) → Fin k → Shift3)) := by
      exact Fintype.card_congr
        { toFun := fun t => (t.initNeg, t.stepShift)
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard]
    simp [card_shift3]
  rw [heq]
  have h3le4 : (3 : ℕ) ≤ 2 ^ 2 := by decide
  have hpow1 : (3 ^ k) ^ (B - 1) ≤ ((2 ^ 2) ^ k) ^ (B - 1) :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left h3le4 k) (B - 1)
  calc 2 ^ k * (3 ^ k) ^ (B - 1)
      ≤ 2 ^ k * ((2 ^ 2) ^ k) ^ (B - 1) := Nat.mul_le_mul_left _ hpow1
    _ = 2 ^ (k + 2 * k * (B - 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1; ring
    _ ≤ 2 ^ (2 * k * B) := by
        apply Nat.pow_le_pow_right (by omega)
        have : 2 * k * B = 2 * k * (B - 1) + 2 * k := by
          have h1 : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
          conv_lhs => rw [h1]
          ring
        omega

/-- Decode a `RelativeShiftTable k B` into an absolute base block table `ℕ → Fin k → ℤ`. -/
def baseOfShift {k B : ℕ} (δ : RelativeShiftTable k B) : ℕ → Fin k → ℤ
  | 0, r => if δ.initNeg r then -1 else 0
  | j + 1, r =>
    if h : j < B - 1 then
      baseOfShift δ j r + (δ.stepShift ⟨j, h⟩ r).delta
    else
      baseOfShift δ j r

/-- Extract the true `RelativeShiftTable k B` of a `BlockTM` run from initial configuration `c₀`. -/
def trueShiftTable {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ)
    (T b B : ℕ) : RelativeShiftTable k B where
  initNeg r := decide (M.trueBase c₀ T b 0 r = -1)
  stepShift j r :=
    let d := M.trueBase c₀ T b (j.val + 1) r - M.trueBase c₀ T b j.val r
    if d = -1 then .down else if d = 1 then .up else .same

/-- Decoding `trueShiftTable` reproduces `trueBase` verbatim for all phases `j < B`. -/
theorem baseOfShift_trueShiftTable {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b) (hc₀ : ∀ r, c₀.head r = 0)
    (B : ℕ) : ∀ j < B, ∀ r : Fin k,
      baseOfShift (trueShiftTable M c₀ T b B) j r = M.trueBase c₀ T b j r := by
  intro j
  induction j with
  | zero =>
    intro _ r
    simp only [baseOfShift, trueShiftTable]
    rcases M.trueBase_zero_bounds c₀ T hb hc₀ r with h | h <;> simp [h]
  | succ j ih =>
    intro hj r
    have hj' : j < B - 1 := by omega
    have hih := ih (by omega) r
    have hdiff := M.trueBase_step_diff c₀ T hb j r
    dsimp only [baseOfShift]
    split_ifs
    rw [hih]
    dsimp only [trueShiftTable]
    split_ifs with h1 h2
    · simp only [Shift3.delta]; omega
    · simp only [Shift3.delta]; omega
    · simp only [Shift3.delta]; omega

/-- Most recent phase `j' < j` whose window on tape `r` contained spatial block `blk`. -/
def prevTouch {k : ℕ} (base : ℕ → Fin k → ℤ) (j : ℕ) (r : Fin k) (blk : ℤ) : Option ℕ :=
  let S := (Finset.range j).filter fun i => base i r = blk ∨ base i r + 1 = blk
  if h : S.Nonempty then some (S.max' h) else none

/-- If `prevTouch base j r blk = some i`, then `i < j` and `blk ∈ {base i r, base i r + 1}`. -/
theorem prevTouch_some_spec {k : ℕ} (base : ℕ → Fin k → ℤ) {j i : ℕ} {r : Fin k} {blk : ℤ}
    (h : prevTouch base j r blk = some i) :
    i < j ∧ (base i r = blk ∨ base i r + 1 = blk) ∧
    ∀ t, i < t → t < j → base t r ≠ blk ∧ base t r + 1 ≠ blk := by
  dsimp only [prevTouch] at h
  split_ifs at h with hne
  injection h with hi
  subst hi
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  refine ⟨Finset.mem_range.mp hmem.1, hmem.2, ?_⟩
  intro t hit htj
  by_contra hc
  push Not at hc
  have htmem : t ∈ (Finset.range j).filter fun q => base q r = blk ∨ base q r + 1 = blk := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htj, ?_⟩
    by_cases h1 : base t r = blk
    · exact Or.inl h1
    · exact Or.inr (hc h1)
  have hle := Finset.le_max' _ t htmem
  omega

/-- If `prevTouch base j r blk = none`, then no phase `t < j` touched block `blk` on tape `r`. -/
theorem prevTouch_none_spec {k : ℕ} (base : ℕ → Fin k → ℤ) {j : ℕ} {r : Fin k} {blk : ℤ}
    (h : prevTouch base j r blk = none) :
    ∀ t < j, base t r ≠ blk ∧ base t r + 1 ≠ blk := by
  dsimp only [prevTouch] at h
  split_ifs at h with hne
  intro t htj
  by_contra hc
  push Not at hc
  apply hne
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htj, ?_⟩⟩
  by_cases h1 : base t r = blk
  · exact Or.inl h1
  · exact Or.inr (hc h1)

/-- The block computation DAG induced by a `RelativeShiftTable k B`: vertices `Fin B`,
predecessors of phase `j` are `j - 1` (if `j > 0`) together with `prevTouch` for each tape `r`
and each of its two window blocks `base j r` and `base j r + 1`. Maximum in-degree is
`2 * k + 1`. -/
def compDAGOfShift {k B : ℕ} (δ : RelativeShiftTable k B) : BoundedDAG B (2 * k + 1) where
  preds j :=
    let base := baseOfShift δ
    let timePred : Finset (Fin B) :=
      if h : 0 < j.val then {⟨j.val - 1, by omega⟩} else ∅
    let tapePreds : Finset (Fin B) :=
      (Finset.univ : Finset (Fin k × Fin 2)).biUnion fun rs =>
        match h : prevTouch base j.val rs.1 (base j.val rs.1 + (rs.2.val : ℤ)) with
        | none => ∅
        | some i => {⟨i, Nat.lt_trans (prevTouch_some_spec base h).1 j.isLt⟩}
    timePred ∪ tapePreds
  acyclic j u hu := by
    simp only [Finset.mem_union] at hu
    rcases hu with ht | hp
    · split_ifs at ht with hj
      · rw [Finset.mem_singleton] at ht; subst ht; simp; omega
      · simp at ht
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨rs, hrs⟩
      split at hrs
      · simp at hrs
      · rename_i i hi
        rw [Finset.mem_singleton] at hrs; subst hrs
        exact (prevTouch_some_spec (baseOfShift δ) hi).1
  indeg_le j := by
    set timePred : Finset (Fin B) :=
      if h : 0 < j.val then {⟨j.val - 1, by omega⟩} else ∅
    set tapePreds : Finset (Fin B) :=
      (Finset.univ : Finset (Fin k × Fin 2)).biUnion fun rs =>
        match h : prevTouch (baseOfShift δ) j.val rs.1
            (baseOfShift δ j.val rs.1 + (rs.2.val : ℤ)) with
        | none => (∅ : Finset (Fin B))
        | some i => {⟨i, Nat.lt_trans (prevTouch_some_spec (baseOfShift δ) h).1 j.isLt⟩}
    have h1 : timePred.card ≤ 1 := by
      dsimp only [timePred]; split_ifs <;> simp
    have h2 : tapePreds.card ≤ 2 * k := by
      dsimp only [tapePreds]
      calc _ ≤ ∑ rs : Fin k × Fin 2,
              (match h : prevTouch (baseOfShift δ) j.val rs.1
                  (baseOfShift δ j.val rs.1 + (rs.2.val : ℤ)) with
              | none => (∅ : Finset (Fin B))
              | some i =>
                {(⟨i, Nat.lt_trans (prevTouch_some_spec (baseOfShift δ) h).1 j.isLt⟩ : Fin B)}).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _rs : Fin k × Fin 2, 1 := by
            refine Finset.sum_le_sum fun rs _ => ?_
            split <;> simp
        _ = 2 * k := by simp [Nat.mul_comm]
    calc (timePred ∪ tapePreds).card
        ≤ timePred.card + tapePreds.card := Finset.card_union_le _ _
      _ ≤ 1 + 2 * k := Nat.add_le_add h1 h2
      _ = 2 * k + 1 := Nat.add_comm _ _

/-- `j - 1` is a predecessor of `j` in `compDAGOfShift δ` whenever `0 < j.val`. -/
theorem timePred_mem_compDAG {k B : ℕ} (δ : RelativeShiftTable k B) (j : Fin B) (hj : 0 < j.val) :
    (⟨j.val - 1, by omega⟩ : Fin B) ∈ (compDAGOfShift δ).preds j := by
  simp only [compDAGOfShift, Finset.mem_union]
  left
  simp [hj]

/-- If `prevTouch` finds an earlier phase `i`, then `i` is a predecessor of `j` in
`compDAGOfShift δ`. -/
theorem prevTouch_mem_compDAG {k B : ℕ} (δ : RelativeShiftTable k B) (j : Fin B)
    (r : Fin k) (side : Fin 2) {i : ℕ}
    (h : prevTouch (baseOfShift δ) j.val r (baseOfShift δ j.val r + (side.val : ℤ)) = some i) :
    (⟨i, Nat.lt_trans (prevTouch_some_spec (baseOfShift δ) h).1 j.isLt⟩ : Fin B) ∈
      (compDAGOfShift δ).preds j := by
  simp only [compDAGOfShift, Finset.mem_union]
  right
  refine Finset.mem_biUnion.mpr ⟨(r, side), Finset.mem_univ _, ?_⟩
  split
  · rename_i hnone
    rw [h] at hnone; cases hnone
  · rename_i i' hsome
    rw [h] at hsome; injection hsome with hEq; subst hEq
    exact Finset.mem_singleton_self _

/-- Phase summary stored on a pebbled node of `compDAGOfShift δ`: validity flag, final control
state, head offsets inside the `2 * b` window, and `2 * b` tape cells per tape. -/
structure PhaseSummary (k b : ℕ) (Q Γ : Type) where
  -- Whether this phase and all predecessor phases respected the claimed windows.
  valid : Bool
  -- Control state at the end of the phase.
  state : Q
  -- Head offset in `Fin (2 * b)` (i.e. `head r - base j r * b`) at the end of the phase.
  headOff : Fin k → Fin (2 * b)
  -- Tape contents of window `[base j r * b, (base j r + 2) * b)` at the end of the phase.
  cells : Fin k → Fin (2 * b) → Γ

/-- `Fintype` instance on `PhaseSummary k b Q Γ`. -/
instance {k b : ℕ} {Q Γ : Type} [Fintype Q] [Fintype Γ] : Fintype (PhaseSummary k b Q Γ) :=
  Fintype.ofEquiv (Bool × Q × (Fin k → Fin (2 * b)) × (Fin k → Fin (2 * b) → Γ))
    { toFun := fun ⟨v, s, h, c⟩ => ⟨v, s, h, c⟩
      invFun := fun s => (s.valid, s.state, s.headOff, s.cells)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Default fallback `PhaseSummary` (used only as dummy value in `evalAlongMoves`). -/
def dummySummary {k b : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (hb : 0 < b) :
    PhaseSummary k b Q Γ where
  valid := false
  state := M.start
  headOff := fun _ => ⟨0, by omega⟩
  cells := fun _ _ => M.blank

/-- Reconstruct the local starting configuration of phase `j` from predecessor summaries and
the initial configuration `c₀`. -/
def reconstructStartConfig {k b B : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c₀ : TMConfig k Q Γ) (δ : RelativeShiftTable k B) (j : Fin B)
    (predVal : (u : Fin B) → u ∈ (compDAGOfShift δ).preds j → PhaseSummary k b Q Γ) :
    Bool × TMConfig k Q Γ :=
  let base := baseOfShift δ
  let stateAndHeads : Bool × Q × (Fin k → ℤ) :=
    if hj : 0 < j.val then
      let prev := predVal ⟨j.val - 1, by omega⟩ (timePred_mem_compDAG δ j hj)
      (prev.valid, prev.state, fun r => base (j.val - 1) r * (b : ℤ) + (prev.headOff r).val)
    else
      (true, c₀.state, c₀.head)
  let tapeInfo : Fin k → Fin 2 → Bool × (Fin b → Γ) := fun r side =>
    match h : prevTouch base j.val r (base j.val r + (side.val : ℤ)) with
    | none =>
      (true, fun off => c₀.tape r ((base j.val r + (side.val : ℤ)) * (b : ℤ) + (off.val : ℤ)))
    | some i =>
      let hi := prevTouch_some_spec base h
      let prev := predVal ⟨i, Nat.lt_trans hi.1 j.isLt⟩ (prevTouch_mem_compDAG δ j r side h)
      let prevSide : ℕ := if base i r = base j.val r + (side.val : ℤ) then 0 else 1
      (prev.valid, fun off => prev.cells r ⟨prevSide * b + off.val, by
        have hps : prevSide ≤ 1 := by dsimp only [prevSide]; split_ifs <;> omega
        have hoff := off.isLt
        have hmul : prevSide * b ≤ 1 * b := Nat.mul_le_mul_right b hps
        omega⟩)
  let allTapeValid : Bool :=
    decide (∀ r : Fin k, ∀ side : Fin 2, (tapeInfo r side).1 = true)
  let cfg : TMConfig k Q Γ :=
    { state := stateAndHeads.2.1
      head := stateAndHeads.2.2
      tape := fun r p =>
        let off := p - base j.val r * (b : ℤ)
        if h0 : 0 ≤ off ∧ off < (b : ℤ) then
          (tapeInfo r ⟨0, by omega⟩).2 ⟨off.toNat, by omega⟩
        else if h1 : (b : ℤ) ≤ off ∧ off < 2 * (b : ℤ) then
          (tapeInfo r ⟨1, by omega⟩).2 ⟨(off - (b : ℤ)).toNat, by omega⟩
        else
          M.blank }
  (stateAndHeads.1 && allTapeValid, cfg)

/-- Local phase gate on `compDAGOfShift δ`: rebuilds the local `2 * b`-cell window configuration
from predecessor summaries, simulates `M` for `phaseLen T b j` steps, checks that all heads
remain inside their claimed windows at every step `0 ≤ s ≤ phaseLen T b j`, and outputs the
new `PhaseSummary`. -/
def phaseGate {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ)
    (T : ℕ) {b : ℕ} (hb : 0 < b) {B : ℕ} (δ : RelativeShiftTable k B) (j : Fin B)
    (predVal : (u : Fin B) → u ∈ (compDAGOfShift δ).preds j → PhaseSummary k b Q Γ) :
    PhaseSummary k b Q Γ :=
  let base := baseOfShift δ
  let (predsOk, cfg0) := reconstructStartConfig M c₀ δ j predVal
  let len := BlockTM.phaseLen T b j.val
  let headsStay : Bool :=
    decide (∀ s : Fin (len + 1), ∀ r : Fin k,
      BlockTM.inWindow b (base j.val r) ((M.run cfg0 s.val).head r))
  let cfgEnd := M.run cfg0 len
  let ok := predsOk && headsStay
  { valid := ok
    state := cfgEnd.state
    headOff := fun r =>
      let off := cfgEnd.head r - base j.val r * (b : ℤ)
      if h : 0 ≤ off ∧ off < (2 * b : ℕ) then ⟨off.toNat, by omega⟩ else ⟨0, by omega⟩
    cells := fun r off => cfgEnd.tape r (base j.val r * (b : ℤ) + (off.val : ℤ)) }

/-- Semantics predicate asserting that a `PhaseSummary` accurately matches the true run of `M`
at `phaseEnd T b j` on window `base j`. -/
def SummaryMatches {k b : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ) (c₀ : TMConfig k Q Γ)
    (T : ℕ) (base : ℕ → Fin k → ℤ) (j : ℕ) (S : PhaseSummary k b Q Γ) : Prop :=
  let cfg := M.run c₀ (BlockTM.phaseEnd T b j)
  S.state = cfg.state ∧
  (∀ r : Fin k, base j r * (b : ℤ) + (S.headOff r).val = cfg.head r) ∧
  (∀ (r : Fin k) (off : Fin (2 * b)),
    S.cells r off = cfg.tape r (base j r * (b : ℤ) + (off.val : ℤ)))

/-- Helper: if no phase in `(i, j)` touched block `blk` on tape `r` and all phases `t < j`
respected `base`, then every cell in block `blk` at time `phaseStart T b j` equals its value at
time `phaseEnd T b i` (or at time `0` when `i` is absent). -/
private theorem tape_unchanged_since_prevTouch {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b) (base : ℕ → Fin k → ℤ)
    (j : ℕ) (r : Fin k) (blk : ℤ) (p : ℤ) (hp : BlockTM.blockIdx b p = blk)
    (hOK : ∀ t < j, M.PhaseOK c₀ T b base t) :
    ∀ t₀ ≤ j,
      (∀ t, t₀ ≤ t → t < j → base t r ≠ blk ∧ base t r + 1 ≠ blk) →
      (M.run c₀ (BlockTM.phaseStart T b j)).tape r p =
        (M.run c₀ (BlockTM.phaseStart T b t₀)).tape r p := by
  intro t₀ ht₀ hno
  have hle : BlockTM.phaseStart T b t₀ ≤ BlockTM.phaseStart T b j := by
    unfold BlockTM.phaseStart
    have : t₀ * b ≤ j * b := Nat.mul_le_mul_right b ht₀
    omega
  have hrunEq : M.run c₀ (BlockTM.phaseStart T b j) =
      M.run (M.run c₀ (BlockTM.phaseStart T b t₀))
        (BlockTM.phaseStart T b j - BlockTM.phaseStart T b t₀) := by
    rw [← M.run_add, Nat.add_sub_of_le hle]
  rw [hrunEq]
  apply M.tape_run_frame
  intro s hs
  rw [← M.run_add]
  set τ := BlockTM.phaseStart T b t₀ + s
  have hτ_lo : BlockTM.phaseStart T b t₀ ≤ τ := Nat.le_add_right _ _
  have hτ_hi : τ < BlockTM.phaseStart T b j := by omega
  have hτ_lt_T : τ < T := Nat.lt_of_lt_of_le hτ_hi (Nat.min_le_left _ _)
  have hτ_lt_jb : τ < j * b := Nat.lt_of_lt_of_le hτ_hi (Nat.min_le_right _ _)
  have ht0_lt_T : BlockTM.phaseStart T b t₀ < T := Nat.lt_of_le_of_lt hτ_lo hτ_lt_T
  have ht0b_le : t₀ * b ≤ τ := by
    have hst : BlockTM.phaseStart T b t₀ = t₀ * b := by
      unfold BlockTM.phaseStart at ht0_lt_T ⊢; omega
    omega
  set t := τ / b
  set rem := τ % b
  have ht_ge : t₀ ≤ t := (Nat.le_div_iff_mul_le hb).mpr ht0b_le
  have ht_lt : t < j := (Nat.div_lt_iff_lt_mul hb).mpr hτ_lt_jb
  have hdiv : t * b + rem = τ := by
    dsimp only [t, rem]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod τ b
  have hτ_eq : τ = BlockTM.phaseStart T b t + rem := by
    have htb_le : t * b ≤ τ := by omega
    have hstart : BlockTM.phaseStart T b t = t * b := by
      unfold BlockTM.phaseStart; omega
    rw [hstart]
    omega
  have hrem_le : rem ≤ BlockTM.phaseLen T b t := by
    unfold BlockTM.phaseLen
    have h1 : rem < b := Nat.mod_lt τ hb
    omega
  have hwin := hOK t ht_lt r rem hrem_le
  rw [← hτ_eq, BlockTM.inWindow_iff_blockIdx hb] at hwin
  intro hEq
  rw [hEq, hp] at hwin
  have hne := hno t ht_ge ht_lt
  rcases hwin with h | h
  · exact hne.1 h.symm
  · exact hne.2 h.symm

/-- **Master Local-Determinism & Self-Verification Theorem for `phaseGate`:**
For any candidate `RelativeShiftTable k B` and every phase `j < B`, the `dagEval` summary
`S_j = dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ) j` satisfies:
1. `S_j.valid = true ↔ ∀ t ≤ j.val, M.PhaseOK c₀ T b (baseOfShift δ) t`;
2. Whenever `S_j.valid = true`, `SummaryMatches M c₀ T (baseOfShift δ) j.val S_j`. -/
theorem phaseGate_sound_and_complete {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b) {B : ℕ}
    (δ : RelativeShiftTable k B) :
    ∀ j : Fin B,
      let S := dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ) j
      (S.valid = true ↔ ∀ t ≤ j.val, M.PhaseOK c₀ T b (baseOfShift δ) t) ∧
      (S.valid = true → SummaryMatches M c₀ T (baseOfShift δ) j.val S) := by
  intro ⟨jval, hjlt⟩
  induction jval using Nat.strong_induction_on with
  | h j ih =>
    set base := baseOfShift δ
    set f := phaseGate M c₀ T hb δ
    set eval := dagEval (compDAGOfShift δ) f
    set jFin : Fin B := ⟨j, hjlt⟩
    have hEval : eval jFin = phaseGate M c₀ T hb δ jFin (fun u _ => eval u) :=
      dagEval_eq (compDAGOfShift δ) f jFin
    set rc := reconstructStartConfig M c₀ δ jFin (fun u _ => eval u)
    set predsOk := rc.1
    set cfg0 := rc.2
    -- Characterize `predsOk = true ↔ ∀ t < j, M.PhaseOK c₀ T b base t`.
    have hpreds_iff : predsOk = true ↔ ∀ t < j, M.PhaseOK c₀ T b base t := by
      simp only [predsOk, rc, reconstructStartConfig, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hTime, _⟩ t ht
        have hjpos : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
        simp only [jFin, hjpos, dite_true] at hTime
        have hprev := (ih (j - 1) (by omega) (by omega)).1.mp hTime
        exact hprev t (by dsimp only; omega)
      · intro hAll
        refine ⟨?_, ?_⟩
        · by_cases hjpos : 0 < j
          · simp only [jFin, hjpos, dite_true]
            exact (ih (j - 1) (by omega) (by omega)).1.mpr fun t ht =>
              hAll t (by dsimp only at ht; omega)
          · simp [jFin, hjpos]
        · intro r side
          dsimp only [jFin]
          split
          · rfl
          · rename_i i hpt
            have hi := (prevTouch_some_spec base hpt).1
            exact (ih i hi (Nat.lt_trans hi hjlt)).1.mpr fun t ht =>
              hAll t (Nat.lt_of_le_of_lt ht hi)
    -- Whenever all earlier phases `t < j` are OK, `cfg0` agrees with `M.run c₀ (phaseStart T b j)`
    -- on window `inWindow b (base j r)`.
    have hcfg0_agree : (∀ t < j, M.PhaseOK c₀ T b base t) →
        BlockTM.AgreeOn (fun r p => BlockTM.inWindow b (base j r) p)
          (M.run c₀ (BlockTM.phaseStart T b j)) cfg0 := by
      intro hAll
      refine ⟨?_, ?_, ?_⟩
      · -- State agreement
        simp only [cfg0, rc, reconstructStartConfig]
        by_cases hjpos : 0 < j
        · simp only [jFin, hjpos, dite_true]
          have hprevV : (eval ⟨j - 1, by omega⟩).valid = true :=
            (ih (j - 1) (by omega) (by omega)).1.mpr fun t ht =>
              hAll t (by dsimp only at ht; omega)
          have hprevM := (ih (j - 1) (by omega) (by omega)).2 hprevV
          have hstart : BlockTM.phaseStart T b j = BlockTM.phaseEnd T b (j - 1) := by
            have : j = (j - 1) + 1 := (Nat.sub_add_cancel hjpos).symm
            conv_lhs => rw [this]
            rfl
          rw [hstart, hprevM.1]
        · have hj0 : j = 0 := by omega
          subst hj0
          simp [jFin, BlockTM.phaseStart]
      · -- Head agreement
        funext r
        simp only [cfg0, rc, reconstructStartConfig]
        by_cases hjpos : 0 < j
        · simp only [jFin, hjpos, dite_true]
          have hprevV : (eval ⟨j - 1, by omega⟩).valid = true :=
            (ih (j - 1) (by omega) (by omega)).1.mpr fun t ht =>
              hAll t (by dsimp only at ht; omega)
          have hprevM := (ih (j - 1) (by omega) (by omega)).2 hprevV
          have hstart : BlockTM.phaseStart T b j = BlockTM.phaseEnd T b (j - 1) := by
            have : j = (j - 1) + 1 := (Nat.sub_add_cancel hjpos).symm
            conv_lhs => rw [this]
            rfl
          rw [hstart, ← hprevM.2.1 r]
        · have hj0 : j = 0 := by omega
          subst hj0
          simp [jFin, BlockTM.phaseStart]
      · -- Tape agreement inside window `[base j r * b, (base j r + 2) * b)`
        intro r p hp
        have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
        have hwin := hp
        unfold BlockTM.inWindow at hwin
        have hring : (base j r + 2) * (b : ℤ) = base j r * (b : ℤ) + 2 * (b : ℤ) := by ring
        dsimp only [cfg0, rc, reconstructStartConfig, jFin]
        split_ifs with h0 h1
        · have hpblk : BlockTM.blockIdx b p = base j r := by
            unfold BlockTM.blockIdx
            have ha : base j r ≤ p / (b : ℤ) := (Int.le_ediv_iff_mul_le hbZ).mpr (by omega)
            have hc : p / (b : ℤ) < base j r + 1 := (Int.ediv_lt_iff_lt_mul hbZ).mpr (by linarith)
            omega
          split
          · rename_i hpt
            have hno := prevTouch_none_spec base hpt
            have hun := tape_unchanged_since_prevTouch M c₀ T hb base j r (base j r) p hpblk hAll
              0 (Nat.zero_le j) (fun t _ htj => by simpa using hno t htj)
            rw [hun]
            simp only [BlockTM.phaseStart, Nat.zero_mul, Nat.min_eq_right (Nat.zero_le T),
              BlockTM.run_zero, Int.natCast_zero, add_zero]
            congr 1
            omega
          · rename_i i hpt
            have hiSpec := prevTouch_some_spec base hpt
            have hiV : (eval ⟨i, Nat.lt_trans hiSpec.1 hjlt⟩).valid = true :=
              (ih i hiSpec.1 (Nat.lt_trans hiSpec.1 hjlt)).1.mpr fun t ht =>
                hAll t (Nat.lt_of_le_of_lt ht hiSpec.1)
            have hiM := (ih i hiSpec.1 (Nat.lt_trans hiSpec.1 hjlt)).2 hiV
            have hun := tape_unchanged_since_prevTouch M c₀ T hb base j r (base j r) p hpblk hAll
              (i + 1) hiSpec.1 (fun t ht1 ht2 => by simpa using hiSpec.2.2 t (by omega) ht2)
            dsimp only
            rw [hun, BlockTM.phaseStart_succ, hiM.2.2 r]
            congr 1
            dsimp only [base] at h0 hiSpec ⊢
            simp only [Int.natCast_zero, add_zero] at hiSpec ⊢
            split_ifs with heq
            · rw [heq]; push_cast; omega
            · have hplus : baseOfShift δ i r + 1 = baseOfShift δ j r := by
                rcases hiSpec.2.1 with h1 | h2
                · exact absurd h1 heq
                · exact h2
              have : baseOfShift δ i r * (b : ℤ) + (b : ℤ) = baseOfShift δ j r * (b : ℤ) := by
                rw [← hplus]; ring
              push_cast; omega
        · have hpblk : BlockTM.blockIdx b p = base j r + 1 := by
            unfold BlockTM.blockIdx
            have ha : base j r + 1 ≤ p / (b : ℤ) := (Int.le_ediv_iff_mul_le hbZ).mpr (by linarith)
            have hc : p / (b : ℤ) < base j r + 2 := (Int.ediv_lt_iff_lt_mul hbZ).mpr (by linarith)
            omega
          split
          · rename_i hpt
            have hno := prevTouch_none_spec base hpt
            have hun := tape_unchanged_since_prevTouch M c₀ T hb base j r (base j r + 1) p hpblk
              hAll 0 (Nat.zero_le j) (fun t _ htj => by simpa using hno t htj)
            rw [hun]
            simp only [BlockTM.phaseStart, Nat.zero_mul, Nat.min_eq_right (Nat.zero_le T),
              BlockTM.run_zero, Int.natCast_one]
            congr 1
            have : (baseOfShift δ j r + 1) * (b : ℤ) = baseOfShift δ j r * (b : ℤ) + (b : ℤ) := by
              ring
            omega
          · rename_i i hpt
            have hiSpec := prevTouch_some_spec base hpt
            have hiV : (eval ⟨i, Nat.lt_trans hiSpec.1 hjlt⟩).valid = true :=
              (ih i hiSpec.1 (Nat.lt_trans hiSpec.1 hjlt)).1.mpr fun t ht =>
                hAll t (Nat.lt_of_le_of_lt ht hiSpec.1)
            have hiM := (ih i hiSpec.1 (Nat.lt_trans hiSpec.1 hjlt)).2 hiV
            have hun := tape_unchanged_since_prevTouch M c₀ T hb base j r (base j r + 1) p hpblk
              hAll (i + 1) hiSpec.1 (fun t ht1 ht2 => by simpa using hiSpec.2.2 t (by omega) ht2)
            dsimp only
            rw [hun, BlockTM.phaseStart_succ, hiM.2.2 r]
            congr 1
            dsimp only [base] at h1 hiSpec ⊢
            simp only [Int.natCast_one] at hiSpec ⊢
            split_ifs with heq
            · have : baseOfShift δ i r * (b : ℤ) = baseOfShift δ j r * (b : ℤ) + (b : ℤ) := by
                rw [heq]; ring
              push_cast; omega
            · have hplus : baseOfShift δ i r + 1 = baseOfShift δ j r + 1 := by
                rcases hiSpec.2.1 with h1 | h2
                · exact absurd h1 heq
                · exact h2
              have : baseOfShift δ i r = baseOfShift δ j r := by omega
              rw [this]; push_cast; omega
        · exfalso
          apply h1
          constructor
          · by_contra hlt
            push Not at hlt
            exact h0 ⟨by linarith, hlt⟩
          · linarith
    -- Now prove both parts of the theorem for `jFin`.
    have hvalid_iff : (eval jFin).valid = true ↔ ∀ t ≤ j, M.PhaseOK c₀ T b base t := by
      rw [hEval]
      simp only [phaseGate, Bool.and_eq_true, decide_eq_true_eq]
      rw [hpreds_iff]
      constructor
      · rintro ⟨hAll, hStay⟩ t ht
        rcases Nat.lt_or_eq_of_le ht with hlt | hEq
        · exact hAll t hlt
        · rw [hEq]
          intro r s hs
          -- By induction on `s`, `M.run c₀ (phaseStart + s)` agrees with `M.run cfg0 s` on window.
          have hStep : ∀ s' ≤ BlockTM.phaseLen T b j,
              BlockTM.AgreeOn (fun r' p => BlockTM.inWindow b (base j r') p)
                (M.run c₀ (BlockTM.phaseStart T b j + s')) (M.run cfg0 s') := by
            intro s' hs'
            rw [M.run_add]
            have h0 := hcfg0_agree hAll
            -- Symmetric `AgreeOn` to apply `agreeOn_run` from `cfg0` (which we know stays inside).
            have h0sym : BlockTM.AgreeOn (fun r' p => BlockTM.inWindow b (base j r') p)
                cfg0 (M.run c₀ (BlockTM.phaseStart T b j)) :=
              ⟨h0.1.symm, h0.2.1.symm, fun r' p hp => (h0.2.2 r' p hp).symm⟩
            have hrun := M.agreeOn_run h0sym s' fun q hq r' =>
              hStay ⟨q, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hq) hs')⟩ r'
            exact ⟨hrun.1.symm, hrun.2.1.symm, fun r' p hp => (hrun.2.2 r' p hp).symm⟩
          have hag := hStep s hs
          rw [congrFun hag.2.1 r]
          exact hStay ⟨s, Nat.lt_succ_of_le hs⟩ r
      · intro hAll
        have hPrev : ∀ t < j, M.PhaseOK c₀ T b base t := fun t ht => hAll t (Nat.le_of_lt ht)
        refine ⟨hPrev, fun s r => ?_⟩
        have hs' : s.val ≤ BlockTM.phaseLen T b j := Nat.lt_succ_iff.mp s.isLt
        have h0 := hcfg0_agree hPrev
        have hrun := M.agreeOn_run h0 s.val fun q hq r' => by
          rw [← M.run_add]
          exact hAll j le_rfl r' q (le_trans (Nat.le_of_lt hq) hs')
        rw [← congrFun hrun.2.1 r, ← M.run_add]
        exact hAll j le_rfl r s.val hs'
    refine ⟨hvalid_iff, fun hv => ?_⟩
    have hAll := hvalid_iff.mp hv
    have hPrev : ∀ t < j, M.PhaseOK c₀ T b base t := fun t ht => hAll t (Nat.le_of_lt ht)
    have h0 := hcfg0_agree hPrev
    have hrun := M.agreeOn_run h0 (BlockTM.phaseLen T b j) fun q hq r' => by
      rw [← M.run_add]
      exact hAll j le_rfl r' q (Nat.le_of_lt hq)
    rw [← M.run_add, ← BlockTM.phaseEnd_eq_start_add_len] at hrun
    rw [hEval]
    unfold SummaryMatches phaseGate
    dsimp only
    refine ⟨hrun.1.symm, ?_, ?_⟩
    · intro r
      have hhead : (M.run cfg0 (BlockTM.phaseLen T b j)).head r =
          (M.run c₀ (BlockTM.phaseEnd T b j)).head r := (congrFun hrun.2.1 r).symm
      have hwin := hAll j le_rfl r (BlockTM.phaseLen T b j) le_rfl
      rw [← BlockTM.phaseEnd_eq_start_add_len] at hwin
      unfold BlockTM.inWindow at hwin
      have hring : (base j r + 2) * (b : ℤ) = base j r * (b : ℤ) + 2 * (b : ℤ) := by ring
      have hcast : ((2 * b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; rfl
      have hcond : 0 ≤ (M.run cfg0 (BlockTM.phaseLen T b j)).head r - base j r * (b : ℤ) ∧
          (M.run cfg0 (BlockTM.phaseLen T b j)).head r - base j r * (b : ℤ) < (2 * b : ℕ) := by
        rw [hhead, hcast]; constructor <;> linarith
      split_ifs with h
      · dsimp only
        have htoNat : (((M.run cfg0 (BlockTM.phaseLen T b j)).head r - base j r * (b : ℤ)).toNat : ℤ) =
            (M.run cfg0 (BlockTM.phaseLen T b j)).head r - base j r * (b : ℤ) :=
          Int.toNat_of_nonneg hcond.1
        dsimp only [base, cfg0, rc, jFin] at htoNat hhead ⊢
        rw [htoNat, hhead]; omega
      · exact absurd hcond h
    · intro r off
      have hwin : BlockTM.inWindow b (base j r) (base j r * (b : ℤ) + (off.val : ℤ)) := by
        unfold BlockTM.inWindow
        have h0off : (0 : ℤ) ≤ (off.val : ℤ) := Int.natCast_nonneg _
        have hoff : (off.val : ℤ) < 2 * (b : ℤ) := by exact_mod_cast off.isLt
        have hring : (base j r + 2) * (b : ℤ) = base j r * (b : ℤ) + 2 * (b : ℤ) := by ring
        constructor <;> linarith
      exact (hrun.2.2 r _ hwin).symm

/-- Corollary 1: On the true shift table `trueShiftTable`, the final phase `B - 1` evaluates to
`valid = true` and exact state `(M.run c₀ T).state`. -/
theorem phaseGate_trueShift_exact {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b) (hc₀ : ∀ r, c₀.head r = 0)
    {B : ℕ} (hB : 1 ≤ B) (hTB : T ≤ B * b) :
    let δ := trueShiftTable M c₀ T b B
    let S := dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ) ⟨B - 1, by omega⟩
    S.valid = true ∧ S.state = (M.run c₀ T).state := by
  intro δ S
  have hsc := phaseGate_sound_and_complete M c₀ T hb δ ⟨B - 1, by omega⟩
  have hv : S.valid = true := by
    apply hsc.1.mpr
    intro t ht r s hs
    have hbase := baseOfShift_trueShiftTable M c₀ T hb hc₀ B t (by omega) r
    change BlockTM.inWindow b (baseOfShift δ t r) _
    rw [hbase]
    exact M.phaseOK_trueBase c₀ T hb t r s hs
  have hm := hsc.2 hv
  refine ⟨hv, ?_⟩
  rw [hm.1, BlockTM.phaseEnd_last T b B hB hTB]

/-- Corollary 2: For ANY candidate shift table `δ`, if the final phase `B - 1` has `valid = true`,
then its output state equals the exact true state `(M.run c₀ T).state`. -/
theorem phaseGate_valid_implies_true_run {k : ℕ} {Q Γ : Type} (M : BlockTM k Q Γ)
    (c₀ : TMConfig k Q Γ) (T : ℕ) {b : ℕ} (hb : 0 < b) {B : ℕ} (hB : 1 ≤ B) (hTB : T ≤ B * b)
    (δ : RelativeShiftTable k B)
    (hv : (dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ) ⟨B - 1, by omega⟩).valid = true) :
    (dagEval (compDAGOfShift δ) (phaseGate M c₀ T hb δ) ⟨B - 1, by omega⟩).state =
      (M.run c₀ T).state := by
  have hm := (phaseGate_sound_and_complete M c₀ T hb δ ⟨B - 1, by omega⟩).2 hv
  rw [hm.1, BlockTM.phaseEnd_last T b B hB hTB]

end PNP.HPV77ComputationDAGPebbleCore
