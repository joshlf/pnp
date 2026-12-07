/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parallel Maximal Independent Set Core & Fan-In-2 `NC` Circuit Framework

Foundational definitions and invariants for Karp and Wigderson's deterministic parallel Maximal
Independent Set (`MIS`) algorithm (*Journal of the ACM* 32(4):762–773, 1985,
`doi:10.1145/4221.4226`):

1. **Finite Undirected Graphs, Independent Sets, & `MIS` (`Section 1`):**
   - Active induced subgraphs on `U : Finset (Fin n)` over `G : SimpleGraph (Fin n)`:
     active neighborhoods `activeNbhd G U v`, active degrees `activeDeg G U v`, directed edge
     sets `dirEdgeFinset G U`, and undirected edge sets `undirEdgeFinset G U` with exact
     handshaking identity `|dirEdgeFinset G U| = ∑ v ∈ U, activeDeg G U v = 2 * |undirEdgeFinset G U|`.
   - Independent sets (`IsIndep`, `IsIndepOn`) and maximal independent sets (`IsMIS`, `IsMISOn`),
     together with the equivalence `isMIS_iff_maximal_indep` between domination and inclusion
     maximality.

2. **Parallel Round-Removal Invariant (`Section 2`):**
   - Closed neighborhood `closedNbhdOn G U I` and residual vertex set `removeClosedNbhd G U I`.
   - Exact edge-accounting identity `dirEdgeFinset_removeClosedNbhd_card` splitting active directed
     edges into residual edges and removed edges `removedDirEdges G U I`.
   - Core parallel induction invariant `isMISOn_union_of_removeClosedNbhd` and
     `isMIS_union_of_removeClosedNbhd`: any independent set `I₀` union an `MIS` of the residual
     graph `G[U \ (I₀ ∪ N_U(I₀))]` is an `MIS` of `G[U]`.

3. **Fan-In-2 De Morgan Boolean Circuits & `NC` Depth/Size Primitives (`Section 3`):**
   - Explicit fan-in-2 De Morgan Boolean circuits (`KW85BoolGate`, `BoolCircuitBuilder`,
     `MultiOutBoolCircuit`) and `InNC` / `InNC2` complexity predicates.
   - Balanced `emitAndTree` / `emitOrTree` (`O(log L)` depth), constant-depth `3`-to-`2` and
     `4`-to-`2` redundant-binary adders (`emitAdd3To2`, `emitAdd4To2`), `O(log K + b)`-depth
     population counting (`emitPopcount`), and `O(b)`-depth binary comparators (`emitBitVecLt`,
     `emitBitVecEq`, `emitBitVecEqConst`) with exact semantic, depth, and size proofs.

## References

- Richard M. Karp and Avi Wigderson (1985), *"A fast parallel algorithm for the maximal independent
  set problem"*, *Journal of the ACM* 32(4):762–773 (`doi:10.1145/4221.4226`; preliminary version:
  *STOC 1984*).
- Michael Luby (1986), *"A simple parallel algorithm for the maximal independent set problem"*,
  *SIAM Journal on Computing* 15(4):1036–1048 (`doi:10.1137/0215074`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace PNP.KW85ParallelMISCore

/-! ## Section 1: Finite Undirected Graphs, Independent Sets, & Maximal Independent Sets -/

/-- Active neighborhood of vertex `v` inside the active vertex set `U` of graph `G`. -/
def activeNbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  U.filter (fun u => G.Adj v u)

/-- Active degree of vertex `v` inside the active vertex set `U` of graph `G`. -/
def activeDeg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) : Nat :=
  (activeNbhd G U v).card

/-- Membership characterization for `activeNbhd G U v`. -/
theorem mem_activeNbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v u : Fin n) :
    u ∈ activeNbhd G U v ↔ u ∈ U ∧ G.Adj v u := by
  simp [activeNbhd]

/-- Every active neighborhood is a subset of `U`. -/
theorem activeNbhd_subset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) :
    activeNbhd G U v ⊆ U :=
  Finset.filter_subset _ U

/-- A vertex never lies in its own active neighborhood. -/
theorem not_mem_activeNbhd_self {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) :
    v ∉ activeNbhd G U v := by
  simp [activeNbhd]

/-- Active degree is bounded by `|U|`. -/
theorem activeDeg_le_card {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) :
    activeDeg G U v ≤ U.card :=
  Finset.card_le_card (activeNbhd_subset G U v)

/-- Active degree is bounded by `n` (in fact strictly less than `n` whenever `n ≥ 1`). -/
theorem activeDeg_le_n {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) :
    activeDeg G U v ≤ n := by
  calc
    activeDeg G U v ≤ U.card := activeDeg_le_card G U v
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ U)
    _ = n := by simp

/-- Active degree is strictly less than `n` whenever `n ≥ 1`. -/
theorem activeDeg_lt_n {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) :
    activeDeg G U v < n := by
  have hsub : activeNbhd G U v ⊆ (Finset.univ : Finset (Fin n)).erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    intro hEq
    subst hEq
    exact not_mem_activeNbhd_self G U u hu
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  change (activeNbhd G U v).card < n
  omega

/-- Directed active edge set `{(u, v) ∈ U × U | G.Adj u v}`. -/
def dirEdgeFinset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (U ×ˢ U).filter (fun e => G.Adj e.1 e.2)

/-- Undirected active edge set represented canonically by ordered pairs `u < v`. -/
def undirEdgeFinset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (U ×ˢ U).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

/-- Membership characterization for `dirEdgeFinset G U`. -/
theorem mem_dirEdgeFinset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (e : Fin n × Fin n) :
    e ∈ dirEdgeFinset G U ↔ e.1 ∈ U ∧ e.2 ∈ U ∧ G.Adj e.1 e.2 := by
  simp [dirEdgeFinset, Finset.mem_product, and_assoc]

/-- Symmetry of `dirEdgeFinset G U` under swapping endpoints. -/
theorem swap_mem_dirEdgeFinset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) {u v : Fin n} (h : (u, v) ∈ dirEdgeFinset G U) :
    (v, u) ∈ dirEdgeFinset G U := by
  rw [mem_dirEdgeFinset] at h ⊢
  exact ⟨h.2.1, h.1, G.symm.symm _ _ h.2.2⟩

/-- Handshaking identity: the number of active directed edges equals the sum of active degrees. -/
theorem dirEdgeFinset_card_eq_sum_deg {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    (dirEdgeFinset G U).card = ∑ v ∈ U, activeDeg G U v := by
  have hEq : dirEdgeFinset G U = (U.sigma (fun v => activeNbhd G U v)).map
      ⟨fun p => (p.1, p.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ := by
    ext ⟨u, v⟩
    simp only [dirEdgeFinset, activeNbhd, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Finset.mem_sigma, Sigma.exists]
    constructor
    · intro ⟨⟨hu, hv⟩, hadj⟩
      exact ⟨u, v, ⟨hu, hv, hadj⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hadj⟩, hEq⟩
      cases hEq
      exact ⟨⟨ha, hb⟩, hadj⟩
  rw [hEq, Finset.card_map, Finset.card_sigma]
  rfl

/-- Exact factor-of-2 relation between directed and undirected active edges. -/
theorem dirEdgeFinset_card_eq_two_mul_undir {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) :
    (dirEdgeFinset G U).card = 2 * (undirEdgeFinset G U).card := by
  let revEdges := (U ×ˢ U).filter (fun e => e.2 < e.1 ∧ G.Adj e.1 e.2)
  have hdisj : Disjoint (undirEdgeFinset G U) revEdges := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [undirEdgeFinset, revEdges, Finset.mem_filter] at he1 he2
    exact lt_asymm he1.2.1 he2.2.1
  have hunion : dirEdgeFinset G U = undirEdgeFinset G U ∪ revEdges := by
    ext ⟨u, v⟩
    simp only [dirEdgeFinset, undirEdgeFinset, revEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · intro ⟨hmem, hadj⟩
      have hne : u ≠ v := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hmem, hlt, hadj⟩
      · exact Or.inr ⟨hmem, hgt, hadj⟩
    · rintro (⟨hmem, _, hadj⟩ | ⟨hmem, _, hadj⟩) <;> exact ⟨hmem, hadj⟩
  have hrevCard : revEdges.card = (undirEdgeFinset G U).card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [revEdges, undirEdgeFinset, Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, he.2.1, G.symm.symm _ _ he.2.2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨u, v⟩ he
      refine ⟨(v, u), ?_, rfl⟩
      simp only [revEdges, undirEdgeFinset, Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, he.2.1, G.symm.symm _ _ he.2.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hrevCard, two_mul]

/-- The number of active directed edges is at most `n * n`. -/
theorem dirEdgeFinset_card_le_sq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    (dirEdgeFinset G U).card ≤ n * n := by
  calc
    (dirEdgeFinset G U).card ≤ (U ×ˢ U).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = U.card * U.card := Finset.card_product U U
    _ ≤ n * n := by
      have hU : U.card ≤ n := by
        calc
          U.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ U)
          _ = n := by simp
      exact Nat.mul_le_mul hU hU

/-- An independent set of `G` contains no adjacent pair of vertices. -/
def IsIndep {n : Nat} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v

/-- An independent set contained inside the active vertex set `U`. -/
def IsIndepOn {n : Nat} (G : SimpleGraph (Fin n)) (U I : Finset (Fin n)) : Prop :=
  I ⊆ U ∧ IsIndep G I

/-- A maximal independent set (`MIS`) of `G`: independent and dominating every vertex. -/
def IsMIS {n : Nat} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  IsIndep G I ∧ ∀ v : Fin n, v ∈ I ∨ ∃ u ∈ I, G.Adj u v

/-- A maximal independent set of the induced subgraph `G[U]`. -/
def IsMISOn {n : Nat} (G : SimpleGraph (Fin n)) (U I : Finset (Fin n)) : Prop :=
  IsIndepOn G U I ∧ ∀ v ∈ U, v ∈ I ∨ ∃ u ∈ I, G.Adj u v

/-- `IsIndep G I` is decidable for finite graphs. -/
instance instDecidableIsIndep {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : Decidable (IsIndep G I) := by
  unfold IsIndep
  infer_instance

/-- `IsMIS G I` is decidable for finite graphs. -/
instance instDecidableIsMIS {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : Decidable (IsMIS G I) := by
  unfold IsMIS
  infer_instance

/-- `IsMISOn G Finset.univ I` is equivalent to `IsMIS G I`. -/
theorem isMISOn_univ_iff {n : Nat} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    IsMISOn G Finset.univ I ↔ IsMIS G I := by
  constructor
  · intro ⟨⟨_, hind⟩, hdom⟩
    exact ⟨hind, fun v => hdom v (Finset.mem_univ v)⟩
  · intro ⟨hind, hdom⟩
    exact ⟨⟨Finset.subset_univ I, hind⟩, fun v _ => hdom v⟩

/-- Domination-based `IsMIS` is equivalent to inclusion-maximal independence. -/
theorem isMIS_iff_maximal_indep {n : Nat} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    IsMIS G I ↔ IsIndep G I ∧ ∀ J : Finset (Fin n), IsIndep G J → I ⊆ J → J = I := by
  constructor
  · intro ⟨hind, hdom⟩
    refine ⟨hind, fun J hJ hsub => Finset.Subset.antisymm ?_ hsub⟩
    intro v hvJ
    rcases hdom v with hvI | ⟨u, huI, hadj⟩
    · exact hvI
    · exact False.elim (hJ u (hsub huI) v hvJ hadj)
  · intro ⟨hind, hmax⟩
    refine ⟨hind, fun v => ?_⟩
    by_cases hv : v ∈ I
    · exact Or.inl hv
    · right
      by_contra hno
      push Not at hno
      have hIns : IsIndep G (insert v I) := by
        intro a ha b hb
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact G.loopless.irrefl _
        · exact fun hadj => hno b hb (G.symm.symm _ _ hadj)
        · exact fun hadj => hno a ha hadj
        · exact hind a ha b hb
      have hEq : insert v I = I := hmax (insert v I) hIns (Finset.subset_insert v I)
      have hvI : v ∈ I := by
        rw [← hEq]
        exact Finset.mem_insert_self v I
      exact hv hvI

/-- If the induced subgraph `G[U]` has no edges, then `U` itself is an `MIS` of `G[U]`. -/
theorem isMISOn_of_dirEdgeFinset_empty {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hempty : (dirEdgeFinset G U).card = 0) :
    IsMISOn G U U := by
  have hE : dirEdgeFinset G U = ∅ := Finset.card_eq_zero.mp hempty
  refine ⟨⟨Finset.Subset.rfl, fun u hu v hv hadj => ?_⟩, fun v hv => Or.inl hv⟩
  have hmem : (u, v) ∈ dirEdgeFinset G U := (mem_dirEdgeFinset G U (u, v)).mpr ⟨hu, hv, hadj⟩
  rw [hE] at hmem
  exact Finset.notMem_empty _ hmem

/-! ## Section 2: Parallel Round-Removal Invariant -/

/-- Closed neighborhood of `I` inside the active vertex set `U`: `I ∪ N_U(I)`. -/
def closedNbhdOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U I : Finset (Fin n)) : Finset (Fin n) :=
  I ∪ U.filter (fun v => ∃ u ∈ I, G.Adj u v)

/-- Residual active vertex set after removing `I` and all its active neighbors `N_U(I)`. -/
def removeClosedNbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U I : Finset (Fin n)) : Finset (Fin n) :=
  U \ closedNbhdOn G U I

/-- Active directed edges incident to `closedNbhdOn G U I` (deleted in this round). -/
def removedDirEdges {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (dirEdgeFinset G U).filter (fun e => e.1 ∈ closedNbhdOn G U I ∨ e.2 ∈ closedNbhdOn G U I)

/-- Membership characterization for `closedNbhdOn G U I`. -/
theorem mem_closedNbhdOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U I : Finset (Fin n)) (v : Fin n) :
    v ∈ closedNbhdOn G U I ↔ v ∈ I ∨ (v ∈ U ∧ ∃ u ∈ I, G.Adj u v) := by
  simp [closedNbhdOn]

/-- Membership characterization for `removeClosedNbhd G U I`. -/
theorem mem_removeClosedNbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U I : Finset (Fin n)) (v : Fin n) :
    v ∈ removeClosedNbhd G U I ↔ v ∈ U ∧ v ∉ I ∧ ∀ u ∈ I, ¬G.Adj u v := by
  simp only [removeClosedNbhd, Finset.mem_sdiff, mem_closedNbhdOn]
  constructor
  · rintro ⟨hvU, hnot⟩
    refine ⟨hvU, fun hvI => hnot (Or.inl hvI), fun u huI hadj => hnot (Or.inr ⟨hvU, u, huI, hadj⟩)⟩
  · rintro ⟨hvU, hvNotI, hnoAdj⟩
    refine ⟨hvU, ?_⟩
    rintro (hvI | ⟨_, u, huI, hadj⟩)
    · exact hvNotI hvI
    · exact hnoAdj u huI hadj

/-- `removeClosedNbhd G U I` is always a subset of `U`. -/
theorem removeClosedNbhd_subset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U I : Finset (Fin n)) :
    removeClosedNbhd G U I ⊆ U :=
  Finset.sdiff_subset

/-- Exact edge-deletion conservation law: residual directed edges plus removed directed edges
equal the active directed edges before the round. -/
theorem dirEdgeFinset_removeClosedNbhd_card {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U I : Finset (Fin n)) :
    (dirEdgeFinset G (removeClosedNbhd G U I)).card + (removedDirEdges G U I).card =
      (dirEdgeFinset G U).card := by
  have hkeep : dirEdgeFinset G (removeClosedNbhd G U I) =
      (dirEdgeFinset G U).filter
        (fun e => ¬(e.1 ∈ closedNbhdOn G U I ∨ e.2 ∈ closedNbhdOn G U I)) := by
    ext ⟨u, v⟩
    simp only [dirEdgeFinset, removeClosedNbhd, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff, not_or]
    tauto
  rw [hkeep, removedDirEdges]
  have hdisj : Disjoint
      ((dirEdgeFinset G U).filter
        (fun e => ¬(e.1 ∈ closedNbhdOn G U I ∨ e.2 ∈ closedNbhdOn G U I)))
      ((dirEdgeFinset G U).filter
        (fun e => e.1 ∈ closedNbhdOn G U I ∨ e.2 ∈ closedNbhdOn G U I)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

/-- Parallel round-removal invariant on an active subgraph `G[U]`: if `I₀` is an independent set
inside `U` and `I_rest` is an `MIS` of `G[U \ (I₀ ∪ N_U(I₀))]`, then `I₀ ∪ I_rest` is an `MIS`
of `G[U]`. -/
theorem isMISOn_union_of_removeClosedNbhd {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U I₀ I_rest : Finset (Fin n))
    (hI₀ : IsIndepOn G U I₀)
    (hRest : IsMISOn G (removeClosedNbhd G U I₀) I_rest) :
    IsMISOn G U (I₀ ∪ I_rest) := by
  rcases hI₀ with ⟨hI₀sub, hI₀ind⟩
  rcases hRest with ⟨⟨hRsub, hRind⟩, hRdom⟩
  refine ⟨⟨Finset.union_subset hI₀sub (hRsub.trans (removeClosedNbhd_subset G U I₀)), ?_⟩, ?_⟩
  · intro u hu v hv
    simp only [Finset.mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hI₀ind u hu v hv
    · have hvRem := (mem_removeClosedNbhd G U I₀ v).mp (hRsub hv)
      exact hvRem.2.2 u hu
    · have huRem := (mem_removeClosedNbhd G U I₀ u).mp (hRsub hu)
      exact fun hadj => huRem.2.2 v hv (G.symm.symm _ _ hadj)
    · exact hRind u hu v hv
  · intro v hvU
    by_cases hvClosed : v ∈ closedNbhdOn G U I₀
    · rcases (mem_closedNbhdOn G U I₀ v).mp hvClosed with hvI₀ | ⟨_, u, huI₀, hadj⟩
      · exact Or.inl (Finset.mem_union_left I_rest hvI₀)
      · exact Or.inr ⟨u, Finset.mem_union_left I_rest huI₀, hadj⟩
    · have hvRem : v ∈ removeClosedNbhd G U I₀ := Finset.mem_sdiff.mpr ⟨hvU, hvClosed⟩
      rcases hRdom v hvRem with hvR | ⟨u, huR, hadj⟩
      · exact Or.inl (Finset.mem_union_right I₀ hvR)
      · exact Or.inr ⟨u, Finset.mem_union_right I₀ huR, hadj⟩

/-- Global parallel round-removal invariant on `G`: if `I₀` is any independent set of `G` and
`I_rest` is an `MIS` of `G \ (I₀ ∪ N(I₀))`, then `I₀ ∪ I_rest` is an `MIS` of `G`. -/
theorem isMIS_union_of_removeClosedNbhd {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (I₀ I_rest : Finset (Fin n))
    (hI₀ : IsIndep G I₀)
    (hRest : IsMISOn G (removeClosedNbhd G Finset.univ I₀) I_rest) :
    IsMIS G (I₀ ∪ I_rest) :=
  (isMISOn_univ_iff G (I₀ ∪ I_rest)).mp
    (isMISOn_union_of_removeClosedNbhd G Finset.univ I₀ I_rest ⟨Finset.subset_univ I₀, hI₀⟩ hRest)

/-! ## Section 3: Fan-In-2 De Morgan Boolean Circuits & `NC` Parallel Depth Framework -/

/-- Fan-in-2 De Morgan Boolean circuit gate over `V` Boolean inputs. -/
inductive KW85BoolGate (V : Nat) : Type where
  | const (b : Bool)
  | input (i : Fin V)
  | not (i : Nat)
  | and (i j : Nat)
  | or (i j : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a single `KW85BoolGate` against input assignment `x` and prior wire values `vals`. -/
def evalKW85Gate {V : Nat} (x : Fin V → Bool) (vals : List Bool) : KW85BoolGate V → Bool
  | .const b => b
  | .input i => x i
  | .not i => !(vals.getD i false)
  | .and i j => vals.getD i false && vals.getD j false
  | .or i j => vals.getD i false || vals.getD j false

/-- Accumulate wire values across a `KW85BoolGate` list. -/
def evalKW85Gates {V : Nat} (x : Fin V → Bool) (vals : List Bool) :
    List (KW85BoolGate V) → List Bool
  | [] => vals
  | g :: gs => evalKW85Gates x (vals ++ [evalKW85Gate x vals g]) gs

/-- Syntactic gate depth of a single `KW85BoolGate` given prior wire depths `ds`. -/
def evalKW85GateDepth {V : Nat} (ds : List Nat) : KW85BoolGate V → Nat
  | .const _ => 0
  | .input _ => 0
  | .not i => ds.getD i 0 + 1
  | .and i j => max (ds.getD i 0) (ds.getD j 0) + 1
  | .or i j => max (ds.getD i 0) (ds.getD j 0) + 1

/-- Accumulate syntactic gate depths across a `KW85BoolGate` list. -/
def evalKW85GateDepths {V : Nat} (ds : List Nat) : List (KW85BoolGate V) → List Nat
  | [] => ds
  | g :: gs => evalKW85GateDepths (ds ++ [evalKW85GateDepth ds g]) gs

/-- Multi-output fan-in-2 De Morgan Boolean DAG circuit over `V` inputs and `M` outputs. -/
structure MultiOutBoolCircuit (V M : Nat) : Type where
  gates : List (KW85BoolGate V)
  outs : Fin M → Nat

/-- Positive syntactic gate count `gates.length + 1` of a `MultiOutBoolCircuit`. -/
def MultiOutBoolCircuit.size {V M : Nat} (C : MultiOutBoolCircuit V M) : Nat :=
  C.gates.length + 1

/-- Maximum syntactic depth across all `M` output wires of `C`. -/
def MultiOutBoolCircuit.depth {V M : Nat} (C : MultiOutBoolCircuit V M) : Nat :=
  let ds := evalKW85GateDepths [] C.gates
  (Finset.univ : Finset (Fin M)).sup (fun j => ds.getD (C.outs j) 0)

/-- Boolean evaluation of output `j : Fin M` of `C` on input `x : Fin V → Bool`. -/
def MultiOutBoolCircuit.eval {V M : Nat} (C : MultiOutBoolCircuit V M)
    (x : Fin V → Bool) (j : Fin M) : Bool :=
  (evalKW85Gates x [] C.gates).getD (C.outs j) false

/-- Membership of a family of multi-output Boolean functions `f n : (Fin (V n) → Bool) → Fin (M n) → Bool`
in deterministic `NC^k`: fan-in-2 Boolean circuits of depth `O((log n)^k)` and polynomial size. -/
def InNC (k : Nat) (V M : Nat → Nat)
    (f : ∀ n, (Fin (V n) → Bool) → Fin (M n) → Bool) : Prop :=
  ∃ (C_d C_s e : Nat) (circ : ∀ n, MultiOutBoolCircuit (V n) (M n)),
    ∀ n,
      (circ n).depth ≤ C_d * (Nat.log2 n + 1) ^ k ∧
      (circ n).size ≤ C_s * (n + 1) ^ e ∧
      ∀ (x : Fin (V n) → Bool) (j : Fin (M n)), (circ n).eval x j = f n x j

/-- Membership in `NC²` (`O(log² n)` depth, `poly(n)` size). -/
abbrev InNC2 (V M : Nat → Nat)
    (f : ∀ n, (Fin (V n) → Bool) → Fin (M n) → Bool) : Prop :=
  InNC 2 V M f

/-- Append-only builder for constructing fan-in-2 Boolean circuits with compositional proofs. -/
structure BoolCircuitBuilder (V : Nat) : Type where
  gates : List (KW85BoolGate V)

/-- Empty circuit builder. -/
def BoolCircuitBuilder.empty (V : Nat) : BoolCircuitBuilder V := ⟨[]⟩

/-- Number of gates currently emitted in builder `b`. -/
def BoolCircuitBuilder.size {V : Nat} (b : BoolCircuitBuilder V) : Nat :=
  b.gates.length

/-- Evaluate wire `w` of builder `b` on input `x`. -/
def BoolCircuitBuilder.evalWire {V : Nat} (b : BoolCircuitBuilder V)
    (x : Fin V → Bool) (w : Nat) : Bool :=
  (evalKW85Gates x [] b.gates).getD w false

/-- Syntactic depth of wire `w` in builder `b`. -/
def BoolCircuitBuilder.wireDepth {V : Nat} (b : BoolCircuitBuilder V) (w : Nat) : Nat :=
  (evalKW85GateDepths [] b.gates).getD w 0

/-- Append a single gate `g` to builder `b`, returning the updated builder and new wire index. -/
def BoolCircuitBuilder.emit {V : Nat} (b : BoolCircuitBuilder V) (g : KW85BoolGate V) :
    BoolCircuitBuilder V × Nat :=
  (⟨b.gates ++ [g]⟩, b.gates.length)

/-- Prefix relation between two circuit builders: `b₂` extends `b₁` solely by appending gates. -/
def IsPrefix {V : Nat} (b₁ b₂ : BoolCircuitBuilder V) : Prop :=
  ∃ gs : List (KW85BoolGate V), b₂.gates = b₁.gates ++ gs

/-- Validity and depth bound for wire `w` in builder `b`. -/
structure WireBounded {V : Nat} (b : BoolCircuitBuilder V) (D w : Nat) : Prop where
  lt_size : w < b.size
  depth_le : b.wireDepth w ≤ D

private theorem evalKW85Gates_append {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs₁ gs₂ : List (KW85BoolGate V)) :
    evalKW85Gates x vals (gs₁ ++ gs₂) = evalKW85Gates x (evalKW85Gates x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => exact ih (vals ++ [evalKW85Gate x vals g])

private theorem evalKW85Gates_length {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs : List (KW85BoolGate V)) :
    (evalKW85Gates x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
    rw [evalKW85Gates, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private theorem evalKW85Gates_prefix_getD {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs : List (KW85BoolGate V)) (i : Nat) (hi : i < vals.length) :
    (evalKW85Gates x vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
    have hi' : i < (vals ++ [evalKW85Gate x vals g]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [evalKW85Gates, ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalKW85GateDepths_append {V : Nat} (ds : List Nat)
    (gs₁ gs₂ : List (KW85BoolGate V)) :
    evalKW85GateDepths ds (gs₁ ++ gs₂) = evalKW85GateDepths (evalKW85GateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => exact ih (ds ++ [evalKW85GateDepth ds g])

private theorem evalKW85GateDepths_length {V : Nat} (ds : List Nat) (gs : List (KW85BoolGate V)) :
    (evalKW85GateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
    rw [evalKW85GateDepths, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

private theorem evalKW85GateDepths_prefix_getD {V : Nat} (ds : List Nat)
    (gs : List (KW85BoolGate V)) (i : Nat) (hi : i < ds.length) :
    (evalKW85GateDepths ds gs).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
    have hi' : i < (ds ++ [evalKW85GateDepth ds g]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [evalKW85GateDepths, ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Reflexivity of `IsPrefix`. -/
theorem IsPrefix.refl {V : Nat} (b : BoolCircuitBuilder V) : IsPrefix b b :=
  ⟨[], by simp⟩

/-- Transitivity of `IsPrefix`. -/
theorem IsPrefix.trans {V : Nat} {b₁ b₂ b₃ : BoolCircuitBuilder V}
    (h₁₂ : IsPrefix b₁ b₂) (h₂₃ : IsPrefix b₂ b₃) : IsPrefix b₁ b₃ := by
  rcases h₁₂ with ⟨gs₁, h1⟩
  rcases h₂₃ with ⟨gs₂, h2⟩
  exact ⟨gs₁ ++ gs₂, by rw [h2, h1, List.append_assoc]⟩

/-- Prefix extensions do not decrease builder size. -/
theorem IsPrefix.size_le {V : Nat} {b₁ b₂ : BoolCircuitBuilder V}
    (h : IsPrefix b₁ b₂) : b₁.size ≤ b₂.size := by
  rcases h with ⟨gs, hEq⟩
  simp only [BoolCircuitBuilder.size, hEq, List.length_append]
  omega

/-- Wire values are invariant under prefix extension. -/
theorem evalWire_of_isPrefix {V : Nat} {b₁ b₂ : BoolCircuitBuilder V}
    (h : IsPrefix b₁ b₂) (x : Fin V → Bool) {w : Nat} (hw : w < b₁.size) :
    b₂.evalWire x w = b₁.evalWire x w := by
  rcases h with ⟨gs, hEq⟩
  simp only [BoolCircuitBuilder.evalWire, hEq, evalKW85Gates_append]
  have hlen : w < (evalKW85Gates x [] b₁.gates).length := by
    rw [evalKW85Gates_length]; simpa [BoolCircuitBuilder.size] using hw
  exact evalKW85Gates_prefix_getD x _ gs w hlen

/-- Wire depths are invariant under prefix extension. -/
theorem wireDepth_of_isPrefix {V : Nat} {b₁ b₂ : BoolCircuitBuilder V}
    (h : IsPrefix b₁ b₂) {w : Nat} (hw : w < b₁.size) :
    b₂.wireDepth w = b₁.wireDepth w := by
  rcases h with ⟨gs, hEq⟩
  simp only [BoolCircuitBuilder.wireDepth, hEq, evalKW85GateDepths_append]
  have hlen : w < (evalKW85GateDepths [] b₁.gates).length := by
    rw [evalKW85GateDepths_length]; simpa [BoolCircuitBuilder.size] using hw
  exact evalKW85GateDepths_prefix_getD _ gs w hlen

/-- `WireBounded` is monotone under prefix extension and depth weakening. -/
theorem WireBounded.mono {V : Nat} {b₁ b₂ : BoolCircuitBuilder V} {D₁ D₂ w : Nat}
    (h : IsPrefix b₁ b₂) (hD : D₁ ≤ D₂) (hw : WireBounded b₁ D₁ w) :
    WireBounded b₂ D₂ w :=
  ⟨Nat.lt_of_lt_of_le hw.lt_size h.size_le, by
    rw [wireDepth_of_isPrefix h hw.lt_size]; exact Nat.le_trans hw.depth_le hD⟩

/-- Emitting a gate produces a prefix extension. -/
theorem emit_isPrefix {V : Nat} (b : BoolCircuitBuilder V) (g : KW85BoolGate V) :
    IsPrefix b (b.emit g).1 :=
  ⟨[g], rfl⟩

/-- Emitting a gate increments builder size by `1`. -/
theorem emit_size {V : Nat} (b : BoolCircuitBuilder V) (g : KW85BoolGate V) :
    (b.emit g).1.size = b.size + 1 := by
  simp [BoolCircuitBuilder.emit, BoolCircuitBuilder.size]

/-- The newly emitted wire index is strictly less than the new builder size. -/
theorem emit_wire_lt {V : Nat} (b : BoolCircuitBuilder V) (g : KW85BoolGate V) :
    (b.emit g).2 < (b.emit g).1.size := by
  simp [BoolCircuitBuilder.emit, BoolCircuitBuilder.size]

/-- Exact evaluation of the newly emitted gate wire. -/
theorem emit_evalWire {V : Nat} (b : BoolCircuitBuilder V) (g : KW85BoolGate V)
    (x : Fin V → Bool) :
    (b.emit g).1.evalWire x (b.emit g).2 =
      evalKW85Gate x (evalKW85Gates x [] b.gates) g := by
  simp only [BoolCircuitBuilder.emit, BoolCircuitBuilder.evalWire, evalKW85Gates_append,
    evalKW85Gates]
  have hlen : (evalKW85Gates x [] b.gates).length = b.gates.length := by
    rw [evalKW85Gates_length]; simp
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right (le_refl _)]
  simp

/-- Exact syntactic depth of the newly emitted gate wire. -/
theorem emit_wireDepth {V : Nat} (b : BoolCircuitBuilder V) (g : KW85BoolGate V) :
    (b.emit g).1.wireDepth (b.emit g).2 =
      evalKW85GateDepth (evalKW85GateDepths [] b.gates) g := by
  simp only [BoolCircuitBuilder.emit, BoolCircuitBuilder.wireDepth, evalKW85GateDepths_append,
    evalKW85GateDepths]
  have hlen : (evalKW85GateDepths [] b.gates).length = b.gates.length := by
    rw [evalKW85GateDepths_length]; simp
  simp only [List.getD_eq_getElem?_getD]
  rw [← hlen, List.getElem?_append_right (le_refl _)]
  simp

/-- Specification of emitting a constant gate. -/
theorem emit_const_spec {V : Nat} (b : BoolCircuitBuilder V) (c : Bool) (D : Nat) :
    let r := b.emit (.const c)
    IsPrefix b r.1 ∧ r.1.size = b.size + 1 ∧ WireBounded r.1 D r.2 ∧
      ∀ x, r.1.evalWire x r.2 = c := by
  refine ⟨emit_isPrefix b _, emit_size b _, ⟨emit_wire_lt b _, ?_⟩, fun x => ?_⟩
  · rw [emit_wireDepth]; simp [evalKW85GateDepth]
  · rw [emit_evalWire]; rfl

/-- Specification of emitting an input wire gate. -/
theorem emit_input_spec {V : Nat} (b : BoolCircuitBuilder V) (i : Fin V) (D : Nat) :
    let r := b.emit (.input i)
    IsPrefix b r.1 ∧ r.1.size = b.size + 1 ∧ WireBounded r.1 D r.2 ∧
      ∀ x, r.1.evalWire x r.2 = x i := by
  refine ⟨emit_isPrefix b _, emit_size b _, ⟨emit_wire_lt b _, ?_⟩, fun x => ?_⟩
  · rw [emit_wireDepth]; simp [evalKW85GateDepth]
  · rw [emit_evalWire]; rfl

/-- Specification of emitting a `not` gate. -/
theorem emit_not_spec {V : Nat} (b : BoolCircuitBuilder V) {D w : Nat}
    (hw : WireBounded b D w) :
    let r := b.emit (.not w)
    IsPrefix b r.1 ∧ r.1.size = b.size + 1 ∧ WireBounded r.1 (D + 1) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = !(b.evalWire x w) := by
  refine ⟨emit_isPrefix b _, emit_size b _, ⟨emit_wire_lt b _, ?_⟩, fun x => ?_⟩
  · rw [emit_wireDepth]; simp only [evalKW85GateDepth]; exact Nat.add_le_add_right hw.depth_le 1
  · rw [emit_evalWire]; rfl

/-- Specification of emitting an `and` gate. -/
theorem emit_and_spec {V : Nat} (b : BoolCircuitBuilder V) {D w₁ w₂ : Nat}
    (h₁ : WireBounded b D w₁) (h₂ : WireBounded b D w₂) :
    let r := b.emit (.and w₁ w₂)
    IsPrefix b r.1 ∧ r.1.size = b.size + 1 ∧ WireBounded r.1 (D + 1) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = (b.evalWire x w₁ && b.evalWire x w₂) := by
  refine ⟨emit_isPrefix b _, emit_size b _, ⟨emit_wire_lt b _, ?_⟩, fun x => ?_⟩
  · rw [emit_wireDepth]; simp only [evalKW85GateDepth]
    exact Nat.add_le_add_right (max_le h₁.depth_le h₂.depth_le) 1
  · rw [emit_evalWire]; rfl

/-- Specification of emitting an `or` gate. -/
theorem emit_or_spec {V : Nat} (b : BoolCircuitBuilder V) {D w₁ w₂ : Nat}
    (h₁ : WireBounded b D w₁) (h₂ : WireBounded b D w₂) :
    let r := b.emit (.or w₁ w₂)
    IsPrefix b r.1 ∧ r.1.size = b.size + 1 ∧ WireBounded r.1 (D + 1) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = (b.evalWire x w₁ || b.evalWire x w₂) := by
  refine ⟨emit_isPrefix b _, emit_size b _, ⟨emit_wire_lt b _, ?_⟩, fun x => ?_⟩
  · rw [emit_wireDepth]; simp only [evalKW85GateDepth]
    exact Nat.add_le_add_right (max_le h₁.depth_le h₂.depth_le) 1
  · rw [emit_evalWire]; rfl

/-- Emit `xor w₁ w₂ = (w₁ ∧ ¬w₂) ∨ (¬w₁ ∧ w₂)` in depth `+3` and `5` gates. -/
def emitXor {V : Nat} (b : BoolCircuitBuilder V) (w₁ w₂ : Nat) : BoolCircuitBuilder V × Nat :=
  let r₁ := b.emit (.not w₁)
  let r₂ := r₁.1.emit (.not w₂)
  let r₃ := r₂.1.emit (.and w₁ r₂.2)
  let r₄ := r₃.1.emit (.and r₁.2 w₂)
  r₄.1.emit (.or r₃.2 r₄.2)

/-- Specification of `emitXor`: depth `+3`, size `+5`, exact Boolean XOR. -/
theorem emitXor_spec {V : Nat} (b : BoolCircuitBuilder V) {D w₁ w₂ : Nat}
    (h₁ : WireBounded b D w₁) (h₂ : WireBounded b D w₂) :
    let r := emitXor b w₁ w₂
    IsPrefix b r.1 ∧ r.1.size = b.size + 5 ∧ WireBounded r.1 (D + 3) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = xor (b.evalWire x w₁) (b.evalWire x w₂) := by
  dsimp only [emitXor]
  have s1 := emit_not_spec b h₁; dsimp only at s1
  set b₁ := (b.emit (.not w₁)).1
  set nw₁ := (b.emit (.not w₁)).2
  have h₂' : WireBounded b₁ D w₂ := h₂.mono s1.1 (le_refl D)
  have s2 := emit_not_spec b₁ h₂'; dsimp only at s2
  set b₂ := (b₁.emit (.not w₂)).1
  set nw₂ := (b₁.emit (.not w₂)).2
  have p02 : IsPrefix b b₂ := s1.1.trans s2.1
  have h₁₂ : WireBounded b₂ (D + 1) w₁ := h₁.mono p02 (by omega)
  have h₂₂ : WireBounded b₂ (D + 1) w₂ := h₂.mono p02 (by omega)
  have hnw₁₂ : WireBounded b₂ (D + 1) nw₁ := s1.2.2.1.mono s2.1 (le_refl _)
  have s3 := emit_and_spec b₂ h₁₂ s2.2.2.1; dsimp only at s3
  set b₃ := (b₂.emit (.and w₁ nw₂)).1
  set a₁ := (b₂.emit (.and w₁ nw₂)).2
  have hnw₁₃ : WireBounded b₃ (D + 1) nw₁ := hnw₁₂.mono s3.1 (le_refl _)
  have h₂₃ : WireBounded b₃ (D + 1) w₂ := h₂₂.mono s3.1 (le_refl _)
  have s4 := emit_and_spec b₃ hnw₁₃ h₂₃; dsimp only at s4
  set b₄ := (b₃.emit (.and nw₁ w₂)).1
  set a₂ := (b₃.emit (.and nw₁ w₂)).2
  have ha₁₄ : WireBounded b₄ (D + 2) a₁ := s3.2.2.1.mono s4.1 (le_refl _)
  have s5 := emit_or_spec b₄ ha₁₄ s4.2.2.1; dsimp only at s5
  refine ⟨p02.trans (s3.1.trans (s4.1.trans s5.1)), ?_, s5.2.2.1, fun x => ?_⟩
  · have hsz1 := s1.2.1; have hsz2 := s2.2.1; have hsz3 := s3.2.1
    have hsz4 := s4.2.1; have hsz5 := s5.2.1; omega
  · rw [s5.2.2.2 x, evalWire_of_isPrefix s4.1 x s3.2.2.1.lt_size, s3.2.2.2 x, s4.2.2.2 x,
      evalWire_of_isPrefix p02 x h₁.lt_size, s2.2.2.2 x, evalWire_of_isPrefix s1.1 x h₂.lt_size,
      evalWire_of_isPrefix (s2.1.trans s3.1) x s1.2.2.1.lt_size, s1.2.2.2 x,
      evalWire_of_isPrefix (p02.trans s3.1) x h₂.lt_size]
    cases b.evalWire x w₁ <;> cases b.evalWire x w₂ <;> rfl

/-- Emit `iff w₁ w₂ = (w₁ ∧ w₂) ∨ (¬w₁ ∧ ¬w₂)` in depth `+3` and `5` gates. -/
def emitIff {V : Nat} (b : BoolCircuitBuilder V) (w₁ w₂ : Nat) : BoolCircuitBuilder V × Nat :=
  let r₁ := b.emit (.not w₁)
  let r₂ := r₁.1.emit (.not w₂)
  let r₃ := r₂.1.emit (.and w₁ w₂)
  let r₄ := r₃.1.emit (.and r₁.2 r₂.2)
  r₄.1.emit (.or r₃.2 r₄.2)

/-- Specification of `emitIff`: depth `+3`, size `+5`, exact Boolean equality. -/
theorem emitIff_spec {V : Nat} (b : BoolCircuitBuilder V) {D w₁ w₂ : Nat}
    (h₁ : WireBounded b D w₁) (h₂ : WireBounded b D w₂) :
    let r := emitIff b w₁ w₂
    IsPrefix b r.1 ∧ r.1.size = b.size + 5 ∧ WireBounded r.1 (D + 3) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = (b.evalWire x w₁ == b.evalWire x w₂) := by
  dsimp only [emitIff]
  have s1 := emit_not_spec b h₁; dsimp only at s1
  set b₁ := (b.emit (.not w₁)).1
  set nw₁ := (b.emit (.not w₁)).2
  have s2 := emit_not_spec b₁ (h₂.mono s1.1 (le_refl D)); dsimp only at s2
  set b₂ := (b₁.emit (.not w₂)).1
  set nw₂ := (b₁.emit (.not w₂)).2
  have p02 : IsPrefix b b₂ := s1.1.trans s2.1
  have h₁₂ : WireBounded b₂ (D + 1) w₁ := h₁.mono p02 (by omega)
  have h₂₂ : WireBounded b₂ (D + 1) w₂ := h₂.mono p02 (by omega)
  have s3 := emit_and_spec b₂ h₁₂ h₂₂; dsimp only at s3
  set b₃ := (b₂.emit (.and w₁ w₂)).1
  set a₁ := (b₂.emit (.and w₁ w₂)).2
  have s4 := emit_and_spec b₃ (s1.2.2.1.mono (s2.1.trans s3.1) (le_refl _))
    (s2.2.2.1.mono s3.1 (le_refl _)); dsimp only at s4
  set b₄ := (b₃.emit (.and nw₁ nw₂)).1
  set a₂ := (b₃.emit (.and nw₁ nw₂)).2
  have s5 := emit_or_spec b₄ (s3.2.2.1.mono s4.1 (le_refl _)) s4.2.2.1; dsimp only at s5
  refine ⟨p02.trans (s3.1.trans (s4.1.trans s5.1)), ?_, s5.2.2.1, fun x => ?_⟩
  · have hsz1 := s1.2.1; have hsz2 := s2.2.1; have hsz3 := s3.2.1
    have hsz4 := s4.2.1; have hsz5 := s5.2.1; omega
  · rw [s5.2.2.2 x, evalWire_of_isPrefix s4.1 x s3.2.2.1.lt_size, s3.2.2.2 x, s4.2.2.2 x,
      evalWire_of_isPrefix p02 x h₁.lt_size, evalWire_of_isPrefix p02 x h₂.lt_size,
      evalWire_of_isPrefix (s2.1.trans s3.1) x s1.2.2.1.lt_size, s1.2.2.2 x,
      evalWire_of_isPrefix s3.1 x s2.2.2.1.lt_size, s2.2.2.2 x,
      evalWire_of_isPrefix s1.1 x h₂.lt_size]
    cases b.evalWire x w₁ <;> cases b.evalWire x w₂ <;> rfl

/-- Boolean majority of three bits. -/
def boolMaj (a b c : Bool) : Bool :=
  (a && b) || ((a && c) || (b && c))

/-- Emit `boolMaj w₁ w₂ w₃` in depth `+3` and `5` gates. -/
def emitMaj {V : Nat} (b : BoolCircuitBuilder V) (w₁ w₂ w₃ : Nat) : BoolCircuitBuilder V × Nat :=
  let r₁ := b.emit (.and w₁ w₂)
  let r₂ := r₁.1.emit (.and w₁ w₃)
  let r₃ := r₂.1.emit (.and w₂ w₃)
  let r₄ := r₃.1.emit (.or r₂.2 r₃.2)
  r₄.1.emit (.or r₁.2 r₄.2)

/-- Specification of `emitMaj`: depth `+3`, size `+5`, exact Boolean majority. -/
theorem emitMaj_spec {V : Nat} (b : BoolCircuitBuilder V) {D w₁ w₂ w₃ : Nat}
    (h₁ : WireBounded b D w₁) (h₂ : WireBounded b D w₂) (h₃ : WireBounded b D w₃) :
    let r := emitMaj b w₁ w₂ w₃
    IsPrefix b r.1 ∧ r.1.size = b.size + 5 ∧ WireBounded r.1 (D + 3) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = boolMaj (b.evalWire x w₁) (b.evalWire x w₂) (b.evalWire x w₃) := by
  dsimp only [emitMaj]
  have s1 := emit_and_spec b h₁ h₂; dsimp only at s1
  set b₁ := (b.emit (.and w₁ w₂)).1
  set a₁ := (b.emit (.and w₁ w₂)).2
  have s2 := emit_and_spec b₁ (h₁.mono s1.1 (le_refl _)) (h₃.mono s1.1 (le_refl _)); dsimp only at s2
  set b₂ := (b₁.emit (.and w₁ w₃)).1
  set a₂ := (b₁.emit (.and w₁ w₃)).2
  have p02 := s1.1.trans s2.1
  have s3 := emit_and_spec b₂ (h₂.mono p02 (le_refl _)) (h₃.mono p02 (le_refl _)); dsimp only at s3
  set b₃ := (b₂.emit (.and w₂ w₃)).1
  set a₃ := (b₂.emit (.and w₂ w₃)).2
  have s4 := emit_or_spec b₃ (s2.2.2.1.mono s3.1 (le_refl _)) s3.2.2.1; dsimp only at s4
  set b₄ := (b₃.emit (.or a₂ a₃)).1
  set o₁ := (b₃.emit (.or a₂ a₃)).2
  have s5 := emit_or_spec b₄ (s1.2.2.1.mono (s2.1.trans (s3.1.trans s4.1)) (by omega)) s4.2.2.1
  dsimp only at s5
  refine ⟨p02.trans (s3.1.trans (s4.1.trans s5.1)), ?_, s5.2.2.1, fun x => ?_⟩
  · have hsz1 := s1.2.1; have hsz2 := s2.2.1; have hsz3 := s3.2.1
    have hsz4 := s4.2.1; have hsz5 := s5.2.1; omega
  · rw [s5.2.2.2 x, evalWire_of_isPrefix (s2.1.trans (s3.1.trans s4.1)) x s1.2.2.1.lt_size,
      s1.2.2.2 x, s4.2.2.2 x, evalWire_of_isPrefix s3.1 x s2.2.2.1.lt_size, s2.2.2.2 x,
      s3.2.2.2 x, evalWire_of_isPrefix s1.1 x h₁.lt_size, evalWire_of_isPrefix s1.1 x h₃.lt_size,
      evalWire_of_isPrefix p02 x h₂.lt_size, evalWire_of_isPrefix p02 x h₃.lt_size]
    rfl

/-- Emit `mux sel t f = (sel ∧ t) ∨ (¬sel ∧ f)` in depth `+3` and `4` gates. -/
def emitMux {V : Nat} (b : BoolCircuitBuilder V) (sel t f : Nat) : BoolCircuitBuilder V × Nat :=
  let r₁ := b.emit (.not sel)
  let r₂ := r₁.1.emit (.and sel t)
  let r₃ := r₂.1.emit (.and r₁.2 f)
  r₃.1.emit (.or r₂.2 r₃.2)

/-- Specification of `emitMux`: depth `+3`, size `+4`, exact conditional selection. -/
theorem emitMux_spec {V : Nat} (b : BoolCircuitBuilder V) {D sel t f : Nat}
    (hs : WireBounded b D sel) (ht : WireBounded b D t) (hf : WireBounded b D f) :
    let r := emitMux b sel t f
    IsPrefix b r.1 ∧ r.1.size = b.size + 4 ∧ WireBounded r.1 (D + 3) r.2 ∧
      ∀ x, r.1.evalWire x r.2 =
        if b.evalWire x sel then b.evalWire x t else b.evalWire x f := by
  dsimp only [emitMux]
  have s1 := emit_not_spec b hs; dsimp only at s1
  set b₁ := (b.emit (.not sel)).1
  set nsel := (b.emit (.not sel)).2
  have hs₁ : WireBounded b₁ (D + 1) sel := hs.mono s1.1 (by omega)
  have ht₁ : WireBounded b₁ (D + 1) t := ht.mono s1.1 (by omega)
  have s2 := emit_and_spec b₁ hs₁ ht₁; dsimp only at s2
  set b₂ := (b₁.emit (.and sel t)).1
  set a₁ := (b₁.emit (.and sel t)).2
  have p02 := s1.1.trans s2.1
  have hf₂ : WireBounded b₂ (D + 1) f := hf.mono p02 (by omega)
  have s3 := emit_and_spec b₂ (s1.2.2.1.mono s2.1 (le_refl _)) hf₂; dsimp only at s3
  set b₃ := (b₂.emit (.and nsel f)).1
  set a₂ := (b₂.emit (.and nsel f)).2
  have s4 := emit_or_spec b₃ (s2.2.2.1.mono s3.1 (le_refl _)) s3.2.2.1; dsimp only at s4
  refine ⟨p02.trans (s3.1.trans s4.1), ?_, s4.2.2.1, fun x => ?_⟩
  · have hsz1 := s1.2.1; have hsz2 := s2.2.1; have hsz3 := s3.2.1; have hsz4 := s4.2.1; omega
  · rw [s4.2.2.2 x, evalWire_of_isPrefix s3.1 x s2.2.2.1.lt_size, s2.2.2.2 x, s3.2.2.2 x,
      evalWire_of_isPrefix s1.1 x hs.lt_size, evalWire_of_isPrefix s1.1 x ht.lt_size,
      evalWire_of_isPrefix s2.1 x s1.2.2.1.lt_size, s1.2.2.2 x,
      evalWire_of_isPrefix p02 x hf.lt_size]
    cases b.evalWire x sel <;> cases b.evalWire x t <;> cases b.evalWire x f <;> rfl

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b < 2
    · have ha : a < 2 := by omega
      have h1 : Nat.log2 a = 0 := by rw [Nat.log2_def]; simp [Nat.not_le.mpr ha]
      omega
    · have hb2 : 2 ≤ b := by omega
      by_cases ha : a < 2
      · have h1 : Nat.log2 a = 0 := by rw [Nat.log2_def]; simp [Nat.not_le.mpr ha]
        omega
      · have ha2 : 2 ≤ a := by omega
        have hla : Nat.log2 a = Nat.log2 (a / 2) + 1 := by rw [Nat.log2_def]; simp [ha2]
        have hlb : Nat.log2 b = Nat.log2 (b / 2) + 1 := by rw [Nat.log2_def]; simp [hb2]
        have hrec := ih (b / 2) (by omega) (by omega : a / 2 ≤ b / 2)
        omega

/-- Elementary logarithm bound: halving a list of length `≥ 2` drops `Nat.log2` by at least `1`. -/
theorem nat_log2_div_two_le (m : Nat) (hm : 2 ≤ m) :
    Nat.log2 (m / 2) + 1 ≤ Nat.log2 m := by
  have h1 : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
    rw [Nat.log2_def]
    simp [hm]
  omega

/-- Elementary logarithm bound for the upper half `m - m / 2`. -/
theorem nat_log2_sub_div_two_le (m : Nat) :
    Nat.log2 (m - m / 2) ≤ Nat.log2 m := by
  exact nat_log2_mono (Nat.sub_le m (m / 2))

private def ceilLog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => ceilLog2 ((n + 2 + 1) / 2) + 1

private theorem ceilLog2_le_log2_pred_add_one :
    ∀ m : Nat, 1 ≤ m → ceilLog2 m ≤ Nat.log2 (m - 1) + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => simp [ceilLog2]
    | 2 => norm_num [ceilLog2]
    | k + 3 =>
      have hcl : ceilLog2 (k + 3) = ceilLog2 ((k + 3 + 1) / 2) + 1 := by
        show ceilLog2 ((k + 1) + 2) = _
        rw [ceilLog2]
      rw [hcl]
      have hlt : (k + 3 + 1) / 2 < k + 3 := by omega
      have hpos : 1 ≤ (k + 3 + 1) / 2 := by omega
      have hih := ih ((k + 3 + 1) / 2) hlt hpos
      have hhalf : (k + 3 + 1) / 2 - 1 ≤ (k + 2) / 2 := by omega
      have hlog1 : Nat.log2 ((k + 3 + 1) / 2 - 1) ≤ Nat.log2 ((k + 2) / 2) :=
        nat_log2_mono hhalf
      have hlog2 : Nat.log2 ((k + 2) / 2) + 1 ≤ Nat.log2 (k + 2) :=
        nat_log2_div_two_le (k + 2) (by omega)
      have hsub : k + 3 - 1 = k + 2 := by omega
      rw [hsub]
      omega

private theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    match b with
    | 0 =>
      have ha : a = 0 := by omega
      subst ha; rfl
    | 1 =>
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp [ceilLog2]
    | k + 2 =>
      match a with
      | 0 => simp [ceilLog2]
      | 1 => simp [ceilLog2]
      | j + 2 =>
        rw [ceilLog2, ceilLog2]
        have hlt : (k + 2 + 1) / 2 < k + 2 := by omega
        have hle : (j + 2 + 1) / 2 ≤ (k + 2 + 1) / 2 := by omega
        exact Nat.add_le_add_right (ih _ hlt hle) 1

private theorem ceilLog2_le_log2_add_one' (m : Nat) : ceilLog2 m ≤ Nat.log2 m + 1 := by
  cases m with
  | zero => simp [ceilLog2]
  | succ k =>
    have h1 := ceilLog2_le_log2_pred_add_one (k + 1) (by omega)
    have h2 : Nat.log2 k ≤ Nat.log2 (k + 1) := nat_log2_mono (by omega)
    simp only [Nat.add_sub_cancel] at h1
    omega

/-- Balanced binary AND tree over a list of wire indices (empty list returns `const true`). -/
def emitAndTree {V : Nat} (b : BoolCircuitBuilder V) (ws : List Nat) :
    BoolCircuitBuilder V × Nat :=
  match h : ws.length with
  | 0 => b.emit (.const true)
  | 1 => (b, ws.head (by intro hnil; simp [hnil] at h))
  | k + 2 =>
    let mid := (k + 2) / 2
    let r₁ := emitAndTree b (ws.take mid)
    let r₂ := emitAndTree r₁.1 (ws.drop mid)
    r₂.1.emit (.and r₁.2 r₂.2)
termination_by ws.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- Specification of `emitAndTree`: depth `+ ceilLog2 ws.length`, tight linear size,
and exact conjunction of all wires in `ws`. -/
theorem emitAndTree_spec {V : Nat} (b : BoolCircuitBuilder V) (ws : List Nat) {D : Nat}
    (hws : ∀ w ∈ ws, WireBounded b D w) :
    let r := emitAndTree b ws
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + (if ws.length = 0 then 1 else ws.length - 1) ∧
      WireBounded r.1 (D + ceilLog2 ws.length) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = ws.all (fun w => b.evalWire x w) := by
  induction hlen : ws.length using Nat.strong_induction_on generalizing b ws with
  | h m ih =>
    match m with
    | 0 =>
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [emitAndTree, List.length_nil, ↓reduceIte, ceilLog2, Nat.add_zero, List.all_nil]
      have sc := emit_const_spec b true D
      exact ⟨sc.1, by omega, sc.2.2.1, sc.2.2.2⟩
    | 1 =>
      rcases List.length_eq_one_iff.mp hlen with ⟨w, rfl⟩
      simp only [emitAndTree, List.length_singleton, List.head_cons, Nat.one_ne_zero, ↓reduceIte,
        Nat.sub_self, Nat.add_zero, ceilLog2, List.all_cons, List.all_nil, Bool.and_true]
      exact ⟨IsPrefix.refl b, le_refl _, hws w (by simp), fun _ => trivial⟩
    | k + 2 =>
      have hmid1 : (ws.take ((k + 2) / 2)).length < k + 2 := by
        rw [List.length_take, hlen]; omega
      have hmid2 : (ws.drop ((k + 2) / 2)).length < k + 2 := by
        rw [List.length_drop, hlen]; omega
      have htake_mem : ∀ w ∈ ws.take ((k + 2) / 2), WireBounded b D w :=
        fun w hw => hws w (List.mem_of_mem_take hw)
      have s1 := ih _ hmid1 b (ws.take ((k + 2) / 2)) htake_mem rfl; dsimp only at s1
      set b₁ := (emitAndTree b (ws.take ((k + 2) / 2))).1
      set w₁ := (emitAndTree b (ws.take ((k + 2) / 2))).2
      have hdrop_mem : ∀ w ∈ ws.drop ((k + 2) / 2), WireBounded b₁ D w :=
        fun w hw => (hws w (List.mem_of_mem_drop hw)).mono s1.1 (le_refl D)
      have s2 := ih _ hmid2 b₁ (ws.drop ((k + 2) / 2)) hdrop_mem rfl; dsimp only at s2
      set b₂ := (emitAndTree b₁ (ws.drop ((k + 2) / 2))).1
      set w₂ := (emitAndTree b₁ (ws.drop ((k + 2) / 2))).2
      have hc1 : ceilLog2 (ws.take ((k + 2) / 2)).length ≤ ceilLog2 ((k + 2 + 1) / 2) :=
        ceilLog2_mono (by rw [List.length_take, hlen]; omega)
      have hc2 : ceilLog2 (ws.drop ((k + 2) / 2)).length ≤ ceilLog2 ((k + 2 + 1) / 2) :=
        ceilLog2_mono (by rw [List.length_drop, hlen]; omega)
      have hw₁' : WireBounded b₂ (D + ceilLog2 ((k + 2 + 1) / 2)) w₁ :=
        s1.2.2.1.mono s2.1 (by omega)
      have hw₂' : WireBounded b₂ (D + ceilLog2 ((k + 2 + 1) / 2)) w₂ :=
        s2.2.2.1.mono (IsPrefix.refl b₂) (by omega)
      have sand := emit_and_spec b₂ hw₁' hw₂'; dsimp only at sand
      have hunf : emitAndTree b ws = b₂.emit (.and w₁ w₂) := by
        rw [emitAndTree]
        split
        · omega
        · omega
        · rename_i k' hk'
          have hkEq : k' = k := by omega
          subst hkEq
          rfl
      rw [hunf]
      have hlen1 : (ws.take ((k + 2) / 2)).length = (k + 2) / 2 := by
        rw [List.length_take, hlen]; omega
      have hlen2 : (ws.drop ((k + 2) / 2)).length = (k + 2) - (k + 2) / 2 := by
        rw [List.length_drop, hlen]
      have hsz : (b₂.emit (.and w₁ w₂)).1.size ≤
          b.size + (if k + 2 = 0 then 1 else k + 2 - 1) := by
        have hs1 := s1.2.1
        have hs2 := s2.2.1
        have hs3 := sand.2.1
        rw [hlen1] at hs1
        rw [hlen2] at hs2
        have hne1 : (k + 2) / 2 ≠ 0 := by omega
        have hne2 : (k + 2) - (k + 2) / 2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte] at hs1 hs2
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        omega
      refine ⟨s1.1.trans (s2.1.trans sand.1), hsz, ?_, fun x => ?_⟩
      · have hcl : ceilLog2 (k + 2) = ceilLog2 ((k + 2 + 1) / 2) + 1 := by
          rw [ceilLog2]
        rw [hcl, ← Nat.add_assoc]
        exact sand.2.2.1
      · rw [sand.2.2.2 x, evalWire_of_isPrefix s2.1 x s1.2.2.1.lt_size, s1.2.2.2 x, s2.2.2.2 x]
        have hdrop_eval : (ws.drop ((k + 2) / 2)).all (fun w => b₁.evalWire x w) =
            (ws.drop ((k + 2) / 2)).all (fun w => b.evalWire x w) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          constructor
          · intro h1 w hw
            rw [← evalWire_of_isPrefix s1.1 x (hws w (List.mem_of_mem_drop hw)).lt_size]
            exact h1 w hw
          · intro h1 w hw
            rw [evalWire_of_isPrefix s1.1 x (hws w (List.mem_of_mem_drop hw)).lt_size]
            exact h1 w hw
        rw [hdrop_eval, ← List.all_append, List.take_append_drop]

/-- Balanced binary OR tree over a list of wire indices (empty list returns `const false`). -/
def emitOrTree {V : Nat} (b : BoolCircuitBuilder V) (ws : List Nat) :
    BoolCircuitBuilder V × Nat :=
  match h : ws.length with
  | 0 => b.emit (.const false)
  | 1 => (b, ws.head (by intro hnil; simp [hnil] at h))
  | k + 2 =>
    let mid := (k + 2) / 2
    let r₁ := emitOrTree b (ws.take mid)
    let r₂ := emitOrTree r₁.1 (ws.drop mid)
    r₂.1.emit (.or r₁.2 r₂.2)
termination_by ws.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- Specification of `emitOrTree`: depth `+ ceilLog2 ws.length`, tight linear size,
and exact disjunction of all wires in `ws`. -/
theorem emitOrTree_spec {V : Nat} (b : BoolCircuitBuilder V) (ws : List Nat) {D : Nat}
    (hws : ∀ w ∈ ws, WireBounded b D w) :
    let r := emitOrTree b ws
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + (if ws.length = 0 then 1 else ws.length - 1) ∧
      WireBounded r.1 (D + ceilLog2 ws.length) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = ws.any (fun w => b.evalWire x w) := by
  induction hlen : ws.length using Nat.strong_induction_on generalizing b ws with
  | h m ih =>
    match m with
    | 0 =>
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [emitOrTree, List.length_nil, ↓reduceIte, ceilLog2, Nat.add_zero, List.any_nil]
      have sc := emit_const_spec b false D
      exact ⟨sc.1, by omega, sc.2.2.1, sc.2.2.2⟩
    | 1 =>
      rcases List.length_eq_one_iff.mp hlen with ⟨w, rfl⟩
      simp only [emitOrTree, List.length_singleton, List.head_cons, Nat.one_ne_zero, ↓reduceIte,
        Nat.sub_self, Nat.add_zero, ceilLog2, List.any_cons, List.any_nil, Bool.or_false]
      exact ⟨IsPrefix.refl b, le_refl _, hws w (by simp), fun _ => trivial⟩
    | k + 2 =>
      have hmid1 : (ws.take ((k + 2) / 2)).length < k + 2 := by
        rw [List.length_take, hlen]; omega
      have hmid2 : (ws.drop ((k + 2) / 2)).length < k + 2 := by
        rw [List.length_drop, hlen]; omega
      have htake_mem : ∀ w ∈ ws.take ((k + 2) / 2), WireBounded b D w :=
        fun w hw => hws w (List.mem_of_mem_take hw)
      have s1 := ih _ hmid1 b (ws.take ((k + 2) / 2)) htake_mem rfl; dsimp only at s1
      set b₁ := (emitOrTree b (ws.take ((k + 2) / 2))).1
      set w₁ := (emitOrTree b (ws.take ((k + 2) / 2))).2
      have hdrop_mem : ∀ w ∈ ws.drop ((k + 2) / 2), WireBounded b₁ D w :=
        fun w hw => (hws w (List.mem_of_mem_drop hw)).mono s1.1 (le_refl D)
      have s2 := ih _ hmid2 b₁ (ws.drop ((k + 2) / 2)) hdrop_mem rfl; dsimp only at s2
      set b₂ := (emitOrTree b₁ (ws.drop ((k + 2) / 2))).1
      set w₂ := (emitOrTree b₁ (ws.drop ((k + 2) / 2))).2
      have hc1 : ceilLog2 (ws.take ((k + 2) / 2)).length ≤ ceilLog2 ((k + 2 + 1) / 2) :=
        ceilLog2_mono (by rw [List.length_take, hlen]; omega)
      have hc2 : ceilLog2 (ws.drop ((k + 2) / 2)).length ≤ ceilLog2 ((k + 2 + 1) / 2) :=
        ceilLog2_mono (by rw [List.length_drop, hlen]; omega)
      have hw₁' : WireBounded b₂ (D + ceilLog2 ((k + 2 + 1) / 2)) w₁ :=
        s1.2.2.1.mono s2.1 (by omega)
      have hw₂' : WireBounded b₂ (D + ceilLog2 ((k + 2 + 1) / 2)) w₂ :=
        s2.2.2.1.mono (IsPrefix.refl b₂) (by omega)
      have sor := emit_or_spec b₂ hw₁' hw₂'; dsimp only at sor
      have hunf : emitOrTree b ws = b₂.emit (.or w₁ w₂) := by
        rw [emitOrTree]
        split
        · omega
        · omega
        · rename_i k' hk'
          have hkEq : k' = k := by omega
          subst hkEq
          rfl
      rw [hunf]
      have hlen1 : (ws.take ((k + 2) / 2)).length = (k + 2) / 2 := by
        rw [List.length_take, hlen]; omega
      have hlen2 : (ws.drop ((k + 2) / 2)).length = (k + 2) - (k + 2) / 2 := by
        rw [List.length_drop, hlen]
      have hsz : (b₂.emit (.or w₁ w₂)).1.size ≤
          b.size + (if k + 2 = 0 then 1 else k + 2 - 1) := by
        have hs1 := s1.2.1
        have hs2 := s2.2.1
        have hs3 := sor.2.1
        rw [hlen1] at hs1
        rw [hlen2] at hs2
        have hne1 : (k + 2) / 2 ≠ 0 := by omega
        have hne2 : (k + 2) - (k + 2) / 2 ≠ 0 := by omega
        simp only [hne1, hne2, ↓reduceIte] at hs1 hs2
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
        omega
      refine ⟨s1.1.trans (s2.1.trans sor.1), hsz, ?_, fun x => ?_⟩
      · have hcl : ceilLog2 (k + 2) = ceilLog2 ((k + 2 + 1) / 2) + 1 := by
          rw [ceilLog2]
        rw [hcl, ← Nat.add_assoc]
        exact sor.2.2.1
      · rw [sor.2.2.2 x, evalWire_of_isPrefix s2.1 x s1.2.2.1.lt_size, s1.2.2.2 x, s2.2.2.2 x]
        have hdrop_eval : (ws.drop ((k + 2) / 2)).any (fun w => b₁.evalWire x w) =
            (ws.drop ((k + 2) / 2)).any (fun w => b.evalWire x w) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          constructor
          · rintro ⟨w, hw, htrue⟩
            refine ⟨w, hw, ?_⟩
            rwa [← evalWire_of_isPrefix s1.1 x (hws w (List.mem_of_mem_drop hw)).lt_size]
          · rintro ⟨w, hw, htrue⟩
            refine ⟨w, hw, ?_⟩
            rwa [evalWire_of_isPrefix s1.1 x (hws w (List.mem_of_mem_drop hw)).lt_size]
        rw [hdrop_eval, ← List.any_append, List.take_append_drop]

/-- Depth bound wrapper for `emitAndTree` using `Nat.log2 ws.length + 1`. -/
theorem emitAndTree_log2_spec {V : Nat} (b : BoolCircuitBuilder V) (ws : List Nat) {D : Nat}
    (hws : ∀ w ∈ ws, WireBounded b D w) :
    let r := emitAndTree b ws
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + ws.length + 1 ∧
      WireBounded r.1 (D + Nat.log2 ws.length + 1) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = ws.all (fun w => b.evalWire x w) := by
  have h := emitAndTree_spec b ws hws
  have hcl := ceilLog2_le_log2_add_one' ws.length
  refine ⟨h.1, ?_, h.2.2.1.mono (IsPrefix.refl _) (by omega), h.2.2.2⟩
  have hsz := h.2.1
  split_ifs at hsz <;> omega

/-- Depth bound wrapper for `emitOrTree` using `Nat.log2 ws.length + 1`. -/
theorem emitOrTree_log2_spec {V : Nat} (b : BoolCircuitBuilder V) (ws : List Nat) {D : Nat}
    (hws : ∀ w ∈ ws, WireBounded b D w) :
    let r := emitOrTree b ws
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + ws.length + 1 ∧
      WireBounded r.1 (D + Nat.log2 ws.length + 1) r.2 ∧
      ∀ x, r.1.evalWire x r.2 = ws.any (fun w => b.evalWire x w) := by
  have h := emitOrTree_spec b ws hws
  have hcl := ceilLog2_le_log2_add_one' ws.length
  refine ⟨h.1, ?_, h.2.2.1.mono (IsPrefix.refl _) (by omega), h.2.2.2⟩
  have hsz := h.2.1
  split_ifs at hsz <;> omega

/-! ### Bit-Vector Arithmetic, Constant-Depth `3`-to-`2` / `4`-to-`2` Adders, & `O(log K)` Popcount -/

/-- Unsigned natural value of a `width`-bit Boolean vector (LSB at index `0`). -/
def bitVecNat {width : Nat} (v : Fin width → Bool) : Nat :=
  ∑ i : Fin width, if v i then 2 ^ i.val else 0

/-- Unsigned natural value of a `width`-bit vector of wires in builder `b`. -/
def evalBitVecWires {V width : Nat} (b : BoolCircuitBuilder V) (x : Fin V → Bool)
    (v : Fin width → Nat) : Nat :=
  bitVecNat (fun i => b.evalWire x (v i))

/-- All `width` wires in a bit-vector are valid and have depth `≤ D`. -/
def BitVecBounded {V width : Nat} (b : BoolCircuitBuilder V) (D : Nat)
    (v : Fin width → Nat) : Prop :=
  ∀ i : Fin width, WireBounded b D (v i)

/-- Monotonicity of `BitVecBounded` under prefix extension and depth weakening. -/
theorem BitVecBounded.mono {V width : Nat} {b₁ b₂ : BoolCircuitBuilder V} {D₁ D₂ : Nat}
    {v : Fin width → Nat} (h : IsPrefix b₁ b₂) (hD : D₁ ≤ D₂) (hv : BitVecBounded b₁ D₁ v) :
    BitVecBounded b₂ D₂ v :=
  fun i => (hv i).mono h hD

/-- Invariance of `evalBitVecWires` under prefix extension. -/
theorem evalBitVecWires_of_isPrefix {V width : Nat} {b₁ b₂ : BoolCircuitBuilder V}
    (h : IsPrefix b₁ b₂) (x : Fin V → Bool) {D : Nat} {v : Fin width → Nat}
    (hv : BitVecBounded b₁ D v) :
    evalBitVecWires b₂ x v = evalBitVecWires b₁ x v := by
  unfold evalBitVecWires bitVecNat
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [evalWire_of_isPrefix h x (hv i).lt_size]

/-- Any `width`-bit vector has unsigned value strictly less than `2 ^ width`. -/
theorem bitVecNat_lt_pow {width : Nat} (v : Fin width → Bool) :
    bitVecNat v < 2 ^ width := by
  induction width with
  | zero => simp [bitVecNat]
  | succ k ih =>
    unfold bitVecNat
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin k, if v i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ k := by
      simpa [bitVecNat] using ih (fun i => v i.castSucc)
    have h2 : (if v (Fin.last k) then 2 ^ (Fin.last k).val else 0) ≤ 2 ^ k := by
      split_ifs <;> simp
    rw [Nat.pow_succ]
    omega

/-- Full-adder 1-bit identity: `a + b + c = xor a (xor b c) + 2 * maj a b c`. -/
theorem fullAdder_bit_identity (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      (xor a (xor b c)).toNat + 2 * (boolMaj a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Bitwise sum output of a `3`-to-`2` carry-save adder. -/
def add3To2Sum {width : Nat} (x y z : Fin width → Bool) (i : Fin width) : Bool :=
  xor (x i) (xor (y i) (z i))

/-- Shifted carry output of a `3`-to-`2` carry-save adder (`c_0 = false`, `c_{i+1} = maj_i`). -/
def add3To2Carry {width : Nat} (x y z : Fin width → Bool) (i : Fin width) : Bool :=
  if h : i.val = 0 then false
  else boolMaj (x ⟨i.val - 1, by omega⟩) (y ⟨i.val - 1, by omega⟩) (z ⟨i.val - 1, by omega⟩)

/-- Exact arithmetic identity for `3`-to-`2` carry-save addition when no overflow occurs. -/
theorem bitVecNat_add3To2 {width : Nat} (x y z : Fin width → Bool)
    (hnoOverflow : bitVecNat x + bitVecNat y + bitVecNat z < 2 ^ width) :
    bitVecNat (add3To2Sum x y z) + bitVecNat (add3To2Carry x y z) =
      bitVecNat x + bitVecNat y + bitVecNat z := by
  have hsum :
      ∀ w (a b c : Fin w → Bool),
        bitVecNat (add3To2Sum a b c) + bitVecNat (add3To2Carry a b c) +
          (if hw : 0 < w then
            if boolMaj (a ⟨w - 1, by omega⟩) (b ⟨w - 1, by omega⟩) (c ⟨w - 1, by omega⟩)
            then 2 ^ w else 0
           else 0) =
          bitVecNat a + bitVecNat b + bitVecNat c := by
    intro w a b c
    have hbit : ∀ i : Fin w,
        (if add3To2Sum a b c i then 2 ^ i.val else 0) +
          (if boolMaj (a i) (b i) (c i) then 2 ^ (i.val + 1) else 0) =
        (if a i then 2 ^ i.val else 0) + (if b i then 2 ^ i.val else 0) +
          (if c i then 2 ^ i.val else 0) := by
      intro i
      simp only [add3To2Sum, boolMaj]
      rw [Nat.pow_succ]
      by_cases ha : a i = true <;> by_cases hb : b i = true <;> by_cases hc : c i = true <;>
        simp [ha, hb, hc] <;> omega
    have htot : (∑ i : Fin w, ((if add3To2Sum a b c i then 2 ^ i.val else 0) +
          (if boolMaj (a i) (b i) (c i) then 2 ^ (i.val + 1) else 0))) =
        ∑ i : Fin w, ((if a i then 2 ^ i.val else 0) + (if b i then 2 ^ i.val else 0) +
          (if c i then 2 ^ i.val else 0)) :=
      Finset.sum_congr rfl (fun i _ => hbit i)
    simp only [Finset.sum_add_distrib] at htot
    -- Relate `∑ i, (if maj_i then 2^(i+1) else 0)` to `bitVecNat (add3To2Carry a b c) + overflow`.
    have hshift :
        (∑ i : Fin w, if boolMaj (a i) (b i) (c i) then 2 ^ (i.val + 1) else 0) =
          bitVecNat (add3To2Carry a b c) +
          (if hw : 0 < w then
            if boolMaj (a ⟨w - 1, by omega⟩) (b ⟨w - 1, by omega⟩) (c ⟨w - 1, by omega⟩)
            then 2 ^ w else 0
           else 0) := by
      cases w with
      | zero => simp [bitVecNat]
      | succ k =>
        rw [Fin.sum_univ_castSucc]
        have hcarry : bitVecNat (add3To2Carry a b c) =
            ∑ i : Fin k, if boolMaj (a i.castSucc) (b i.castSucc) (c i.castSucc)
              then 2 ^ (i.val + 1) else 0 := by
          unfold bitVecNat
          rw [Fin.sum_univ_succ]
          simp only [add3To2Carry, Fin.val_zero, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
            zero_add, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl (fun i _ => rfl)
        rw [hcarry]
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_last]
        rfl
    rw [hshift] at htot
    unfold bitVecNat at htot ⊢
    omega
  have hmain := hsum width x y z
  by_cases hw : 0 < width
  · simp only [hw, ↓reduceDIte] at hmain
    split_ifs at hmain with hmaj
    · omega
    · omega
  · simp only [hw, ↓reduceDIte, Nat.add_zero] at hmain
    exact hmain

/-- Emit a single-bit full-adder step (sum and carry wires) at depth `+6` and `15` gates. -/
def emitFullAdderBit {V : Nat} (b : BoolCircuitBuilder V) (x y z : Nat) :
    BoolCircuitBuilder V × Nat × Nat :=
  let r₁ := emitXor b y z
  let r₂ := emitXor r₁.1 x r₁.2
  let r₃ := emitMaj r₂.1 x y z
  (r₃.1, r₂.2, r₃.2)

/-- Specification of `emitFullAdderBit`: depth `+6`, size `+15`, exact sum and carry. -/
theorem emitFullAdderBit_spec {V : Nat} (b : BoolCircuitBuilder V) {D x y z : Nat}
    (hx : WireBounded b D x) (hy : WireBounded b D y) (hz : WireBounded b D z) :
    let r := emitFullAdderBit b x y z
    IsPrefix b r.1 ∧ r.1.size = b.size + 15 ∧
      WireBounded r.1 (D + 6) r.2.1 ∧ WireBounded r.1 (D + 6) r.2.2 ∧
      (∀ inp, r.1.evalWire inp r.2.1 =
        xor (b.evalWire inp x) (xor (b.evalWire inp y) (b.evalWire inp z))) ∧
      (∀ inp, r.1.evalWire inp r.2.2 =
        boolMaj (b.evalWire inp x) (b.evalWire inp y) (b.evalWire inp z)) := by
  dsimp only [emitFullAdderBit]
  have s1 := emitXor_spec b hy hz; dsimp only at s1
  set b₁ := (emitXor b y z).1
  set yz := (emitXor b y z).2
  have s2 := emitXor_spec b₁ (hx.mono s1.1 (by omega)) s1.2.2.1; dsimp only at s2
  set b₂ := (emitXor b₁ x yz).1
  set s := (emitXor b₁ x yz).2
  have p02 := s1.1.trans s2.1
  have s3 := emitMaj_spec b₂ (hx.mono p02 (le_refl _)) (hy.mono p02 (le_refl _))
    (hz.mono p02 (le_refl _)); dsimp only at s3
  refine ⟨p02.trans s3.1, ?_, s2.2.2.1.mono s3.1 (by omega),
    s3.2.2.1.mono (IsPrefix.refl _) (by omega), fun inp => ?_, fun inp => ?_⟩
  · have h1 := s1.2.1; have h2 := s2.2.1; have h3 := s3.2.1; omega
  · rw [evalWire_of_isPrefix s3.1 inp s2.2.2.1.lt_size, s2.2.2.2 inp,
      evalWire_of_isPrefix s1.1 inp hx.lt_size, s1.2.2.2 inp]
  · rw [s3.2.2.2 inp, evalWire_of_isPrefix p02 inp hx.lt_size,
      evalWire_of_isPrefix p02 inp hy.lt_size, evalWire_of_isPrefix p02 inp hz.lt_size]

/-- Helper emitting `k` parallel full-adder bits for indices `< k`. -/
private def emitAdd3To2Aux {V width : Nat} (b : BoolCircuitBuilder V)
    (x y z : Fin width → Nat) (zWire : Nat) :
    (k : Nat) → k ≤ width →
      BoolCircuitBuilder V × (Fin k → Nat) × (Fin k → Nat)
  | 0, _ => (b, fun i => Fin.elim0 i, fun i => Fin.elim0 i)
  | k + 1, hk =>
    let r₁ := emitAdd3To2Aux b x y z zWire k (by omega)
    let idx : Fin width := ⟨k, hk⟩
    let r₂ := emitFullAdderBit r₁.1 (x idx) (y idx) (z idx)
    (r₂.1,
     fun i => if h : i.val < k then r₁.2.1 ⟨i.val, h⟩ else r₂.2.1,
     fun i => if h : i.val < k then r₁.2.2 ⟨i.val, h⟩ else r₂.2.2)

private theorem emitAdd3To2Aux_spec {V width : Nat} (b : BoolCircuitBuilder V)
    {D : Nat} (x y z : Fin width → Nat) (zWire : Nat)
    (hx : BitVecBounded b D x) (hy : BitVecBounded b D y) (hz : BitVecBounded b D z)
    (k : Nat) (hk : k ≤ width) :
    let r := emitAdd3To2Aux b x y z zWire k hk
    IsPrefix b r.1 ∧ r.1.size = b.size + 15 * k ∧
      BitVecBounded r.1 (D + 6) r.2.1 ∧ BitVecBounded r.1 (D + 6) r.2.2 ∧
      (∀ inp (i : Fin k), r.1.evalWire inp (r.2.1 i) =
        xor (b.evalWire inp (x ⟨i.val, by omega⟩))
            (xor (b.evalWire inp (y ⟨i.val, by omega⟩))
                 (b.evalWire inp (z ⟨i.val, by omega⟩)))) ∧
      (∀ inp (i : Fin k), r.1.evalWire inp (r.2.2 i) =
        boolMaj (b.evalWire inp (x ⟨i.val, by omega⟩))
                (b.evalWire inp (y ⟨i.val, by omega⟩))
                (b.evalWire inp (z ⟨i.val, by omega⟩))) := by
  induction k with
  | zero =>
    refine ⟨IsPrefix.refl b, by simp [emitAdd3To2Aux], fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    have hprev := ih (by omega); dsimp only at hprev
    dsimp only [emitAdd3To2Aux]
    set b₁ := (emitAdd3To2Aux b x y z zWire k (by omega)).1
    set sPrev := (emitAdd3To2Aux b x y z zWire k (by omega)).2.1
    set cPrev := (emitAdd3To2Aux b x y z zWire k (by omega)).2.2
    let idx : Fin width := ⟨k, hk⟩
    have hfa := emitFullAdderBit_spec b₁
      ((hx idx).mono hprev.1 (le_refl D))
      ((hy idx).mono hprev.1 (le_refl D))
      ((hz idx).mono hprev.1 (le_refl D)); dsimp only at hfa
    set b₂ := (emitFullAdderBit b₁ (x idx) (y idx) (z idx)).1
    set sK := (emitFullAdderBit b₁ (x idx) (y idx) (z idx)).2.1
    set cK := (emitFullAdderBit b₁ (x idx) (y idx) (z idx)).2.2
    refine ⟨hprev.1.trans hfa.1, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := hprev.2.1; have h2 := hfa.2.1; omega
    · intro i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact (hprev.2.2.1 ⟨i.val, hi⟩).mono hfa.1 (le_refl _)
      · simp only [hi, ↓reduceDIte]
        exact hfa.2.2.1
    · intro i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact (hprev.2.2.2.1 ⟨i.val, hi⟩).mono hfa.1 (le_refl _)
      · simp only [hi, ↓reduceDIte]
        exact hfa.2.2.2.1
    · intro inp i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        rw [evalWire_of_isPrefix hfa.1 inp (hprev.2.2.1 ⟨i.val, hi⟩).lt_size]
        exact hprev.2.2.2.2.1 inp ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        have heq : i.val = k := by omega
        rw [hfa.2.2.2.2.1 inp, evalWire_of_isPrefix hprev.1 inp (hx idx).lt_size,
          evalWire_of_isPrefix hprev.1 inp (hy idx).lt_size,
          evalWire_of_isPrefix hprev.1 inp (hz idx).lt_size]
        simp [idx, heq]
    · intro inp i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        rw [evalWire_of_isPrefix hfa.1 inp (hprev.2.2.2.1 ⟨i.val, hi⟩).lt_size]
        exact hprev.2.2.2.2.2 inp ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        have heq : i.val = k := by omega
        rw [hfa.2.2.2.2.2 inp, evalWire_of_isPrefix hprev.1 inp (hx idx).lt_size,
          evalWire_of_isPrefix hprev.1 inp (hy idx).lt_size,
          evalWire_of_isPrefix hprev.1 inp (hz idx).lt_size]
        simp [idx, heq]

/-- Emit a constant-depth (`+6`) `3`-to-`2` carry-save adder on `width`-bit wire vectors. -/
def emitAdd3To2 {V width : Nat} (b : BoolCircuitBuilder V)
    (x y z : Fin width → Nat) :
    BoolCircuitBuilder V × (Fin width → Nat) × (Fin width → Nat) :=
  let r₀ := b.emit (.const false)
  let r₁ := emitAdd3To2Aux r₀.1 x y z r₀.2 width (le_refl width)
  (r₁.1, r₁.2.1, fun i => if h : i.val = 0 then r₀.2 else r₁.2.2 ⟨i.val - 1, by omega⟩)

/-- Specification of `emitAdd3To2`: constant depth `+6`, size `15 * width + 1`, exact sum
preservation whenever `val(x) + val(y) + val(z) < 2 ^ width`. -/
theorem emitAdd3To2_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y z : Fin width → Nat)
    (hx : BitVecBounded b D x) (hy : BitVecBounded b D y) (hz : BitVecBounded b D z) :
    let r := emitAdd3To2 b x y z
    IsPrefix b r.1 ∧ r.1.size = b.size + 15 * width + 1 ∧
      BitVecBounded r.1 (D + 6) r.2.1 ∧ BitVecBounded r.1 (D + 6) r.2.2 ∧
      ∀ inp,
        evalBitVecWires b inp x + evalBitVecWires b inp y + evalBitVecWires b inp z < 2 ^ width →
        evalBitVecWires r.1 inp r.2.1 + evalBitVecWires r.1 inp r.2.2 =
          evalBitVecWires b inp x + evalBitVecWires b inp y + evalBitVecWires b inp z := by
  dsimp only [emitAdd3To2]
  have s0 := emit_const_spec b false D; dsimp only at s0
  set b₀ := (b.emit (.const false)).1
  set zWire := (b.emit (.const false)).2
  have s1 := emitAdd3To2Aux_spec b₀ x y z zWire
    (hx.mono s0.1 (le_refl D)) (hy.mono s0.1 (le_refl D)) (hz.mono s0.1 (le_refl D))
    width (le_refl width); dsimp only at s1
  set b₁ := (emitAdd3To2Aux b₀ x y z zWire width (le_refl width)).1
  set sVec := (emitAdd3To2Aux b₀ x y z zWire width (le_refl width)).2.1
  set cRaw := (emitAdd3To2Aux b₀ x y z zWire width (le_refl width)).2.2
  refine ⟨s0.1.trans s1.1, ?_, s1.2.2.1, ?_, fun inp hlt => ?_⟩
  · have h0 := s0.2.1; have h1 := s1.2.1; omega
  · intro i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte]
      exact s0.2.2.1.mono s1.1 (by omega)
    · simp only [hi, ↓reduceDIte]
      exact s1.2.2.2.1 ⟨i.val - 1, by omega⟩
  · let xb := fun i => b.evalWire inp (x i)
    let yb := fun i => b.evalWire inp (y i)
    let zb := fun i => b.evalWire inp (z i)
    have hsEq : (fun i => b₁.evalWire inp (sVec i)) = add3To2Sum xb yb zb := by
      funext i
      rw [s1.2.2.2.2.1 inp i]
      have hx0 := evalWire_of_isPrefix s0.1 inp (hx i).lt_size
      have hy0 := evalWire_of_isPrefix s0.1 inp (hy i).lt_size
      have hz0 := evalWire_of_isPrefix s0.1 inp (hz i).lt_size
      change xor (b₀.evalWire inp (x i)) (xor (b₀.evalWire inp (y i)) (b₀.evalWire inp (z i))) =
        xor (b.evalWire inp (x i)) (xor (b.evalWire inp (y i)) (b.evalWire inp (z i)))
      rw [hx0, hy0, hz0]
    have hcEq : (fun i => b₁.evalWire inp
        (if h : i.val = 0 then zWire else cRaw ⟨i.val - 1, by omega⟩)) =
        add3To2Carry xb yb zb := by
      funext i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, add3To2Carry]
        rw [evalWire_of_isPrefix s1.1 inp s0.2.2.1.lt_size, s0.2.2.2 inp]
      · simp only [hi, ↓reduceDIte, add3To2Carry]
        rw [s1.2.2.2.2.2 inp ⟨i.val - 1, by omega⟩]
        let j : Fin width := ⟨i.val - 1, by omega⟩
        have hx0 := evalWire_of_isPrefix s0.1 inp (hx j).lt_size
        have hy0 := evalWire_of_isPrefix s0.1 inp (hy j).lt_size
        have hz0 := evalWire_of_isPrefix s0.1 inp (hz j).lt_size
        change boolMaj (b₀.evalWire inp (x j)) (b₀.evalWire inp (y j)) (b₀.evalWire inp (z j)) =
          boolMaj (b.evalWire inp (x j)) (b.evalWire inp (y j)) (b.evalWire inp (z j))
        rw [hx0, hy0, hz0]
    unfold evalBitVecWires at hlt ⊢
    rw [hsEq, hcEq]
    exact bitVecNat_add3To2 xb yb zb hlt

/-- Emit a constant-depth (`+12`) `4`-to-`2` compressor combining two redundant-binary pairs
`(s₁, c₁)` and `(s₂, c₂)` into a single pair `(s', c')`. -/
def emitAdd4To2 {V width : Nat} (b : BoolCircuitBuilder V)
    (s₁ c₁ s₂ c₂ : Fin width → Nat) :
    BoolCircuitBuilder V × (Fin width → Nat) × (Fin width → Nat) :=
  let r₁ := emitAdd3To2 b s₁ c₁ s₂
  emitAdd3To2 r₁.1 r₁.2.1 r₁.2.2 c₂

/-- Specification of `emitAdd4To2`: constant depth `+12`, size `30 * width + 2`, exact sum
preservation whenever `val(s₁) + val(c₁) + val(s₂) + val(c₂) < 2 ^ width`. -/
theorem emitAdd4To2_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (s₁ c₁ s₂ c₂ : Fin width → Nat)
    (hs₁ : BitVecBounded b D s₁) (hc₁ : BitVecBounded b D c₁)
    (hs₂ : BitVecBounded b D s₂) (hc₂ : BitVecBounded b D c₂) :
    let r := emitAdd4To2 b s₁ c₁ s₂ c₂
    IsPrefix b r.1 ∧ r.1.size = b.size + 30 * width + 2 ∧
      BitVecBounded r.1 (D + 12) r.2.1 ∧ BitVecBounded r.1 (D + 12) r.2.2 ∧
      ∀ inp,
        evalBitVecWires b inp s₁ + evalBitVecWires b inp c₁ +
          evalBitVecWires b inp s₂ + evalBitVecWires b inp c₂ < 2 ^ width →
        evalBitVecWires r.1 inp r.2.1 + evalBitVecWires r.1 inp r.2.2 =
          evalBitVecWires b inp s₁ + evalBitVecWires b inp c₁ +
            evalBitVecWires b inp s₂ + evalBitVecWires b inp c₂ := by
  dsimp only [emitAdd4To2]
  have p1 := emitAdd3To2_spec b s₁ c₁ s₂ hs₁ hc₁ hs₂; dsimp only at p1
  set b₁ := (emitAdd3To2 b s₁ c₁ s₂).1
  set t := (emitAdd3To2 b s₁ c₁ s₂).2.1
  set d₁ := (emitAdd3To2 b s₁ c₁ s₂).2.2
  have p2 := emitAdd3To2_spec b₁ t d₁ c₂ p1.2.2.1 p1.2.2.2.1 (hc₂.mono p1.1 (by omega))
  dsimp only at p2
  refine ⟨p1.1.trans p2.1, ?_, ?_, ?_, fun inp hlt => ?_⟩
  · have h1 := p1.2.1; have h2 := p2.2.1; omega
  · exact p2.2.2.1.mono (IsPrefix.refl _) (by omega)
  · exact p2.2.2.2.1.mono (IsPrefix.refl _) (by omega)
  · have hlt1 : evalBitVecWires b inp s₁ + evalBitVecWires b inp c₁ +
        evalBitVecWires b inp s₂ < 2 ^ width := by omega
    have heq1 := p1.2.2.2.2 inp hlt1
    have hc₂Eq := evalBitVecWires_of_isPrefix p1.1 inp hc₂
    have hlt2 : evalBitVecWires b₁ inp t + evalBitVecWires b₁ inp d₁ +
        evalBitVecWires b₁ inp c₂ < 2 ^ width := by omega
    have heq2 := p2.2.2.2.2 inp hlt2
    omega

/-- Helper emitting a `k`-bit ripple-carry adder from LSB to bit `k - 1`. -/
private def emitRippleAddAux {V width : Nat} (b : BoolCircuitBuilder V)
    (x y : Fin width → Nat) (cin : Nat) :
    (k : Nat) → k ≤ width → BoolCircuitBuilder V × (Fin k → Nat) × Nat
  | 0, _ => (b, fun i => Fin.elim0 i, cin)
  | k + 1, hk =>
    let r₁ := emitRippleAddAux b x y cin k (by omega)
    let idx : Fin width := ⟨k, hk⟩
    let r₂ := emitFullAdderBit r₁.1 (x idx) (y idx) r₁.2.2
    (r₂.1, fun i => if h : i.val < k then r₁.2.1 ⟨i.val, h⟩ else r₂.2.1, r₂.2.2)

private theorem emitRippleAddAux_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y : Fin width → Nat) (cin : Nat)
    (hx : BitVecBounded b D x) (hy : BitVecBounded b D y) (hcin : WireBounded b D cin)
    (k : Nat) (hk : k ≤ width) :
    let r := emitRippleAddAux b x y cin k hk
    IsPrefix b r.1 ∧ r.1.size = b.size + 15 * k ∧
      BitVecBounded r.1 (D + 6 * k) r.2.1 ∧ WireBounded r.1 (D + 6 * k) r.2.2 ∧
      ∀ inp,
        (∑ i : Fin k, if r.1.evalWire inp (r.2.1 i) then 2 ^ i.val else 0) +
          (if r.1.evalWire inp r.2.2 then 2 ^ k else 0) =
        (∑ i : Fin k, if b.evalWire inp (x ⟨i.val, by omega⟩) then 2 ^ i.val else 0) +
          (∑ i : Fin k, if b.evalWire inp (y ⟨i.val, by omega⟩) then 2 ^ i.val else 0) +
          (if b.evalWire inp cin then 1 else 0) := by
  induction k with
  | zero =>
    refine ⟨IsPrefix.refl b, by simp [emitRippleAddAux], fun i => Fin.elim0 i, hcin, fun inp => ?_⟩
    simp [emitRippleAddAux]
  | succ k ih =>
    have hprev := ih (by omega); dsimp only at hprev
    dsimp only [emitRippleAddAux]
    set b₁ := (emitRippleAddAux b x y cin k (by omega)).1
    set sPrev := (emitRippleAddAux b x y cin k (by omega)).2.1
    set cPrev := (emitRippleAddAux b x y cin k (by omega)).2.2
    let idx : Fin width := ⟨k, hk⟩
    have hfa := emitFullAdderBit_spec b₁
      ((hx idx).mono hprev.1 (by omega))
      ((hy idx).mono hprev.1 (by omega))
      hprev.2.2.2.1; dsimp only at hfa
    set b₂ := (emitFullAdderBit b₁ (x idx) (y idx) cPrev).1
    set sK := (emitFullAdderBit b₁ (x idx) (y idx) cPrev).2.1
    set cK := (emitFullAdderBit b₁ (x idx) (y idx) cPrev).2.2
    refine ⟨hprev.1.trans hfa.1, ?_, ?_, ?_, fun inp => ?_⟩
    · have h1 := hprev.2.1; have h2 := hfa.2.1; omega
    · intro i
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact (hprev.2.2.1 ⟨i.val, hi⟩).mono hfa.1 (by omega)
      · simp only [hi, ↓reduceDIte]
        exact hfa.2.2.1.mono (IsPrefix.refl _) (by omega)
    · exact hfa.2.2.2.1.mono (IsPrefix.refl _) (by omega)
    · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hcast :
          (∑ i : Fin k,
            if b₂.evalWire inp (if h : i.castSucc.val < k then sPrev ⟨i.castSucc.val, h⟩ else sK)
            then 2 ^ i.castSucc.val else 0) =
          ∑ i : Fin k, if b₁.evalWire inp (sPrev i) then 2 ^ i.val else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
        simp only [evalWire_of_isPrefix hfa.1 inp (hprev.2.2.1 i).lt_size]
      rw [hcast]
      have hltkk : ¬(k < k) := Nat.lt_irrefl k
      simp only [Fin.val_last, hltkk, ↓reduceDIte]
      have hsK : b₂.evalWire inp sK =
          xor (b.evalWire inp (x idx)) (xor (b.evalWire inp (y idx)) (b₁.evalWire inp cPrev)) := by
        rw [hfa.2.2.2.2.1 inp, evalWire_of_isPrefix hprev.1 inp (hx idx).lt_size,
          evalWire_of_isPrefix hprev.1 inp (hy idx).lt_size]
      have hcK : b₂.evalWire inp cK =
          boolMaj (b.evalWire inp (x idx)) (b.evalWire inp (y idx)) (b₁.evalWire inp cPrev) := by
        rw [hfa.2.2.2.2.2 inp, evalWire_of_isPrefix hprev.1 inp (hx idx).lt_size,
          evalWire_of_isPrefix hprev.1 inp (hy idx).lt_size]
      simp only [hsK, hcK]
      have hprevEq := hprev.2.2.2.2 inp
      have hbitK :
          (if xor (b.evalWire inp (x idx)) (xor (b.evalWire inp (y idx)) (b₁.evalWire inp cPrev))
           then 2 ^ k else 0) +
          (if boolMaj (b.evalWire inp (x idx)) (b.evalWire inp (y idx)) (b₁.evalWire inp cPrev)
           then 2 ^ (k + 1) else 0) =
          (if b.evalWire inp (x idx) then 2 ^ k else 0) +
          (if b.evalWire inp (y idx) then 2 ^ k else 0) +
          (if b₁.evalWire inp cPrev then 2 ^ k else 0) := by
        rw [Nat.pow_succ]
        by_cases ha : b.evalWire inp (x idx) = true <;>
          by_cases hb : b.evalWire inp (y idx) = true <;>
          by_cases hc : b₁.evalWire inp cPrev = true <;>
          simp [boolMaj, ha, hb, hc] <;> omega
      have hxcast : (∑ i : Fin k, if b.evalWire inp (x ⟨i.castSucc.val, by omega⟩)
          then 2 ^ i.castSucc.val else 0) =
          ∑ i : Fin k, if b.evalWire inp (x ⟨i.val, by omega⟩) then 2 ^ i.val else 0 := rfl
      have hycast : (∑ i : Fin k, if b.evalWire inp (y ⟨i.castSucc.val, by omega⟩)
          then 2 ^ i.castSucc.val else 0) =
          ∑ i : Fin k, if b.evalWire inp (y ⟨i.val, by omega⟩) then 2 ^ i.val else 0 := rfl
      rw [hxcast, hycast]
      change _ + _ + _ = _ + (if b.evalWire inp (x idx) then 2 ^ k else 0) +
        (_ + (if b.evalWire inp (y idx) then 2 ^ k else 0)) + _
      omega

/-- Emit a `width`-bit ripple-carry adder of depth `+ 6 * width` and size `15 * width + 1`. -/
def emitRippleAdd {V width : Nat} (b : BoolCircuitBuilder V)
    (x y : Fin width → Nat) : BoolCircuitBuilder V × (Fin width → Nat) :=
  let r₀ := b.emit (.const false)
  let r₁ := emitRippleAddAux r₀.1 x y r₀.2 width (le_refl width)
  (r₁.1, r₁.2.1)

/-- Specification of `emitRippleAdd`: exact unsigned sum when `val(x) + val(y) < 2 ^ width`. -/
theorem emitRippleAdd_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y : Fin width → Nat) (hx : BitVecBounded b D x) (hy : BitVecBounded b D y) :
    let r := emitRippleAdd b x y
    IsPrefix b r.1 ∧ r.1.size = b.size + 15 * width + 1 ∧
      BitVecBounded r.1 (D + 6 * width) r.2 ∧
      ∀ inp,
        evalBitVecWires b inp x + evalBitVecWires b inp y < 2 ^ width →
        evalBitVecWires r.1 inp r.2 = evalBitVecWires b inp x + evalBitVecWires b inp y := by
  dsimp only [emitRippleAdd]
  have s0 := emit_const_spec b false D; dsimp only at s0
  set b₀ := (b.emit (.const false)).1
  set zWire := (b.emit (.const false)).2
  have s1 := emitRippleAddAux_spec b₀ x y zWire
    (hx.mono s0.1 (le_refl D)) (hy.mono s0.1 (le_refl D)) s0.2.2.1 width (le_refl width)
  dsimp only at s1
  refine ⟨s0.1.trans s1.1, ?_, s1.2.2.1, fun inp hlt => ?_⟩
  · have h0 := s0.2.1; have h1 := s1.2.1; omega
  · have heq := s1.2.2.2.2 inp
    rw [s0.2.2.2 inp] at heq
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
    have hxEq : (∑ i : Fin width, if b₀.evalWire inp (x ⟨i.val, by omega⟩) then 2 ^ i.val else 0) =
        evalBitVecWires b inp x := by
      unfold evalBitVecWires bitVecNat
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [evalWire_of_isPrefix s0.1 inp (hx i).lt_size]
    have hyEq : (∑ i : Fin width, if b₀.evalWire inp (y ⟨i.val, by omega⟩) then 2 ^ i.val else 0) =
        evalBitVecWires b inp y := by
      unfold evalBitVecWires bitVecNat
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [evalWire_of_isPrefix s0.1 inp (hy i).lt_size]
    rw [hxEq, hyEq] at heq
    unfold evalBitVecWires bitVecNat at heq hlt ⊢
    dsimp only at heq hlt ⊢
    split_ifs at heq <;> omega

/-- Balanced binary tree of `4`-to-`2` compressors summing a list of Boolean wires into a
redundant-binary pair `(s, c)` of `width`-bit vectors in `12 * ceilLog2 ws.length` depth. -/
private def emitPopcountTree {V : Nat} (width : Nat) (b : BoolCircuitBuilder V)
    (ws : List Nat) : BoolCircuitBuilder V × (Fin width → Nat) × (Fin width → Nat) :=
  match h : ws.length with
  | 0 =>
    let r₀ := b.emit (.const false)
    (r₀.1, fun _ => r₀.2, fun _ => r₀.2)
  | 1 =>
    let r₀ := b.emit (.const false)
    let w := ws.head (by intro hnil; simp [hnil] at h)
    (r₀.1, fun i => if i.val = 0 then w else r₀.2, fun _ => r₀.2)
  | k + 2 =>
    let mid := (k + 2) / 2
    let r₁ := emitPopcountTree width b (ws.take mid)
    let r₂ := emitPopcountTree width r₁.1 (ws.drop mid)
    emitAdd4To2 r₂.1 r₁.2.1 r₁.2.2 r₂.2.1 r₂.2.2
termination_by ws.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

private theorem emitPopcountTree_spec {V : Nat} (width : Nat) (hwPos : 1 ≤ width)
    (b : BoolCircuitBuilder V) (ws : List Nat) {D : Nat}
    (hws : ∀ w ∈ ws, WireBounded b D w) (hcap : ws.length < 2 ^ width) :
    let r := emitPopcountTree width b ws
    IsPrefix b r.1 ∧
      r.1.size ≤ b.size + 1 + (30 * width + 3) * (ws.length - 1) ∧
      BitVecBounded r.1 (D + 12 * ceilLog2 ws.length) r.2.1 ∧
      BitVecBounded r.1 (D + 12 * ceilLog2 ws.length) r.2.2 ∧
      ∀ inp,
        evalBitVecWires r.1 inp r.2.1 + evalBitVecWires r.1 inp r.2.2 =
          ws.countP (fun w => b.evalWire inp w) := by
  induction hlen : ws.length using Nat.strong_induction_on generalizing b ws with
  | h m ih =>
    match m with
    | 0 =>
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [emitPopcountTree, List.length_nil, ceilLog2, Nat.mul_zero, Nat.add_zero,
        List.countP_nil]
      have s0 := emit_const_spec b false D; dsimp only at s0
      refine ⟨s0.1, by have h0 := s0.2.1; omega, fun _ => s0.2.2.1, fun _ => s0.2.2.1, fun inp => ?_⟩
      unfold evalBitVecWires bitVecNat
      simp [s0.2.2.2 inp]
    | 1 =>
      rcases List.length_eq_one_iff.mp hlen with ⟨w, rfl⟩
      simp only [emitPopcountTree, List.length_singleton, List.head_cons, ceilLog2,
        Nat.mul_zero, Nat.add_zero, List.countP_cons, List.countP_nil]
      have s0 := emit_const_spec b false D; dsimp only at s0
      set b₁ := (b.emit (.const false)).1
      set z := (b.emit (.const false)).2
      refine ⟨s0.1, by have h0 := s0.2.1; omega, ?_, fun _ => s0.2.2.1, fun inp => ?_⟩
      · intro i
        dsimp only
        split_ifs
        · exact (hws w (by simp)).mono s0.1 (le_refl D)
        · exact s0.2.2.1
      · have hz0 : evalBitVecWires b₁ inp (fun _ : Fin width => z) = 0 := by
          unfold evalBitVecWires bitVecNat
          have hzF : b₁.evalWire inp z = false := s0.2.2.2 inp
          simp [hzF]
        rw [hz0, Nat.add_zero, Nat.zero_add]
        unfold evalBitVecWires bitVecNat
        cases width with
        | zero => omega
        | succ k =>
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, pow_zero, Fin.val_succ, Nat.succ_ne_zero]
          have hzF : b₁.evalWire inp z = false := s0.2.2.2 inp
          have htail : (∑ x : Fin k, if b₁.evalWire inp z then 2 ^ (x.val + 1) else 0) = 0 := by
            simp [hzF]
          rw [htail, Nat.add_zero]
          simp only [evalWire_of_isPrefix s0.1 inp (hws w (by simp)).lt_size]
    | k + 2 =>
      have hmid1 : (ws.take ((k + 2) / 2)).length < k + 2 := by
        rw [List.length_take, hlen]; omega
      have hmid2 : (ws.drop ((k + 2) / 2)).length < k + 2 := by
        rw [List.length_drop, hlen]; omega
      have hlen1 : (ws.take ((k + 2) / 2)).length = (k + 2) / 2 := by
        rw [List.length_take, hlen]; omega
      have hlen2 : (ws.drop ((k + 2) / 2)).length = (k + 2) - (k + 2) / 2 := by
        rw [List.length_drop, hlen]
      have s1 := ih _ hmid1 b (ws.take ((k + 2) / 2))
        (fun w hw => hws w (List.mem_of_mem_take hw)) (by omega) rfl; dsimp only at s1
      set b₁ := (emitPopcountTree width b (ws.take ((k + 2) / 2))).1
      set s₁ := (emitPopcountTree width b (ws.take ((k + 2) / 2))).2.1
      set c₁ := (emitPopcountTree width b (ws.take ((k + 2) / 2))).2.2
      have s2 := ih _ hmid2 b₁ (ws.drop ((k + 2) / 2))
        (fun w hw => (hws w (List.mem_of_mem_drop hw)).mono s1.1 (le_refl D)) (by omega) rfl
      dsimp only at s2
      set b₂ := (emitPopcountTree width b₁ (ws.drop ((k + 2) / 2))).1
      set s₂ := (emitPopcountTree width b₁ (ws.drop ((k + 2) / 2))).2.1
      set c₂ := (emitPopcountTree width b₁ (ws.drop ((k + 2) / 2))).2.2
      have hc1 : ceilLog2 (ws.take ((k + 2) / 2)).length ≤ ceilLog2 ((k + 2 + 1) / 2) :=
        ceilLog2_mono (by omega)
      have hc2 : ceilLog2 (ws.drop ((k + 2) / 2)).length ≤ ceilLog2 ((k + 2 + 1) / 2) :=
        ceilLog2_mono (by omega)
      have hs₁' : BitVecBounded b₂ (D + 12 * ceilLog2 ((k + 2 + 1) / 2)) s₁ :=
        s1.2.2.1.mono s2.1 (by omega)
      have hc₁' : BitVecBounded b₂ (D + 12 * ceilLog2 ((k + 2 + 1) / 2)) c₁ :=
        s1.2.2.2.1.mono s2.1 (by omega)
      have hs₂' : BitVecBounded b₂ (D + 12 * ceilLog2 ((k + 2 + 1) / 2)) s₂ :=
        s2.2.2.1.mono (IsPrefix.refl _) (by omega)
      have hc₂' : BitVecBounded b₂ (D + 12 * ceilLog2 ((k + 2 + 1) / 2)) c₂ :=
        s2.2.2.2.1.mono (IsPrefix.refl _) (by omega)
      have h4 := emitAdd4To2_spec b₂ s₁ c₁ s₂ c₂ hs₁' hc₁' hs₂' hc₂'; dsimp only at h4
      have hunf : emitPopcountTree width b ws = emitAdd4To2 b₂ s₁ c₁ s₂ c₂ := by
        rw [emitPopcountTree]
        split
        · omega
        · omega
        · rename_i k' hk'
          have hkEq : k' = k := by omega
          subst hkEq
          rfl
      rw [hunf]
      have hcl : ceilLog2 (k + 2) = ceilLog2 ((k + 2 + 1) / 2) + 1 := by
        rw [ceilLog2]
      have hsz : (emitAdd4To2 b₂ s₁ c₁ s₂ c₂).1.size ≤
          b.size + 1 + (30 * width + 3) * (k + 2 - 1) := by
        have hsz1 := s1.2.1
        have hsz2 := s2.2.1
        have hsz4 := h4.2.1
        rw [hlen1] at hsz1
        rw [hlen2] at hsz2
        have hsumSub : ((k + 2) / 2 - 1) + ((k + 2) - (k + 2) / 2 - 1) + 1 = k + 2 - 1 := by
          omega
        have hmul : (30 * width + 3) * ((k + 2) / 2 - 1) +
            (30 * width + 3) * ((k + 2) - (k + 2) / 2 - 1) + (30 * width + 3) =
            (30 * width + 3) * (k + 2 - 1) := by
          rw [← hsumSub]
          ring
        linarith
      refine ⟨s1.1.trans (s2.1.trans h4.1), hsz, ?_, ?_, fun inp => ?_⟩
      · exact h4.2.2.1.mono (IsPrefix.refl _) (by rw [hcl]; omega)
      · exact h4.2.2.2.1.mono (IsPrefix.refl _) (by rw [hcl]; omega)
      · have hs1Eq := evalBitVecWires_of_isPrefix s2.1 inp s1.2.2.1
        have hc1Eq := evalBitVecWires_of_isPrefix s2.1 inp s1.2.2.2.1
        have hcnt1 := s1.2.2.2.2 inp
        have hcnt2 := s2.2.2.2.2 inp
        have hdrop_cnt : (ws.drop ((k + 2) / 2)).countP (fun w => b₁.evalWire inp w) =
            (ws.drop ((k + 2) / 2)).countP (fun w => b.evalWire inp w) := by
          refine List.countP_congr (fun w hw => ?_)
          rw [evalWire_of_isPrefix s1.1 inp (hws w (List.mem_of_mem_drop hw)).lt_size]
        rw [hdrop_cnt] at hcnt2
        have htot_cnt :
            (ws.take ((k + 2) / 2)).countP (fun w => b.evalWire inp w) +
              (ws.drop ((k + 2) / 2)).countP (fun w => b.evalWire inp w) =
            ws.countP (fun w => b.evalWire inp w) := by
          rw [← List.countP_append, List.take_append_drop]
        have hcnt_le : ws.countP (fun w => b.evalWire inp w) ≤ ws.length :=
          List.countP_le_length
        have hlt4 : evalBitVecWires b₂ inp s₁ + evalBitVecWires b₂ inp c₁ +
            evalBitVecWires b₂ inp s₂ + evalBitVecWires b₂ inp c₂ < 2 ^ width := by
          rw [hs1Eq, hc1Eq]; omega
        rw [h4.2.2.2.2 inp hlt4, hs1Eq, hc1Eq]
        omega

/-- Emit an `O(log ws.length + width)`-depth population counter summing a list of Boolean wires
into a `width`-bit binary wire vector. -/
def emitPopcount {V : Nat} (width : Nat) (b : BoolCircuitBuilder V)
    (ws : List Nat) : BoolCircuitBuilder V × (Fin width → Nat) :=
  let r₁ := emitPopcountTree width b ws
  emitRippleAdd r₁.1 r₁.2.1 r₁.2.2

/-- Exact specification of `emitPopcount`: depth `+ 12 * (Nat.log2 ws.length + 1) + 6 * width`,
size `O(width * (ws.length + 1))`, exact population count whenever `ws.length < 2 ^ width`. -/
theorem emitPopcount_spec {V : Nat} (width : Nat) (hwPos : 1 ≤ width)
    (b : BoolCircuitBuilder V) (ws : List Nat) {D : Nat}
    (hws : ∀ w ∈ ws, WireBounded b D w) (hcap : ws.length < 2 ^ width) :
    let r := emitPopcount width b ws
    IsPrefix b r.1 ∧
      r.1.size ≤ b.size + (30 * width + 3) * (ws.length + 1) + 15 * width + 1 ∧
      BitVecBounded r.1 (D + 12 * (Nat.log2 ws.length + 1) + 6 * width) r.2 ∧
      ∀ inp, evalBitVecWires r.1 inp r.2 = ws.countP (fun w => b.evalWire inp w) := by
  dsimp only [emitPopcount]
  have ht := emitPopcountTree_spec width hwPos b ws hws hcap; dsimp only at ht
  set b₁ := (emitPopcountTree width b ws).1
  set s := (emitPopcountTree width b ws).2.1
  set c := (emitPopcountTree width b ws).2.2
  have ha := emitRippleAdd_spec b₁ s c ht.2.2.1 ht.2.2.2.1; dsimp only at ha
  have hcl := ceilLog2_le_log2_add_one' ws.length
  refine ⟨ht.1.trans ha.1, ?_, ha.2.2.1.mono (IsPrefix.refl _) (by omega), fun inp => ?_⟩
  · have h1 := ht.2.1; have h2 := ha.2.1
    have hmul : (30 * width + 3) * (ws.length - 1) + 1 ≤ (30 * width + 3) * (ws.length + 1) := by
      have hle : ws.length - 1 + 1 ≤ ws.length + 1 := by omega
      calc
        (30 * width + 3) * (ws.length - 1) + 1
            ≤ (30 * width + 3) * (ws.length - 1) + (30 * width + 3) := by omega
        _ = (30 * width + 3) * ((ws.length - 1) + 1) := by ring
        _ ≤ (30 * width + 3) * (ws.length + 1) := Nat.mul_le_mul_left _ hle
    omega
  · have hcnt := ht.2.2.2.2 inp
    have hle : ws.countP (fun w => b.evalWire inp w) ≤ ws.length := List.countP_le_length
    rw [ha.2.2.2 inp (by omega), hcnt]

/-- Helper emitting bit-vector equality over the first `k` bits. -/
private def emitBitVecEqAux {V width : Nat} (b : BoolCircuitBuilder V)
    (x y : Fin width → Nat) : (k : Nat) → k ≤ width → BoolCircuitBuilder V × Nat
  | 0, _ => b.emit (.const true)
  | k + 1, hk =>
    let r₁ := emitBitVecEqAux b x y k (by omega)
    let idx : Fin width := ⟨k, hk⟩
    let r₂ := emitIff r₁.1 (x idx) (y idx)
    r₂.1.emit (.and r₁.2 r₂.2)

private theorem emitBitVecEqAux_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y : Fin width → Nat) (hx : BitVecBounded b D x) (hy : BitVecBounded b D y)
    (k : Nat) (hk : k ≤ width) :
    let r := emitBitVecEqAux b x y k hk
    IsPrefix b r.1 ∧ r.1.size = b.size + 6 * k + 1 ∧
      WireBounded r.1 (D + 4 * k) r.2 ∧
      ∀ inp, r.1.evalWire inp r.2 =
        decide (∀ i : Fin k,
          b.evalWire inp (x ⟨i.val, by omega⟩) = b.evalWire inp (y ⟨i.val, by omega⟩)) := by
  induction k with
  | zero =>
    have s0 := emit_const_spec b true D
    refine ⟨s0.1, by simp [emitBitVecEqAux, s0.2.1], s0.2.2.1, fun inp => ?_⟩
    simp [emitBitVecEqAux, s0.2.2.2 inp]
  | succ k ih =>
    have hprev := ih (by omega); dsimp only at hprev
    dsimp only [emitBitVecEqAux]
    set b₁ := (emitBitVecEqAux b x y k (by omega)).1
    set acc := (emitBitVecEqAux b x y k (by omega)).2
    let idx : Fin width := ⟨k, hk⟩
    have siff := emitIff_spec b₁ ((hx idx).mono hprev.1 (le_refl D))
      ((hy idx).mono hprev.1 (le_refl D)); dsimp only at siff
    set b₂ := (emitIff b₁ (x idx) (y idx)).1
    set eqK := (emitIff b₁ (x idx) (y idx)).2
    have hacc2 : WireBounded b₂ (D + 4 * k + 3) acc := hprev.2.2.1.mono siff.1 (by omega)
    have heq2 : WireBounded b₂ (D + 4 * k + 3) eqK := siff.2.2.1.mono (IsPrefix.refl _) (by omega)
    have sand := emit_and_spec b₂ hacc2 heq2; dsimp only at sand
    refine ⟨hprev.1.trans (siff.1.trans sand.1), ?_,
      sand.2.2.1.mono (IsPrefix.refl _) (by omega), fun inp => ?_⟩
    · have h1 := hprev.2.1; have h2 := siff.2.1; have h3 := sand.2.1; omega
    · rw [sand.2.2.2 inp, evalWire_of_isPrefix siff.1 inp hprev.2.2.1.lt_size,
        hprev.2.2.2 inp, siff.2.2.2 inp,
        evalWire_of_isPrefix hprev.1 inp (hx idx).lt_size,
        evalWire_of_isPrefix hprev.1 inp (hy idx).lt_size]
      by_cases hAll : ∀ i : Fin k,
          b.evalWire inp (x ⟨i.val, by omega⟩) = b.evalWire inp (y ⟨i.val, by omega⟩)
      · by_cases hK : b.evalWire inp (x idx) = b.evalWire inp (y idx)
        · have hSucc : ∀ i : Fin (k + 1),
              b.evalWire inp (x ⟨i.val, by omega⟩) = b.evalWire inp (y ⟨i.val, by omega⟩) := by
            intro i
            by_cases hi : i.val < k
            · exact hAll ⟨i.val, hi⟩
            · have heq : i.val = k := by omega
              simpa [idx, heq] using hK
          simp [hAll, hK, hSucc]
        · have hNot : ¬∀ i : Fin (k + 1),
              b.evalWire inp (x ⟨i.val, by omega⟩) = b.evalWire inp (y ⟨i.val, by omega⟩) := by
            intro h; exact hK (h ⟨k, Nat.lt_succ_self k⟩)
          simp [hAll, hK, hNot]
      · have hNot : ¬∀ i : Fin (k + 1),
            b.evalWire inp (x ⟨i.val, by omega⟩) = b.evalWire inp (y ⟨i.val, by omega⟩) := by
          intro h; exact hAll (fun i => h ⟨i.val, by omega⟩)
        simp [hAll, hNot]

/-- Equality of two `width`-bit unsigned numbers agrees with bitwise equality. -/
theorem bitVecNat_eq_iff {width : Nat} (x y : Fin width → Bool) :
    bitVecNat x = bitVecNat y ↔ ∀ i : Fin width, x i = y i := by
  constructor
  · intro h
    induction width with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      unfold bitVecNat at h
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
      have h1 : (∑ i : Fin k, if x i.castSucc then 2 ^ i.val else 0) < 2 ^ k := by
        simpa [bitVecNat] using bitVecNat_lt_pow (fun i : Fin k => x i.castSucc)
      have h2 : (∑ i : Fin k, if y i.castSucc then 2 ^ i.val else 0) < 2 ^ k := by
        simpa [bitVecNat] using bitVecNat_lt_pow (fun i : Fin k => y i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last] at h
      have hlast : x (Fin.last k) = y (Fin.last k) := by
        cases hx : x (Fin.last k) <;> cases hy : y (Fin.last k) <;>
          simp [hx, hy] at h ⊢ <;> omega
      have hlo : (∑ i : Fin k, if x i.castSucc then 2 ^ i.val else 0) =
          ∑ i : Fin k, if y i.castSucc then 2 ^ i.val else 0 := by
        rw [hlast] at h; omega
      have hprev := ih (fun i => x i.castSucc) (fun i => y i.castSucc) hlo
      intro i
      refine Fin.lastCases hlast (fun j => hprev j) i
  · intro h
    unfold bitVecNat
    refine Finset.sum_congr rfl (fun i _ => by rw [h i])

/-- Emit a `width`-bit equality comparator (`val(x) == val(y)`) in depth `+ 4 * width` and
size `6 * width + 1`. -/
def emitBitVecEq {V width : Nat} (b : BoolCircuitBuilder V)
    (x y : Fin width → Nat) : BoolCircuitBuilder V × Nat :=
  emitBitVecEqAux b x y width (le_refl width)

/-- Specification of `emitBitVecEq`. -/
theorem emitBitVecEq_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y : Fin width → Nat) (hx : BitVecBounded b D x) (hy : BitVecBounded b D y) :
    let r := emitBitVecEq b x y
    IsPrefix b r.1 ∧ r.1.size = b.size + 6 * width + 1 ∧
      WireBounded r.1 (D + 4 * width) r.2 ∧
      ∀ inp, r.1.evalWire inp r.2 =
        decide (evalBitVecWires b inp x = evalBitVecWires b inp y) := by
  dsimp only [emitBitVecEq]
  have h := emitBitVecEqAux_spec b x y hx hy width (le_refl width)
  refine ⟨h.1, h.2.1, h.2.2.1, fun inp => ?_⟩
  rw [h.2.2.2 inp]
  simp only [evalBitVecWires, bitVecNat_eq_iff]

/-- Helper emitting strict unsigned comparison `x[0..k) < y[0..k)` from LSB to bit `k - 1`. -/
private def emitBitVecLtAux {V width : Nat} (b : BoolCircuitBuilder V)
    (x y : Fin width → Nat) : (k : Nat) → k ≤ width → BoolCircuitBuilder V × Nat
  | 0, _ => b.emit (.const false)
  | k + 1, hk =>
    let r₁ := emitBitVecLtAux b x y k (by omega)
    let idx : Fin width := ⟨k, hk⟩
    let r₂ := r₁.1.emit (.not (x idx))
    let r₃ := r₂.1.emit (.and r₂.2 (y idx))
    let r₄ := emitIff r₃.1 (x idx) (y idx)
    let r₅ := r₄.1.emit (.and r₄.2 r₁.2)
    r₅.1.emit (.or r₃.2 r₅.2)

private theorem emitBitVecLtAux_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y : Fin width → Nat) (hx : BitVecBounded b D x) (hy : BitVecBounded b D y)
    (k : Nat) (hk : k ≤ width) :
    let r := emitBitVecLtAux b x y k hk
    IsPrefix b r.1 ∧ r.1.size = b.size + 9 * k + 1 ∧
      WireBounded r.1 (D + 5 * k) r.2 ∧
      ∀ inp, r.1.evalWire inp r.2 =
        decide ((∑ i : Fin k, if b.evalWire inp (x ⟨i.val, by omega⟩) then 2 ^ i.val else 0) <
                (∑ i : Fin k, if b.evalWire inp (y ⟨i.val, by omega⟩) then 2 ^ i.val else 0)) := by
  induction k with
  | zero =>
    have s0 := emit_const_spec b false D
    refine ⟨s0.1, by simp [emitBitVecLtAux, s0.2.1], s0.2.2.1, fun inp => ?_⟩
    simp [emitBitVecLtAux, s0.2.2.2 inp]
  | succ k ih =>
    have hprev := ih (by omega); dsimp only at hprev
    dsimp only [emitBitVecLtAux]
    set b₁ := (emitBitVecLtAux b x y k (by omega)).1
    set ltPrev := (emitBitVecLtAux b x y k (by omega)).2
    let idx : Fin width := ⟨k, hk⟩
    have s2 := emit_not_spec b₁ ((hx idx).mono hprev.1 (le_refl D)); dsimp only at s2
    set b₂ := (b₁.emit (.not (x idx))).1
    set nx := (b₁.emit (.not (x idx))).2
    have s3 := emit_and_spec b₂ s2.2.2.1 ((hy idx).mono (hprev.1.trans s2.1) (by omega))
    dsimp only at s3
    set b₃ := (b₂.emit (.and nx (y idx))).1
    set ltHere := (b₂.emit (.and nx (y idx))).2
    have p03 := hprev.1.trans (s2.1.trans s3.1)
    have s4 := emitIff_spec b₃ ((hx idx).mono p03 (le_refl D)) ((hy idx).mono p03 (le_refl D))
    dsimp only at s4
    set b₄ := (emitIff b₃ (x idx) (y idx)).1
    set eqHere := (emitIff b₃ (x idx) (y idx)).2
    have p14 := s2.1.trans (s3.1.trans s4.1)
    have heq4 : WireBounded b₄ (D + 5 * k + 3) eqHere := s4.2.2.1.mono (IsPrefix.refl _) (by omega)
    have hlt4 : WireBounded b₄ (D + 5 * k + 3) ltPrev := hprev.2.2.1.mono p14 (by omega)
    have s5 := emit_and_spec b₄ heq4 hlt4; dsimp only at s5
    set b₅ := (b₄.emit (.and eqHere ltPrev)).1
    set eqAndLt := (b₄.emit (.and eqHere ltPrev)).2
    have hltHere5 : WireBounded b₅ (D + 5 * k + 4) ltHere :=
      s3.2.2.1.mono (s4.1.trans s5.1) (by omega)
    have s6 := emit_or_spec b₅ hltHere5 s5.2.2.1; dsimp only at s6
    refine ⟨p03.trans (s4.1.trans (s5.1.trans s6.1)), ?_,
      s6.2.2.1.mono (IsPrefix.refl _) (by omega), fun inp => ?_⟩
    · have h1 := hprev.2.1; have h2 := s2.2.1; have h3 := s3.2.1
      have h4 := s4.2.1; have h5 := s5.2.1; have h6 := s6.2.1; omega
    · rw [s6.2.2.2 inp, evalWire_of_isPrefix (s4.1.trans s5.1) inp s3.2.2.1.lt_size,
        s3.2.2.2 inp, s2.2.2.2 inp,
        evalWire_of_isPrefix hprev.1 inp (hx idx).lt_size,
        evalWire_of_isPrefix (hprev.1.trans s2.1) inp (hy idx).lt_size,
        s5.2.2.2 inp, s4.2.2.2 inp, evalWire_of_isPrefix p03 inp (hx idx).lt_size,
        evalWire_of_isPrefix p03 inp (hy idx).lt_size,
        evalWire_of_isPrefix p14 inp hprev.2.2.1.lt_size, hprev.2.2.2 inp]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hltX := bitVecNat_lt_pow (fun i : Fin k => b.evalWire inp (x ⟨i.val, by omega⟩))
      have hltY := bitVecNat_lt_pow (fun i : Fin k => b.evalWire inp (y ⟨i.val, by omega⟩))
      unfold bitVecNat at hltX hltY
      dsimp only at hltX hltY
      change (((!b.evalWire inp (x idx) && b.evalWire inp (y idx)) ||
        ((b.evalWire inp (x idx) == b.evalWire inp (y idx)) &&
          decide ((∑ i : Fin k, if b.evalWire inp (x ⟨i.val, by omega⟩) then 2 ^ i.val else 0) <
                  (∑ i : Fin k, if b.evalWire inp (y ⟨i.val, by omega⟩) then 2 ^ i.val else 0)))) =
        decide ((∑ i : Fin k, if b.evalWire inp (x ⟨i.val, by omega⟩) then 2 ^ i.val else 0) +
                  (if b.evalWire inp (x idx) then 2 ^ k else 0) <
                (∑ i : Fin k, if b.evalWire inp (y ⟨i.val, by omega⟩) then 2 ^ i.val else 0) +
                  (if b.evalWire inp (y idx) then 2 ^ k else 0)))
      by_cases hxK : b.evalWire inp (x idx) = true <;>
        by_cases hyK : b.evalWire inp (y idx) = true <;>
        simp [hxK, hyK] <;> omega

/-- Emit a `width`-bit strict unsigned comparator (`val(x) < val(y)`) in depth `+ 5 * width`
and size `9 * width + 1`. -/
def emitBitVecLt {V width : Nat} (b : BoolCircuitBuilder V)
    (x y : Fin width → Nat) : BoolCircuitBuilder V × Nat :=
  emitBitVecLtAux b x y width (le_refl width)

/-- Specification of `emitBitVecLt`. -/
theorem emitBitVecLt_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x y : Fin width → Nat) (hx : BitVecBounded b D x) (hy : BitVecBounded b D y) :
    let r := emitBitVecLt b x y
    IsPrefix b r.1 ∧ r.1.size = b.size + 9 * width + 1 ∧
      WireBounded r.1 (D + 5 * width) r.2 ∧
      ∀ inp, r.1.evalWire inp r.2 =
        decide (evalBitVecWires b inp x < evalBitVecWires b inp y) :=
  emitBitVecLtAux_spec b x y hx hy width (le_refl width)

/-- Emit a `width`-bit compile-time constant `c : Nat` as constant gates (depth `0`,
size `2`). -/
def emitBitVecConst {V : Nat} (width : Nat) (b : BoolCircuitBuilder V) (c : Nat) :
    BoolCircuitBuilder V × (Fin width → Nat) :=
  let r₁ := b.emit (.const false)
  let r₂ := r₁.1.emit (.const true)
  (r₂.1, fun i => if c.testBit i.val then r₂.2 else r₁.2)

/-- Exact binary expansion of a natural number `< 2 ^ width`. -/
theorem bitVecNat_testBit_eq {width c : Nat} (hc : c < 2 ^ width) :
    bitVecNat (fun i : Fin width => c.testBit i.val) = c := by
  induction width generalizing c with
  | zero => simp [bitVecNat]; omega
  | succ k ih =>
    unfold bitVecNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_zero, Nat.testBit_succ]
    have hdiv : c / 2 < 2 ^ k := by rw [Nat.pow_succ] at hc; omega
    have hrec := ih hdiv
    unfold bitVecNat at hrec
    have hsum : (∑ x : Fin k, if (c / 2).testBit x.val then 2 ^ (x.val + 1) else 0) =
        2 * (∑ x : Fin k, if (c / 2).testBit x.val then 2 ^ x.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Nat.pow_succ]; split_ifs <;> omega
    rw [hsum, hrec]
    by_cases hodd : c % 2 = 1
    · simp [hodd]; omega
    · have heven : c % 2 = 0 := by omega
      simp [heven]; omega

/-- Specification of `emitBitVecConst`: depth `0` (bounded by any `D`), size `+2`, exact value
when `c < 2 ^ width`. -/
theorem emitBitVecConst_spec {V : Nat} (width : Nat) (b : BoolCircuitBuilder V)
    (c D : Nat) (hc : c < 2 ^ width) :
    let r := emitBitVecConst width b c
    IsPrefix b r.1 ∧ r.1.size = b.size + 2 ∧ BitVecBounded r.1 D r.2 ∧
      ∀ inp, evalBitVecWires r.1 inp r.2 = c := by
  dsimp only [emitBitVecConst]
  have sf := emit_const_spec b false D; dsimp only at sf
  set b₁ := (b.emit (.const false)).1
  set fWire := (b.emit (.const false)).2
  have st := emit_const_spec b₁ true D; dsimp only at st
  set b₂ := (b₁.emit (.const true)).1
  set tWire := (b₁.emit (.const true)).2
  refine ⟨sf.1.trans st.1, ?_, ?_, fun inp => ?_⟩
  · have h1 := sf.2.1; have h2 := st.2.1; omega
  · intro i
    dsimp only
    split_ifs
    · exact st.2.2.1
    · exact sf.2.2.1.mono st.1 (le_refl D)
  · unfold evalBitVecWires
    have heval : (fun i : Fin width =>
        b₂.evalWire inp (if c.testBit i.val then tWire else fWire)) =
        (fun i : Fin width => c.testBit i.val) := by
      funext i
      by_cases hbit : c.testBit i.val = true
      · simp only [hbit, ↓reduceIte]
        exact st.2.2.2 inp
      · have hbf : c.testBit i.val = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [evalWire_of_isPrefix st.1 inp sf.2.2.1.lt_size, sf.2.2.2 inp]
    rw [heval]
    exact bitVecNat_testBit_eq hc

/-- Emit equality test against a compile-time constant `c < 2 ^ width` in depth `+ 4 * width`
and size `6 * width + 3`. -/
def emitBitVecEqConst {V width : Nat} (b : BoolCircuitBuilder V)
    (x : Fin width → Nat) (c : Nat) : BoolCircuitBuilder V × Nat :=
  let r₁ := emitBitVecConst width b c
  emitBitVecEq r₁.1 x r₁.2

/-- Specification of `emitBitVecEqConst`. -/
theorem emitBitVecEqConst_spec {V width : Nat} (b : BoolCircuitBuilder V) {D : Nat}
    (x : Fin width → Nat) (c : Nat) (hx : BitVecBounded b D x) (hc : c < 2 ^ width) :
    let r := emitBitVecEqConst b x c
    IsPrefix b r.1 ∧ r.1.size = b.size + 6 * width + 3 ∧
      WireBounded r.1 (D + 4 * width) r.2 ∧
      ∀ inp, r.1.evalWire inp r.2 = decide (evalBitVecWires b inp x = c) := by
  dsimp only [emitBitVecEqConst]
  have sc := emitBitVecConst_spec width b c D hc; dsimp only at sc
  set b₁ := (emitBitVecConst width b c).1
  set cVec := (emitBitVecConst width b c).2
  have seq := emitBitVecEq_spec b₁ x cVec (hx.mono sc.1 (le_refl D)) sc.2.2.1; dsimp only at seq
  refine ⟨sc.1.trans seq.1, ?_, seq.2.2.1, fun inp => ?_⟩
  · have h1 := sc.2.1; have h2 := seq.2.1; omega
  · rw [seq.2.2.2 inp, evalBitVecWires_of_isPrefix sc.1 inp hx, sc.2.2.2 inp]

/-- Convert a builder and `M` output wire indices into a `MultiOutBoolCircuit V M`. -/
def BoolCircuitBuilder.toMultiOut {V M : Nat} (b : BoolCircuitBuilder V)
    (outs : Fin M → Nat) : MultiOutBoolCircuit V M :=
  ⟨b.gates, outs⟩

/-- Depth bound for `b.toMultiOut outs` when every output wire has depth `≤ D`. -/
theorem toMultiOut_depth_le {V M : Nat} (b : BoolCircuitBuilder V) (outs : Fin M → Nat)
    {D : Nat} (houts : ∀ j : Fin M, WireBounded b D (outs j)) :
    (b.toMultiOut outs).depth ≤ D := by
  unfold MultiOutBoolCircuit.depth BoolCircuitBuilder.toMultiOut
  refine Finset.sup_le (fun j _ => (houts j).depth_le)

/-- Exact evaluation of `b.toMultiOut outs`. -/
theorem toMultiOut_eval {V M : Nat} (b : BoolCircuitBuilder V) (outs : Fin M → Nat)
    (x : Fin V → Bool) (j : Fin M) :
    (b.toMultiOut outs).eval x j = b.evalWire x (outs j) :=
  rfl

/-- Iterate a circuit-builder state transition `R` times. -/
def iterateCircuitStep {V M : Nat}
    (step : BoolCircuitBuilder V → (Fin M → Nat) → BoolCircuitBuilder V × (Fin M → Nat)) :
    Nat → BoolCircuitBuilder V → (Fin M → Nat) → BoolCircuitBuilder V × (Fin M → Nat)
  | 0, b, state => (b, state)
  | R + 1, b, state =>
    let r₁ := iterateCircuitStep step R b state
    step r₁.1 r₁.2

/-- Parallel round composition theorem: iterating an `NC¹`-depth (`D_step`) state-transition
circuit builder `R` times yields depth `≤ D₀ + R * D_step` and size `≤ b₀.size + R * S_step`. -/
theorem parallel_round_composition {V M : Nat}
    (step : BoolCircuitBuilder V → (Fin M → Nat) → BoolCircuitBuilder V × (Fin M → Nat))
    (D_step S_step : Nat)
    (hstep : ∀ b state D,
      (∀ j, WireBounded b D (state j)) →
      let r := step b state
      IsPrefix b r.1 ∧ r.1.size ≤ b.size + S_step ∧
        ∀ j, WireBounded r.1 (D + D_step) (r.2 j)) :
    ∀ R (b₀ : BoolCircuitBuilder V) (state₀ : Fin M → Nat) (D₀ : Nat),
      (∀ j, WireBounded b₀ D₀ (state₀ j)) →
      let r := iterateCircuitStep step R b₀ state₀
      IsPrefix b₀ r.1 ∧ r.1.size ≤ b₀.size + R * S_step ∧
        ∀ j, WireBounded r.1 (D₀ + R * D_step) (r.2 j) := by
  intro R
  induction R with
  | zero =>
    intro b₀ state₀ D₀ h₀
    exact ⟨IsPrefix.refl b₀, by simp [iterateCircuitStep], by simpa [iterateCircuitStep] using h₀⟩
  | succ R ih =>
    intro b₀ state₀ D₀ h₀
    have hprev := ih b₀ state₀ D₀ h₀
    dsimp only [iterateCircuitStep]
    set acc := iterateCircuitStep step R b₀ state₀
    have hcur := hstep acc.1 acc.2 (D₀ + R * D_step) hprev.2.2
    refine ⟨hprev.1.trans hcur.1, ?_, fun j => ?_⟩
    · have h1 := hprev.2.1; have h2 := hcur.2.1; rw [Nat.succ_mul]; omega
    · exact (hcur.2.2 j).mono (IsPrefix.refl _) (by rw [Nat.succ_mul]; omega)

end PNP.KW85ParallelMISCore
