/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesVerifierCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sokolov (STOC 2024) Two-Width Measure, Polymorphic Triangle-DAGs, and Greedy Peeling Core

This module establishes the foundational communication-protocol and 2-width infrastructure for
Dmitry Sokolov's *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)* (*STOC 2024*,
pp. 2008–2015, `https://doi.org/10.1145/3618260.3649636`; ECCC Report TR23-086):

1. **Polymorphic `TriangleOver R α β` and `TriangleDAGOver R α β γ Rel` (Section 1):**
   - Generalizes `PNP.CuttingPlanesVerifierCore.TriangleDAG` (which is `Int`-valued) to any
     `[LinearOrder R]`, supporting real-coefficient semantic Cutting Planes (`R = ℝ`), integer
     syntactic Cutting Planes (`R = Int`), and `OrderDual R` `X ↔ Y` symmetry (`TriangleOver.swap`)
     within a single unified theory.
   - Proves exact size-preserving embeddings from live `CuttingPlanesVerifierCore.TriangleDAG`
     into `TriangleDAGOver Int` and `TriangleDAGOver ℝ`, together with a finite order-embedding
     theorem (`triangleDAGOver_to_int_triangleDAG`) proving that any finite `TriangleDAGOver R`
     compiles without size loss into an integer-valued `CuttingPlanesVerifierCore.TriangleDAG`.

2. **Real-Coefficient Semantic Cutting Planes (`SemCPProof`) and Lemma A.3 (Section 2):**
   - Formalizes semantic Cutting Planes over real linear inequalities (`RealLineq`, `SemCPProof`),
     proves unconditional soundness (`semCPProof_sound`), embeds syntactic
     `PNP.BoundedDepthFregeAndInterpolation.CPProof` with exact size preservation
     (`cpProof_to_semCPProof`), and proves **Sokolov Lemma A.3**
     (`semCPProof_to_triangleDAGOver`, `semCPProof_to_indexedTriangleDAGOver`): any semantic CP
     refutation of size `S` compiles to a real `TriangleDAGOver ℝ` of exact size `S` solving the
     bipartite unsatisfied-clause search problem `Search_φ`.

3. **Maximal Clause Rectangles and Variable-Support Injection Counting (Section 3):**
   - Factors every clause falsification event across a variable partition `side : Fin n → Bool`
     into its canonical maximal clause rectangle `R_c = clauseRectX side c × clauseRectY side c`
     (`mem_clauseRect_iff`).
   - Proves the unconditional projection-injection counting bound (`card_falsifying_set_X_le`,
     `card_falsifying_set_Y_le`): for any set `S` of clauses, the number of `X`-assignments
     falsifying all `X`-parts of `S` is at most `2 ^ (|V_x| - |N_x(S)|)`.

4. **`δ`-Good Partition Pruning and Maximal-Rectangle 2-Width `w(h, z)` (Section 4):**
   - Defines `DeltaGoodPartition` parameterized by an explicit balance bound `B : ℝ` (covering
     both Sokolov's `B = 10 * √n` and exact-balanced `B = 1` partitions), proves that pruning
     `X' × Y'` to assignments satisfying `ψ_x` and `ψ_y` forces every active DAG point into a
     clause of `ψ` (`pruned_dag_covered_by_psi`), and proves that restricting monochromatic
     coverings to canonical maximal clause rectangles `{R_i | i ∈ ψ}` preserves the 2-width
     `w(h, z)` identically (`coversSliceX_iff_monochromatic_rects`), alongside monotonicity,
     `OrderDual R` duality, leaf bound `≤ 1`, and **Remark 4.3** semi-additivity.

5. **Algorithm 1 Greedy Peel, Remark 4.4, and Section 4.1.3 Domain Lower Bound (Section 5):**
   - Formalizes Algorithm 1 leaf-to-root greedy peeling (`peelState`, `peelEraseX`, `peelEraseY`),
     proves the exact disjoint-sum counting identity (`sum_peelErase_eq_removed`), **Remark 4.4**
     pre- and post-iteration bounds (`w ≤ 2k` before, `w ≤ k` after), and the **Section 4.1.3** domain
     lower bound `|Dom(μ)| ≥ (1/2) min(|X|, |Y|) ≥ (9/20) · 2 ^ min(|V_x|, |V_y|)`
     (`peel_domain_card_ge`, `peel_domain_real_lb`).

## Prior Art and Attribution

External Lean 4 formalizations of semantic Cutting Planes and triangle-DAG communication
protocols include `cslib-community/cslib-frontier` (`CuttingPlanes/SemanticLowerBound.lean` for
Clique–Coloring semantic Cutting Planes lower bounds, and `RealWPluck/TriangleDAG.lean` /
`RealWPluck/HarnikRazTriangleDAG.lean` for real-communication triangle-DAGs and Harnik–Raz bounds).
This development is completely self-contained and builds directly on `PNP.CuttingPlanesVerifierCore`
and Mathlib order and finite-set combinatorics.

## References

- Dmitry Sokolov (2024), *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*,
  *STOC 2024*, pp. 2008–2015 (`https://doi.org/10.1145/3618260.3649636`); ECCC Report TR23-086.
- Dmitry Sokolov (2017), *Dag-Like Communication and Its Applications*, *CSR 2017*,
  LNCS Vol. 10304, pp. 294–307 (`https://doi.org/10.1007/978-3-319-58747-9_26`).
- William J. Cook, Collette R. Coullard, and György Turán (1987), *On the complexity of
  cutting-plane proofs*, *Discrete Applied Mathematics* 18(1), pp. 25–38
  (`https://doi.org/10.1016/0166-218X(87)90039-4`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Sokolov24TwoWidthTriangleDAGCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation
  (CPLineq CPStep CPProof cpRun cpRun_length cpStepsValid clauseToCPLineq clauseToCPLineq_sound
    cuttingPlanes_sound)
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add)
open PNP.CuttingPlanesVerifierCore
  (Triangle TriangleDAGNode TriangleDAG lineqTriangle lineqTriangle_mem_iff
    cp_extracts_triangleDAG)

/-! ## Section 1: Polymorphic `TriangleOver` and `TriangleDAGOver` -/

/-- A combinatorial triangle over `α × β` with weights in an ordered type `R`,
representing `{(x, y) ∈ α × β | a x < b y}`. -/
structure TriangleOver (R α β : Type) where
  -- Left-side labeling function `a : α → R`.
  a : α → R
  -- Right-side labeling function `b : β → R`.
  b : β → R

/-- Membership predicate for `TriangleOver`: `(x, y) ∈ T` iff `T.a x < T.b y`. -/
def TriangleOver.mem {R α β : Type} [LinearOrder R] (T : TriangleOver R α β)
    (x : α) (y : β) : Prop :=
  T.a x < T.b y

/-- Transpose a triangle across `α ↔ β` using the dual linear order `OrderDual R`. -/
def TriangleOver.swap {R α β : Type} (T : TriangleOver R α β) :
    TriangleOver (OrderDual R) β α where
  a y := OrderDual.toDual (T.b y)
  b x := OrderDual.toDual (T.a x)

/-- Transposing a triangle via `OrderDual R` preserves membership identically:
`T.swap.mem y x ↔ T.mem x y`. -/
@[simp] theorem TriangleOver.swap_mem_iff {R α β : Type} [LinearOrder R]
    (T : TriangleOver R α β) (x : α) (y : β) :
    T.swap.mem y x ↔ T.mem x y := by
  rfl

/-- Push a triangle forward along a value map `φ : R → S`. -/
def TriangleOver.mapOrder {R S α β : Type} (φ : R → S) (T : TriangleOver R α β) :
    TriangleOver S α β where
  a x := φ (T.a x)
  b y := φ (T.b y)

/-- A strictly order-reflecting and order-preserving map `φ : R → S` preserves `TriangleOver.mem`. -/
theorem TriangleOver.mapOrder_mem_iff {R S α β : Type} [LinearOrder R] [LinearOrder S]
    {φ : R → S} (hφ : ∀ u v : R, u < v ↔ φ u < φ v) (T : TriangleOver R α β) (x : α) (y : β) :
    (T.mapOrder φ).mem x y ↔ T.mem x y :=
  (hφ (T.a x) (T.b y)).symm

/-- A node of a polymorphic triangle-DAG over `R` with output labels in `γ`. -/
inductive TriangleDAGNodeOver (R α β γ : Type) where
  -- Leaf node labeled by an output witness `label : γ`.
  | leaf (tri : TriangleOver R α β) (label : γ)
  -- Internal union-covering node referencing two earlier indices `left`, `right`.
  | internal (tri : TriangleOver R α β) (left right : Nat)

/-- Underlying triangle stored at a `TriangleDAGNodeOver`. -/
def TriangleDAGNodeOver.tri {R α β γ : Type} :
    TriangleDAGNodeOver R α β γ → TriangleOver R α β
  | .leaf T _ => T
  | .internal T _ _ => T

/-- A topologically ordered polymorphic triangle-DAG (real/ordered dag-like communication protocol)
over `[LinearOrder R]` solving relation `Rel : α → β → γ → Prop`, with root at the final index. -/
structure TriangleDAGOver (R α β γ : Type) [LinearOrder R] (Rel : α → β → γ → Prop) where
  -- Topologically ordered list of nodes with root at `nodes.length - 1`.
  nodes : List (TriangleDAGNodeOver R α β γ)
  -- The DAG contains at least one root node.
  nonempty : nodes ≠ []
  -- Leaf soundness and internal union-covering condition at every node.
  sound : ∀ idx, (hidx : idx < nodes.length) →
    match nodes[idx] with
    | .leaf T c => ∀ x y, T.mem x y → Rel x y c
    | .internal T l r =>
        ∃ (hl : l < idx) (hr : r < idx),
          ∀ x y, T.mem x y →
            (nodes[l]'(Nat.lt_trans hl hidx)).tri.mem x y ∨
            (nodes[r]'(Nat.lt_trans hr hidx)).tri.mem x y
  -- The root triangle covers the entire product `α × β`.
  root_full : ∀ x y,
    (nodes[nodes.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil nonempty)
      Nat.zero_lt_one)).tri.mem x y

/-- Number of nodes in a `TriangleDAGOver`. -/
def TriangleDAGOver.size {R α β γ : Type} [LinearOrder R] {Rel : α → β → γ → Prop}
    (D : TriangleDAGOver R α β γ Rel) : Nat :=
  D.nodes.length

/-- Push a `TriangleDAGOver` forward along any order-embedding map `φ : R → S` without changing
its size. -/
def TriangleDAGOver.mapOrder {R S α β γ : Type} [LinearOrder R] [LinearOrder S]
    {Rel : α → β → γ → Prop} (φ : R → S) (hφ : ∀ u v : R, u < v ↔ φ u < φ v)
    (D : TriangleDAGOver R α β γ Rel) : TriangleDAGOver S α β γ Rel :=
  let mapNode : TriangleDAGNodeOver R α β γ → TriangleDAGNodeOver S α β γ
    | .leaf T c => .leaf (T.mapOrder φ) c
    | .internal T l r => .internal (T.mapOrder φ) l r
  have htri_map : ∀ nd : TriangleDAGNodeOver R α β γ, (mapNode nd).tri = nd.tri.mapOrder φ := by
    intro nd; cases nd <;> rfl
  { nodes := D.nodes.map mapNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    sound := by
      intro idx hidx
      have hidx' : idx < D.nodes.length := by simpa using hidx
      have hs := D.sound idx hidx'
      simp only [List.getElem_map]
      cases hnd : D.nodes[idx]'hidx' with
      | leaf T c =>
          rw [hnd] at hs
          intro x y hmem
          exact hs x y ((T.mapOrder_mem_iff hφ x y).mp hmem)
      | internal T l r =>
          rw [hnd] at hs
          obtain ⟨hl, hr, hcov⟩ := hs
          refine ⟨hl, hr, fun x y hmem => ?_⟩
          simp only [List.getElem_map, htri_map, TriangleOver.mapOrder_mem_iff hφ]
          exact hcov x y ((T.mapOrder_mem_iff hφ x y).mp hmem)
    root_full := by
      intro x y
      have hpos : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
      simp only [List.getElem_map, List.length_map, htri_map, TriangleOver.mapOrder_mem_iff hφ]
      exact D.root_full x y }

/-- `TriangleDAGOver.mapOrder` preserves DAG size identically. -/
@[simp] theorem TriangleDAGOver.mapOrder_size {R S α β γ : Type} [LinearOrder R] [LinearOrder S]
    {Rel : α → β → γ → Prop} (φ : R → S) (hφ : ∀ u v : R, u < v ↔ φ u < φ v)
    (D : TriangleDAGOver R α β γ Rel) :
    (D.mapOrder φ hφ).size = D.size := by
  simp [TriangleDAGOver.size, TriangleDAGOver.mapOrder]

/-- Relabel leaves of a `TriangleDAGOver` along a witness map `f : γ → γ'` preserving soundness
and size. -/
def TriangleDAGOver.mapLabel {R α β γ γ' : Type} [LinearOrder R]
    {Rel : α → β → γ → Prop} {Rel' : α → β → γ' → Prop}
    (f : γ → γ') (hf : ∀ x y c, Rel x y c → Rel' x y (f c))
    (D : TriangleDAGOver R α β γ Rel) : TriangleDAGOver R α β γ' Rel' :=
  let mapNode : TriangleDAGNodeOver R α β γ → TriangleDAGNodeOver R α β γ'
    | .leaf T c => .leaf T (f c)
    | .internal T l r => .internal T l r
  have htri_eq : ∀ nd : TriangleDAGNodeOver R α β γ, (mapNode nd).tri = nd.tri := by
    intro nd; cases nd <;> rfl
  { nodes := D.nodes.map mapNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    sound := by
      intro idx hidx
      have hidx' : idx < D.nodes.length := by simpa using hidx
      have hs := D.sound idx hidx'
      simp only [List.getElem_map]
      cases hnd : D.nodes[idx]'hidx' with
      | leaf T c =>
          rw [hnd] at hs
          intro x y hmem
          exact hf x y c (hs x y hmem)
      | internal T l r =>
          rw [hnd] at hs
          obtain ⟨hl, hr, hcov⟩ := hs
          refine ⟨hl, hr, fun x y hmem => ?_⟩
          simp only [List.getElem_map, htri_eq]
          exact hcov x y hmem
    root_full := by
      intro x y
      simp only [List.getElem_map, List.length_map, htri_eq]
      exact D.root_full x y }

/-- `TriangleDAGOver.mapLabel` preserves DAG size identically. -/
@[simp] theorem TriangleDAGOver.mapLabel_size {R α β γ γ' : Type} [LinearOrder R]
    {Rel : α → β → γ → Prop} {Rel' : α → β → γ' → Prop}
    (f : γ → γ') (hf : ∀ x y c, Rel x y c → Rel' x y (f c))
    (D : TriangleDAGOver R α β γ Rel) :
    (D.mapLabel f hf).size = D.size := by
  simp [TriangleDAGOver.size, TriangleDAGOver.mapLabel]

/-- Convert a live `Int`-valued `CuttingPlanesVerifierCore.Triangle` into `TriangleOver Int`. -/
def triangleToOverInt {α β : Type} (T : Triangle α β) : TriangleOver Int α β where
  a := T.f
  b := T.g

/-- Convert a live `Int`-valued `CuttingPlanesVerifierCore.TriangleDAG` into `TriangleDAGOver Int`
of identical size. -/
def triangleDAGToOverInt {α β γ : Type} {Rel : α → β → γ → Prop}
    (D : TriangleDAG α β γ Rel) : TriangleDAGOver Int α β γ Rel :=
  let mapNode : TriangleDAGNode α β γ → TriangleDAGNodeOver Int α β γ
    | .leaf T c => .leaf (triangleToOverInt T) c
    | .internal T l r => .internal (triangleToOverInt T) l r
  have htri_eq : ∀ nd : TriangleDAGNode α β γ, (mapNode nd).tri = triangleToOverInt nd.tri := by
    intro nd; cases nd <;> rfl
  { nodes := D.nodes.map mapNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    sound := by
      intro idx hidx
      have hidx' : idx < D.nodes.length := by simpa using hidx
      have hs := D.sound idx hidx'
      simp only [List.getElem_map]
      cases hnd : D.nodes[idx]'hidx' with
      | leaf T c =>
          rw [hnd] at hs
          intro x y hmem
          exact hs x y ((Triangle.mem_iff T x y).mpr hmem)
      | internal T l r =>
          rw [hnd] at hs
          obtain ⟨hl, hr, hcov⟩ := hs
          refine ⟨hl, hr, fun x y hmem => ?_⟩
          simp only [List.getElem_map, htri_eq]
          rcases hcov x y ((Triangle.mem_iff T x y).mpr hmem) with h1 | h2
          · exact Or.inl ((Triangle.mem_iff _ x y).mp h1)
          · exact Or.inr ((Triangle.mem_iff _ x y).mp h2)
    root_full := by
      intro x y
      simp only [List.getElem_map, List.length_map, htri_eq]
      exact (Triangle.mem_iff _ x y).mp (D.root_full x y) }

/-- `triangleDAGToOverInt` preserves DAG size identically. -/
@[simp] theorem triangleDAGToOverInt_size {α β γ : Type} {Rel : α → β → γ → Prop}
    (D : TriangleDAG α β γ Rel) :
    (triangleDAGToOverInt D).size = D.size := by
  simp [TriangleDAGOver.size, TriangleDAG.size, triangleDAGToOverInt]

/-- Embed a live `CuttingPlanesVerifierCore.TriangleDAG` into `TriangleDAGOver ℝ` via `Int.cast`. -/
noncomputable def triangleDAGToOverReal {α β γ : Type} {Rel : α → β → γ → Prop}
    (D : TriangleDAG α β γ Rel) : TriangleDAGOver ℝ α β γ Rel :=
  (triangleDAGToOverInt D).mapOrder (fun z : Int => (z : ℝ)) (fun _ _ => Int.cast_lt.symm)

/-- `triangleDAGToOverReal` preserves DAG size identically. -/
@[simp] theorem triangleDAGToOverReal_size {α β γ : Type} {Rel : α → β → γ → Prop}
    (D : TriangleDAG α β γ Rel) :
    (triangleDAGToOverReal D).size = D.size := by
  simp [triangleDAGToOverReal]

private noncomputable def finsetOrderRank {R : Type} [LinearOrder R]
    (vals : Finset R) (r : R) : Int :=
  ((vals.filter (· < r)).card : Int)

private theorem finsetOrderRank_lt_iff {R : Type} [LinearOrder R]
    (vals : Finset R) {u v : R} (hu : u ∈ vals) (_hv : v ∈ vals) :
    finsetOrderRank vals u < finsetOrderRank vals v ↔ u < v := by
  unfold finsetOrderRank
  rw [Int.ofNat_lt]
  constructor
  · intro hlt
    by_contra hnot
    have hvu : v ≤ u := le_of_not_gt hnot
    have hsub : vals.filter (· < v) ⊆ vals.filter (· < u) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_of_lt_of_le hw.2 hvu⟩
    have hle := Finset.card_le_card hsub
    omega
  · intro huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 huv⟩
    · intro heq
      have hu_in : u ∈ vals.filter (· < v) := Finset.mem_filter.mpr ⟨hu, huv⟩
      rw [← heq, Finset.mem_filter] at hu_in
      exact lt_irrefl u hu_in.2

/-- Order-embed a single finite `TriangleOver R α β` into an `Int`-valued
`CuttingPlanesVerifierCore.Triangle α β` with identical membership. -/
noncomputable def triangleOverToIntTriangle {R α β : Type} [LinearOrder R]
    [Fintype α] [Fintype β] (T : TriangleOver R α β) : Triangle α β :=
  let vals : Finset R := (Finset.univ.image T.a) ∪ (Finset.univ.image T.b)
  ⟨fun x => finsetOrderRank vals (T.a x), fun y => finsetOrderRank vals (T.b y)⟩

/-- `triangleOverToIntTriangle` preserves membership identically on finite domains. -/
theorem triangleOverToIntTriangle_mem_iff {R α β : Type} [LinearOrder R]
    [Fintype α] [Fintype β] (T : TriangleOver R α β) (x : α) (y : β) :
    (triangleOverToIntTriangle T).mem x y = true ↔ T.mem x y := by
  dsimp only [triangleOverToIntTriangle]
  rw [Triangle.mem_iff]
  have ha : T.a x ∈ (Finset.univ.image T.a) ∪ (Finset.univ.image T.b) :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hb : T.b y ∈ (Finset.univ.image T.a) ∪ (Finset.univ.image T.b) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  exact finsetOrderRank_lt_iff _ ha hb

/-- **Finite Order-Embedding Theorem (`triangleDAGOver_to_int_triangleDAG`):**
Over finite domains `α`, `β`, every polymorphic `TriangleDAGOver R α β γ Rel` over any
`[LinearOrder R]` (in particular `R = ℝ` or `R = ℚ`) order-embeds into an `Int`-valued
`CuttingPlanesVerifierCore.TriangleDAG α β γ Rel` of exact same size. -/
noncomputable def triangleDAGOverToIntTriangleDAG {R α β γ : Type} [LinearOrder R]
    [Fintype α] [Fintype β] {Rel : α → β → γ → Prop}
    (D : TriangleDAGOver R α β γ Rel) : TriangleDAG α β γ Rel :=
  let mapNode : TriangleDAGNodeOver R α β γ → TriangleDAGNode α β γ
    | .leaf T c => .leaf (triangleOverToIntTriangle T) c
    | .internal T l r => .internal (triangleOverToIntTriangle T) l r
  have htri_eq : ∀ nd : TriangleDAGNodeOver R α β γ,
      (mapNode nd).tri = triangleOverToIntTriangle nd.tri := by
    intro nd; cases nd <;> rfl
  { nodes := D.nodes.map mapNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    sound := by
      intro idx hidx
      have hidx' : idx < D.nodes.length := by simpa using hidx
      have hs := D.sound idx hidx'
      simp only [List.getElem_map]
      cases hnd : D.nodes[idx]'hidx' with
      | leaf T c =>
          rw [hnd] at hs
          intro x y hmem
          exact hs x y ((triangleOverToIntTriangle_mem_iff T x y).mp hmem)
      | internal T l r =>
          rw [hnd] at hs
          obtain ⟨hl, hr, hcov⟩ := hs
          refine ⟨hl, hr, fun x y hmem => ?_⟩
          simp only [List.getElem_map, htri_eq, triangleOverToIntTriangle_mem_iff]
          exact hcov x y ((triangleOverToIntTriangle_mem_iff T x y).mp hmem)
    root_full := by
      intro x y
      simp only [List.getElem_map, List.length_map, htri_eq, triangleOverToIntTriangle_mem_iff]
      exact D.root_full x y }

/-- `triangleDAGOverToIntTriangleDAG` preserves DAG size identically. -/
@[simp] theorem triangleDAGOverToIntTriangleDAG_size {R α β γ : Type} [LinearOrder R]
    [Fintype α] [Fintype β] {Rel : α → β → γ → Prop}
    (D : TriangleDAGOver R α β γ Rel) :
    (triangleDAGOverToIntTriangleDAG D).size = D.size := by
  simp [TriangleDAG.size, TriangleDAGOver.size, triangleDAGOverToIntTriangleDAG]

/-! ## Section 2: Semantic Cutting Planes and Sokolov Lemma A.3 -/

/-- A real-coefficient linear inequality `∑ v, coeffs v · x_v ≥ rhs` over Boolean inputs `Fin n`. -/
structure RealLineq (n : Nat) where
  -- Real coefficient vector indexed by `Fin n`.
  coeffs : Fin n → ℝ
  -- Real right-hand threshold.
  rhs : ℝ

/-- Evaluate the left-hand side `∑ v, if α v then coeffs v else 0` of a `RealLineq`. -/
def RealLineq.lhs {n : Nat} (L : RealLineq n) (α : Assignment n) : ℝ :=
  ∑ v : Fin n, if α v then L.coeffs v else 0

/-- Satisfaction predicate `L.rhs ≤ L.lhs α` for a real linear inequality on Boolean assignment `α`. -/
def RealLineq.Sat {n : Nat} (L : RealLineq n) (α : Assignment n) : Prop :=
  L.rhs ≤ L.lhs α

private theorem intSum_finRange_cast_eq_sum {n : Nat} (f : Fin n → Int) :
    ((intSum (List.finRange n) f : Int) : ℝ) = ∑ v : Fin n, (f v : ℝ) := by
  have hlist : ∀ l : List (Fin n), l.Nodup →
      ((intSum l f : Int) : ℝ) = ∑ v ∈ l.toFinset, (f v : ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp [intSum_nil]
    | cons a ls ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [intSum_cons, Int.cast_add, ih hnd.2, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1)]
  rw [hlist (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext v; simp

/-- Cast an integer `CPLineq n` into a `RealLineq n`. -/
def cpLineqToRealLineq {n : Nat} (l : CPLineq n) : RealLineq n where
  coeffs v := (l.coeffs v : ℝ)
  rhs := (l.rhs : ℝ)

/-- Casting an integer `CPLineq` to `RealLineq` preserves evaluation on every Boolean assignment. -/
theorem cpLineqToRealLineq_sat_iff {n : Nat} (l : CPLineq n) (α : Assignment n) :
    (cpLineqToRealLineq l).Sat α ↔ l.eval α = true := by
  rw [CPLineq.eval_eq_true_iff]
  unfold RealLineq.Sat RealLineq.lhs cpLineqToRealLineq CPLineq.lhs
  have hlhs :
      (∑ v : Fin n, if α v then (l.coeffs v : ℝ) else 0) =
      ((intSum (List.finRange n) (fun i => if α i then l.coeffs i else 0) : Int) : ℝ) := by
    rw [intSum_finRange_cast_eq_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases α v <;> simp
  rw [hlhs]
  exact Int.cast_le

/-- Encode a CNF clause as a `RealLineq n` via `clauseToCPLineq`. -/
def clauseToRealLineq {n : Nat} (c : Clause n) : RealLineq n :=
  cpLineqToRealLineq (clauseToCPLineq c)

/-- Every assignment satisfying clause `c` satisfies `clauseToRealLineq c`. -/
theorem clauseToRealLineq_sound {n : Nat} (c : Clause n) (α : Assignment n)
    (hc : c.eval α = true) : (clauseToRealLineq c).Sat α :=
  (cpLineqToRealLineq_sat_iff (clauseToCPLineq c) α).mpr (clauseToCPLineq_sound c α hc)

/-- Derivation justification for a line of a semantic Cutting Planes proof. -/
inductive SemCPStep (n : Nat) where
  -- Linear encoding of a clause from the input CNF.
  | axiomClause (c : Clause n)
  -- Semantic tautology over `{0, 1}^n` (subsumes `x_i ≥ 0`, `x_i ≤ 1`).
  | taut
  -- Two-premise semantic inference on `{0, 1}^n` from earlier lines `i, j`.
  | semInfer (i j : Nat)

/-- A semantic Cutting Planes refutation (`SemCPProof`) of `cnf` with arbitrary real coefficients
and two-premise `{0, 1}`-semantic deduction steps, ending in a `{0, 1}`-unsatisfiable inequality. -/
structure SemCPProof {n : Nat} (cnf : CNF n) where
  -- Sequence of derived real linear inequalities.
  lines : List (RealLineq n)
  -- Parallel sequence of step justifications.
  steps : List (SemCPStep n)
  -- Exact length alignment between lines and step justifications.
  len_eq : steps.length = lines.length
  -- At least one line (the final contradiction).
  nonempty : lines ≠ []
  -- Local validity of every step on `{0, 1}^n`.
  valid : ∀ idx, (hidx : idx < lines.length) →
    match steps[idx]'(by omega) with
    | .axiomClause c => c ∈ cnf ∧ ∀ α : Assignment n, c.eval α = true → (lines[idx]'hidx).Sat α
    | .taut => ∀ α : Assignment n, (lines[idx]'hidx).Sat α
    | .semInfer i j =>
        ∃ (hi : i < idx) (hj : j < idx),
          ∀ α : Assignment n,
            (lines[i]'(Nat.lt_trans hi hidx)).Sat α →
            (lines[j]'(Nat.lt_trans hj hidx)).Sat α →
            (lines[idx]'hidx).Sat α
  -- The final inequality is unsatisfied by every Boolean assignment (e.g., `0 ≥ 1`).
  last_unsat : ∀ α : Assignment n,
    ¬ (lines[lines.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil nonempty)
        Nat.zero_lt_one)).Sat α

/-- Number of lines in a semantic Cutting Planes refutation `SemCPProof`. -/
def SemCPProof.size {n : Nat} {cnf : CNF n} (π : SemCPProof cnf) : Nat :=
  π.lines.length

/-- Unconditional soundness of semantic Cutting Planes: any `SemCPProof cnf` implies
`cnf.Unsatisfiable`. -/
theorem semCPProof_sound {n : Nat} {cnf : CNF n} (π : SemCPProof cnf) :
    cnf.Unsatisfiable := by
  intro α
  by_contra hnotf
  have hsat : cnf.eval α = true := Bool.eq_true_of_not_eq_false hnotf
  have hall : ∀ idx, (hidx : idx < π.lines.length) → (π.lines[idx]'hidx).Sat α := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
        intro hidx
        have hv := π.valid idx hidx
        cases hst : π.steps[idx]'(by have := π.len_eq; omega) with
        | axiomClause c =>
            rw [hst] at hv
            have hc : c.eval α = true := (CNF.eval_eq_true_iff cnf α).mp hsat c hv.1
            exact hv.2 α hc
        | taut =>
            rw [hst] at hv
            exact hv α
        | semInfer i j =>
            rw [hst] at hv
            obtain ⟨hi, hj, himp⟩ := hv
            exact himp α (ih i hi (Nat.lt_trans hi hidx)) (ih j hj (Nat.lt_trans hj hidx))
  have hlast := hall (π.lines.length - 1)
    (Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one)
  exact π.last_unsat α hlast

private theorem semCPProof_cnf_nonempty {n : Nat} {cnf : CNF n} (π : SemCPProof cnf) :
    ∃ c₀ : Clause n, c₀ ∈ cnf := by
  cases hcnf : cnf with
  | nil =>
      exfalso
      have hunsat := semCPProof_sound π (fun _ => false)
      have ht : cnf.eval (fun _ => false) = true := by
        rw [hcnf, CNF.eval_eq_true_iff]; intro c hc; cases hc
      rw [ht] at hunsat; cases hunsat
  | cons c₀ _ => exact ⟨c₀, List.mem_cons_self⟩

private theorem cpRun_append_tail_aux {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      ∃ tail : List (CPLineq n), cpRun prev ss = prev ++ tail := by
  intro prev ss
  induction ss generalizing prev with
  | nil => exact ⟨[], by simp [cpRun]⟩
  | cons s ss ih =>
      obtain ⟨tail, htail⟩ := ih (prev ++ [s.ineq prev])
      refine ⟨s.ineq prev :: tail, ?_⟩
      dsimp only [cpRun]
      rw [htail, List.append_assoc, List.singleton_append]

private theorem cpRun_take_eq_aux {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n))
    (k : Nat) : (cpRun prev ss).take (prev.length + k) = cpRun prev (ss.take k) := by
  have heq := PNP.BoundedDepthFregeAndInterpolation.cpRun_append prev (ss.take k) (ss.drop k)
  rw [List.take_append_drop] at heq
  by_cases hk : k ≤ ss.length
  · obtain ⟨tail, htail⟩ := cpRun_append_tail_aux (cpRun prev (ss.take k)) (ss.drop k)
    rw [heq, htail]
    have hlen : (cpRun prev (ss.take k)).length = prev.length + k := by
      rw [cpRun_length, List.length_take, Nat.min_eq_left hk]
    rw [← hlen, List.take_left]
  · have hge : ss.length ≤ k := Nat.le_of_not_ge hk
    rw [List.take_of_length_le hge]
    have hlen : (cpRun prev ss).length ≤ prev.length + k := by
      rw [cpRun_length]; omega
    exact List.take_of_length_le hlen

private theorem cpStepsValid_getD_aux {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (k : Nat) (hk : k < ss.length),
      cpStepsValid cnf prev ss = true →
      ss[k].isValid cnf (cpRun prev (ss.take k)) = true ∧
      (cpRun prev ss).getD (prev.length + k) (.zero n) =
        ss[k].ineq (cpRun prev (ss.take k)) := by
  intro prev ss
  induction ss generalizing prev with
  | nil => intro k hk; cases hk
  | cons s ss ih =>
      intro k hk hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero, List.take_zero, cpRun]
          refine ⟨hval.1, ?_⟩
          obtain ⟨tail, htail⟩ := cpRun_append_tail_aux (prev ++ [s.ineq prev]) ss
          rw [htail]
          simp only [List.getD_eq_getElem?_getD, Nat.add_zero,
            List.getElem?_append_left (show prev.length < (prev ++ [s.ineq prev]).length by simp),
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
      | succ k =>
          simp only [List.length_cons] at hk
          have h1 := ih (prev ++ [s.ineq prev]) k (by omega) hval.2
          have hlen_eq : (prev ++ [s.ineq prev]).length + k = prev.length + (k + 1) := by
            simp [List.length_append]; omega
          simp only [List.getElem_cons_succ, List.take_succ_cons, cpRun]
          refine ⟨h1.1, ?_⟩
          simpa only [hlen_eq] using h1.2

private theorem cpStepsValid_getD_lt_aux {n : Nat} (ss : List (CPStep n)) (k i : Nat)
    (hi : i < k) (hk : k ≤ ss.length) :
    (cpRun [] (ss.take k)).getD i (.zero n) = (cpRun [] ss).getD i (.zero n) := by
  have htake := cpRun_take_eq_aux ([] : List (CPLineq n)) ss k
  simp only [List.length_nil, Nat.zero_add] at htake
  have h2 : i < (cpRun [] ss).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; omega
  have h3 : i < ((cpRun [] ss).take k).length := by
    rw [List.length_take]; omega
  simp only [List.getD_eq_getElem?_getD]
  rw [← htake, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h2, List.getElem_take]

private theorem intSum_nonneg_unit_aux {n : Nat} (b : Fin n → Bool) (v : Fin n) :
    ∀ l : List (Fin n),
      0 ≤ intSum l (fun w => if b w then (if w == v then (1 : Int) else 0) else 0)
  | [] => by simp [intSum_nil]
  | a :: ls => by
      rw [intSum_cons]
      have ih := intSum_nonneg_unit_aux b v ls
      have hhd : 0 ≤ if b a then (if a == v then (1 : Int) else 0) else 0 := by
        cases b a <;> cases a == v <;> simp
      omega

private theorem intSum_zero_unit_aux {n : Nat} (b : Fin n → Bool) (a : Fin n) :
    ∀ ls : List (Fin n), (∀ w ∈ ls, w ≠ a) →
      intSum ls (fun w => if b w then (if w == a then (-1 : Int) else 0) else 0) = 0
  | [], _ => by simp [intSum_nil]
  | c :: cs, hne => by
      rw [intSum_cons, intSum_zero_unit_aux b a cs (fun w hw => hne w (List.mem_cons_of_mem _ hw))]
      have hca : (c == a) = false := decide_eq_false (hne c List.mem_cons_self)
      cases b c <;> simp [hca]

private theorem intSum_ge_neg_one_unit_aux {n : Nat} (b : Fin n → Bool) (v : Fin n) :
    ∀ l : List (Fin n), l.Nodup →
      -1 ≤ intSum l (fun w => if b w then (if w == v then (-1 : Int) else 0) else 0)
  | [], _ => by simp [intSum_nil]
  | a :: ls, hnd => by
      have ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      rw [intSum_cons]
      by_cases ha : a = v
      · subst ha
        have hzero := intSum_zero_unit_aux b a ls (fun w hw heq => ha_nin (heq ▸ hw))
        have hhd : -1 ≤ if b a then (if a == a then (-1 : Int) else 0) else 0 := by
          cases b a <;> simp
        omega
      · have hbf : (a == v) = false := decide_eq_false ha
        have ih := intSum_ge_neg_one_unit_aux b v ls hls_nd
        have hhd : (if b a then (if a == v then (-1 : Int) else 0) else 0) = 0 := by
          cases b a <;> simp [hbf]
        rw [hhd, Int.zero_add]
        exact ih

/-- Faithful size-preserving embedding of any syntactic Cutting Planes refutation `ρ : CPProof cnf`
into a real-coefficient semantic Cutting Planes refutation `SemCPProof cnf` of exact size `ρ.size`. -/
def cpProofToSemCPProof {n : Nat} {cnf : CNF n} (ρ : CPProof cnf) : SemCPProof cnf :=
  let run := cpRun [] ρ.steps
  have hrun_len : run.length = ρ.steps.length := by
    dsimp only [run]; rw [cpRun_length, List.length_nil, Nat.zero_add]
  let lines := run.map cpLineqToRealLineq
  let steps := ρ.steps.map fun
    | .axiomNonneg _ => SemCPStep.taut
    | .axiomUpper _ => SemCPStep.taut
    | .axiomClause c => SemCPStep.axiomClause c
    | .add i j => SemCPStep.semInfer i j
    | .scale _ i => SemCPStep.semInfer i i
    | .div _ i => SemCPStep.semInfer i i
  { lines := lines
    steps := steps
    len_eq := by simp [lines, steps, hrun_len]
    nonempty := by
      intro h
      have hnil : run = [] := List.map_eq_nil_iff.mp h
      have hlen0 : ρ.steps.length = 0 := by rw [← hrun_len, hnil]; rfl
      exact ρ.nonempty (List.eq_nil_of_length_eq_zero hlen0)
    valid := by
      intro idx hidx
      have hidx' : idx < ρ.steps.length := by
        have : idx < run.length := by simpa [lines] using hidx
        omega
      have hstep := cpStepsValid_getD_aux cnf [] ρ.steps idx hidx' ρ.valid
      have hpre_len : (cpRun [] (ρ.steps.take idx)).length = idx := by
        rw [cpRun_length, List.length_nil, Nat.zero_add, List.length_take]; omega
      have hget : run[idx]'(by omega) = run.getD idx (.zero n) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show idx < run.length by omega)]
      have hl_eq : run[idx]'(by omega) = ρ.steps[idx].ineq (cpRun [] (ρ.steps.take idx)) := by
        rw [hget]
        simpa only [List.length_nil, Nat.zero_add] using hstep.2
      have hval := hstep.1
      have hline_at : ∀ (j : Nat) (hj : j < lines.length),
          lines[j]'hj = cpLineqToRealLineq (run[j]'(by simpa [lines] using hj)) := by
        intro j hj; simp [lines]
      simp only [steps, List.getElem_map]
      cases hs : ρ.steps[idx]'hidx' with
      | axiomNonneg v =>
          intro α
          rw [hline_at idx hidx, cpLineqToRealLineq_sat_iff, hl_eq, hs, CPLineq.eval_eq_true_iff]
          exact intSum_nonneg_unit_aux α v (List.finRange n)
      | axiomUpper v =>
          intro α
          rw [hline_at idx hidx, cpLineqToRealLineq_sat_iff, hl_eq, hs, CPLineq.eval_eq_true_iff]
          exact intSum_ge_neg_one_unit_aux α v (List.finRange n) (List.nodup_finRange n)
      | axiomClause c =>
          rw [hs] at hval
          refine ⟨of_decide_eq_true hval, fun α hc => ?_⟩
          rw [hline_at idx hidx, cpLineqToRealLineq_sat_iff, hl_eq, hs]
          exact clauseToCPLineq_sound c α hc
      | add i j =>
          rw [hs] at hval
          simp only [CPStep.isValid, hpre_len, Bool.and_eq_true, decide_eq_true_eq] at hval
          refine ⟨hval.1, hval.2, fun α h1 h2 => ?_⟩
          rw [hline_at idx hidx, cpLineqToRealLineq_sat_iff]
          rw [hline_at i _, cpLineqToRealLineq_sat_iff] at h1
          rw [hline_at j _, cpLineqToRealLineq_sat_iff] at h2
          have hi_eq := cpStepsValid_getD_lt_aux ρ.steps idx i hval.1 (Nat.le_of_lt hidx')
          have hj_eq := cpStepsValid_getD_lt_aux ρ.steps idx j hval.2 (Nat.le_of_lt hidx')
          have hri : run[i]'(by omega) = run.getD i (.zero n) := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i < run.length by omega)]
          have hrj : run[j]'(by omega) = run.getD j (.zero n) := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show j < run.length by omega)]
          rw [hl_eq, hs]; dsimp only [CPStep.ineq]; rw [hi_eq, hj_eq, ← hri, ← hrj]
          exact CPLineq.add_sound h1 h2
      | scale k i =>
          rw [hs] at hval
          simp only [CPStep.isValid, hpre_len, decide_eq_true_eq] at hval
          refine ⟨hval, hval, fun α h1 _ => ?_⟩
          rw [hline_at idx hidx, cpLineqToRealLineq_sat_iff]
          rw [hline_at i _, cpLineqToRealLineq_sat_iff] at h1
          have hi_eq := cpStepsValid_getD_lt_aux ρ.steps idx i hval (Nat.le_of_lt hidx')
          have hri : run[i]'(by omega) = run.getD i (.zero n) := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i < run.length by omega)]
          rw [hl_eq, hs]; dsimp only [CPStep.ineq]; rw [hi_eq, ← hri]
          exact CPLineq.scale_sound k h1
      | div d i =>
          rw [hs] at hval
          simp only [CPStep.isValid, hpre_len, Bool.and_eq_true, and_assoc,
            decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hval
          refine ⟨hval.1, hval.1, fun α h1 _ => ?_⟩
          rw [hline_at idx hidx, cpLineqToRealLineq_sat_iff]
          rw [hline_at i _, cpLineqToRealLineq_sat_iff] at h1
          have hi_eq := cpStepsValid_getD_lt_aux ρ.steps idx i hval.1 (Nat.le_of_lt hidx')
          have hri : run[i]'(by omega) = run.getD i (.zero n) := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i < run.length by omega)]
          have hdiv_all : ∀ v ∈ List.finRange n, (run[i]'(by omega)).coeffs v % (d : Int) = 0 :=
            fun v hv => by rw [hri, ← hi_eq]; exact hval.2.2 v hv
          rw [hl_eq, hs]; dsimp only [CPStep.ineq]; rw [hi_eq, ← hri]
          exact CPLineq.div_sound hval.2.1 hdiv_all h1
    last_unsat := by
      intro α hsat
      have hpos : 0 < ρ.steps.length := List.length_pos_of_ne_nil ρ.nonempty
      have hlen_lines : lines.length = ρ.steps.length := by simp [lines, hrun_len]
      have hlast_eq : lines[lines.length - 1]'(Nat.sub_lt (by omega) Nat.zero_lt_one) =
          cpLineqToRealLineq (run.getD (ρ.steps.length - 1) (.zero n)) := by
        simp only [lines, List.getElem_map]
        congr 1
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show ρ.steps.length - 1 < run.length by omega), Option.getD_some]
        congr 1
        exact congrArg (· - 1) hlen_lines
      rw [hlast_eq, cpLineqToRealLineq_sat_iff] at hsat
      have hf := CPLineq.isContradiction_unsat ρ.last_contra α
      rw [hsat] at hf
      cases hf }

/-- `cpProofToSemCPProof` preserves proof size identically (`size = ρ.size`). -/
@[simp] theorem cpProofToSemCPProof_size {n : Nat} {cnf : CNF n} (ρ : CPProof cnf) :
    (cpProofToSemCPProof ρ).size = ρ.size := by
  simp [SemCPProof.size, CPProof.size, cpProofToSemCPProof, cpRun_length]

/-- Variables assigned to Alice (`side v = false`) under partition `side : Fin n → Bool`. -/
def xVars {n : Nat} (side : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v => side v = false)

/-- Variables assigned to Bob (`side v = true`) under partition `side : Fin n → Bool`. -/
def yVars {n : Nat} (side : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v => side v = true)

/-- The `X`- and `Y`-variable sets partition `Fin n`, so their cardinalities sum to `n`. -/
theorem card_xVars_add_yVars {n : Nat} (side : Fin n → Bool) :
    (xVars side).card + (yVars side).card = n := by
  have hdisj : Disjoint (xVars side) (yVars side) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [xVars, yVars, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion : xVars side ∪ yVars side = Finset.univ := by
    ext v
    simp only [xVars, yVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases side v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Assignments to the `V_x` variables (`side v = false`). -/
abbrev XDom {n : Nat} (side : Fin n → Bool) : Type :=
  {v : Fin n // side v = false} → Bool

/-- Assignments to the `V_y` variables (`side v = true`). -/
abbrev YDom {n : Nat} (side : Fin n → Bool) : Type :=
  {v : Fin n // side v = true} → Bool

/-- Exact cardinality of `XDom side`: `2 ^ (xVars side).card`. -/
theorem card_xDom {n : Nat} (side : Fin n → Bool) :
    Fintype.card (XDom side) = 2 ^ (xVars side).card := by
  rw [Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype, xVars]

/-- Exact cardinality of `YDom side`: `2 ^ (yVars side).card`. -/
theorem card_yDom {n : Nat} (side : Fin n → Bool) :
    Fintype.card (YDom side) = 2 ^ (yVars side).card := by
  rw [Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype, yVars]

/-- Combine a `V_x`-assignment `x : XDom side` and a `V_y`-assignment `y : YDom side` into a
full Boolean assignment on `Fin n`. -/
def combineAssign {n : Nat} (side : Fin n → Bool)
    (x : XDom side) (y : YDom side) : Assignment n :=
  fun v => if h : side v = true then y ⟨v, h⟩ else x ⟨v, Bool.eq_false_iff.mpr h⟩

/-- An indexed `m`-clause CNF over `n` variables. -/
abbrev IndexedCNF (n m : Nat) : Type := Fin m → Clause n

/-- Convert an `IndexedCNF n m` into a `CNF n` (`List (Clause n)`). -/
def IndexedCNF.toCNF {n m : Nat} (φ : IndexedCNF n m) : CNF n :=
  (List.finRange m).map φ

/-- Unsatisfied-clause search relation `Search_cnf` over `XDom side × YDom side × Clause n`. -/
def SearchRel {n : Nat} (cnf : CNF n) (side : Fin n → Bool)
    (x : XDom side) (y : YDom side) (c : Clause n) : Prop :=
  c ∈ cnf ∧ c.eval (combineAssign side x y) = false

/-- Indexed unsatisfied-clause search relation over `XDom side × YDom side × Fin m`. -/
def IndexedSearchRel {n m : Nat} (φ : IndexedCNF n m) (side : Fin n → Bool)
    (x : XDom side) (y : YDom side) (i : Fin m) : Prop :=
  (φ i).eval (combineAssign side x y) = false

/-- Bipartite real triangle associated with a `RealLineq n` under partition `side`:
`a(x) = ∑_{v ∈ V_x} c_v x_v - rhs`, `b(y) = - ∑_{v ∈ V_y} c_v y_v`. -/
def realLineqTriangle {n : Nat} (side : Fin n → Bool) (L : RealLineq n) :
    TriangleOver ℝ (XDom side) (YDom side) where
  a x := (∑ v : {v : Fin n // side v = false}, if x v then L.coeffs v.1 else 0) - L.rhs
  b y := -(∑ v : {v : Fin n // side v = true}, if y v then L.coeffs v.1 else 0)

/-- Exact equivalence: `(x, y)` lies in `realLineqTriangle side L` iff `combineAssign side x y`
falsifies `L`. -/
theorem realLineqTriangle_mem_iff {n : Nat} (side : Fin n → Bool) (L : RealLineq n)
    (x : XDom side) (y : YDom side) :
    (realLineqTriangle side L).mem x y ↔ ¬ L.Sat (combineAssign side x y) := by
  have hsplit :
      L.lhs (combineAssign side x y) =
      (∑ v : {v : Fin n // side v = false}, if x v then L.coeffs v.1 else 0) +
      (∑ v : {v : Fin n // side v = true}, if y v then L.coeffs v.1 else 0) := by
    unfold RealLineq.lhs
    have hdisj : Disjoint (xVars side) (yVars side) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [xVars, yVars, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : xVars side ∪ yVars side = Finset.univ := by
      ext v
      simp only [xVars, yVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases side v <;> simp
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · symm
      refine Finset.sum_bij (fun (v : {v : Fin n // side v = false}) _ => v.1) ?_ ?_ ?_ ?_
      · intro v _; simp [xVars, v.2]
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        have hws : side w = false := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, hws⟩, Finset.mem_univ _, rfl⟩
      · intro v _
        have hvf : side v.1 ≠ true := by rw [v.2]; decide
        simp [combineAssign, hvf]
    · symm
      refine Finset.sum_bij (fun (v : {v : Fin n // side v = true}) _ => v.1) ?_ ?_ ?_ ?_
      · intro v _; simp [yVars, v.2]
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        have hws : side w = true := (Finset.mem_filter.mp hw).2
        exact ⟨⟨w, hws⟩, Finset.mem_univ _, rfl⟩
      · intro v _
        simp [combineAssign, v.2]
  unfold TriangleOver.mem realLineqTriangle RealLineq.Sat
  rw [hsplit]
  constructor <;> intro h <;> linarith

/-- **Sokolov Lemma A.3 (`semCPProof_to_triangleDAGOver`, `[Sok17]`):**
Every semantic Cutting Planes refutation `π : SemCPProof cnf` of size `S` compiles directly into a
real `TriangleDAGOver ℝ` of exact size `S` solving `SearchRel cnf side`. -/
theorem semCPProof_to_triangleDAGOver {n : Nat} {cnf : CNF n} (π : SemCPProof cnf)
    (side : Fin n → Bool) :
    ∃ D : TriangleDAGOver ℝ (XDom side) (YDom side) (Clause n) (SearchRel cnf side),
      D.size = π.size := by
  obtain ⟨c₀, _⟩ := semCPProof_cnf_nonempty π
  let mkNode : Nat → TriangleDAGNodeOver ℝ (XDom side) (YDom side) (Clause n) := fun idx =>
    let L := π.lines.getD idx ⟨fun _ => 0, 0⟩
    let tri := realLineqTriangle side L
    match π.steps.getD idx .taut with
    | .axiomClause c => .leaf tri c
    | .taut => .leaf tri c₀
    | .semInfer i j => .internal tri i j
  let nodes := (List.range π.lines.length).map mkNode
  have hlen : nodes.length = π.lines.length := by simp [nodes]
  have htri_at : ∀ (j : Nat) (hj : j < nodes.length),
      (nodes[j]'hj).tri = realLineqTriangle side (π.lines[j]'(by omega)) := by
    intro j hj
    have hj' : j < π.lines.length := by omega
    simp only [nodes, List.getElem_map, List.getElem_range]
    dsimp only [mkNode]
    have hget : π.lines.getD j ⟨fun _ => 0, 0⟩ = π.lines[j]'hj' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [hget]
    cases π.steps.getD j .taut <;> rfl
  refine ⟨{
    nodes := nodes
    nonempty := by
      rw [← List.length_pos_iff_ne_nil, hlen]
      exact List.length_pos_of_ne_nil π.nonempty
    sound := by
      intro idx hidx
      have hidx' : idx < π.lines.length := by omega
      have hst_idx : idx < π.steps.length := by have := π.len_eq; omega
      have hv := π.valid idx hidx'
      have hnode_eq : nodes[idx]'hidx = mkNode idx := by
        simp [nodes]
      rw [hnode_eq]
      dsimp only [mkNode]
      have hgetL : π.lines.getD idx ⟨fun _ => 0, 0⟩ = π.lines[idx]'hidx' := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
      have hgetS : π.steps.getD idx .taut = π.steps[idx]'hst_idx := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hst_idx]
      rw [hgetL, hgetS]
      cases hs : π.steps[idx]'hst_idx with
      | axiomClause c =>
          rw [hs] at hv
          intro x y hmem
          rw [realLineqTriangle_mem_iff] at hmem
          refine ⟨hv.1, ?_⟩
          by_contra hc_true
          exact hmem (hv.2 (combineAssign side x y) (Bool.eq_true_of_not_eq_false hc_true))
      | taut =>
          rw [hs] at hv
          intro x y hmem
          rw [realLineqTriangle_mem_iff] at hmem
          exact absurd (hv (combineAssign side x y)) hmem
      | semInfer i j =>
          rw [hs] at hv
          obtain ⟨hi, hj, himp⟩ := hv
          refine ⟨hi, hj, fun x y hmem => ?_⟩
          rw [realLineqTriangle_mem_iff] at hmem
          rw [htri_at i (by omega), htri_at j (by omega),
            realLineqTriangle_mem_iff, realLineqTriangle_mem_iff]
          by_contra hboth
          rw [not_or, not_not, not_not] at hboth
          exact hmem (himp (combineAssign side x y) hboth.1 hboth.2)
    root_full := by
      intro x y
      have hpos : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
      rw [htri_at (nodes.length - 1) (Nat.sub_lt (by omega) Nat.zero_lt_one),
        realLineqTriangle_mem_iff]
      have hidx_eq : nodes.length - 1 = π.lines.length - 1 := by omega
      simp only [hidx_eq]
      exact π.last_unsat (combineAssign side x y) },
    by dsimp only [TriangleDAGOver.size, SemCPProof.size]; exact hlen⟩

/-- **Indexed Sokolov Lemma A.3 (`semCPProof_to_indexedTriangleDAGOver`):**
Any semantic Cutting Planes refutation `π : SemCPProof φ.toCNF` of an indexed CNF `φ : IndexedCNF n m`
compiles into a `TriangleDAGOver ℝ` of exact size `π.size` solving `IndexedSearchRel φ side`. -/
theorem semCPProof_to_indexedTriangleDAGOver {n m : Nat} (φ : IndexedCNF n m)
    (π : SemCPProof φ.toCNF) (side : Fin n → Bool) :
    ∃ D : TriangleDAGOver ℝ (XDom side) (YDom side) (Fin m) (IndexedSearchRel φ side),
      D.size = π.size := by
  obtain ⟨D₀, hsz⟩ := semCPProof_to_triangleDAGOver π side
  obtain ⟨c₀, hc₀⟩ := semCPProof_cnf_nonempty π
  have hm_pos : 0 < m := by
    rcases List.mem_map.mp hc₀ with ⟨i₀, _, _⟩
    exact Fin.pos i₀
  let idxOf : Clause n → Fin m := fun c =>
    if h : ∃ i : Fin m, φ i = c then Classical.choose h else ⟨0, hm_pos⟩
  have hrel : ∀ x y c, SearchRel φ.toCNF side x y c → IndexedSearchRel φ side x y (idxOf c) := by
    intro x y c ⟨hmem, hfalse⟩
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    have hex : ∃ i : Fin m, φ i = c := ⟨i, hi⟩
    dsimp only [IndexedSearchRel, idxOf]
    simp only [hex, ↓reduceDIte, Classical.choose_spec hex]
    exact hfalse
  exact ⟨D₀.mapLabel idxOf hrel, by rw [TriangleDAGOver.mapLabel_size, hsz]⟩

/-- Syntactic Cutting Planes bridge: any live `CPProof φ.toCNF` yields both a `TriangleDAGOver ℝ`
and an `Int`-valued `TriangleDAGOver Int` of exact size `ρ.size` solving `IndexedSearchRel φ side`. -/
theorem cpProof_to_indexedTriangleDAGOver {n m : Nat} (φ : IndexedCNF n m)
    (ρ : CPProof φ.toCNF) (side : Fin n → Bool) :
    (∃ D : TriangleDAGOver ℝ (XDom side) (YDom side) (Fin m) (IndexedSearchRel φ side),
      D.size = ρ.size) ∧
    (∃ D : TriangleDAGOver Int (XDom side) (YDom side) (Fin m) (IndexedSearchRel φ side),
      D.size = ρ.size) := by
  obtain ⟨Dℝ, hsz⟩ := semCPProof_to_indexedTriangleDAGOver φ (cpProofToSemCPProof ρ) side
  rw [cpProofToSemCPProof_size] at hsz
  refine ⟨⟨Dℝ, hsz⟩, ⟨triangleDAGToOverInt (triangleDAGOverToIntTriangleDAG Dℝ), ?_⟩⟩
  rw [triangleDAGToOverInt_size, triangleDAGOverToIntTriangleDAG_size, hsz]

/-! ## Section 3: Maximal Clause Rectangles and Support Injection Counting -/

/-- Set of variables occurring in clause `c`. -/
def clauseVars {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map (·.var)).toFinset

/-- Variables of clause `c` lying on the `V_x` side (`side v = false`). -/
def clauseVarsX {n : Nat} (side : Fin n → Bool) (c : Clause n) : Finset (Fin n) :=
  (clauseVars c).filter (fun v => side v = false)

/-- Variables of clause `c` lying on the `V_y` side (`side v = true`). -/
def clauseVarsY {n : Nat} (side : Fin n → Bool) (c : Clause n) : Finset (Fin n) :=
  (clauseVars c).filter (fun v => side v = true)

/-- The `V_x`- and `V_y`-variable sets of a clause partition `clauseVars c`. -/
theorem card_clauseVarsX_add_Y {n : Nat} (side : Fin n → Bool) (c : Clause n) :
    (clauseVarsX side c).card + (clauseVarsY side c).card = (clauseVars c).card := by
  have hdisj : Disjoint (clauseVarsX side c) (clauseVarsY side c) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [clauseVarsX, clauseVarsY, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2; cases h2.2
  have hunion : clauseVarsX side c ∪ clauseVarsY side c = clauseVars c := by
    ext v
    simp only [clauseVarsX, clauseVarsY, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv; cases h : side v <;> simp [hv, h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Check whether `x : XDom side` satisfies some `V_x`-literal of clause `c`. -/
def clauseSatX {n : Nat} (side : Fin n → Bool) (c : Clause n) (x : XDom side) : Bool :=
  c.any fun l => if h : side l.var = false then (x ⟨l.var, h⟩ == l.sign) else false

/-- Check whether `y : YDom side` satisfies some `V_y`-literal of clause `c`. -/
def clauseSatY {n : Nat} (side : Fin n → Bool) (c : Clause n) (y : YDom side) : Bool :=
  c.any fun l => if h : side l.var = true then (y ⟨l.var, h⟩ == l.sign) else false

/-- **Exact Clause Factorization:**
`c.eval (combineAssign side x y)` is `true` iff either `clauseSatX side c x = true` or
`clauseSatY side c y = true`. -/
theorem clause_eval_combineAssign {n : Nat} (side : Fin n → Bool) (c : Clause n)
    (x : XDom side) (y : YDom side) :
    c.eval (combineAssign side x y) = (clauseSatX side c x || clauseSatY side c y) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval_cons, clauseSatX, clauseSatY, List.any_cons] at ih ⊢
      have hl : l.eval (combineAssign side x y) =
          ((if h : side l.var = false then x ⟨l.var, h⟩ == l.sign else false) ||
           (if h : side l.var = true then y ⟨l.var, h⟩ == l.sign else false)) := by
        unfold Lit.eval combineAssign
        by_cases hs : side l.var = true
        · have hnf : ¬(side l.var = false) := by rw [hs]; decide
          simp [hs, hnf]
        · have hsf : side l.var = false := Bool.eq_false_iff.mpr hs
          simp [hs, hsf]
      rw [hl, ih]
      cases (if h : side l.var = false then x ⟨l.var, h⟩ == l.sign else false) <;>
      cases (if h : side l.var = true then y ⟨l.var, h⟩ == l.sign else false) <;>
      cases ls.any (fun l => if h : side l.var = false then x ⟨l.var, h⟩ == l.sign else false) <;>
      cases ls.any (fun l => if h : side l.var = true then y ⟨l.var, h⟩ == l.sign else false) <;>
      rfl

/-- Canonical `X`-side of the maximal clause rectangle `R_c`: all `x : XDom side` falsifying every
`V_x`-literal of `c`. -/
def clauseRectX {n : Nat} (side : Fin n → Bool) (c : Clause n) : Finset (XDom side) :=
  Finset.univ.filter (fun x => clauseSatX side c x = false)

/-- Canonical `Y`-side of the maximal clause rectangle `R_c`: all `y : YDom side` falsifying every
`V_y`-literal of `c`. -/
def clauseRectY {n : Nat} (side : Fin n → Bool) (c : Clause n) : Finset (YDom side) :=
  Finset.univ.filter (fun y => clauseSatY side c y = false)

/-- Membership in the maximal clause rectangle `clauseRectX side c × clauseRectY side c` is
equivalent to falsifying clause `c` on `combineAssign side x y`. -/
theorem mem_clauseRect_iff {n : Nat} (side : Fin n → Bool) (c : Clause n)
    (x : XDom side) (y : YDom side) :
    (x ∈ clauseRectX side c ∧ y ∈ clauseRectY side c) ↔
      c.eval (combineAssign side x y) = false := by
  simp only [clauseRectX, clauseRectY, Finset.mem_filter, Finset.mem_univ, true_and,
    clause_eval_combineAssign, Bool.or_eq_false_iff]

/-- If `x ∈ clauseRectX side c`, then every `V_x`-literal `l ∈ c` is falsified by `x`. -/
theorem mem_clauseRectX_lit_eq {n : Nat} {side : Fin n → Bool} {c : Clause n} {x : XDom side}
    (hx : x ∈ clauseRectX side c) {l : Lit n} (hl : l ∈ c) (hside : side l.var = false) :
    x ⟨l.var, hside⟩ = !l.sign := by
  simp only [clauseRectX, Finset.mem_filter, Finset.mem_univ, true_and, clauseSatX,
    List.any_eq_false] at hx
  have h1 := hx l hl
  simp only [hside, ↓reduceDIte, beq_eq_false_iff_ne] at h1
  cases hx' : x ⟨l.var, hside⟩ <;> cases hs' : l.sign <;> simp_all

/-- If `y ∈ clauseRectY side c`, then every `V_y`-literal `l ∈ c` is falsified by `y`. -/
theorem mem_clauseRectY_lit_eq {n : Nat} {side : Fin n → Bool} {c : Clause n} {y : YDom side}
    (hy : y ∈ clauseRectY side c) {l : Lit n} (hl : l ∈ c) (hside : side l.var = true) :
    y ⟨l.var, hside⟩ = !l.sign := by
  simp only [clauseRectY, Finset.mem_filter, Finset.mem_univ, true_and, clauseSatY,
    List.any_eq_false] at hy
  have h1 := hy l hl
  simp only [hside, ↓reduceDIte, beq_eq_false_iff_ne] at h1
  cases hy' : y ⟨l.var, hside⟩ <;> cases hs' : l.sign <;> simp_all

private theorem card_fixed_subset_bool_fun_le {V : Type} [Fintype V] [DecidableEq V]
    (Fixed : Finset V) (A : Finset (V → Bool))
    (hdet : ∀ f ∈ A, ∀ g ∈ A, ∀ v ∈ Fixed, f v = g v) :
    2 ^ Fixed.card * A.card ≤ 2 ^ Fintype.card V := by
  let Free := Finset.univ \ Fixed
  let proj : (V → Bool) → ({v : V // v ∈ Free} → Bool) := fun f v => f v.1
  have hinj : Set.InjOn proj (A : Set (V → Bool)) := by
    intro f hf g hg hfg
    funext v
    by_cases hv : v ∈ Fixed
    · exact hdet f hf g hg v hv
    · have hvfree : v ∈ Free := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      exact congrFun hfg ⟨v, hvfree⟩
  have hle_free : A.card ≤ Fintype.card ({v : V // v ∈ Free} → Bool) := by
    calc A.card = (A.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({v : V // v ∈ Free} → Bool)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ({v : V // v ∈ Free} → Bool) := Finset.card_univ
  have hcard_free : Fintype.card ({v : V // v ∈ Free} → Bool) = 2 ^ Free.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hsum : Fixed.card + Free.card = Fintype.card V := by
    have hdisj : Disjoint Fixed Free := disjoint_sdiff_self_right
    have hunion : Fixed ∪ Free = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  calc 2 ^ Fixed.card * A.card
      ≤ 2 ^ Fixed.card * 2 ^ Free.card := by
        rw [← hcard_free]; exact Nat.mul_le_mul_left _ hle_free
    _ = 2 ^ (Fixed.card + Free.card) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ Fintype.card V := by rw [hsum]

/-- **Universal `X`-Projection Injection Bound (`card_falsifying_set_X_le`):**
For any set `S : Finset (Fin m)` of clauses of `φ`, letting `N_x(S)` be the union of their
`V_x`-variables, at most `2 ^ (|V_x| - |N_x(S)|)` assignments `x : XDom side` simultaneously lie
in `clauseRectX side (φ i)` for all `i ∈ S`. -/
theorem card_falsifying_set_X_le {n m : Nat} (φ : IndexedCNF n m) (side : Fin n → Bool)
    (S : Finset (Fin m)) :
    2 ^ (S.biUnion (fun i => clauseVarsX side (φ i))).card *
        (Finset.univ.filter (fun x : XDom side => ∀ i ∈ S, x ∈ clauseRectX side (φ i))).card ≤
      2 ^ (xVars side).card := by
  let Nx := S.biUnion (fun i => clauseVarsX side (φ i))
  let Fixed : Finset {v : Fin n // side v = false} :=
    Finset.univ.filter (fun v => v.1 ∈ Nx)
  have hcard_fixed : Fixed.card = Nx.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq
      exact Subtype.ext heq
    · intro w hw
      have hws : side w = false := by
        rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩
        exact (Finset.mem_filter.mp hi).2
      exact ⟨⟨w, hws⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hdet : ∀ x₁ ∈ Finset.univ.filter (fun x : XDom side => ∀ i ∈ S, x ∈ clauseRectX side (φ i)),
      ∀ x₂ ∈ Finset.univ.filter (fun x : XDom side => ∀ i ∈ S, x ∈ clauseRectX side (φ i)),
      ∀ v ∈ Fixed, x₁ v = x₂ v := by
    intro x₁ hx₁ x₂ hx₂ v hv
    have hvNx : v.1 ∈ Nx := (Finset.mem_filter.mp hv).2
    rcases Finset.mem_biUnion.mp hvNx with ⟨i, hiS, hvi⟩
    have hv_vars : v.1 ∈ clauseVars (φ i) := (Finset.mem_filter.mp hvi).1
    simp only [clauseVars, List.mem_toFinset, List.mem_map] at hv_vars
    rcases hv_vars with ⟨l, hl_mem, hl_var⟩
    have hx₁i : x₁ ∈ clauseRectX side (φ i) := (Finset.mem_filter.mp hx₁).2 i hiS
    have hx₂i : x₂ ∈ clauseRectX side (φ i) := (Finset.mem_filter.mp hx₂).2 i hiS
    have hside_l : side l.var = false := by rw [hl_var]; exact v.2
    have hv_eq : v = ⟨l.var, hside_l⟩ := Subtype.ext hl_var.symm
    rw [hv_eq, mem_clauseRectX_lit_eq hx₁i hl_mem hside_l,
      mem_clauseRectX_lit_eq hx₂i hl_mem hside_l]
  have h := card_fixed_subset_bool_fun_le Fixed _ hdet
  rw [hcard_fixed, Fintype.card_subtype] at h
  exact h

/-- **Universal `Y`-Projection Injection Bound (`card_falsifying_set_Y_le`):**
Symmetric to `card_falsifying_set_X_le` for the `V_y`-variable projection `N_y(S)`. -/
theorem card_falsifying_set_Y_le {n m : Nat} (φ : IndexedCNF n m) (side : Fin n → Bool)
    (S : Finset (Fin m)) :
    2 ^ (S.biUnion (fun i => clauseVarsY side (φ i))).card *
        (Finset.univ.filter (fun y : YDom side => ∀ i ∈ S, y ∈ clauseRectY side (φ i))).card ≤
      2 ^ (yVars side).card := by
  let Ny := S.biUnion (fun i => clauseVarsY side (φ i))
  let Fixed : Finset {v : Fin n // side v = true} :=
    Finset.univ.filter (fun v => v.1 ∈ Ny)
  have hcard_fixed : Fixed.card = Ny.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ heq
      exact Subtype.ext heq
    · intro w hw
      have hws : side w = true := by
        rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩
        exact (Finset.mem_filter.mp hi).2
      exact ⟨⟨w, hws⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hdet : ∀ y₁ ∈ Finset.univ.filter (fun y : YDom side => ∀ i ∈ S, y ∈ clauseRectY side (φ i)),
      ∀ y₂ ∈ Finset.univ.filter (fun y : YDom side => ∀ i ∈ S, y ∈ clauseRectY side (φ i)),
      ∀ v ∈ Fixed, y₁ v = y₂ v := by
    intro y₁ hy₁ y₂ hy₂ v hv
    have hvNy : v.1 ∈ Ny := (Finset.mem_filter.mp hv).2
    rcases Finset.mem_biUnion.mp hvNy with ⟨i, hiS, hvi⟩
    have hv_vars : v.1 ∈ clauseVars (φ i) := (Finset.mem_filter.mp hvi).1
    simp only [clauseVars, List.mem_toFinset, List.mem_map] at hv_vars
    rcases hv_vars with ⟨l, hl_mem, hl_var⟩
    have hy₁i : y₁ ∈ clauseRectY side (φ i) := (Finset.mem_filter.mp hy₁).2 i hiS
    have hy₂i : y₂ ∈ clauseRectY side (φ i) := (Finset.mem_filter.mp hy₂).2 i hiS
    have hside_l : side l.var = true := by rw [hl_var]; exact v.2
    have hv_eq : v = ⟨l.var, hside_l⟩ := Subtype.ext hl_var.symm
    rw [hv_eq, mem_clauseRectY_lit_eq hy₁i hl_mem hside_l,
      mem_clauseRectY_lit_eq hy₂i hl_mem hside_l]
  have h := card_fixed_subset_bool_fun_le Fixed _ hdet
  rw [hcard_fixed, Fintype.card_subtype] at h
  exact h

/-- Single-clause `X`-rectangle cardinality bound: `2 ^ |clauseVarsX side c| * |clauseRectX| ≤ 2 ^ |V_x|`. -/
theorem card_clauseRectX_le {n : Nat} (side : Fin n → Bool) (c : Clause n) :
    2 ^ (clauseVarsX side c).card * (clauseRectX side c).card ≤ 2 ^ (xVars side).card := by
  let φ : IndexedCNF n 1 := fun _ => c
  have h := card_falsifying_set_X_le φ side {(0 : Fin 1)}
  simpa [φ, clauseRectX] using h

/-- Single-clause `Y`-rectangle cardinality bound: `2 ^ |clauseVarsY side c| * |clauseRectY| ≤ 2 ^ |V_y|`. -/
theorem card_clauseRectY_le {n : Nat} (side : Fin n → Bool) (c : Clause n) :
    2 ^ (clauseVarsY side c).card * (clauseRectY side c).card ≤ 2 ^ (yVars side).card := by
  let φ : IndexedCNF n 1 := fun _ => c
  have h := card_falsifying_set_Y_le φ side {(0 : Fin 1)}
  simpa [φ, clauseRectY] using h

/-! ## Section 4: `δ`-Good Partition, Pruning, and 2-Width Measure `w(h, z)` -/

/-- A `δ`-good variable partition of `φ : IndexedCNF n m` with balance parameter `B : ℝ`
(`B = 10 * Real.sqrt n` in Sokolov's random coin-flip partition, `B = 1` for an exact balanced
partition `|V_x| = ⌊n / 2⌋`). -/
structure DeltaGoodPartition {n m : Nat} (φ : IndexedCNF n m) (Δ : Nat) (δ B : ℝ) where
  -- Variable assignment to Alice (`false`) or Bob (`true`).
  side : Fin n → Bool
  -- Surviving balanced clauses `ψ`.
  ψ : Finset (Fin m)
  -- `V_x`-heavy clauses `ψ_x`.
  ψ_x : Finset (Fin m)
  -- `V_y`-heavy clauses `ψ_y`.
  ψ_y : Finset (Fin m)
  -- Every clause of `φ` belongs to `ψ`, `ψ_x`, or `ψ_y`.
  cover : ∀ i : Fin m, i ∈ ψ ∨ i ∈ ψ_x ∨ i ∈ ψ_y
  -- Balance condition `||V_x| - |V_y|| ≤ B`.
  balance : |((xVars side).card : ℝ) - ((yVars side).card : ℝ)| ≤ B
  -- Every clause in `ψ` has at least `δ * Δ` variables in `V_x`.
  psi_x_deg : ∀ i ∈ ψ, δ * (Δ : ℝ) ≤ ((clauseVarsX side (φ i)).card : ℝ)
  -- Every clause in `ψ` has at least `δ * Δ` variables in `V_y`.
  psi_y_deg : ∀ i ∈ ψ, δ * (Δ : ℝ) ≤ ((clauseVarsY side (φ i)).card : ℝ)
  -- At least `0.9` of `XDom side` satisfies all `V_x`-parts of `ψ_x`.
  satX_density :
    (9 / 10 : ℝ) * (Fintype.card (XDom side) : ℝ) ≤
      ((Finset.univ.filter (fun x : XDom side =>
          ∀ i ∈ ψ_x, clauseSatX side (φ i) x = true)).card : ℝ)
  -- At least `0.9` of `YDom side` satisfies all `V_y`-parts of `ψ_y`.
  satY_density :
    (9 / 10 : ℝ) * (Fintype.card (YDom side) : ℝ) ≤
      ((Finset.univ.filter (fun y : YDom side =>
          ∀ i ∈ ψ_y, clauseSatY side (φ i) y = true)).card : ℝ)

/-- Pruned `X`-domain consisting of all `V_x`-assignments satisfying every clause of `G.ψ_x`. -/
def DeltaGoodPartition.prunedX {n m Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (G : DeltaGoodPartition φ Δ δ B) : Finset (XDom G.side) :=
  Finset.univ.filter (fun x => ∀ i ∈ G.ψ_x, clauseSatX G.side (φ i) x = true)

/-- Pruned `Y`-domain consisting of all `V_y`-assignments satisfying every clause of `G.ψ_y`. -/
def DeltaGoodPartition.prunedY {n m Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (G : DeltaGoodPartition φ Δ δ B) : Finset (YDom G.side) :=
  Finset.univ.filter (fun y => ∀ i ∈ G.ψ_y, clauseSatY G.side (φ i) y = true)

/-- Any pair `(x, y) ∈ G.prunedX × G.prunedY` falsifying clause `i` forces `i ∈ G.ψ`. -/
theorem pruned_falsified_mem_psi {n m Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (G : DeltaGoodPartition φ Δ δ B) {x : XDom G.side} {y : YDom G.side}
    (hx : x ∈ G.prunedX) (hy : y ∈ G.prunedY) {i : Fin m}
    (hrel : IndexedSearchRel φ G.side x y i) :
    i ∈ G.ψ ∧ x ∈ clauseRectX G.side (φ i) ∧ y ∈ clauseRectY G.side (φ i) := by
  have hrect := (mem_clauseRect_iff G.side (φ i) x y).mpr hrel
  have hx_sat : ∀ j ∈ G.ψ_x, clauseSatX G.side (φ j) x = true := (Finset.mem_filter.mp hx).2
  have hy_sat : ∀ j ∈ G.ψ_y, clauseSatY G.side (φ j) y = true := (Finset.mem_filter.mp hy).2
  have hxi : i ∉ G.ψ_x := by
    intro hmem
    have h1 := hx_sat i hmem
    have h2 : clauseSatX G.side (φ i) x = false := (Finset.mem_filter.mp hrect.1).2
    rw [h1] at h2; cases h2
  have hyi : i ∉ G.ψ_y := by
    intro hmem
    have h1 := hy_sat i hmem
    have h2 : clauseSatY G.side (φ i) y = false := (Finset.mem_filter.mp hrect.2).2
    rw [h1] at h2; cases h2
  rcases G.cover i with hψ | hψx | hψy
  · exact ⟨hψ, hrect.1, hrect.2⟩
  · exact absurd hψx hxi
  · exact absurd hψy hyi

/-- Every point `(x, y) ∈ G.prunedX × G.prunedY` contained in any triangle of a `TriangleDAGOver`
for `IndexedSearchRel φ G.side` is covered by some maximal clause rectangle `R_i` with `i ∈ G.ψ`. -/
theorem pruned_dag_covered_by_psi {R : Type} [LinearOrder R]
    {n m Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side)) :
    ∀ idx, (hidx : idx < D.nodes.length) →
      ∀ x ∈ G.prunedX, ∀ y ∈ G.prunedY,
        (D.nodes[idx]'hidx).tri.mem x y →
        ∃ i ∈ G.ψ, x ∈ clauseRectX G.side (φ i) ∧ y ∈ clauseRectY G.side (φ i) := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
      intro hidx x hx y hy hmem
      have hs := D.sound idx hidx
      cases hnd : D.nodes[idx]'hidx with
      | leaf T i =>
          rw [hnd] at hs
          have htri : (D.nodes[idx]'hidx).tri = T := by rw [hnd]; rfl
          rw [htri] at hmem
          obtain ⟨hi, hrx, hry⟩ := pruned_falsified_mem_psi G hx hy (hs x y hmem)
          exact ⟨i, hi, hrx, hry⟩
      | internal T l r =>
          rw [hnd] at hs
          obtain ⟨hl, hr, hcov⟩ := hs
          have htri : (D.nodes[idx]'hidx).tri = T := by rw [hnd]; rfl
          rw [htri] at hmem
          rcases hcov x y hmem with h1 | h2
          · exact ih l hl (Nat.lt_trans hl hidx) x hx y hy h1
          · exact ih r hr (Nat.lt_trans hr hidx) x hx y hy h2

/-- A clause subset `K ⊆ ψ` covers the horizontal slice `T^x ∩ (X_a × Y_a)` using maximal
rectangles `rectX i × rectY i`. -/
def CoversSliceX {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (Y_a : Finset β) (x : α) (K : Finset (Fin m)) : Prop :=
  K ⊆ ψ ∧ ∀ y ∈ Y_a, T.mem x y → ∃ i ∈ K, x ∈ rectX i ∧ y ∈ rectY i

/-- A clause subset `K ⊆ ψ` covers the vertical slice `T^y ∩ (X_a × Y_a)` using maximal
rectangles `rectX i × rectY i`. -/
def CoversSliceY {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (X_a : Finset α) (y : β) (K : Finset (Fin m)) : Prop :=
  K ⊆ ψ ∧ ∀ x ∈ X_a, T.mem x y → ∃ i ∈ K, x ∈ rectX i ∧ y ∈ rectY i

/-- `CoversSliceY` on `T` is identically `CoversSliceX` on `T.swap` under `OrderDual R`. -/
theorem coversSliceY_iff_swap {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (X_a : Finset α) (y : β) (K : Finset (Fin m)) :
    CoversSliceY rectX rectY ψ T X_a y K ↔
      CoversSliceX rectY rectX ψ T.swap X_a y K := by
  unfold CoversSliceY CoversSliceX
  constructor <;> rintro ⟨hsub, hcov⟩ <;> refine ⟨hsub, fun x hx hmem => ?_⟩
  · rcases hcov x hx hmem with ⟨i, hi, hrx, hry⟩
    exact ⟨i, hi, hry, hrx⟩
  · rcases hcov x hx hmem with ⟨i, hi, hry, hrx⟩
    exact ⟨i, hi, hrx, hry⟩

/-- A monochromatic subrectangle `A × B` with respect to maximal rectangles `(rectX, rectY)` over `ψ`. -/
def IsMonoSubrect {α β : Type} {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (A : Finset α) (B : Finset β) : Prop :=
  ∃ i ∈ ψ, ∀ x ∈ A, ∀ y ∈ B, x ∈ rectX i ∧ y ∈ rectY i

/-- **Maximal-Rectangle Equivalence (`coversSliceX_iff_monochromatic_rects`):**
Restricting the monochromatic rectangle family `ℳ` to the canonical maximal clause rectangles
`{rectX i × rectY i | i ∈ ψ}` preserves the minimum covering size of every horizontal slice
`T^x` identically. -/
theorem coversSliceX_iff_monochromatic_rects {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (Y_a : Finset β) (x : α) (k : Nat) :
    (∃ K : Finset (Fin m), K.card ≤ k ∧ CoversSliceX rectX rectY ψ T Y_a x K) ↔
      (∃ Ms : List (Finset α × Finset β),
        Ms.length ≤ k ∧
        (∀ M ∈ Ms, IsMonoSubrect rectX rectY ψ M.1 M.2) ∧
        (∀ y ∈ Y_a, T.mem x y → ∃ M ∈ Ms, x ∈ M.1 ∧ y ∈ M.2)) := by
  constructor
  · rintro ⟨K, hcard, hsub, hcov⟩
    refine ⟨K.toList.map (fun i => (rectX i, rectY i)), ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList]; exact hcard
    · intro M hM
      rcases List.mem_map.mp hM with ⟨i, hi, rfl⟩
      exact ⟨i, hsub (Finset.mem_toList.mp hi), fun _ hx _ hy => ⟨hx, hy⟩⟩
    · intro y hy hmem
      rcases hcov y hy hmem with ⟨i, hi, hrx, hry⟩
      exact ⟨(rectX i, rectY i),
        List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, hrx, hry⟩
  · rintro ⟨Ms, hlen, hmono, hcov⟩
    classical
    let pick : Finset α × Finset β → Option (Fin m) := fun M =>
      if h : ∃ i ∈ ψ, ∀ u ∈ M.1, ∀ v ∈ M.2, u ∈ rectX i ∧ v ∈ rectY i then
        some (Classical.choose h)
      else none
    let K : Finset (Fin m) := (Ms.filterMap pick).toFinset
    refine ⟨K, ?_, ?_, ?_⟩
    · calc K.card ≤ (Ms.filterMap pick).length := List.toFinset_card_le _
        _ ≤ Ms.length := List.length_filterMap_le _ _
        _ ≤ k := hlen
    · intro i hi
      have hmem := List.mem_toFinset.mp hi
      rcases List.mem_filterMap.mp hmem with ⟨M, _, hpick⟩
      dsimp only [pick] at hpick
      split_ifs at hpick with hex
      cases hpick
      exact (Classical.choose_spec hex).1
    · intro y hy hmem
      rcases hcov y hy hmem with ⟨M, hM, hxM, hyM⟩
      have hex := hmono M hM
      let i := Classical.choose hex
      have hspec := Classical.choose_spec hex
      have hiK : i ∈ K := by
        refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨M, hM, ?_⟩)
        dsimp only [pick]
        split_ifs with h
        · rfl
        · exact absurd hex h
      exact ⟨i, hiK, (hspec.2 x hxM y hyM).1, (hspec.2 x hxM y hyM).2⟩

section TwoWidthDef

open scoped Classical

/-- Horizontal 2-width `w(T, x)` restricted to `Y_a`: minimum cardinality of a clause subset `K ⊆ ψ`
covering `T^x ∩ ({x} × Y_a)` (returning `0` only if no cover exists). -/
noncomputable def twoWidthX {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (Y_a : Finset β) (x : α) : Nat :=
  if h : ∃ k : Nat, ∃ K : Finset (Fin m), K.card ≤ k ∧ CoversSliceX rectX rectY ψ T Y_a x K then
    Nat.find h
  else 0

/-- Vertical 2-width `w(T, y)` restricted to `X_a`: minimum cardinality of a clause subset `K ⊆ ψ`
covering `T^y ∩ (X_a × {y})`. -/
noncomputable def twoWidthY {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (X_a : Finset α) (y : β) : Nat :=
  twoWidthX rectY rectX ψ T.swap X_a y

/-- Upper-bound characterization of `twoWidthX`: if `K` covers `T^x ∩ ({x} × Y_a)`, then
`twoWidthX ≤ K.card`. -/
theorem twoWidthX_le_of_cover {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {Y_a : Finset β} {x : α} {K : Finset (Fin m)}
    (hcov : CoversSliceX rectX rectY ψ T Y_a x K) :
    twoWidthX rectX rectY ψ T Y_a x ≤ K.card := by
  have hex : ∃ k : Nat, ∃ K' : Finset (Fin m), K'.card ≤ k ∧
      CoversSliceX rectX rectY ψ T Y_a x K' := ⟨K.card, K, le_refl _, hcov⟩
  unfold twoWidthX
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨K, le_refl _, hcov⟩

/-- Upper-bound characterization of `twoWidthY`: if `K` covers `T^y ∩ (X_a × {y})`, then
`twoWidthY ≤ K.card`. -/
theorem twoWidthY_le_of_cover {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {X_a : Finset α} {y : β} {K : Finset (Fin m)}
    (hcov : CoversSliceY rectX rectY ψ T X_a y K) :
    twoWidthY rectX rectY ψ T X_a y ≤ K.card :=
  twoWidthX_le_of_cover ((coversSliceY_iff_swap rectX rectY ψ T X_a y K).mp hcov)

/-- Exact attainment of `twoWidthX`: whenever `ψ` covers `T^x ∩ ({x} × Y_a)`, there exists a
minimum-cardinality covering `K ⊆ ψ` with `K.card = twoWidthX` (and no strictly smaller cover). -/
theorem exists_min_coverX {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {Y_a : Finset β} {x : α}
    (hcov_all : CoversSliceX rectX rectY ψ T Y_a x ψ) :
    ∃ K : Finset (Fin m),
      K.card = twoWidthX rectX rectY ψ T Y_a x ∧
      CoversSliceX rectX rectY ψ T Y_a x K ∧
      ∀ K' : Finset (Fin m), CoversSliceX rectX rectY ψ T Y_a x K' → K.card ≤ K'.card := by
  have hex : ∃ k : Nat, ∃ K : Finset (Fin m), K.card ≤ k ∧
      CoversSliceX rectX rectY ψ T Y_a x K := ⟨ψ.card, ψ, le_refl _, hcov_all⟩
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨K, hcard_le, hKcov⟩
  have hge : Nat.find hex ≤ K.card := Nat.find_min' hex ⟨K, le_refl _, hKcov⟩
  have heq : K.card = twoWidthX rectX rectY ψ T Y_a x := by
    unfold twoWidthX
    simp only [hex, ↓reduceDIte]
    omega
  refine ⟨K, heq, hKcov, fun K' hK' => ?_⟩
  rw [heq]
  exact twoWidthX_le_of_cover hK'

end TwoWidthDef

/-- Exact attainment of `twoWidthY`: whenever `ψ` covers `T^y ∩ (X_a × {y})`, there exists a
minimum-cardinality covering `K ⊆ ψ` with `K.card = twoWidthY`. -/
theorem exists_min_coverY {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {X_a : Finset α} {y : β}
    (hcov_all : CoversSliceY rectX rectY ψ T X_a y ψ) :
    ∃ K : Finset (Fin m),
      K.card = twoWidthY rectX rectY ψ T X_a y ∧
      CoversSliceY rectX rectY ψ T X_a y K ∧
      ∀ K' : Finset (Fin m), CoversSliceY rectX rectY ψ T X_a y K' → K.card ≤ K'.card := by
  obtain ⟨K, hcard, hcov, hmin⟩ :=
    exists_min_coverX ((coversSliceY_iff_swap rectX rectY ψ T X_a y ψ).mp hcov_all)
  refine ⟨K, hcard, (coversSliceY_iff_swap rectX rectY ψ T X_a y K).mpr hcov, fun K' hK' =>
    hmin K' ((coversSliceY_iff_swap rectX rectY ψ T X_a y K').mp hK')⟩

/-- Shrinking the active `Y`-set can only decrease `twoWidthX`. -/
theorem twoWidthX_mono_Y {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {Y₁ Y₂ : Finset β} (hsub : Y₁ ⊆ Y₂) {x : α}
    (hcov₂ : CoversSliceX rectX rectY ψ T Y₂ x ψ) :
    twoWidthX rectX rectY ψ T Y₁ x ≤ twoWidthX rectX rectY ψ T Y₂ x := by
  obtain ⟨K, hcard, hKsub, hKcov⟩ := exists_min_coverX hcov₂
  rw [← hcard]
  exact twoWidthX_le_of_cover ⟨hKsub.1, fun y hy hmem => hKsub.2 y (hsub hy) hmem⟩

/-- Shrinking the active `X`-set can only decrease `twoWidthY`. -/
theorem twoWidthY_mono_X {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {X₁ X₂ : Finset α} (hsub : X₁ ⊆ X₂) {y : β}
    (hcov₂ : CoversSliceY rectX rectY ψ T X₂ y ψ) :
    twoWidthY rectX rectY ψ T X₁ y ≤ twoWidthY rectX rectY ψ T X₂ y :=
  twoWidthX_mono_Y hsub ((coversSliceY_iff_swap rectX rectY ψ T X₂ y ψ).mp hcov₂)

/-- An empty horizontal slice has `twoWidthX = 0`. -/
theorem twoWidthX_eq_zero_of_empty {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {Y_a : Finset β} {x : α}
    (hempty : ∀ y ∈ Y_a, ¬ T.mem x y) :
    twoWidthX rectX rectY ψ T Y_a x = 0 := by
  have h0 : twoWidthX rectX rectY ψ T Y_a x ≤ (∅ : Finset (Fin m)).card :=
    twoWidthX_le_of_cover ⟨Finset.empty_subset ψ, fun y hy hmem => absurd hmem (hempty y hy)⟩
  simp at h0
  exact h0

/-- **Leaf 2-Width Bound (`twoWidthX_le_one_of_single`, `twoWidthY_le_one_of_single`):**
If every point of `T^x ∩ ({x} × Y_a)` lies in a single maximal rectangle `R_i` (`i ∈ ψ`), then
`twoWidthX ≤ 1`. -/
theorem twoWidthX_le_one_of_single {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {Y_a : Finset β} {x : α}
    (huniq : ∃ i₀ : Fin m, ∀ y ∈ Y_a, T.mem x y → i₀ ∈ ψ ∧ x ∈ rectX i₀ ∧ y ∈ rectY i₀) :
    twoWidthX rectX rectY ψ T Y_a x ≤ 1 := by
  by_cases hne : ∃ y ∈ Y_a, T.mem x y
  · rcases huniq with ⟨i₀, hi₀⟩
    rcases hne with ⟨y₀, hy₀, hmem₀⟩
    have hi₀ψ : i₀ ∈ ψ := (hi₀ y₀ hy₀ hmem₀).1
    have hle := twoWidthX_le_of_cover (K := {i₀}) (rectX := rectX) (rectY := rectY) (ψ := ψ)
      (T := T) (Y_a := Y_a) (x := x)
      ⟨Finset.singleton_subset_iff.mpr hi₀ψ, fun y hy hmem =>
        ⟨i₀, Finset.mem_singleton_self i₀, (hi₀ y hy hmem).2.1, (hi₀ y hy hmem).2.2⟩⟩
    simpa using hle
  · push Not at hne
    rw [twoWidthX_eq_zero_of_empty hne]
    exact Nat.zero_le 1

/-- **Sokolov Remark 4.3 (Horizontal Semi-Additivity, `twoWidthX_union_le`):**
If `T ⊆ T₁ ∪ T₂` on `{x} × Y_a`, then `twoWidthX T ≤ twoWidthX T₁ + twoWidthX T₂`. -/
theorem twoWidthX_union_le {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T T₁ T₂ : TriangleOver R α β} {Y_a : Finset β} {x : α}
    (hsub : ∀ y ∈ Y_a, T.mem x y → T₁.mem x y ∨ T₂.mem x y)
    (hcov₁ : CoversSliceX rectX rectY ψ T₁ Y_a x ψ)
    (hcov₂ : CoversSliceX rectX rectY ψ T₂ Y_a x ψ) :
    twoWidthX rectX rectY ψ T Y_a x ≤
      twoWidthX rectX rectY ψ T₁ Y_a x + twoWidthX rectX rectY ψ T₂ Y_a x := by
  obtain ⟨K₁, hcard₁, hK₁, _⟩ := exists_min_coverX hcov₁
  obtain ⟨K₂, hcard₂, hK₂, _⟩ := exists_min_coverX hcov₂
  have hunion : CoversSliceX rectX rectY ψ T Y_a x (K₁ ∪ K₂) := by
    refine ⟨Finset.union_subset hK₁.1 hK₂.1, fun y hy hmem => ?_⟩
    rcases hsub y hy hmem with h1 | h2
    · rcases hK₁.2 y hy h1 with ⟨i, hi, hrx, hry⟩
      exact ⟨i, Finset.mem_union_left K₂ hi, hrx, hry⟩
    · rcases hK₂.2 y hy h2 with ⟨i, hi, hrx, hry⟩
      exact ⟨i, Finset.mem_union_right K₁ hi, hrx, hry⟩
  calc twoWidthX rectX rectY ψ T Y_a x
      ≤ (K₁ ∪ K₂).card := twoWidthX_le_of_cover hunion
    _ ≤ K₁.card + K₂.card := Finset.card_union_le K₁ K₂
    _ = twoWidthX rectX rectY ψ T₁ Y_a x + twoWidthX rectX rectY ψ T₂ Y_a x := by
          rw [hcard₁, hcard₂]

/-- **Sokolov Remark 4.3 (Vertical Semi-Additivity, `twoWidthY_union_le`):**
If `T ⊆ T₁ ∪ T₂` on `X_a × {y}`, then `twoWidthY T ≤ twoWidthY T₁ + twoWidthY T₂`. -/
theorem twoWidthY_union_le {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T T₁ T₂ : TriangleOver R α β} {X_a : Finset α} {y : β}
    (hsub : ∀ x ∈ X_a, T.mem x y → T₁.mem x y ∨ T₂.mem x y)
    (hcov₁ : CoversSliceY rectX rectY ψ T₁ X_a y ψ)
    (hcov₂ : CoversSliceY rectX rectY ψ T₂ X_a y ψ) :
    twoWidthY rectX rectY ψ T X_a y ≤
      twoWidthY rectX rectY ψ T₁ X_a y + twoWidthY rectX rectY ψ T₂ X_a y :=
  twoWidthX_union_le hsub
    ((coversSliceY_iff_swap rectX rectY ψ T₁ X_a y ψ).mp hcov₁)
    ((coversSliceY_iff_swap rectX rectY ψ T₂ X_a y ψ).mp hcov₂)

/-! ## Section 5: Algorithm 1 Greedy Peel, Remark 4.4, and Section 4.1.3 Domain Bound -/

/-- One step of Algorithm 1 greedy peeling at triangle `T` with width threshold `k`:
first remove all `x ∈ X` with `w(T, x) > k`, then all `y ∈ Y` with `w(T, y) > k` on the
remaining `X'`. -/
noncomputable def peelStep {R α β : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (T : TriangleOver R α β) (st : Finset α × Finset β) : Finset α × Finset β :=
  let eraseX := st.1.filter (fun x => k < twoWidthX rectX rectY ψ T st.2 x)
  let X' := st.1 \ eraseX
  let eraseY := st.2.filter (fun y => k < twoWidthY rectX rectY ψ T X' y)
  (X', st.2 \ eraseY)

/-- State `(X_t, Y_t)` of Algorithm 1 immediately before processing node `t` (for `0 ≤ t ≤ s`). -/
noncomputable def peelState {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β) :
    Nat → Finset α × Finset β
  | 0 => (X₀, Y₀)
  | t + 1 =>
      let prev := peelState rectX rectY ψ k D X₀ Y₀ t
      if ht : t < D.nodes.length then
        peelStep rectX rectY ψ k (D.nodes[t]'ht).tri prev
      else prev

/-- Set of `x ∈ X_t` mapped to node `t` by Algorithm 1 (`μ^{-1}(t) ∩ X`). -/
noncomputable def peelEraseX {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    (t : Nat) : Finset α :=
  if ht : t < D.nodes.length then
    let st := peelState rectX rectY ψ k D X₀ Y₀ t
    st.1.filter (fun x => k < twoWidthX rectX rectY ψ (D.nodes[t]'ht).tri st.2 x)
  else ∅

/-- Set of `y ∈ Y_t` mapped to node `t` by Algorithm 1 (`μ^{-1}(t) ∩ Y`). -/
noncomputable def peelEraseY {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    (t : Nat) : Finset β :=
  if ht : t < D.nodes.length then
    let st := peelState rectX rectY ψ k D X₀ Y₀ t
    let X' := st.1 \ peelEraseX rectX rectY ψ k D X₀ Y₀ t
    st.2.filter (fun y => k < twoWidthY rectX rectY ψ (D.nodes[t]'ht).tri X' y)
  else ∅

/-- Step relation for `peelState`: `X_{t+1} = X_t \ peelEraseX t` and `Y_{t+1} = Y_t \ peelEraseY t`. -/
theorem peelState_succ_eq {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    {t : Nat} (ht : t < D.nodes.length) :
    peelState rectX rectY ψ k D X₀ Y₀ (t + 1) =
      ((peelState rectX rectY ψ k D X₀ Y₀ t).1 \ peelEraseX rectX rectY ψ k D X₀ Y₀ t,
       (peelState rectX rectY ψ k D X₀ Y₀ t).2 \ peelEraseY rectX rectY ψ k D X₀ Y₀ t) := by
  simp only [peelState, peelStep, peelEraseX, peelEraseY, ht, ↓reduceDIte]

/-- `peelState` is antitone in step index `t`: `X_{t₂} ⊆ X_{t₁}` and `Y_{t₂} ⊆ Y_{t₁}` for `t₁ ≤ t₂`. -/
theorem peelState_antitone {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    (peelState rectX rectY ψ k D X₀ Y₀ t₂).1 ⊆ (peelState rectX rectY ψ k D X₀ Y₀ t₁).1 ∧
    (peelState rectX rectY ψ k D X₀ Y₀ t₂).2 ⊆ (peelState rectX rectY ψ k D X₀ Y₀ t₁).2 := by
  induction hle with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | @step t _ ih =>
      by_cases ht : t < D.nodes.length
      · rw [peelState_succ_eq rectX rectY ψ k D X₀ Y₀ ht]
        exact ⟨Finset.Subset.trans Finset.sdiff_subset ih.1,
          Finset.Subset.trans Finset.sdiff_subset ih.2⟩
      · simp only [peelState, ht, ↓reduceDIte]
        exact ih

/-- Every `peelState t` stays within `(X₀, Y₀)`. -/
theorem peelState_subset_init {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β) (t : Nat) :
    (peelState rectX rectY ψ k D X₀ Y₀ t).1 ⊆ X₀ ∧
    (peelState rectX rectY ψ k D X₀ Y₀ t).2 ⊆ Y₀ :=
  peelState_antitone rectX rectY ψ k D X₀ Y₀ (Nat.zero_le t)

/-- **Exact Peeling Partition Identity (`sum_peelErase_eq_removed`):**
The sum of `|μ^{-1}(t)| = |peelEraseX t| + |peelEraseY t|` over all `t < D.nodes.length` equals
the exact total number of erased points `|X₀ \ X_s| + |Y₀ \ Y_s|`. -/
theorem sum_peelErase_eq_removed {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β) :
    ∀ t ≤ D.nodes.length,
      (∑ j ∈ Finset.range t,
          ((peelEraseX rectX rectY ψ k D X₀ Y₀ j).card +
           (peelEraseY rectX rectY ψ k D X₀ Y₀ j).card)) =
        (X₀ \ (peelState rectX rectY ψ k D X₀ Y₀ t).1).card +
        (Y₀ \ (peelState rectX rectY ψ k D X₀ Y₀ t).2).card := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [peelState]
  | succ t ih =>
      intro hle
      have ht : t < D.nodes.length := by omega
      rw [Finset.sum_range_succ, ih (by omega)]
      have hsucc := peelState_succ_eq rectX rectY ψ k D X₀ Y₀ ht
      have hsub := peelState_subset_init rectX rectY ψ k D X₀ Y₀ t
      have hsub1 := peelState_subset_init rectX rectY ψ k D X₀ Y₀ (t + 1)
      have heX : peelEraseX rectX rectY ψ k D X₀ Y₀ t ⊆
          (peelState rectX rectY ψ k D X₀ Y₀ t).1 := by
        simp only [peelEraseX, ht, ↓reduceDIte]; exact Finset.filter_subset _ _
      have heY : peelEraseY rectX rectY ψ k D X₀ Y₀ t ⊆
          (peelState rectX rectY ψ k D X₀ Y₀ t).2 := by
        simp only [peelEraseY, ht, ↓reduceDIte]; exact Finset.filter_subset _ _
      have hcX1 : (peelState rectX rectY ψ k D X₀ Y₀ (t + 1)).1.card +
          (peelEraseX rectX rectY ψ k D X₀ Y₀ t).card =
          (peelState rectX rectY ψ k D X₀ Y₀ t).1.card := by
        rw [hsucc]; exact Finset.card_sdiff_add_card_eq_card heX
      have hcY1 : (peelState rectX rectY ψ k D X₀ Y₀ (t + 1)).2.card +
          (peelEraseY rectX rectY ψ k D X₀ Y₀ t).card =
          (peelState rectX rectY ψ k D X₀ Y₀ t).2.card := by
        rw [hsucc]; exact Finset.card_sdiff_add_card_eq_card heY
      have hdX0 := Finset.card_sdiff_add_card_eq_card hsub.1
      have hdY0 := Finset.card_sdiff_add_card_eq_card hsub.2
      have hdX1 := Finset.card_sdiff_add_card_eq_card hsub1.1
      have hdY1 := Finset.card_sdiff_add_card_eq_card hsub1.2
      omega

/-- Every `y ∈ peelEraseY t` also has `twoWidthY > k` at the pre-step rectangle `(X_t, Y_t)`. -/
theorem peelEraseY_subset_pre {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    (hcov_all : ∀ idx, (hidx : idx < D.nodes.length) → ∀ x ∈ X₀, ∀ y ∈ Y₀,
      (D.nodes[idx]'hidx).tri.mem x y → ∃ i ∈ ψ, x ∈ rectX i ∧ y ∈ rectY i)
    {t : Nat} (ht : t < D.nodes.length) :
    peelEraseY rectX rectY ψ k D X₀ Y₀ t ⊆
      (peelState rectX rectY ψ k D X₀ Y₀ t).2.filter
        (fun y => k < twoWidthY rectX rectY ψ (D.nodes[t]'ht).tri
          (peelState rectX rectY ψ k D X₀ Y₀ t).1 y) := by
  intro y hy
  simp only [peelEraseY, ht, ↓reduceDIte, Finset.mem_filter] at hy
  refine Finset.mem_filter.mpr ⟨hy.1, ?_⟩
  have hsub_init := peelState_subset_init rectX rectY ψ k D X₀ Y₀ t
  have hcovY : CoversSliceY rectX rectY ψ (D.nodes[t]'ht).tri
      (peelState rectX rectY ψ k D X₀ Y₀ t).1 y ψ :=
    ⟨Finset.Subset.refl _, fun x hx hmem =>
      hcov_all t ht x (hsub_init.1 hx) y (hsub_init.2 hy.1) hmem⟩
  have hmono := twoWidthY_mono_X (X₁ := (peelState rectX rectY ψ k D X₀ Y₀ t).1 \
      peelEraseX rectX rectY ψ k D X₀ Y₀ t)
    (X₂ := (peelState rectX rectY ψ k D X₀ Y₀ t).1) Finset.sdiff_subset hcovY
  omega

/-- **Sokolov Remark 4.4(2) (`peel_post_invariant`):**
After processing all nodes `< t`, every earlier node `j < t` has `twoWidthX ≤ k` on `X_t` and
`twoWidthY ≤ k` on `Y_t`. -/
theorem peel_post_invariant {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (k : Nat) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    (hcov_all : ∀ idx, (hidx : idx < D.nodes.length) → ∀ x ∈ X₀, ∀ y ∈ Y₀,
      (D.nodes[idx]'hidx).tri.mem x y → ∃ i ∈ ψ, x ∈ rectX i ∧ y ∈ rectY i) :
    ∀ t, (ht_le : t ≤ D.nodes.length) → ∀ j, (hj : j < t) →
      (∀ x ∈ (peelState rectX rectY ψ k D X₀ Y₀ t).1,
        twoWidthX rectX rectY ψ (D.nodes[j]'(by omega)).tri
          (peelState rectX rectY ψ k D X₀ Y₀ t).2 x ≤ k) ∧
      (∀ y ∈ (peelState rectX rectY ψ k D X₀ Y₀ t).2,
        twoWidthY rectX rectY ψ (D.nodes[j]'(by omega)).tri
          (peelState rectX rectY ψ k D X₀ Y₀ t).1 y ≤ k) := by
  intro t
  induction t with
  | zero => intro _ j hj; cases hj
  | succ t ih =>
      intro ht_le j hj
      have ht : t < D.nodes.length := by omega
      have hsucc := peelState_succ_eq rectX rectY ψ k D X₀ Y₀ ht
      have hsub_t := peelState_subset_init rectX rectY ψ k D X₀ Y₀ t
      by_cases hjt : j < t
      · obtain ⟨ihX, ihY⟩ := ih (by omega) j hjt
        have hanti := peelState_antitone rectX rectY ψ k D X₀ Y₀ (Nat.le_succ t)
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · have hx_t : x ∈ (peelState rectX rectY ψ k D X₀ Y₀ t).1 := hanti.1 hx
          have hcov : CoversSliceX rectX rectY ψ (D.nodes[j]'(by omega)).tri
              (peelState rectX rectY ψ k D X₀ Y₀ t).2 x ψ :=
            ⟨Finset.Subset.refl _, fun y hy hmem =>
              hcov_all j (by omega) x (hsub_t.1 hx_t) y (hsub_t.2 hy) hmem⟩
          exact le_trans (twoWidthX_mono_Y hanti.2 hcov) (ihX x hx_t)
        · have hy_t : y ∈ (peelState rectX rectY ψ k D X₀ Y₀ t).2 := hanti.2 hy
          have hcov : CoversSliceY rectX rectY ψ (D.nodes[j]'(by omega)).tri
              (peelState rectX rectY ψ k D X₀ Y₀ t).1 y ψ :=
            ⟨Finset.Subset.refl _, fun x hx hmem =>
              hcov_all j (by omega) x (hsub_t.1 hx) y (hsub_t.2 hy_t) hmem⟩
          exact le_trans (twoWidthY_mono_X hanti.1 hcov) (ihY y hy_t)
      · have hjeq : j = t := by omega
        subst hjeq
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rw [hsucc] at hx ⊢
          have hx1 : x ∈ (peelState rectX rectY ψ k D X₀ Y₀ j).1 := (Finset.mem_sdiff.mp hx).1
          have hx_not : x ∉ peelEraseX rectX rectY ψ k D X₀ Y₀ j := (Finset.mem_sdiff.mp hx).2
          simp only [peelEraseX, ht, ↓reduceDIte, Finset.mem_filter, not_and, not_lt] at hx_not
          have hle_k := hx_not hx1
          have hcov : CoversSliceX rectX rectY ψ (D.nodes[j]'ht).tri
              (peelState rectX rectY ψ k D X₀ Y₀ j).2 x ψ :=
            ⟨Finset.Subset.refl _, fun y hy hmem =>
              hcov_all j ht x (hsub_t.1 hx1) y (hsub_t.2 hy) hmem⟩
          exact le_trans (twoWidthX_mono_Y Finset.sdiff_subset hcov) hle_k
        · rw [hsucc] at hy ⊢
          have hy1 : y ∈ (peelState rectX rectY ψ k D X₀ Y₀ j).2 := (Finset.mem_sdiff.mp hy).1
          have hy_not : y ∉ peelEraseY rectX rectY ψ k D X₀ Y₀ j := (Finset.mem_sdiff.mp hy).2
          simp only [peelEraseY, ht, ↓reduceDIte, Finset.mem_filter, not_and, not_lt] at hy_not
          exact hy_not hy1

/-- **Sokolov Remark 4.4(1) (`peel_pre_invariant`):**
At the beginning of iteration `t` of Algorithm 1 (for `1 ≤ k`), every active `x ∈ X_t` and
every active `y ∈ Y_t` satisfy `twoWidthX ≤ 2 * k` and `twoWidthY ≤ 2 * k`. -/
theorem peel_pre_invariant {R α β γ : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} {Rel : α → β → γ → Prop}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    {k : Nat} (hk : 1 ≤ k) (D : TriangleDAGOver R α β γ Rel) (X₀ : Finset α) (Y₀ : Finset β)
    (hleaf_cov : ∀ idx, (hidx : idx < D.nodes.length) →
      ∀ T c, D.nodes[idx]'hidx = .leaf T c →
      ∃ i₀ : Fin m, ∀ x ∈ X₀, ∀ y ∈ Y₀, T.mem x y → i₀ ∈ ψ ∧ x ∈ rectX i₀ ∧ y ∈ rectY i₀)
    (hcov_all : ∀ idx, (hidx : idx < D.nodes.length) → ∀ x ∈ X₀, ∀ y ∈ Y₀,
      (D.nodes[idx]'hidx).tri.mem x y → ∃ i ∈ ψ, x ∈ rectX i ∧ y ∈ rectY i)
    {t : Nat} (ht : t < D.nodes.length) :
    (∀ x ∈ (peelState rectX rectY ψ k D X₀ Y₀ t).1,
      twoWidthX rectX rectY ψ (D.nodes[t]'ht).tri
        (peelState rectX rectY ψ k D X₀ Y₀ t).2 x ≤ 2 * k) ∧
    (∀ y ∈ (peelState rectX rectY ψ k D X₀ Y₀ t).2,
      twoWidthY rectX rectY ψ (D.nodes[t]'ht).tri
        (peelState rectX rectY ψ k D X₀ Y₀ t).1 y ≤ 2 * k) := by
  have hsub_t := peelState_subset_init rectX rectY ψ k D X₀ Y₀ t
  have hpost := peel_post_invariant rectX rectY ψ k D X₀ Y₀ hcov_all t (Nat.le_of_lt ht)
  have hs := D.sound t ht
  cases hnd : D.nodes[t]'ht with
  | leaf T c =>
      obtain ⟨i₀, hi₀⟩ := hleaf_cov t ht T c hnd
      dsimp only [TriangleDAGNodeOver.tri]
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have h1 := twoWidthX_le_one_of_single (rectX := rectX) (rectY := rectY) (ψ := ψ)
          (T := T) (Y_a := (peelState rectX rectY ψ k D X₀ Y₀ t).2) (x := x)
          ⟨i₀, fun y hy hmem => hi₀ x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
        omega
      · have h1 := twoWidthX_le_one_of_single (rectX := rectY) (rectY := rectX) (ψ := ψ)
          (T := T.swap) (Y_a := (peelState rectX rectY ψ k D X₀ Y₀ t).1) (x := y)
          ⟨i₀, fun x hx hmem => by
            have := hi₀ x (hsub_t.1 hx) y (hsub_t.2 hy) hmem
            exact ⟨this.1, this.2.2, this.2.1⟩⟩
        unfold twoWidthY
        omega
  | internal T l r =>
      rw [hnd] at hs
      obtain ⟨hl, hr, hcov⟩ := hs
      dsimp only [TriangleDAGNodeOver.tri]
      obtain ⟨hlX, hlY⟩ := hpost l hl
      obtain ⟨hrX, hrY⟩ := hpost r hr
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have hcovL : CoversSliceX rectX rectY ψ (D.nodes[l]'(Nat.lt_trans hl ht)).tri
            (peelState rectX rectY ψ k D X₀ Y₀ t).2 x ψ :=
          ⟨Finset.Subset.refl _, fun y hy hmem =>
            hcov_all l (Nat.lt_trans hl ht) x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
        have hcovR : CoversSliceX rectX rectY ψ (D.nodes[r]'(Nat.lt_trans hr ht)).tri
            (peelState rectX rectY ψ k D X₀ Y₀ t).2 x ψ :=
          ⟨Finset.Subset.refl _, fun y hy hmem =>
            hcov_all r (Nat.lt_trans hr ht) x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
        have hadd := twoWidthX_union_le (fun y _ hmem => hcov x y hmem) hcovL hcovR
        have h1 := hlX x hx
        have h2 := hrX x hx
        omega
      · have hcovL : CoversSliceY rectX rectY ψ (D.nodes[l]'(Nat.lt_trans hl ht)).tri
            (peelState rectX rectY ψ k D X₀ Y₀ t).1 y ψ :=
          ⟨Finset.Subset.refl _, fun x hx hmem =>
            hcov_all l (Nat.lt_trans hl ht) x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
        have hcovR : CoversSliceY rectX rectY ψ (D.nodes[r]'(Nat.lt_trans hr ht)).tri
            (peelState rectX rectY ψ k D X₀ Y₀ t).1 y ψ :=
          ⟨Finset.Subset.refl _, fun x hx hmem =>
            hcov_all r (Nat.lt_trans hr ht) x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
        have hadd := twoWidthY_union_le (fun x _ hmem => hcov x y hmem) hcovL hcovR
        have h1 := hlY y hy
        have h2 := hrY y hy
        omega

/-- **Sokolov Section 4.1.3 Domain Lower Bound (`peel_domain_card_ge`):**
For any `δ`-good partition `G` and `k` satisfying `20 * k ≤ 9 * 2 ^ (δ * Δ)`, Algorithm 1
maps at least `(1 / 2) * min(|X|, |Y|)` assignments (`min |X| |Y| ≤ 2 * |Dom(μ)|`). -/
theorem peel_domain_card_ge {R : Type} [LinearOrder R]
    {n m Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk_small : 20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ (δ * (Δ : ℝ))) :
    min G.prunedX.card G.prunedY.card ≤
      2 * ((G.prunedX \ (peelState (fun i => clauseRectX G.side (φ i))
            (fun i => clauseRectY G.side (φ i)) G.ψ k D G.prunedX G.prunedY D.nodes.length).1).card +
           (G.prunedY \ (peelState (fun i => clauseRectX G.side (φ i))
            (fun i => clauseRectY G.side (φ i)) G.ψ k D G.prunedX G.prunedY D.nodes.length).2).card) := by
  let rectX := fun i : Fin m => clauseRectX G.side (φ i)
  let rectY := fun i : Fin m => clauseRectY G.side (φ i)
  let stEnd := peelState rectX rectY G.ψ k D G.prunedX G.prunedY D.nodes.length
  by_contra hlt
  push Not at hlt
  change 2 * ((G.prunedX \ stEnd.1).card + (G.prunedY \ stEnd.2).card) <
    min G.prunedX.card G.prunedY.card at hlt
  have hXpos : 0 < G.prunedX.card := by
    have hcardX : (0 : ℝ) < (Fintype.card (XDom G.side) : ℝ) := by
      rw [card_xDom]; positivity
    have hdens := G.satX_density
    change (9 / 10 : ℝ) * (Fintype.card (XDom G.side) : ℝ) ≤ (G.prunedX.card : ℝ) at hdens
    have : (0 : ℝ) < (G.prunedX.card : ℝ) := by linarith
    exact_mod_cast this
  have hYpos : 0 < G.prunedY.card := by
    have hcardY : (0 : ℝ) < (Fintype.card (YDom G.side) : ℝ) := by
      rw [card_yDom]; positivity
    have hdens := G.satY_density
    change (9 / 10 : ℝ) * (Fintype.card (YDom G.side) : ℝ) ≤ (G.prunedY.card : ℝ) at hdens
    have : (0 : ℝ) < (G.prunedY.card : ℝ) := by linarith
    exact_mod_cast this
  have hsubEnd : stEnd.1 ⊆ G.prunedX ∧ stEnd.2 ⊆ G.prunedY :=
    peelState_subset_init rectX rectY G.ψ k D G.prunedX G.prunedY D.nodes.length
  have hcardX_eq := Finset.card_sdiff_add_card_eq_card hsubEnd.1
  have hcardY_eq := Finset.card_sdiff_add_card_eq_card hsubEnd.2
  have hX_rem_pos : 0 < stEnd.1.card := by
    have hmin_le : min G.prunedX.card G.prunedY.card ≤ G.prunedX.card := min_le_left _ _
    omega
  have hY_rem_gt : G.prunedY.card < 2 * stEnd.2.card := by
    have hmin_le : min G.prunedX.card G.prunedY.card ≤ G.prunedY.card := min_le_right _ _
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hX_rem_pos
  have hpos_len : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
  have hroot_lt : D.nodes.length - 1 < D.nodes.length := Nat.sub_lt hpos_len Nat.zero_lt_one
  have hcov_all : ∀ idx, (hidx : idx < D.nodes.length) → ∀ x ∈ G.prunedX, ∀ y ∈ G.prunedY,
      (D.nodes[idx]'hidx).tri.mem x y → ∃ i ∈ G.ψ, x ∈ rectX i ∧ y ∈ rectY i :=
    pruned_dag_covered_by_psi G D
  have hpost := peel_post_invariant rectX rectY G.ψ k D G.prunedX G.prunedY hcov_all
    D.nodes.length (le_refl _) (D.nodes.length - 1) hroot_lt
  have hw_le : twoWidthX rectX rectY G.ψ (D.nodes[D.nodes.length - 1]'hroot_lt).tri stEnd.2 x₀ ≤ k :=
    hpost.1 x₀ hx₀
  have hcov_root : CoversSliceX rectX rectY G.ψ (D.nodes[D.nodes.length - 1]'hroot_lt).tri
      stEnd.2 x₀ G.ψ :=
    ⟨Finset.Subset.refl _, fun y hy hmem =>
      hcov_all (D.nodes.length - 1) hroot_lt x₀ (hsubEnd.1 hx₀) y (hsubEnd.2 hy) hmem⟩
  obtain ⟨S, hScard, hScov, _⟩ := exists_min_coverX hcov_root
  have hS_le_k : S.card ≤ k := by omega
  have hY_sub_union : stEnd.2 ⊆ S.biUnion (fun i => rectY i) := by
    intro y hy
    rcases hScov.2 y hy (D.root_full x₀ y) with ⟨i, hiS, _, hry⟩
    exact Finset.mem_biUnion.mpr ⟨i, hiS, hry⟩
  have hY_card_le : (stEnd.2.card : ℝ) ≤ ∑ i ∈ S, ((rectY i).card : ℝ) := by
    have hnat : stEnd.2.card ≤ ∑ i ∈ S, (rectY i).card :=
      le_trans (Finset.card_le_card hY_sub_union) Finset.card_biUnion_le
    exact_mod_cast hnat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (δ * (Δ : ℝ)) := by positivity
  have hterm : ∀ i ∈ S, ((rectY i).card : ℝ) ≤
      (Fintype.card (YDom G.side) : ℝ) / (2 : ℝ) ^ (δ * (Δ : ℝ)) := by
    intro i hiS
    have hiψ : i ∈ G.ψ := hScov.1 hiS
    have hdeg := G.psi_y_deg i hiψ
    have hmul := card_clauseRectY_le G.side (φ i)
    have hmul_r : (2 : ℝ) ^ (clauseVarsY G.side (φ i)).card * ((rectY i).card : ℝ) ≤
        (Fintype.card (YDom G.side) : ℝ) := by
      rw [card_yDom]
      exact_mod_cast hmul
    have hpow_le : (2 : ℝ) ^ (δ * (Δ : ℝ)) ≤ (2 : ℝ) ^ (clauseVarsY G.side (φ i)).card := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdeg
    have hmul2 : (2 : ℝ) ^ (δ * (Δ : ℝ)) * ((rectY i).card : ℝ) ≤
        (Fintype.card (YDom G.side) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hmul_r
    rw [le_div_iff₀ h2pos]
    linarith
  have hsum_le : (stEnd.2.card : ℝ) ≤
      (k : ℝ) * ((Fintype.card (YDom G.side) : ℝ) / (2 : ℝ) ^ (δ * (Δ : ℝ))) := by
    calc (stEnd.2.card : ℝ)
        ≤ ∑ i ∈ S, ((rectY i).card : ℝ) := hY_card_le
      _ ≤ ∑ _i ∈ S, ((Fintype.card (YDom G.side) : ℝ) / (2 : ℝ) ^ (δ * (Δ : ℝ))) :=
            Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * ((Fintype.card (YDom G.side) : ℝ) / (2 : ℝ) ^ (δ * (Δ : ℝ))) := by
            simp
      _ ≤ (k : ℝ) * ((Fintype.card (YDom G.side) : ℝ) / (2 : ℝ) ^ (δ * (Δ : ℝ))) := by
            apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_le_k)
            positivity
  have hY_dens : (9 / 10 : ℝ) * (Fintype.card (YDom G.side) : ℝ) ≤ (G.prunedY.card : ℝ) :=
    G.satY_density
  have hY_card_lt : (G.prunedY.card : ℝ) < 2 * (stEnd.2.card : ℝ) := by exact_mod_cast hY_rem_gt
  have hstep1 : 2 * (stEnd.2.card : ℝ) * (2 : ℝ) ^ (δ * (Δ : ℝ)) ≤
      2 * (k : ℝ) * (Fintype.card (YDom G.side) : ℝ) := by
    have := (mul_le_mul_of_nonneg_right hsum_le (le_of_lt h2pos))
    have hrhs : (k : ℝ) * ((Fintype.card (YDom G.side) : ℝ) / (2 : ℝ) ^ (δ * (Δ : ℝ))) *
        (2 : ℝ) ^ (δ * (Δ : ℝ)) = (k : ℝ) * (Fintype.card (YDom G.side) : ℝ) := by
      field_simp [ne_of_gt h2pos]
    rw [hrhs] at this
    linarith
  have hstep2 : 2 * (k : ℝ) * (Fintype.card (YDom G.side) : ℝ) ≤
      (9 / 10 : ℝ) * (Fintype.card (YDom G.side) : ℝ) * (2 : ℝ) ^ (δ * (Δ : ℝ)) := by
    have hnn : (0 : ℝ) ≤ (Fintype.card (YDom G.side) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hstep3 : (G.prunedY.card : ℝ) * (2 : ℝ) ^ (δ * (Δ : ℝ)) <
      2 * (stEnd.2.card : ℝ) * (2 : ℝ) ^ (δ * (Δ : ℝ)) :=
    mul_lt_mul_of_pos_right hY_card_lt h2pos
  nlinarith

/-- **Real-Valued Domain Lower Bound (`peel_domain_real_lb`):**
Combining `peel_domain_card_ge` with `|X| ≥ (9 / 10) * 2 ^ |V_x|` and `|Y| ≥ (9 / 10) * 2 ^ |V_y|`
yields `(9 / 20) * 2 ^ min(|V_x|, |V_y|) ≤ ∑_{t < |H|} (|peelEraseX t| + |peelEraseY t|)`. -/
theorem peel_domain_real_lb {R : Type} [LinearOrder R]
    {n m Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk_small : 20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ (δ * (Δ : ℝ))) :
    (9 / 20 : ℝ) * (2 : ℝ) ^ (min (xVars G.side).card (yVars G.side).card) ≤
      ∑ t ∈ Finset.range D.nodes.length,
        (((peelEraseX (fun i => clauseRectX G.side (φ i))
            (fun i => clauseRectY G.side (φ i)) G.ψ k D G.prunedX G.prunedY t).card : ℝ) +
         ((peelEraseY (fun i => clauseRectX G.side (φ i))
            (fun i => clauseRectY G.side (φ i)) G.ψ k D G.prunedX G.prunedY t).card : ℝ)) := by
  let rectX := fun i : Fin m => clauseRectX G.side (φ i)
  let rectY := fun i : Fin m => clauseRectY G.side (φ i)
  have hsum := sum_peelErase_eq_removed rectX rectY G.ψ k D G.prunedX G.prunedY
    D.nodes.length (le_refl _)
  have hdom := peel_domain_card_ge G D hk_small
  have hdom_r : ((min G.prunedX.card G.prunedY.card : Nat) : ℝ) ≤
      2 * ((∑ t ∈ Finset.range D.nodes.length,
        ((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card +
         (peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card) : Nat) : ℝ) := by
    rw [hsum]
    exact_mod_cast hdom
  have hmin_eq : ((min G.prunedX.card G.prunedY.card : Nat) : ℝ) =
      min (G.prunedX.card : ℝ) (G.prunedY.card : ℝ) := Nat.cast_min _ _
  have hX_lb : (9 / 10 : ℝ) * (2 : ℝ) ^ (min (xVars G.side).card (yVars G.side).card) ≤
      (G.prunedX.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (min (xVars G.side).card (yVars G.side).card) ≤
        (2 : ℝ) ^ (xVars G.side).card :=
      pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
    have hdens := G.satX_density
    change (9 / 10 : ℝ) * (Fintype.card (XDom G.side) : ℝ) ≤ (G.prunedX.card : ℝ) at hdens
    rw [card_xDom, Nat.cast_pow, Nat.cast_ofNat] at hdens
    linarith
  have hY_lb : (9 / 10 : ℝ) * (2 : ℝ) ^ (min (xVars G.side).card (yVars G.side).card) ≤
      (G.prunedY.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (min (xVars G.side).card (yVars G.side).card) ≤
        (2 : ℝ) ^ (yVars G.side).card :=
      pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
    have hdens := G.satY_density
    change (9 / 10 : ℝ) * (Fintype.card (YDom G.side) : ℝ) ≤ (G.prunedY.card : ℝ) at hdens
    rw [card_yDom, Nat.cast_pow, Nat.cast_ofNat] at hdens
    linarith
  have hmin_lb : (9 / 10 : ℝ) * (2 : ℝ) ^ (min (xVars G.side).card (yVars G.side).card) ≤
      min (G.prunedX.card : ℝ) (G.prunedY.card : ℝ) := le_min hX_lb hY_lb
  rw [hmin_eq] at hdom_r
  push_cast at hdom_r
  linarith

end PNP.Sokolov24TwoWidthTriangleDAGCore
