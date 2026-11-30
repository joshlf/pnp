/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier
import PNP.DAGResolutionWidthSize
import PNP.SimplexDAGLiftingCore
import PNP.MonotoneUnsatCertificateCore

/-!
# Rectangle-DAGs, Triangle-DAGs, and Exact Monotone Circuit / Cutting Planes Equivalences

This module formalizes DAG-like two-party communication protocols—both **Rectangle-DAGs**
(`RectDAG`) and **Triangle-DAGs** (`TriangleDAG`, also called real-communication or threshold
DAGs)—and proves their exact structural equivalences with monotone Boolean circuits, monotone
real circuits, Cutting Planes refutations, and multi-party simplex DAGs:

1. **Combinatorial Rectangles & Rectangle-DAGs (`Rect`, `RectDAG`, `PropRectDAG`):**
   - Defines `Rect X Y`, rooted covering DAGs `RectDAG X Y Out S` with root `X × Y`, internal
     covering invariant `R_v ⊆ R_{u₁} ∪ R_{u₂}`, and leaf soundness `R_v(x, y) → S x y out`,
     along with contravariant pullback `RectDAG.mapRelation` and a classical adapter from
     `Prop`-valued rectangles (`PropRectDAG.toRectDAG`).
   - Proves the elementary four-case rectangle covering dichotomy (`rect_cover_dichotomy`):
     whenever `A × B ⊆ (A₁ × B₁) ∪ (A₂ × B₂)` with `A, B` nonempty, either `A × B` lies inside
     one child, or `A ⊆ A₁ ∪ A₂ ∧ B ⊆ B₁ ∩ B₂` (`OR`), or `A ⊆ A₁ ∩ A₂ ∧ B ⊆ B₁ ∪ B₂` (`AND`).

2. **Exact Equivalence with Monotone Circuits (`rectDAG_iff_monotoneCircuit`):**
   - Formalizes Razborov (1995), Pudlák (2010), and Sokolov (2017):
     * `monotoneCircuit_to_rectDAG_sep` / `monotoneCircuit_to_rectDAG`: every well-formed
       `MonotoneCircuit n` of size `s` separating `(U, V)` (or computing `f`) compiles to a
       `RectDAG` solving `mKW(f)` with `D.internalCount ≤ s` and `D.size ≤ 3 * s + 1`.
     * `rectDAG_to_monotoneCircuit_sep` / `rectDAG_to_monotoneCircuit`: every `RectDAG` solving
       `mKW(f)` (or promise separation `(U, V)`) compiles bottom-up to a well-formed
       `MonotoneCircuit n` computing `f` with `C.size ≤ D.internalCount ≤ D.size`.
     * `kwProtocol_to_rectDAG`: embeds tree-like `KWProtocol`s directly into `RectDAG`s.

3. **Triangle-DAGs, Monotone Real Circuits, & Cutting Planes Extraction
   (`TriangleDAG`, `triangleDAG_iff_monotoneRealCircuit`, `triangleDAG_to_rectDAG_or_monotone`):**
   - Defines `Triangle X Y` (`a x < b y` over `ℚ`) and `TriangleDAG X Y Out S`, proves zero-overhead
     embedding `rectDAG_to_triangleDAG`, and establishes the exact equivalence between
     `TriangleDAG`s solving `mKW(f)` and `MonotoneRealCircuit`s separating `f⁻¹(1)` from `f⁻¹(0)`
     (`monotoneRealCircuit_to_triangleDAG`, `triangleDAG_to_monotoneRealCircuit`).
   - Extracts `TriangleDAG`s directly from Cutting Planes proofs (`cpProof_to_triangleDAG`),
     Hrubeš–Pudlák monotone real unsatisfiability certificates (`unsatCert_to_triangleDAG`), and
     degree-`≤ 1` `MultiSimplexDAG`s (`multiSimplexDAG_to_triangleDAG`).

## References

- Alexander A. Razborov (1995), *Unprovability of lower bounds on circuit size in certain
  fragments of bounded arithmetic*, Izvestiya: Mathematics 59(1), 205–227.
- Pavel Pudlák (2010), *On extracting computations from propositional proofs (a survey)*,
  FSTTCS 2010, LIPIcs 8, 30–41.
- Dmitry Sokolov (2017), *Dag-like communication and its applications*, CSR 2017, LNCS 10304,
  294–307.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2018 / 2020), *Monotone circuit
  lower bounds from resolution*, STOC 2018 / JACM 67(6), Article 34.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RectangleDAGCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.SimplexDAGLiftingCore
open PNP.TreeCPDensityCore (XDom)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append
  intSum_congr intSum_add)

/-! ## Section 1: Combinatorial Rectangles & Rectangle-DAGs (`Rect`, `RectDAG`) -/

/-- A decidable combinatorial rectangle `A × B ⊆ X × Y`. -/
structure Rect (X Y : Type*) where
  A : X → Bool
  B : Y → Bool

/-- Membership test `(x, y) ∈ R` for a combinatorial rectangle `R : Rect X Y`. -/
def Rect.mem {X Y : Type*} (R : Rect X Y) (x : X) (y : Y) : Bool :=
  R.A x && R.B y

/-- The universal rectangle `X × Y`. -/
def Rect.univ (X Y : Type*) : Rect X Y where
  A := fun _ => true
  B := fun _ => true

/-- Characterization of rectangle membership `R.mem x y = true ↔ R.A x = true ∧ R.B y = true`. -/
@[simp] theorem Rect.mem_eq_true_iff {X Y : Type*} (R : Rect X Y) (x : X) (y : Y) :
    R.mem x y = true ↔ R.A x = true ∧ R.B y = true := by
  simp [Rect.mem]

/-- Pull back a combinatorial rectangle along maps `fX : X' → X` and `fY : Y' → Y`. -/
def Rect.pullback {X Y X' Y' : Type*} (fX : X' → X) (fY : Y' → Y) (R : Rect X Y) : Rect X' Y' where
  A := fun x' => R.A (fX x')
  B := fun y' => R.B (fY y')

/-- A single node in a Rectangle-DAG solving a two-party search relation with outputs in `Out`. -/
inductive RectDAGNode (X Y Out : Type*) where
  | leaf (rect : Rect X Y) (out : Out)
  | internal (rect : Rect X Y) (left right : Nat)

/-- Extract the combinatorial rectangle attached to a `RectDAGNode`. -/
def RectDAGNode.rect {X Y Out : Type*} : RectDAGNode X Y Out → Rect X Y
  | .leaf r _ => r
  | .internal r _ _ => r

/-- Predicate testing whether a `RectDAGNode` is an internal (branching) node. -/
def RectDAGNode.isInternal {X Y Out : Type*} : RectDAGNode X Y Out → Bool
  | .leaf _ _ => false
  | .internal _ _ _ => true

/-- A finite rooted **Rectangle-DAG** (`RectDAG X Y Out S`) solving a two-party search relation
`S : X → Y → Out → Prop`:
- Node `0` is the root covering all of `X × Y`;
- Every internal node `i` points to children `l, r` with `i < l < nodes.length` and
  `i < r < nodes.length` satisfying the covering invariant `R_i ⊆ R_l ∪ R_r`;
- Every leaf node `i` carries an output `o : Out` valid on every `(x, y) ∈ R_i`. -/
structure RectDAG (X Y Out : Type*) (S : X → Y → Out → Prop) where
  nodes : List (RectDAGNode X Y Out)
  nonempty : nodes ≠ []
  root_univ : ∀ x y, (nodes[0]'(List.length_pos_of_ne_nil nonempty)).rect.mem x y = true
  dag_valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf r o => ∀ x y, r.mem x y = true → S x y o
    | .internal r l rgt =>
        ∃ (hl : i < l ∧ l < nodes.length) (hr : i < rgt ∧ rgt < nodes.length),
        ∀ x y, r.mem x y = true →
          (nodes[l]'hl.2).rect.mem x y = true ∨ (nodes[rgt]'hr.2).rect.mem x y = true

/-- Total node count (`D.nodes.length`) of a `RectDAG`. -/
def RectDAG.size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) : Nat :=
  D.nodes.length

/-- Number of internal (non-leaf) nodes in a `RectDAG`. -/
def RectDAG.internalCount {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) : Nat :=
  (D.nodes.filter RectDAGNode.isInternal).length

/-- Every `RectDAG` has `D.internalCount ≤ D.size`. -/
theorem RectDAG.internalCount_le_size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) : D.internalCount ≤ D.size :=
  List.length_filter_le _ _

/-- Every `RectDAG` has at least one node (`1 ≤ D.size`). -/
theorem RectDAG.one_le_size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) : 1 ≤ D.size :=
  List.length_pos_of_ne_nil D.nonempty

/-- Map a `RectDAGNode` contravariantly on inputs `(fX, fY)` and covariantly on output `fOut`. -/
def RectDAGNode.map {X Y Out X' Y' Out' : Type*}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out') :
    RectDAGNode X Y Out → RectDAGNode X' Y' Out'
  | .leaf r o => .leaf (r.pullback fX fY) (fOut o)
  | .internal r l rgt => .internal (r.pullback fX fY) l rgt

private theorem map_rect_eq {X Y Out X' Y' Out' : Type*}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out') (nd : RectDAGNode X Y Out) :
    (nd.map fX fY fOut).rect = nd.rect.pullback fX fY := by
  cases nd <;> rfl

private theorem map_isInternal_eq {X Y Out X' Y' Out' : Type*}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out') (nd : RectDAGNode X Y Out) :
    (nd.map fX fY fOut).isInternal = nd.isInternal := by
  cases nd <;> rfl

/-- Reduction / pullback of a `RectDAG`: if `(fX, fY, fOut)` reduces `S'` to `S`, then any
`RectDAG` solving `S` pulls back to a `RectDAG` solving `S'` with identical `size` and
`internalCount`. -/
def RectDAG.mapRelation {X Y Out X' Y' Out' : Type*}
    {S : X → Y → Out → Prop} {S' : X' → Y' → Out' → Prop}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out')
    (hred : ∀ x' y' o, S (fX x') (fY y') o → S' x' y' (fOut o))
    (D : RectDAG X Y Out S) : RectDAG X' Y' Out' S' where
  nodes := D.nodes.map (RectDAGNode.map fX fY fOut)
  nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
  root_univ := fun x' y' => by
    rw [List.getElem_map, map_rect_eq]
    exact D.root_univ (fX x') (fY y')
  dag_valid := fun i hi => by
    have hi' : i < D.nodes.length := by simpa using hi
    rw [List.getElem_map]
    have hdv := D.dag_valid i hi'
    cases hnd : D.nodes[i]'hi' with
    | leaf r o =>
        rw [hnd] at hdv
        dsimp only [RectDAGNode.map]
        intro x' y' hmem
        exact hred x' y' o (hdv (fX x') (fY y') hmem)
    | internal r l rgt =>
        rw [hnd] at hdv
        dsimp only [RectDAGNode.map]
        obtain ⟨hl, hr, hcov⟩ := hdv
        refine ⟨⟨hl.1, by simpa using hl.2⟩, ⟨hr.1, by simpa using hr.2⟩, fun x' y' hmem => ?_⟩
        rw [List.getElem_map, List.getElem_map, map_rect_eq, map_rect_eq]
        exact hcov (fX x') (fY y') hmem

/-- `RectDAG.mapRelation` preserves total node count `size` exactly. -/
theorem RectDAG.mapRelation_size {X Y Out X' Y' Out' : Type*}
    {S : X → Y → Out → Prop} {S' : X' → Y' → Out' → Prop}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out')
    (hred : ∀ x' y' o, S (fX x') (fY y') o → S' x' y' (fOut o))
    (D : RectDAG X Y Out S) :
    (D.mapRelation fX fY fOut hred).size = D.size :=
  List.length_map _

/-- `RectDAG.mapRelation` preserves `internalCount` exactly. -/
theorem RectDAG.mapRelation_internalCount {X Y Out X' Y' Out' : Type*}
    {S : X → Y → Out → Prop} {S' : X' → Y' → Out' → Prop}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out')
    (hred : ∀ x' y' o, S (fX x') (fY y') o → S' x' y' (fOut o))
    (D : RectDAG X Y Out S) :
    (D.mapRelation fX fY fOut hred).internalCount = D.internalCount := by
  dsimp only [RectDAG.internalCount, RectDAG.mapRelation]
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun nd _ => ?_
  exact map_isInternal_eq fX fY fOut nd

/-- Proposition-valued combinatorial rectangle `A × B ⊆ X × Y` for classical interoperability. -/
structure PropRect (X Y : Type*) where
  A : X → Prop
  B : Y → Prop

/-- Node in a proposition-valued Rectangle-DAG `PropRectDAG`. -/
inductive PropRectDAGNode (X Y Out : Type*) where
  | leaf (rect : PropRect X Y) (out : Out)
  | internal (rect : PropRect X Y) (left right : Nat)

/-- Extract the underlying `PropRect` of a `PropRectDAGNode`. -/
def PropRectDAGNode.rect {X Y Out : Type*} : PropRectDAGNode X Y Out → PropRect X Y
  | .leaf r _ => r
  | .internal r _ _ => r

/-- Classical `Prop`-valued Rectangle-DAG solving `S : X → Y → Out → Prop`. -/
structure PropRectDAG (X Y Out : Type*) (S : X → Y → Out → Prop) where
  nodes : List (PropRectDAGNode X Y Out)
  nonempty : nodes ≠ []
  root_univ : ∀ x y,
    (nodes[0]'(List.length_pos_of_ne_nil nonempty)).rect.A x ∧
    (nodes[0]'(List.length_pos_of_ne_nil nonempty)).rect.B y
  dag_valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf r o => ∀ x y, r.A x → r.B y → S x y o
    | .internal r l rgt =>
        ∃ (hl : i < l ∧ l < nodes.length) (hr : i < rgt ∧ rgt < nodes.length),
        ∀ x y, r.A x → r.B y →
          ((nodes[l]'hl.2).rect.A x ∧ (nodes[l]'hl.2).rect.B y) ∨
          ((nodes[rgt]'hr.2).rect.A x ∧ (nodes[rgt]'hr.2).rect.B y)

/-- Convert any classical `PropRectDAG` into a `RectDAG` of identical node count via
`Classical.decPred`. -/
noncomputable def PropRectDAG.toRectDAG {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : PropRectDAG X Y Out S) : RectDAG X Y Out S := by
  classical
  let toR : PropRect X Y → Rect X Y := fun r =>
    ⟨fun x => decide (r.A x), fun y => decide (r.B y)⟩
  let toNode : PropRectDAGNode X Y Out → RectDAGNode X Y Out
    | .leaf r o => .leaf (toR r) o
    | .internal r l rgt => .internal (toR r) l rgt
  have hrect : ∀ nd, (toNode nd).rect = toR nd.rect := fun nd => by cases nd <;> rfl
  refine
    { nodes := D.nodes.map toNode
      nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
      root_univ := fun x y => by
        rw [List.getElem_map, hrect, Rect.mem_eq_true_iff]
        have h0 := D.root_univ x y
        exact ⟨decide_eq_true h0.1, decide_eq_true h0.2⟩
      dag_valid := fun i hi => by
        have hi' : i < D.nodes.length := by simpa using hi
        rw [List.getElem_map]
        have hdv := D.dag_valid i hi'
        cases hnd : D.nodes[i]'hi' with
        | leaf r o =>
            rw [hnd] at hdv
            intro x y hmem
            rw [Rect.mem_eq_true_iff] at hmem
            exact hdv x y (of_decide_eq_true hmem.1) (of_decide_eq_true hmem.2)
        | internal r l rgt =>
            rw [hnd] at hdv
            obtain ⟨hl, hr, hcov⟩ := hdv
            refine ⟨⟨hl.1, by simpa using hl.2⟩, ⟨hr.1, by simpa using hr.2⟩, fun x y hmem => ?_⟩
            rw [Rect.mem_eq_true_iff] at hmem
            rw [List.getElem_map, List.getElem_map, hrect, hrect,
              Rect.mem_eq_true_iff, Rect.mem_eq_true_iff]
            rcases hcov x y (of_decide_eq_true hmem.1) (of_decide_eq_true hmem.2) with h1 | h2
            · exact Or.inl ⟨decide_eq_true h1.1, decide_eq_true h1.2⟩
            · exact Or.inr ⟨decide_eq_true h2.1, decide_eq_true h2.2⟩ }

/-- `PropRectDAG.toRectDAG` preserves exact node count. -/
theorem PropRectDAG.toRectDAG_size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : PropRectDAG X Y Out S) : D.toRectDAG.size = D.nodes.length := by
  classical
  dsimp only [PropRectDAG.toRectDAG, RectDAG.size]
  exact List.length_map _

/-- **Four-Case Rectangle Covering Dichotomy (Pudlák 2010 / Sokolov 2017):**
Whenever `R ⊆ R₁ ∪ R₂` with `R = A × B` nonempty (`x₀ ∈ A`, `y₀ ∈ B`), at least one of four
structural cases holds:
1. `R ⊆ R₁` (`A ⊆ A₁ ∧ B ⊆ B₁`),
2. `R ⊆ R₂` (`A ⊆ A₂ ∧ B ⊆ B₂`),
3. Alice-union / Bob-intersection (`A ⊆ A₁ ∪ A₂ ∧ B ⊆ B₁ ∩ B₂`, corresponding to an `OR` gate),
4. Alice-intersection / Bob-union (`A ⊆ A₁ ∩ A₂ ∧ B ⊆ B₁ ∪ B₂`, corresponding to an `AND` gate). -/
theorem rect_cover_dichotomy {X Y : Type*} {R R₁ R₂ : Rect X Y}
    (hcov : ∀ x y, R.mem x y = true → R₁.mem x y = true ∨ R₂.mem x y = true)
    {x₀ : X} {y₀ : Y} (hx₀ : R.A x₀ = true) (hy₀ : R.B y₀ = true) :
    ((∀ x, R.A x = true → R₁.A x = true) ∧ (∀ y, R.B y = true → R₁.B y = true)) ∨
    ((∀ x, R.A x = true → R₂.A x = true) ∧ (∀ y, R.B y = true → R₂.B y = true)) ∨
    ((∀ x, R.A x = true → R₁.A x = true ∨ R₂.A x = true) ∧
      (∀ y, R.B y = true → R₁.B y = true ∧ R₂.B y = true)) ∨
    ((∀ x, R.A x = true → R₁.A x = true ∧ R₂.A x = true) ∧
      (∀ y, R.B y = true → R₁.B y = true ∨ R₂.B y = true)) := by
  by_cases hA1 : ∀ x, R.A x = true → R₁.A x = true
  · by_cases hA2 : ∀ x, R.A x = true → R₂.A x = true
    · refine Or.inr (Or.inr (Or.inr ⟨fun x hx => ⟨hA1 x hx, hA2 x hx⟩, fun y hy => ?_⟩))
      rcases hcov x₀ y ((Rect.mem_eq_true_iff R x₀ y).mpr ⟨hx₀, hy⟩) with h1 | h2
      · exact Or.inl ((Rect.mem_eq_true_iff R₁ x₀ y).mp h1).2
      · exact Or.inr ((Rect.mem_eq_true_iff R₂ x₀ y).mp h2).2
    · refine Or.inl ⟨hA1, fun y hy => ?_⟩
      have hex : ∃ x, R.A x = true ∧ R₂.A x ≠ true := by
        by_contra hno
        exact hA2 fun x hx => by
          by_contra hne
          exact hno ⟨x, hx, hne⟩
      obtain ⟨x₂, hx₂, hx₂n⟩ := hex
      rcases hcov x₂ y ((Rect.mem_eq_true_iff R x₂ y).mpr ⟨hx₂, hy⟩) with h1 | h2
      · exact ((Rect.mem_eq_true_iff R₁ x₂ y).mp h1).2
      · exact absurd ((Rect.mem_eq_true_iff R₂ x₂ y).mp h2).1 hx₂n
  · have hex1 : ∃ x, R.A x = true ∧ R₁.A x ≠ true := by
      by_contra hno
      exact hA1 fun x hx => by
        by_contra hne
        exact hno ⟨x, hx, hne⟩
    obtain ⟨x₁, hx₁, hx₁n⟩ := hex1
    have hB2 : ∀ y, R.B y = true → R₂.B y = true := fun y hy => by
      rcases hcov x₁ y ((Rect.mem_eq_true_iff R x₁ y).mpr ⟨hx₁, hy⟩) with h1 | h2
      · exact absurd ((Rect.mem_eq_true_iff R₁ x₁ y).mp h1).1 hx₁n
      · exact ((Rect.mem_eq_true_iff R₂ x₁ y).mp h2).2
    by_cases hA2 : ∀ x, R.A x = true → R₂.A x = true
    · exact Or.inr (Or.inl ⟨hA2, hB2⟩)
    · have hex2 : ∃ x, R.A x = true ∧ R₂.A x ≠ true := by
        by_contra hno
        exact hA2 fun x hx => by
          by_contra hne
          exact hno ⟨x, hx, hne⟩
      obtain ⟨x₂, hx₂, hx₂n⟩ := hex2
      have hB1 : ∀ y, R.B y = true → R₁.B y = true := fun y hy => by
        rcases hcov x₂ y ((Rect.mem_eq_true_iff R x₂ y).mpr ⟨hx₂, hy⟩) with h1 | h2
        · exact ((Rect.mem_eq_true_iff R₁ x₂ y).mp h1).2
        · exact absurd ((Rect.mem_eq_true_iff R₂ x₂ y).mp h2).1 hx₂n
      refine Or.inr (Or.inr (Or.inl ⟨fun x hx => ?_, fun y hy => ⟨hB1 y hy, hB2 y hy⟩⟩))
      rcases hcov x y₀ ((Rect.mem_eq_true_iff R x y₀).mpr ⟨hx, hy₀⟩) with h1 | h2
      · exact Or.inl ((Rect.mem_eq_true_iff R₁ x y₀).mp h1).1
      · exact Or.inr ((Rect.mem_eq_true_iff R₂ x y₀).mp h2).1

/-! ## Section 2: Exact Equivalence with Monotone Circuits (`rectDAG_iff_monotoneCircuit`) -/

/-- Alice's domain for the monotone Karchmer–Wigderson relation `mKW(f)`: inputs with `f x = true`. -/
abbrev MonoKWYes {n : Nat} (f : Assignment n → Bool) : Type :=
  { x : Assignment n // f x = true }

/-- Bob's domain for the monotone Karchmer–Wigderson relation `mKW(f)`: inputs with `f y = false`. -/
abbrev MonoKWNo {n : Nat} (f : Assignment n → Bool) : Type :=
  { y : Assignment n // f y = false }

/-- The monotone Karchmer–Wigderson search relation `mKW(f)`: given `x ∈ f⁻¹(1)` and
`y ∈ f⁻¹(0)`, find a coordinate `i : Fin n` with `x i = true ∧ y i = false`. -/
def mKWRel {n : Nat} (f : Assignment n → Bool) :
    MonoKWYes f → MonoKWNo f → Fin n → Prop :=
  fun x y i => x.1 i = true ∧ y.1 i = false

/-- Promise monotone separation relation for arbitrary subsets `U, V : Assignment n → Bool`:
given `x ∈ U` and `y ∈ V`, find `i : Fin n` with `x i = true ∧ y i = false`. -/
def monoSepRel {n : Nat} (U V : Assignment n → Bool) :
    { x : Assignment n // U x = true } → { y : Assignment n // V y = true } → Fin n → Prop :=
  fun x y i => x.1 i = true ∧ y.1 i = false

/-- Complete duplicate-free enumeration of `Assignment n` (`length = 2 ^ n`). -/
def allAssignList : (n : Nat) → List (Assignment n)
  | 0 => [Fin.elim0]
  | n + 1 =>
      [false, true].flatMap fun b =>
        (allAssignList n).map fun f => Fin.cases b f

/-- Every `Assignment n` occurs in `allAssignList n`. -/
theorem mem_allAssignList : ∀ {n : Nat} (z : Assignment n), z ∈ allAssignList n
  | 0, z => by
      simp only [allAssignList, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | n + 1, z => by
      dsimp only [allAssignList]
      refine List.mem_flatMap.mpr ⟨z 0, by cases z 0 <;> simp,
        List.mem_map.mpr ⟨fun i => z i.succ, mem_allAssignList _, ?_⟩⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem evalMonoGates_gate_eq {n : Nat} (C : MonotoneCircuit n) (hWF : C.WellFormed)
    (z : Assignment n) (i : Nat) (hi : i < C.gates.length) :
    (evalMonoGates z C.gates []).getD i false =
      (C.gates[i]'hi).eval z (evalMonoGates z C.gates []) := by
  have hsplit : C.gates = C.gates.take i ++ [C.gates[i]'hi] ++ C.gates.drop (i + 1) := by
    have hdrop : C.gates.drop i = C.gates[i]'hi :: C.gates.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have h1 : C.gates.take i ++ C.gates.drop i = C.gates := List.take_append_drop i C.gates
    rw [hdrop] at h1
    exact h1.symm.trans (by simp)
  have htlen : (C.gates.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpre_len : (evalMonoGates z (C.gates.take i ++ [C.gates[i]'hi]) []).length = i + 1 := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, htlen]
  have hget1 : (evalMonoGates z C.gates []).getD i false =
      (evalMonoGates z (C.gates.take i ++ [C.gates[i]'hi]) []).getD i false := by
    conv_lhs => rw [hsplit]
    rw [evalMonoGates_append]
    simp only [List.getD_eq_getElem?_getD]
    rw [evalMonoGates_getElem?_prefix z (C.gates.drop (i + 1)) _ i (by omega)]
  have hget2 : (evalMonoGates z (C.gates.take i ++ [C.gates[i]'hi]) []).getD i false =
      (C.gates[i]'hi).eval z (evalMonoGates z (C.gates.take i) []) := by
    have := evalMonoGates_snoc_getD z (C.gates.take i) (C.gates[i]'hi)
    rwa [htlen] at this
  have hgate_valid : (C.gates[i]'hi).valid (C.gates.take i).length = true := by
    rw [htlen]; exact hWF.2 i hi
  have hgate_eq : (C.gates[i]'hi).eval z (evalMonoGates z C.gates []) =
      (C.gates[i]'hi).eval z (evalMonoGates z (C.gates.take i) []) := by
    have hsplit2 : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
    cases hg : C.gates[i]'hi with
    | and l r =>
        rw [hg] at hgate_valid
        have hl := (Bool.and_eq_true _ _).mp hgate_valid
        dsimp only [MonoGate.eval]
        conv_lhs => rw [hsplit2]
        rw [MonoWire.eval_append z _ _ hl.1, MonoWire.eval_append z _ _ hl.2]
    | or l r =>
        rw [hg] at hgate_valid
        have hl := (Bool.and_eq_true _ _).mp hgate_valid
        dsimp only [MonoGate.eval]
        conv_lhs => rw [hsplit2]
        rw [MonoWire.eval_append z _ _ hl.1, MonoWire.eval_append z _ _ hl.2]
  rw [hget1, hget2, hgate_eq]

private def monoWireRect {n : Nat} (U V : Assignment n → Bool) (C : MonotoneCircuit n)
    (w : MonoWire n) :
    Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true } where
  A := fun x => w.eval x.1 (evalMonoGates x.1 C.gates [])
  B := fun y => !(w.eval y.1 (evalMonoGates y.1 C.gates []))

private def monoGateLeft {n : Nat} : MonoGate n → MonoWire n
  | .and l _ => l
  | .or l _ => l

private def monoGateRight {n : Nat} : MonoGate n → MonoWire n
  | .and _ r => r
  | .or _ r => r

private def monoLeafNode {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneCircuit n) : MonoWire n →
    RectDAGNode { x : Assignment n // U x = true } { y : Assignment n // V y = true } (Fin n)
  | .const b => .leaf (monoWireRect U V C (.const b)) ⟨0, hn⟩
  | .var v => .leaf (monoWireRect U V C (.var v)) v
  | .gate _ => .leaf (monoWireRect U V C (.const false)) ⟨0, hn⟩

private theorem monoLeafNode_valid {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneCircuit n) (w : MonoWire n) :
    match monoLeafNode hn U V C w with
    | .leaf r o => ∀ x y, r.mem x y = true → monoSepRel U V x y o
    | .internal _ _ _ => True := by
  cases w with
  | const b =>
      intro x y hmem
      rw [Rect.mem_eq_true_iff] at hmem
      dsimp only [monoWireRect, MonoWire.eval] at hmem
      cases b <;> simp at hmem
  | var v =>
      intro x y hmem
      rw [Rect.mem_eq_true_iff] at hmem
      dsimp only [monoWireRect, MonoWire.eval] at hmem
      exact ⟨hmem.1, by cases hv : y.1 v <;> simp_all⟩
  | gate _ =>
      intro x y hmem
      rw [Rect.mem_eq_true_iff] at hmem
      simp [monoWireRect, MonoWire.eval] at hmem

/-- **Forward Compilation (`monotoneCircuit_to_rectDAG_sep`, Razborov 1995 / Pudlák 2010 /
Sokolov 2017):** Every well-formed `MonotoneCircuit n` `C` separating `(U, V)` compiles
computably to a `RectDAG` solving `monoSepRel U V` with `D.internalCount ≤ C.size` and
`D.size ≤ 3 * C.size + 1`. -/
def monotoneCircuit_to_rectDAG_sep {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneCircuit n) (hWF : C.WellFormed)
    (hU : ∀ x, U x = true → C.eval x = true)
    (hV : ∀ y, V y = true → C.eval y = false) :
    RectDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V) :=
  match hout : C.output with
  | .const b =>
      { nodes := [.leaf (monoWireRect U V C (.const b)) ⟨0, hn⟩]
        nonempty := by simp
        root_univ := fun x y => by
          have hx := hU x.1 x.2
          have hy := hV y.1 y.2
          simp only [MonotoneCircuit.eval, hout, MonoWire.eval] at hx hy
          rw [hx] at hy; cases hy
        dag_valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact monoLeafNode_valid hn U V C (.const b) }
  | .var v =>
      { nodes := [.leaf (monoWireRect U V C (.var v)) v]
        nonempty := by simp
        root_univ := fun x y => by
          have hx := hU x.1 x.2
          have hy := hV y.1 y.2
          simp only [MonotoneCircuit.eval, hout, MonoWire.eval] at hx hy
          simp [RectDAGNode.rect, monoWireRect, MonoWire.eval, hx, hy]
        dag_valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact monoLeafNode_valid hn U V C (.var v) }
  | .gate outIdx =>
      let m := outIdx + 1
      have hout_lt : outIdx < C.gates.length := by
        have hv := hWF.1
        rw [hout] at hv
        exact of_decide_eq_true hv
      let dfltGate : MonoGate n := .and (.const false) (.const false)
      have hgetD_gate : ∀ (j : Nat) (hj : j < C.gates.length),
          C.gates.getD j dfltGate = C.gates[j]'hj := fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      let childIdx (k : Nat) (isRight : Bool) (w : MonoWire n) : Nat :=
        match w with
        | .gate j => outIdx - j
        | _ => m + 2 * k + (if isRight then 1 else 0)
      let mkNode (idx : Nat) :
          RectDAGNode { x : Assignment n // U x = true }
            { y : Assignment n // V y = true } (Fin n) :=
        if idx < m then
          let g := C.gates.getD (outIdx - idx) dfltGate
          .internal (monoWireRect U V C (.gate (outIdx - idx)))
            (childIdx idx false (monoGateLeft g))
            (childIdx idx true (monoGateRight g))
        else
          let off := idx - m
          let k := off / 2
          let isRight := decide (off % 2 = 1)
          if k < m then
            let g := C.gates.getD (outIdx - k) dfltGate
            let w := if isRight then monoGateRight g else monoGateLeft g
            monoLeafNode hn U V C w
          else
            .leaf (monoWireRect U V C (.const false)) ⟨0, hn⟩
      let nodes := (List.finRange (3 * m)).map fun i => mkNode i.val
      have hlen : nodes.length = 3 * m := by simp [nodes]
      have hget : ∀ (i : Nat) (hi : i < nodes.length), nodes[i]'hi = mkNode i := fun i hi => by
        dsimp only [nodes]; simp
      have hchild_rect : ∀ (k : Nat) (hk : k < m) (isRight : Bool) (w : MonoWire n)
          (hw_val : w.valid (outIdx - k) = true)
          (hw_gate : w = if isRight then monoGateRight (C.gates.getD (outIdx - k) dfltGate)
                         else monoGateLeft (C.gates.getD (outIdx - k) dfltGate)),
          ∃ hlt : k < childIdx k isRight w ∧ childIdx k isRight w < nodes.length,
            (nodes[childIdx k isRight w]'hlt.2).rect = monoWireRect U V C w := by
        intro k hk isRight w hw_val hw_gate
        cases w with
        | gate j =>
            have hj : j < outIdx - k := of_decide_eq_true hw_val
            have hlt1 : k < outIdx - j := by omega
            have hlt2 : outIdx - j < m := by omega
            have hlt3 : outIdx - j < nodes.length := by rw [hlen]; omega
            refine ⟨⟨hlt1, hlt3⟩, ?_⟩
            rw [hget]
            dsimp only [mkNode, childIdx]
            simp only [hlt2, ↓reduceIte, RectDAGNode.rect]
            have heq : outIdx - (outIdx - j) = j := by omega
            rw [heq]
        | var v =>
            let c := m + 2 * k + (if isRight then 1 else 0)
            have hlt1 : k < c := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hlt2 : c < nodes.length := by
              dsimp only [c]; rw [hlen]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hnotm : ¬ (c < m) := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hdiv : (c - m) / 2 = k := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hmod : decide ((c - m) % 2 = 1) = isRight := by
              dsimp only [c]
              cases isRight <;>
                simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
            refine ⟨⟨hlt1, hlt2⟩, ?_⟩
            change (nodes[c]'hlt2).rect = monoWireRect U V C (.var v)
            rw [hget]
            dsimp only [mkNode]
            simp only [hnotm, ↓reduceIte, hdiv, hmod, hk]
            rw [← hw_gate]
            rfl
        | const b =>
            let c := m + 2 * k + (if isRight then 1 else 0)
            have hlt1 : k < c := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hlt2 : c < nodes.length := by
              dsimp only [c]; rw [hlen]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hnotm : ¬ (c < m) := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hdiv : (c - m) / 2 = k := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hmod : decide ((c - m) % 2 = 1) = isRight := by
              dsimp only [c]
              cases isRight <;>
                simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
            refine ⟨⟨hlt1, hlt2⟩, ?_⟩
            change (nodes[c]'hlt2).rect = monoWireRect U V C (.const b)
            rw [hget]
            dsimp only [mkNode]
            simp only [hnotm, ↓reduceIte, hdiv, hmod, hk]
            rw [← hw_gate]
            rfl
      { nodes := nodes
        nonempty := List.ne_nil_of_length_pos (by rw [hlen]; omega)
        root_univ := fun x y => by
          rw [hget]
          dsimp only [mkNode]
          have hm0 : 0 < m := by omega
          simp only [hm0, ↓reduceIte, Nat.sub_zero, RectDAGNode.rect, Rect.mem_eq_true_iff,
            monoWireRect]
          have hx := hU x.1 x.2
          have hy := hV y.1 y.2
          simp only [MonotoneCircuit.eval, hout] at hx hy
          exact ⟨hx, by rw [hy]; rfl⟩
        dag_valid := fun i hi => by
          rw [hget]
          dsimp only [mkNode]
          by_cases hk : i < m
          · simp only [hk, ↓reduceIte]
            let gIdx := outIdx - i
            have hgIdx : gIdx < C.gates.length := by dsimp only [gIdx, m] at hk ⊢; omega
            have hg_eq : C.gates.getD gIdx dfltGate = C.gates[gIdx]'hgIdx := hgetD_gate gIdx hgIdx
            let g := C.gates.getD gIdx dfltGate
            have hgVal : g.valid gIdx = true := by dsimp only [g]; rw [hg_eq]; exact hWF.2 gIdx hgIdx
            have hlVal : (monoGateLeft g).valid gIdx = true := by
              cases hg : g with
              | and l r => rw [hg] at hgVal; exact ((Bool.and_eq_true _ _).mp hgVal).1
              | or l r => rw [hg] at hgVal; exact ((Bool.and_eq_true _ _).mp hgVal).1
            have hrVal : (monoGateRight g).valid gIdx = true := by
              cases hg : g with
              | and l r => rw [hg] at hgVal; exact ((Bool.and_eq_true _ _).mp hgVal).2
              | or l r => rw [hg] at hgVal; exact ((Bool.and_eq_true _ _).mp hgVal).2
            obtain ⟨hl_lt, hl_rect⟩ := hchild_rect i hk false (monoGateLeft g) hlVal (by simp [g, gIdx])
            obtain ⟨hr_lt, hr_rect⟩ := hchild_rect i hk true (monoGateRight g) hrVal (by simp [g, gIdx])
            refine ⟨hl_lt, hr_lt, fun x y hmem => ?_⟩
            rw [hl_rect, hr_rect, Rect.mem_eq_true_iff, Rect.mem_eq_true_iff]
            rw [Rect.mem_eq_true_iff] at hmem
            dsimp only [monoWireRect] at hmem ⊢
            dsimp only [MonoWire.eval] at hmem
            have hx_eq := evalMonoGates_gate_eq C hWF x.1 gIdx hgIdx
            have hy_eq := evalMonoGates_gate_eq C hWF y.1 gIdx hgIdx
            rw [hx_eq, ← hg_eq] at hmem
            rw [hy_eq, ← hg_eq] at hmem
            dsimp only [g]
            cases hg : C.gates.getD gIdx dfltGate with
            | and l r =>
                rw [hg] at hmem
                have hgx : (l.eval x.1 (evalMonoGates x.1 C.gates []) &&
                    r.eval x.1 (evalMonoGates x.1 C.gates [])) = true := hmem.1
                have hgy : (!(l.eval y.1 (evalMonoGates y.1 C.gates []) &&
                    r.eval y.1 (evalMonoGates y.1 C.gates []))) = true := hmem.2
                have ⟨hxl, hxr⟩ := (Bool.and_eq_true _ _).mp hgx
                have hylr : l.eval y.1 (evalMonoGates y.1 C.gates []) = false ∨
                    r.eval y.1 (evalMonoGates y.1 C.gates []) = false := by
                  cases hl : l.eval y.1 (evalMonoGates y.1 C.gates []) <;>
                    cases hr : r.eval y.1 (evalMonoGates y.1 C.gates []) <;> simp_all
                rcases hylr with hyl | hyr
                · exact Or.inl ⟨hxl, by dsimp only [monoGateLeft]; rw [hyl]; rfl⟩
                · exact Or.inr ⟨hxr, by dsimp only [monoGateRight]; rw [hyr]; rfl⟩
            | or l r =>
                rw [hg] at hmem
                have hgx : (l.eval x.1 (evalMonoGates x.1 C.gates []) ||
                    r.eval x.1 (evalMonoGates x.1 C.gates [])) = true := hmem.1
                have hgy : (!(l.eval y.1 (evalMonoGates y.1 C.gates []) ||
                    r.eval y.1 (evalMonoGates y.1 C.gates []))) = true := hmem.2
                have hylr : l.eval y.1 (evalMonoGates y.1 C.gates []) = false ∧
                    r.eval y.1 (evalMonoGates y.1 C.gates []) = false := by
                  cases hl : l.eval y.1 (evalMonoGates y.1 C.gates []) <;>
                    cases hr : r.eval y.1 (evalMonoGates y.1 C.gates []) <;> simp_all
                rcases (Bool.or_eq_true _ _).mp hgx with hxl | hxr
                · exact Or.inl ⟨hxl, by dsimp only [monoGateLeft]; rw [hylr.1]; rfl⟩
                · exact Or.inr ⟨hxr, by dsimp only [monoGateRight]; rw [hylr.2]; rfl⟩
          · simp only [hk, ↓reduceIte]
            by_cases hk' : (i - m) / 2 < m
            · simp only [hk', ↓reduceIte]
              cases hw : (if decide ((i - m) % 2 = 1) then
                  monoGateRight (C.gates.getD (outIdx - (i - m) / 2) dfltGate)
                else monoGateLeft (C.gates.getD (outIdx - (i - m) / 2) dfltGate)) with
              | const b => exact monoLeafNode_valid hn U V C (.const b)
              | var v => exact monoLeafNode_valid hn U V C (.var v)
              | gate j => exact monoLeafNode_valid hn U V C (.gate j)
            · simp only [hk', ↓reduceIte]
              intro x y hmem
              rw [Rect.mem_eq_true_iff] at hmem
              simp [monoWireRect, MonoWire.eval] at hmem }

private theorem finRange_filter_lt_length :
    ∀ (N m : Nat), m ≤ N → ((List.finRange N).filter fun i => decide (i.val < m)).length = m
  | 0, m, hm => by
      have : m = 0 := by omega
      subst this; rfl
  | N + 1, m, hm => by
      rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map,
        List.length_map]
      rw [show ((fun i : Fin (N + 1) => decide (i.val < m)) ∘ Fin.castSucc) =
          (fun i : Fin N => decide (i.val < m)) from rfl]
      by_cases hlt : N < m
      · have hmeq : m = N + 1 := by omega
        subst hmeq
        have hall : (List.finRange N).filter (fun i : Fin N => decide (i.val < N + 1)) =
            List.finRange N :=
          List.filter_eq_self.mpr fun i _ => decide_eq_true (Nat.lt_succ_of_lt i.isLt)
        rw [hall, List.length_finRange]
        have hlast : ([Fin.last N].filter fun i : Fin (N + 1) => decide (i.val < N + 1)) =
            [Fin.last N] := by simp [Fin.last]
        rw [hlast]; rfl
      · have hle : m ≤ N := by omega
        rw [finRange_filter_lt_length N m hle]
        have hlast : ([Fin.last N].filter fun i : Fin (N + 1) => decide (i.val < m)) = [] := by
          simp [Fin.last]; omega
        rw [hlast]; simp

/-- Size and internal-node bounds for `monotoneCircuit_to_rectDAG_sep`:
`D.internalCount ≤ C.size` and `D.size ≤ 3 * C.size + 1`. -/
theorem monotoneCircuit_to_rectDAG_sep_bounds {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneCircuit n) (hWF : C.WellFormed)
    (hU : ∀ x, U x = true → C.eval x = true)
    (hV : ∀ y, V y = true → C.eval y = false) :
    let D := monotoneCircuit_to_rectDAG_sep hn U V C hWF hU hV
    D.internalCount ≤ C.size ∧ D.size ≤ 3 * C.size + 1 := by
  dsimp only [monotoneCircuit_to_rectDAG_sep]
  split
  · simp [RectDAG.internalCount, RectDAG.size, RectDAGNode.isInternal]
  · simp [RectDAG.internalCount, RectDAG.size, RectDAGNode.isInternal]
  · rename_i outIdx hout
    have hout_lt : outIdx < C.gates.length := by
      have hv := hWF.1
      rw [hout] at hv
      exact of_decide_eq_true hv
    refine ⟨?_, ?_⟩
    · dsimp only [RectDAG.internalCount]
      rw [List.filter_map, List.length_map]
      have hleaf : ∀ w, (monoLeafNode hn U V C w).isInternal = false := fun w => by
        cases w <;> rfl
      refine Nat.le_trans (Nat.le_of_eq (congrArg List.length
        (List.filter_congr (q := fun i => decide (i.val < outIdx + 1)) fun i _ => ?_))) ?_
      · dsimp only [Function.comp_def]
        by_cases h1 : i.val < outIdx + 1
        · simp [h1, RectDAGNode.isInternal]
        · simp only [h1, ↓reduceIte, decide_false]
          by_cases h2 : (i.val - (outIdx + 1)) / 2 < outIdx + 1
          · simp only [h2, ↓reduceIte, hleaf]
          · simp only [h2, ↓reduceIte, RectDAGNode.isInternal]
      · rw [finRange_filter_lt_length (3 * (outIdx + 1)) (outIdx + 1) (by omega)]
        dsimp only [MonotoneCircuit.size]
        omega
    · dsimp only [RectDAG.size, MonotoneCircuit.size]
      rw [List.length_map, List.length_finRange]
      omega

/-- Compile any well-formed `MonotoneCircuit n` computing `f` into a `RectDAG` solving `mKW(f)`
with `D.internalCount ≤ C.size` and `D.size ≤ 3 * C.size + 1`. -/
def monotoneCircuit_to_rectDAG {n : Nat} (hn : 0 < n) (f : Assignment n → Bool)
    (C : MonotoneCircuit n) (hWF : C.WellFormed) (hcomp : ∀ z, C.eval z = f z) :
    RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f) :=
  (monotoneCircuit_to_rectDAG_sep hn f (fun y => !f y) C hWF
    (fun x hx => by rw [hcomp x, hx])
    (fun y hy => by rw [hcomp y]; cases hf : f y <;> simp_all)).mapRelation
    (fun x => x)
    (fun y => ⟨y.1, by simp [y.2]⟩)
    (fun i => i)
    (fun _ _ _ h => h)

/-- Size and internal-node bounds for `monotoneCircuit_to_rectDAG`. -/
theorem monotoneCircuit_to_rectDAG_bounds {n : Nat} (hn : 0 < n) (f : Assignment n → Bool)
    (C : MonotoneCircuit n) (hWF : C.WellFormed) (hcomp : ∀ z, C.eval z = f z) :
    let D := monotoneCircuit_to_rectDAG hn f C hWF hcomp
    D.internalCount ≤ C.size ∧ D.size ≤ 3 * C.size + 1 := by
  have hb := monotoneCircuit_to_rectDAG_sep_bounds hn f (fun y => !f y) C hWF
    (fun x hx => by rw [hcomp x, hx])
    (fun y hy => by rw [hcomp y]; cases hf : f y <;> simp_all)
  refine ⟨?_, ?_⟩
  · unfold monotoneCircuit_to_rectDAG
    have heq := RectDAG.mapRelation_internalCount
      (S' := mKWRel f) (fun x => x) (fun (y : MonoKWNo f) => ⟨y.1, by simp [y.2]⟩)
      (fun i => i) (fun _ _ _ h => h)
      (monotoneCircuit_to_rectDAG_sep hn f (fun y => !f y) C hWF
        (fun x hx => by rw [hcomp x, hx])
        (fun y hy => by rw [hcomp y]; cases hf : f y <;> simp_all))
    exact Nat.le_trans (Nat.le_of_eq heq) hb.1
  · unfold monotoneCircuit_to_rectDAG
    have heq := RectDAG.mapRelation_size
      (S' := mKWRel f) (fun x => x) (fun (y : MonoKWNo f) => ⟨y.1, by simp [y.2]⟩)
      (fun i => i) (fun _ _ _ h => h)
      (monotoneCircuit_to_rectDAG_sep hn f (fun y => !f y) C hWF
        (fun x hx => by rw [hcomp x, hx])
        (fun y hy => by rw [hcomp y]; cases hf : f y <;> simp_all))
    exact Nat.le_trans (Nat.le_of_eq heq) hb.2

/-! ### Reverse Compilation (`RectDAG → MonotoneCircuit`) -/

private def existsAIn {n : Nat} {U V : Assignment n → Bool}
    (R : Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true }) : Bool :=
  (allAssignList n).any fun x => if hx : U x = true then R.A ⟨x, hx⟩ else false

private def existsBIn {n : Nat} {U V : Assignment n → Bool}
    (R : Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true }) : Bool :=
  (allAssignList n).any fun y => if hy : V y = true then R.B ⟨y, hy⟩ else false

private def allASub {n : Nat} {U V : Assignment n → Bool}
    (R R₁ : Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true }) : Bool :=
  (allAssignList n).all fun x =>
    if hx : U x = true then !(R.A ⟨x, hx⟩) || R₁.A ⟨x, hx⟩ else true

private theorem existsAIn_eq_true_iff {n : Nat} {U V : Assignment n → Bool}
    (R : Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true }) :
    existsAIn R = true ↔ ∃ x : { x : Assignment n // U x = true }, R.A x = true := by
  dsimp only [existsAIn]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, h⟩
    by_cases hx : U x = true
    · simp only [hx, ↓reduceDIte] at h
      exact ⟨⟨x, hx⟩, h⟩
    · simp only [hx, ↓reduceDIte] at h
      cases h
  · rintro ⟨⟨x, hx⟩, hR⟩
    exact ⟨x, mem_allAssignList x, by simp [hx, hR]⟩

private theorem existsBIn_eq_true_iff {n : Nat} {U V : Assignment n → Bool}
    (R : Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true }) :
    existsBIn R = true ↔ ∃ y : { y : Assignment n // V y = true }, R.B y = true := by
  dsimp only [existsBIn]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, _, h⟩
    by_cases hy : V y = true
    · simp only [hy, ↓reduceDIte] at h
      exact ⟨⟨y, hy⟩, h⟩
    · simp only [hy, ↓reduceDIte] at h
      cases h
  · rintro ⟨⟨y, hy⟩, hR⟩
    exact ⟨y, mem_allAssignList y, by simp [hy, hR]⟩

private theorem allASub_eq_true_iff {n : Nat} {U V : Assignment n → Bool}
    (R R₁ : Rect { x : Assignment n // U x = true } { y : Assignment n // V y = true }) :
    allASub R R₁ = true ↔ ∀ x : { x : Assignment n // U x = true }, R.A x = true → R₁.A x = true := by
  dsimp only [allASub]
  rw [List.all_eq_true]
  constructor
  · intro h ⟨x, hx⟩ hRx
    have hx' := h x (mem_allAssignList x)
    simp only [hx, ↓reduceDIte, hRx, Bool.not_true, Bool.false_or] at hx'
    exact hx'
  · intro h x _
    split_ifs with hx
    · cases hRx : R.A ⟨x, hx⟩
      · rfl
      · simp [h ⟨x, hx⟩ hRx]
    · rfl

private structure MonoSynthState (n : Nat) where
  gates : List (MonoGate n)
  wireOf : Nat → MonoWire n

private def synthRectStep {n : Nat} {U V : Assignment n → Bool}
    (D : RectDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V))
    (i : Nat) (st : MonoSynthState n) : MonoSynthState n :=
  if hi : i < D.nodes.length then
    match D.nodes[i]'hi with
    | .leaf R o =>
        let w : MonoWire n :=
          if !(existsAIn R) then .const false
          else if !(existsBIn R) then .const true
          else .var o
        { gates := st.gates, wireOf := fun j => if j = i then w else st.wireOf j }
    | .internal R l r =>
        let Rl := if hl : l < D.nodes.length then (D.nodes[l]'hl).rect else R
        let Rr := if hr : r < D.nodes.length then (D.nodes[r]'hr).rect else R
        if !(existsAIn R) then
          { gates := st.gates, wireOf := fun j => if j = i then .const false else st.wireOf j }
        else if !(existsBIn R) then
          { gates := st.gates, wireOf := fun j => if j = i then .const true else st.wireOf j }
        else if allASub R Rl then
          if allASub R Rr then
            let idx := st.gates.length
            let g := MonoGate.and (st.wireOf l) (st.wireOf r)
            { gates := st.gates ++ [g]
              wireOf := fun j => if j = i then .gate idx else st.wireOf j }
          else
            { gates := st.gates, wireOf := fun j => if j = i then st.wireOf l else st.wireOf j }
        else if allASub R Rr then
          { gates := st.gates, wireOf := fun j => if j = i then st.wireOf r else st.wireOf j }
        else
          let idx := st.gates.length
          let g := MonoGate.or (st.wireOf l) (st.wireOf r)
          { gates := st.gates ++ [g]
            wireOf := fun j => if j = i then .gate idx else st.wireOf j }
  else st

private def synthRectLoop {n : Nat} {U V : Assignment n → Bool}
    (D : RectDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) : Nat → MonoSynthState n
  | 0 => { gates := [], wireOf := fun _ => .const false }
  | t + 1 => synthRectStep D (D.nodes.length - 1 - t) (synthRectLoop D t)

private theorem countInternal_drop_step {X Y Out : Type*} (l : List (RectDAGNode X Y Out))
    (i : Nat) (hi : i < l.length) :
    ((l.drop i).filter RectDAGNode.isInternal).length =
      (if (l[i]'hi).isInternal then 1 else 0) +
        ((l.drop (i + 1)).filter RectDAGNode.isInternal).length := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons]
  cases (l[i]'hi).isInternal <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem synthRectLoop_spec {n : Nat} {U V : Assignment n → Bool}
    (D : RectDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) :
    ∀ t : Nat, t ≤ D.nodes.length →
      let st := synthRectLoop D t
      (∀ (k : Nat) (hk : k < st.gates.length), st.gates[k].valid k = true) ∧
      st.gates.length ≤ ((D.nodes.drop (D.nodes.length - t)).filter RectDAGNode.isInternal).length ∧
      ∀ (j : Nat) (hj : j < D.nodes.length), D.nodes.length - t ≤ j →
        (st.wireOf j).valid st.gates.length = true ∧
        (∀ x : { x : Assignment n // U x = true }, (D.nodes[j]'hj).rect.A x = true →
          (st.wireOf j).eval x.1 (evalMonoGates x.1 st.gates []) = true) ∧
        (∀ y : { y : Assignment n // V y = true }, (D.nodes[j]'hj).rect.B y = true →
          (st.wireOf j).eval y.1 (evalMonoGates y.1 st.gates []) = false)
  | 0, _ => by
      refine ⟨fun k hk => by simp [synthRectLoop] at hk, Nat.zero_le _, fun j hj hge => ?_⟩
      omega
  | t + 1, ht => by
      have ih := synthRectLoop_spec D t (by omega)
      set st := synthRectLoop D t
      obtain ⟨hWF_prev, hlen_prev, hinv_prev⟩ := ih
      set i := D.nodes.length - 1 - t
      have hi : i < D.nodes.length := by dsimp only [i]; omega
      have hdrop_eq : D.nodes.length - (t + 1) = i := by dsimp only [i]; omega
      have hdrop_succ : D.nodes.length - t = i + 1 := by dsimp only [i]; omega
      have hcnt : ((D.nodes.drop (D.nodes.length - (t + 1))).filter RectDAGNode.isInternal).length =
          (if (D.nodes[i]'hi).isInternal then 1 else 0) +
            ((D.nodes.drop (D.nodes.length - t)).filter RectDAGNode.isInternal).length := by
        rw [hdrop_eq, hdrop_succ]
        exact countInternal_drop_step D.nodes i hi
      have hdv := D.dag_valid i hi
      cases hnd : D.nodes[i]'hi with
      | leaf R o =>
          have hstep_eq : synthRectLoop D (t + 1) =
              { gates := st.gates
                wireOf := fun j => if j = i then
                  (if !(existsAIn R) then .const false
                   else if !(existsBIn R) then .const true
                   else .var o)
                else st.wireOf j } := by
            change synthRectStep D i st = _
            dsimp only [synthRectStep]
            simp only [hi, ↓reduceDIte, hnd]
          rw [hnd] at hdv hcnt
          simp only [RectDAGNode.isInternal, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hcnt
          dsimp only
          rw [hstep_eq]
          dsimp only
          refine ⟨hWF_prev, by omega, fun j hj hge => ?_⟩
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, hnd, RectDAGNode.rect]
            by_cases hA : existsAIn R = true
            · by_cases hB : existsBIn R = true
              · simp only [hA, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨x₀, hx₀⟩ := (existsAIn_eq_true_iff R).mp hA
                obtain ⟨y₀, hy₀⟩ := (existsBIn_eq_true_iff R).mp hB
                refine ⟨rfl, fun x hx => ?_, fun y hy => ?_⟩
                · exact (hdv x y₀ ((Rect.mem_eq_true_iff R x y₀).mpr ⟨hx, hy₀⟩)).1
                · exact (hdv x₀ y ((Rect.mem_eq_true_iff R x₀ y).mpr ⟨hx₀, hy⟩)).2
              · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                refine ⟨rfl, fun _ _ => rfl, fun y hy => ?_⟩
                exact absurd ((existsBIn_eq_true_iff R).mpr ⟨y, hy⟩) hB
            · simp only [hA, Bool.not_false, ↓reduceIte]
              refine ⟨rfl, fun x hx => ?_, fun _ _ => rfl⟩
              exact absurd ((existsAIn_eq_true_iff R).mpr ⟨x, hx⟩) hA
          · simp only [hji, ↓reduceIte]
            exact hinv_prev j hj (by omega)
      | internal R l r =>
          have hstep_eq : synthRectLoop D (t + 1) =
              (let Rl := if hl : l < D.nodes.length then (D.nodes[l]'hl).rect else R
               let Rr := if hr : r < D.nodes.length then (D.nodes[r]'hr).rect else R
               if !(existsAIn R) then
                 { gates := st.gates, wireOf := fun j => if j = i then .const false else st.wireOf j }
               else if !(existsBIn R) then
                 { gates := st.gates, wireOf := fun j => if j = i then .const true else st.wireOf j }
               else if allASub R Rl then
                 if allASub R Rr then
                   { gates := st.gates ++ [MonoGate.and (st.wireOf l) (st.wireOf r)]
                     wireOf := fun j => if j = i then .gate st.gates.length else st.wireOf j }
                 else
                   { gates := st.gates, wireOf := fun j => if j = i then st.wireOf l else st.wireOf j }
               else if allASub R Rr then
                 { gates := st.gates, wireOf := fun j => if j = i then st.wireOf r else st.wireOf j }
               else
                 { gates := st.gates ++ [MonoGate.or (st.wireOf l) (st.wireOf r)]
                   wireOf := fun j => if j = i then .gate st.gates.length else st.wireOf j }) := by
            change synthRectStep D i st = _
            dsimp only [synthRectStep]
            simp only [hi, ↓reduceDIte, hnd]
          rw [hnd] at hdv hcnt
          simp only [RectDAGNode.isInternal, ↓reduceIte] at hcnt
          dsimp only
          rw [hstep_eq]
          dsimp only
          obtain ⟨hl, hr, hcov⟩ := hdv
          have hRl : (if hl' : l < D.nodes.length then (D.nodes[l]'hl').rect else R) =
              (D.nodes[l]'hl.2).rect := by simp [hl.2]
          have hRr : (if hr' : r < D.nodes.length then (D.nodes[r]'hr').rect else R) =
              (D.nodes[r]'hr.2).rect := by simp [hr.2]
          obtain ⟨hwl_v, hwl_A, hwl_B⟩ := hinv_prev l hl.2 (by omega)
          obtain ⟨hwr_v, hwr_A, hwr_B⟩ := hinv_prev r hr.2 (by omega)
          by_cases hA : existsAIn R = true
          · by_cases hB : existsBIn R = true
            · obtain ⟨x₀, hx₀⟩ := (existsAIn_eq_true_iff R).mp hA
              obtain ⟨y₀, hy₀⟩ := (existsBIn_eq_true_iff R).mp hB
              have hdic := rect_cover_dichotomy hcov hx₀ hy₀
              by_cases hSubL : allASub R (D.nodes[l]'hl.2).rect = true
              · by_cases hSubR : allASub R (D.nodes[r]'hr.2).rect = true
                · -- AND gate case
                  simp only [hA, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRl, hRr,
                    hSubL, hSubR]
                  have hSubL' := (allASub_eq_true_iff R _).mp hSubL
                  have hSubR' := (allASub_eq_true_iff R _).mp hSubR
                  have hB_or : ∀ y, R.B y = true →
                      (D.nodes[l]'hl.2).rect.B y = true ∨ (D.nodes[r]'hr.2).rect.B y = true := by
                    intro y hy
                    rcases hcov x₀ y ((Rect.mem_eq_true_iff R x₀ y).mpr ⟨hx₀, hy⟩) with h1 | h2
                    · exact Or.inl ((Rect.mem_eq_true_iff _ x₀ y).mp h1).2
                    · exact Or.inr ((Rect.mem_eq_true_iff _ x₀ y).mp h2).2
                  let g := MonoGate.and (st.wireOf l) (st.wireOf r)
                  refine ⟨fun k hk => ?_, by rw [List.length_append, List.length_singleton]; omega,
                    fun j hj hge => ?_⟩
                  · rw [List.length_append, List.length_singleton] at hk
                    by_cases hkl : k < st.gates.length
                    · rw [List.getElem_append_left hkl]; exact hWF_prev k hkl
                    · have hkeq : k = st.gates.length := by omega
                      subst hkeq
                      rw [List.getElem_append_right (Nat.le_refl _)]
                      simp [g, MonoGate.valid, hwl_v, hwr_v]
                  · by_cases hji : j = i
                    · subst hji
                      simp only [↓reduceIte, hnd, RectDAGNode.rect]
                      refine ⟨by simp [MonoWire.valid], fun x hx => ?_, fun y hy => ?_⟩
                      · dsimp only [MonoWire.eval]
                        rw [evalMonoGates_snoc_getD]
                        dsimp only [g, MonoGate.eval]
                        rw [hwl_A x (hSubL' x hx), hwr_A x (hSubR' x hx)]; rfl
                      · dsimp only [MonoWire.eval]
                        rw [evalMonoGates_snoc_getD]
                        dsimp only [g, MonoGate.eval]
                        rcases hB_or y hy with hyl | hyr
                        · rw [hwl_B y hyl]; rfl
                        · rw [hwr_B y hyr, Bool.and_false]
                    · simp only [hji, ↓reduceIte]
                      obtain ⟨hwj_v, hwj_A, hwj_B⟩ := hinv_prev j hj (by omega)
                      refine ⟨MonoWire.valid_mono (by simp) hwj_v, fun x hx => ?_, fun y hy => ?_⟩
                      · rw [MonoWire.eval_append x.1 st.gates [g] hwj_v]; exact hwj_A x hx
                      · rw [MonoWire.eval_append y.1 st.gates [g] hwj_v]; exact hwj_B y hy
                · -- Wire `l` case (`R ⊆ R_l`)
                  simp only [hA, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRl, hRr,
                    hSubL, hSubR]
                  have hSubL' := (allASub_eq_true_iff R _).mp hSubL
                  have hB_l : ∀ y, R.B y = true → (D.nodes[l]'hl.2).rect.B y = true := by
                    have hnotR : ¬ ∀ x, R.A x = true → (D.nodes[r]'hr.2).rect.A x = true :=
                      fun h => hSubR ((allASub_eq_true_iff R _).mpr h)
                    have hex : ∃ x, R.A x = true ∧ (D.nodes[r]'hr.2).rect.A x ≠ true := by
                      by_contra hno
                      exact hnotR fun x hx => by by_contra hne; exact hno ⟨x, hx, hne⟩
                    obtain ⟨x₂, hx₂, hx₂n⟩ := hex
                    intro y hy
                    rcases hcov x₂ y ((Rect.mem_eq_true_iff R x₂ y).mpr ⟨hx₂, hy⟩) with h1 | h2
                    · exact ((Rect.mem_eq_true_iff _ x₂ y).mp h1).2
                    · exact absurd ((Rect.mem_eq_true_iff _ x₂ y).mp h2).1 hx₂n
                  refine ⟨hWF_prev, by omega, fun j hj hge => ?_⟩
                  by_cases hji : j = i
                  · subst hji
                    simp only [↓reduceIte, hnd, RectDAGNode.rect]
                    exact ⟨hwl_v, fun x hx => hwl_A x (hSubL' x hx),
                      fun y hy => hwl_B y (hB_l y hy)⟩
                  · simp only [hji, ↓reduceIte]
                    exact hinv_prev j hj (by omega)
              · by_cases hSubR : allASub R (D.nodes[r]'hr.2).rect = true
                · -- Wire `r` case (`R ⊆ R_r`)
                  simp only [hA, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRl, hRr,
                    hSubL, hSubR]
                  have hSubR' := (allASub_eq_true_iff R _).mp hSubR
                  have hB_r : ∀ y, R.B y = true → (D.nodes[r]'hr.2).rect.B y = true := by
                    have hnotL : ¬ ∀ x, R.A x = true → (D.nodes[l]'hl.2).rect.A x = true :=
                      fun h => hSubL ((allASub_eq_true_iff R _).mpr h)
                    have hex : ∃ x, R.A x = true ∧ (D.nodes[l]'hl.2).rect.A x ≠ true := by
                      by_contra hno
                      exact hnotL fun x hx => by by_contra hne; exact hno ⟨x, hx, hne⟩
                    obtain ⟨x₁, hx₁, hx₁n⟩ := hex
                    intro y hy
                    rcases hcov x₁ y ((Rect.mem_eq_true_iff R x₁ y).mpr ⟨hx₁, hy⟩) with h1 | h2
                    · exact absurd ((Rect.mem_eq_true_iff _ x₁ y).mp h1).1 hx₁n
                    · exact ((Rect.mem_eq_true_iff _ x₁ y).mp h2).2
                  refine ⟨hWF_prev, by omega, fun j hj hge => ?_⟩
                  by_cases hji : j = i
                  · subst hji
                    simp only [↓reduceIte, hnd, RectDAGNode.rect]
                    exact ⟨hwr_v, fun x hx => hwr_A x (hSubR' x hx),
                      fun y hy => hwr_B y (hB_r y hy)⟩
                  · simp only [hji, ↓reduceIte]
                    exact hinv_prev j hj (by omega)
                · -- OR gate case
                  simp only [hA, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRl, hRr,
                    hSubL, hSubR]
                  have hnotL : ¬ ∀ x, R.A x = true → (D.nodes[l]'hl.2).rect.A x = true :=
                    fun h => hSubL ((allASub_eq_true_iff R _).mpr h)
                  have hnotR : ¬ ∀ x, R.A x = true → (D.nodes[r]'hr.2).rect.A x = true :=
                    fun h => hSubR ((allASub_eq_true_iff R _).mpr h)
                  have ⟨hA_or, hB_and⟩ :
                      (∀ x, R.A x = true →
                        (D.nodes[l]'hl.2).rect.A x = true ∨ (D.nodes[r]'hr.2).rect.A x = true) ∧
                      (∀ y, R.B y = true →
                        (D.nodes[l]'hl.2).rect.B y = true ∧ (D.nodes[r]'hr.2).rect.B y = true) := by
                    rcases hdic with h1 | h2 | h3 | h4
                    · exact absurd h1.1 hnotL
                    · exact absurd h2.1 hnotR
                    · exact h3
                    · exact absurd (fun x hx => (h4.1 x hx).1) hnotL
                  let g := MonoGate.or (st.wireOf l) (st.wireOf r)
                  refine ⟨fun k hk => ?_, by rw [List.length_append, List.length_singleton]; omega,
                    fun j hj hge => ?_⟩
                  · rw [List.length_append, List.length_singleton] at hk
                    by_cases hkl : k < st.gates.length
                    · rw [List.getElem_append_left hkl]; exact hWF_prev k hkl
                    · have hkeq : k = st.gates.length := by omega
                      subst hkeq
                      rw [List.getElem_append_right (Nat.le_refl _)]
                      simp [g, MonoGate.valid, hwl_v, hwr_v]
                  · by_cases hji : j = i
                    · subst hji
                      simp only [↓reduceIte, hnd, RectDAGNode.rect]
                      refine ⟨by simp [MonoWire.valid], fun x hx => ?_, fun y hy => ?_⟩
                      · dsimp only [MonoWire.eval]
                        rw [evalMonoGates_snoc_getD]
                        dsimp only [g, MonoGate.eval]
                        rcases hA_or x hx with hxl | hxr
                        · rw [hwl_A x hxl]; rfl
                        · rw [hwr_A x hxr, Bool.or_true]
                      · dsimp only [MonoWire.eval]
                        rw [evalMonoGates_snoc_getD]
                        dsimp only [g, MonoGate.eval]
                        rw [hwl_B y (hB_and y hy).1, hwr_B y (hB_and y hy).2]; rfl
                    · simp only [hji, ↓reduceIte]
                      obtain ⟨hwj_v, hwj_A, hwj_B⟩ := hinv_prev j hj (by omega)
                      refine ⟨MonoWire.valid_mono (by simp) hwj_v, fun x hx => ?_, fun y hy => ?_⟩
                      · rw [MonoWire.eval_append x.1 st.gates [g] hwj_v]; exact hwj_A x hx
                      · rw [MonoWire.eval_append y.1 st.gates [g] hwj_v]; exact hwj_B y hy
            · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hWF_prev, by omega, fun j hj hge => ?_⟩
              by_cases hji : j = i
              · subst hji
                simp only [↓reduceIte, hnd, RectDAGNode.rect]
                refine ⟨rfl, fun _ _ => rfl, fun y hy => ?_⟩
                exact absurd ((existsBIn_eq_true_iff R).mpr ⟨y, hy⟩) hB
              · simp only [hji, ↓reduceIte]
                exact hinv_prev j hj (by omega)
          · simp only [hA, Bool.not_false, ↓reduceIte]
            refine ⟨hWF_prev, by omega, fun j hj hge => ?_⟩
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, hnd, RectDAGNode.rect]
              refine ⟨rfl, fun x hx => ?_, fun _ _ => rfl⟩
              exact absurd ((existsAIn_eq_true_iff R).mpr ⟨x, hx⟩) hA
            · simp only [hji, ↓reduceIte]
              exact hinv_prev j hj (by omega)

/-- **Reverse Compilation (`rectDAG_to_monotoneCircuit_sep`, Razborov 1995 / Pudlák 2010 /
Sokolov 2017):** Every `RectDAG` solving `monoSepRel U V` compiles computably bottom-up to a
well-formed `MonotoneCircuit n` separating `U` from `V` with `C.size ≤ D.internalCount ≤ D.size`. -/
def rectDAG_to_monotoneCircuit_sep {n : Nat} {U V : Assignment n → Bool}
    (D : RectDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) : MonotoneCircuit n :=
  if !((allAssignList n).any U) then
    { gates := [], output := .const false }
  else if !((allAssignList n).any V) then
    { gates := [], output := .const true }
  else
    let st := synthRectLoop D D.nodes.length
    { gates := st.gates, output := st.wireOf 0 }

/-- Soundness and exact size bound for `rectDAG_to_monotoneCircuit_sep`. -/
theorem rectDAG_to_monotoneCircuit_sep_spec {n : Nat} {U V : Assignment n → Bool}
    (D : RectDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) :
    let C := rectDAG_to_monotoneCircuit_sep D
    C.WellFormed ∧
    C.size ≤ D.internalCount ∧
    (∀ x, U x = true → C.eval x = true) ∧
    (∀ y, V y = true → C.eval y = false) := by
  dsimp only [rectDAG_to_monotoneCircuit_sep]
  by_cases hUany : (allAssignList n).any U = true
  · by_cases hVany : (allAssignList n).any V = true
    · simp only [hUany, hVany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x₀, _, hx₀⟩ := List.any_eq_true.mp hUany
      obtain ⟨y₀, _, hy₀⟩ := List.any_eq_true.mp hVany
      have hspec := synthRectLoop_spec D D.nodes.length (Nat.le_refl _)
      obtain ⟨hWF_g, hlen, hinv⟩ := hspec
      have h0_lt : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
      obtain ⟨hw0_v, hw0_A, hw0_B⟩ := hinv 0 h0_lt (by omega)
      refine ⟨⟨hw0_v, hWF_g⟩, ?_, fun x hx => ?_, fun y hy => ?_⟩
      · simpa [MonotoneCircuit.size, RectDAG.internalCount] using hlen
      · have hA0 : (D.nodes[0]'h0_lt).rect.A ⟨x, hx⟩ = true :=
          ((Rect.mem_eq_true_iff (D.nodes[0]'h0_lt).rect ⟨x, hx⟩ ⟨y₀, hy₀⟩).mp
            (D.root_univ ⟨x, hx⟩ ⟨y₀, hy₀⟩)).1
        exact hw0_A ⟨x, hx⟩ hA0
      · have hB0 : (D.nodes[0]'h0_lt).rect.B ⟨y, hy⟩ = true :=
          ((Rect.mem_eq_true_iff (D.nodes[0]'h0_lt).rect ⟨x₀, hx₀⟩ ⟨y, hy⟩).mp
            (D.root_univ ⟨x₀, hx₀⟩ ⟨y, hy⟩)).2
        exact hw0_B ⟨y, hy⟩ hB0
    · simp only [hUany, hVany, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨rfl, fun i hi => by simp at hi⟩, Nat.zero_le _, fun _ _ => rfl, fun y hy => ?_⟩
      exact absurd (List.any_eq_true.mpr ⟨y, mem_allAssignList y, hy⟩) hVany
  · simp only [hUany, Bool.not_false, ↓reduceIte]
    refine ⟨⟨rfl, fun i hi => by simp at hi⟩, Nat.zero_le _, fun x hx => ?_, fun _ _ => rfl⟩
    exact absurd (List.any_eq_true.mpr ⟨x, mem_allAssignList x, hx⟩) hUany

/-- Compile any `RectDAG` solving `mKW(f)` into a well-formed `MonotoneCircuit n` computing `f`
with `C.size ≤ D.internalCount ≤ D.size`. -/
def rectDAG_to_monotoneCircuit {n : Nat} {f : Assignment n → Bool}
    (D : RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f)) : MonotoneCircuit n :=
  rectDAG_to_monotoneCircuit_sep (U := f) (V := fun y => !f y)
    (D.mapRelation (S' := monoSepRel f (fun y => !f y)) (fun x => x)
      (fun (y : { y : Assignment n // (!f y) = true }) =>
        ⟨y.1, by cases hf : f y.1 with | false => rfl | true => have hy := y.2; rw [hf] at hy; cases hy⟩)
      (fun i => i) (fun _ _ _ h => h))

/-- Soundness and exact size bound for `rectDAG_to_monotoneCircuit`: `C.eval z = f z` for all `z`,
with `C.size ≤ D.internalCount ≤ D.size`. -/
theorem rectDAG_to_monotoneCircuit_spec {n : Nat} {f : Assignment n → Bool}
    (D : RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f)) :
    let C := rectDAG_to_monotoneCircuit D
    C.WellFormed ∧ C.size ≤ D.internalCount ∧ C.size ≤ D.size ∧
      ∀ z : Assignment n, C.eval z = f z := by
  let D' := D.mapRelation (S' := monoSepRel f (fun y => !f y)) (fun x => x)
    (fun (y : { y : Assignment n // (!f y) = true }) =>
      ⟨y.1, by cases hf : f y.1 with | false => rfl | true => have hy := y.2; rw [hf] at hy; cases hy⟩)
    (fun i => i) (fun _ _ _ h => h)
  have hspec := rectDAG_to_monotoneCircuit_sep_spec (U := f) (V := fun y => !f y) D'
  have hcnt : D'.internalCount = D.internalCount :=
    RectDAG.mapRelation_internalCount (S' := monoSepRel f (fun y => !f y)) (fun x => x)
      (fun (y : { y : Assignment n // (!f y) = true }) =>
        ⟨y.1, by cases hf : f y.1 with | false => rfl | true => have hy := y.2; rw [hf] at hy; cases hy⟩)
      (fun i => i) (fun _ _ _ h => h) D
  refine ⟨hspec.1, hcnt ▸ hspec.2.1, Nat.le_trans (hcnt ▸ hspec.2.1) D.internalCount_le_size, fun z => ?_⟩
  cases hfz : f z with
  | true => exact hspec.2.2.1 z hfz
  | false => exact hspec.2.2.2 z (by simp [hfz])

/-- **Exact Equivalence between `RectDAG` and `MonotoneCircuit` (Razborov 1995 / Pudlák 2010 /
Sokolov 2017):** For every Boolean function `f : Assignment n → Bool` (`0 < n`) and gate budget `s`,
`f` is computed by a well-formed `MonotoneCircuit` of size `≤ s` if and only if `mKW(f)` is solved
by a `RectDAG` with at most `s` internal nodes (and total size `≤ 3 * s + 1` in the forward
direction). -/
theorem rectDAG_iff_monotoneCircuit {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) (s : Nat) :
    (∃ C : MonotoneCircuit n, C.WellFormed ∧ (∀ z, C.eval z = f z) ∧ C.size ≤ s) ↔
    (∃ D : RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
      D.internalCount ≤ s ∧ D.size ≤ 3 * s + 1) := by
  constructor
  · rintro ⟨C, hWF, hcomp, hsz⟩
    let D := monotoneCircuit_to_rectDAG hn f C hWF hcomp
    have hb := monotoneCircuit_to_rectDAG_bounds hn f C hWF hcomp
    exact ⟨D, Nat.le_trans hb.1 hsz, Nat.le_trans hb.2 (by omega)⟩
  · rintro ⟨D, hint, _⟩
    let C := rectDAG_to_monotoneCircuit D
    have hs := rectDAG_to_monotoneCircuit_spec D
    exact ⟨C, hs.1, hs.2.2.2, Nat.le_trans hs.2.1 hint⟩

/-- Exact node count (internal + leaves) of a tree-like `KWProtocol n`. -/
def kwNodeCount {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 1
  | .alice _ l r => 1 + kwNodeCount l + kwNodeCount r
  | .bob _ l r => 1 + kwNodeCount l + kwNodeCount r

private def shiftRectNode {X Y Out : Type*} (off : Nat) : RectDAGNode X Y Out → RectDAGNode X Y Out
  | .leaf r o => .leaf r o
  | .internal r l rgt => .internal r (l + off) (rgt + off)

private theorem shiftRectNode_rect {X Y Out : Type*} (off : Nat) (nd : RectDAGNode X Y Out) :
    (shiftRectNode off nd).rect = nd.rect := by
  cases nd <;> rfl

private def kwToRectNodes {n : Nat} {f : Assignment n → Bool} :
    KWProtocol n → Rect (MonoKWYes f) (MonoKWNo f) →
      List (RectDAGNode (MonoKWYes f) (MonoKWNo f) (Fin n))
  | .leaf i, R => [.leaf R i]
  | .alice bit onF onT, R =>
      let Rf : Rect (MonoKWYes f) (MonoKWNo f) := ⟨fun x => R.A x && !(bit x.1), R.B⟩
      let Rt : Rect (MonoKWYes f) (MonoKWNo f) := ⟨fun x => R.A x && bit x.1, R.B⟩
      let lf := kwToRectNodes onF Rf
      let rt := kwToRectNodes onT Rt
      .internal R 1 (1 + lf.length) ::
        (lf.map (shiftRectNode 1) ++ rt.map (shiftRectNode (1 + lf.length)))
  | .bob bit onF onT, R =>
      let Rf : Rect (MonoKWYes f) (MonoKWNo f) := ⟨R.A, fun y => R.B y && !(bit y.1)⟩
      let Rt : Rect (MonoKWYes f) (MonoKWNo f) := ⟨R.A, fun y => R.B y && bit y.1⟩
      let lf := kwToRectNodes onF Rf
      let rt := kwToRectNodes onT Rt
      .internal R 1 (1 + lf.length) ::
        (lf.map (shiftRectNode 1) ++ rt.map (shiftRectNode (1 + lf.length)))

private theorem kwToRectNodes_length {n : Nat} {f : Assignment n → Bool} :
    ∀ (π : KWProtocol n) (R : Rect (MonoKWYes f) (MonoKWNo f)),
      (kwToRectNodes π R).length = kwNodeCount π
  | .leaf _, _ => rfl
  | .alice _ l r, R => by
      dsimp only [kwToRectNodes, kwNodeCount]
      simp [List.length_append, List.length_map, kwToRectNodes_length l, kwToRectNodes_length r]
      omega
  | .bob _ l r, R => by
      dsimp only [kwToRectNodes, kwNodeCount]
      simp [List.length_append, List.length_map, kwToRectNodes_length l, kwToRectNodes_length r]
      omega

private theorem kwNodeCount_pos {n : Nat} : ∀ (π : KWProtocol n), 0 < kwNodeCount π
  | .leaf _ => by simp [kwNodeCount]
  | .alice _ _ _ => by simp [kwNodeCount]
  | .bob _ _ _ => by simp [kwNodeCount]

private theorem kwToRectNodes_head_rect {n : Nat} {f : Assignment n → Bool} :
    ∀ (π : KWProtocol n) (R : Rect (MonoKWYes f) (MonoKWNo f))
      (h0 : 0 < (kwToRectNodes π R).length),
      (GetElem.getElem (kwToRectNodes π R) 0 h0).rect = R
  | .leaf _, _, _ => rfl
  | .alice _ _ _, _, _ => rfl
  | .bob _ _ _, _, _ => rfl

private theorem getElem_cons_append_map_left {α β : Type*} (hd : β) (f g : α → β)
    (l1 l2 : List α) (j : Nat) (hj : j < l1.length)
    (hi : j + 1 < (hd :: (l1.map f ++ l2.map g)).length) :
    GetElem.getElem (hd :: (l1.map f ++ l2.map g)) (j + 1) hi = f (l1[j]'hj) := by
  have hj' : j < (l1.map f).length := by simpa using hj
  rw [List.getElem_cons_succ, List.getElem_append_left hj', List.getElem_map]

private theorem getElem_cons_append_map_right_add {α β : Type*} (hd : β) (f g : α → β)
    (l1 l2 : List α) (k : Nat) (hk : k < l2.length)
    (hi : k + l1.length + 1 < (hd :: (l1.map f ++ l2.map g)).length) :
    GetElem.getElem (hd :: (l1.map f ++ l2.map g)) (k + l1.length + 1) hi = g (l2[k]'hk) := by
  have hge : (l1.map f).length ≤ k + l1.length := by simp
  rw [List.getElem_cons_succ, List.getElem_append_right hge, List.getElem_map]
  congr 1
  simp [List.length_map]

private theorem kwToRectNodes_branch_valid {n : Nat} {f : Assignment n → Bool}
    (R Rf Rt : Rect (MonoKWYes f) (MonoKWNo f))
    (lf rt : List (RectDAGNode (MonoKWYes f) (MonoKWNo f) (Fin n)))
    (hlf_pos : 0 < lf.length) (hrt_pos : 0 < rt.length)
    (hlf_hd : (lf[0]'hlf_pos).rect = Rf) (hrt_hd : (rt[0]'hrt_pos).rect = Rt)
    (hsplit : ∀ x y, R.mem x y = true → Rf.mem x y = true ∨ Rt.mem x y = true)
    (ihF : ∀ (i : Nat) (hi : i < lf.length),
      match lf[i]'hi with
      | .leaf r o => ∀ x y, r.mem x y = true → mKWRel f x y o
      | .internal r l rgt =>
          ∃ (hl : i < l ∧ l < lf.length) (hr : i < rgt ∧ rgt < lf.length),
          ∀ x y, r.mem x y = true →
            (lf[l]'hl.2).rect.mem x y = true ∨ (lf[rgt]'hr.2).rect.mem x y = true)
    (ihT : ∀ (i : Nat) (hi : i < rt.length),
      match rt[i]'hi with
      | .leaf r o => ∀ x y, r.mem x y = true → mKWRel f x y o
      | .internal r l rgt =>
          ∃ (hl : i < l ∧ l < rt.length) (hr : i < rgt ∧ rgt < rt.length),
          ∀ x y, r.mem x y = true →
            (rt[l]'hl.2).rect.mem x y = true ∨ (rt[rgt]'hr.2).rect.mem x y = true) :
    let nodes := RectDAGNode.internal R 1 (1 + lf.length) ::
      (lf.map (shiftRectNode 1) ++ rt.map (shiftRectNode (1 + lf.length)))
    ∀ (i : Nat) (hi : i < nodes.length),
      match nodes[i]'hi with
      | .leaf r o => ∀ x y, r.mem x y = true → mKWRel f x y o
      | .internal r l rgt =>
          ∃ (hl : i < l ∧ l < nodes.length) (hr : i < rgt ∧ rgt < nodes.length),
          ∀ x y, r.mem x y = true →
            (nodes[l]'hl.2).rect.mem x y = true ∨ (nodes[rgt]'hr.2).rect.mem x y = true := by
  intro nodes i hi
  have hlen : nodes.length = 1 + lf.length + rt.length := by
    simp [nodes, List.length_append, List.length_map]; omega
  cases i with
  | zero =>
      have h1 : 1 < nodes.length := by omega
      have h2 : 1 + lf.length < nodes.length := by omega
      refine ⟨⟨Nat.zero_lt_one, h1⟩, ⟨by omega, h2⟩, fun x y hmem => ?_⟩
      have hgl : nodes[1]'h1 = shiftRectNode 1 (lf[0]'hlf_pos) :=
        getElem_cons_append_map_left _ _ _ lf rt 0 hlf_pos h1
      have hgr : nodes[1 + lf.length]'h2 = shiftRectNode (1 + lf.length) (rt[0]'hrt_pos) := by
        have hcomm : 1 + lf.length = 0 + lf.length + 1 := by omega
        have hgr' := getElem_cons_append_map_right_add
          (RectDAGNode.internal R 1 (1 + lf.length)) (shiftRectNode 1)
          (shiftRectNode (1 + lf.length)) lf rt 0 hrt_pos (hcomm ▸ h2)
        exact Eq.trans (by congr 1) hgr'
      change (nodes[1]'h1).rect.mem x y = true ∨ (nodes[1 + lf.length]'h2).rect.mem x y = true
      rw [hgl, hgr, shiftRectNode_rect, shiftRectNode_rect, hlf_hd, hrt_hd]
      exact hsplit x y hmem
  | succ j =>
      by_cases hjl : j < lf.length
      · have hget : nodes[j + 1]'hi = shiftRectNode 1 (lf[j]'hjl) :=
          getElem_cons_append_map_left _ _ _ lf rt j hjl hi
        have hv := ihF j hjl
        change match nodes[j + 1]'hi with | _ => _
        rw [hget]
        cases hnd : lf[j]'hjl with
        | leaf r o =>
            dsimp only [shiftRectNode]
            simpa [hnd] using hv
        | internal r l rgt =>
            have hv' : ∃ (hl : j < l ∧ l < lf.length) (hr : j < rgt ∧ rgt < lf.length),
                ∀ x y, r.mem x y = true →
                  (lf[l]'hl.2).rect.mem x y = true ∨ (lf[rgt]'hr.2).rect.mem x y = true := by
              simpa [hnd] using hv
            obtain ⟨hl, hr, hcov⟩ := hv'
            have hl' : j + 1 < l + 1 ∧ l + 1 < nodes.length := ⟨by omega, by omega⟩
            have hr' : j + 1 < rgt + 1 ∧ rgt + 1 < nodes.length := ⟨by omega, by omega⟩
            refine ⟨hl', hr', fun x y hmem => ?_⟩
            have hgl : nodes[l + 1]'hl'.2 = shiftRectNode 1 (lf[l]'hl.2) :=
              getElem_cons_append_map_left _ _ _ lf rt l hl.2 hl'.2
            have hgr : nodes[rgt + 1]'hr'.2 = shiftRectNode 1 (lf[rgt]'hr.2) :=
              getElem_cons_append_map_left _ _ _ lf rt rgt hr.2 hr'.2
            change (nodes[l + 1]'hl'.2).rect.mem x y = true ∨
              (nodes[rgt + 1]'hr'.2).rect.mem x y = true
            rw [hgl, hgr, shiftRectNode_rect, shiftRectNode_rect]
            exact hcov x y hmem
      · have hge : lf.length ≤ j := Nat.le_of_not_lt hjl
        have hjr : j - lf.length < rt.length := by omega
        have hget : nodes[j + 1]'hi = shiftRectNode (1 + lf.length) (rt[j - lf.length]'hjr) := by
          have hidx : j + 1 = (j - lf.length) + lf.length + 1 := by omega
          have hg' := getElem_cons_append_map_right_add
            (RectDAGNode.internal R 1 (1 + lf.length)) (shiftRectNode 1)
            (shiftRectNode (1 + lf.length)) lf rt (j - lf.length) hjr (hidx ▸ hi)
          exact Eq.trans (by congr 1) hg'
        have hv := ihT (j - lf.length) hjr
        change match nodes[j + 1]'hi with | _ => _
        rw [hget]
        cases hnd : rt[j - lf.length]'hjr with
        | leaf r o =>
            dsimp only [shiftRectNode]
            simpa [hnd] using hv
        | internal r l rgt =>
            have hv' : ∃ (hl : j - lf.length < l ∧ l < rt.length)
                (hr : j - lf.length < rgt ∧ rgt < rt.length),
                ∀ x y, r.mem x y = true →
                  (rt[l]'hl.2).rect.mem x y = true ∨ (rt[rgt]'hr.2).rect.mem x y = true := by
              simpa [hnd] using hv
            obtain ⟨hl, hr, hcov⟩ := hv'
            have hl' : j + 1 < l + (1 + lf.length) ∧ l + (1 + lf.length) < nodes.length :=
              ⟨by omega, by omega⟩
            have hr' : j + 1 < rgt + (1 + lf.length) ∧ rgt + (1 + lf.length) < nodes.length :=
              ⟨by omega, by omega⟩
            refine ⟨hl', hr', fun x y hmem => ?_⟩
            have hgl : nodes[l + (1 + lf.length)]'hl'.2 =
                shiftRectNode (1 + lf.length) (rt[l]'hl.2) := by
              have hidx : l + (1 + lf.length) = l + lf.length + 1 := by omega
              have hg' := getElem_cons_append_map_right_add
                (RectDAGNode.internal R 1 (1 + lf.length)) (shiftRectNode 1)
                (shiftRectNode (1 + lf.length)) lf rt l hl.2 (hidx ▸ hl'.2)
              exact Eq.trans (by congr 1) hg'
            have hgr : nodes[rgt + (1 + lf.length)]'hr'.2 =
                shiftRectNode (1 + lf.length) (rt[rgt]'hr.2) := by
              have hidx : rgt + (1 + lf.length) = rgt + lf.length + 1 := by omega
              have hg' := getElem_cons_append_map_right_add
                (RectDAGNode.internal R 1 (1 + lf.length)) (shiftRectNode 1)
                (shiftRectNode (1 + lf.length)) lf rt rgt hr.2 (hidx ▸ hr'.2)
              exact Eq.trans (by congr 1) hg'
            change (nodes[l + (1 + lf.length)]'hl'.2).rect.mem x y = true ∨
              (nodes[rgt + (1 + lf.length)]'hr'.2).rect.mem x y = true
            rw [hgl, hgr, shiftRectNode_rect, shiftRectNode_rect]
            exact hcov x y hmem

private theorem kwToRectNodes_valid {n : Nat} {f : Assignment n → Bool} :
    ∀ (π : KWProtocol n) (R : Rect (MonoKWYes f) (MonoKWNo f)),
      (∀ x y, R.mem x y = true → x.1 (π.run x.1 y.1) = true ∧ y.1 (π.run x.1 y.1) = false) →
      ∀ (i : Nat) (hi : i < (kwToRectNodes π R).length),
        match GetElem.getElem (kwToRectNodes π R) i hi with
        | .leaf r o => ∀ x y, r.mem x y = true → mKWRel f x y o
        | .internal r l rgt =>
            ∃ (hl : i < l ∧ l < (kwToRectNodes π R).length)
              (hr : i < rgt ∧ rgt < (kwToRectNodes π R).length),
            ∀ x y, r.mem x y = true →
              (GetElem.getElem (kwToRectNodes π R) l hl.2).rect.mem x y = true ∨
              (GetElem.getElem (kwToRectNodes π R) rgt hr.2).rect.mem x y = true
  | .leaf o, R, hsol => fun i hi => by
      have hi0 : i = 0 := by simp [kwToRectNodes] at hi; omega
      subst hi0
      exact fun x y hmem => hsol x y hmem
  | .alice bit onF onT, R, hsol => by
      let Rf : Rect (MonoKWYes f) (MonoKWNo f) := ⟨fun x => R.A x && !(bit x.1), R.B⟩
      let Rt : Rect (MonoKWYes f) (MonoKWNo f) := ⟨fun x => R.A x && bit x.1, R.B⟩
      have hlf_pos : 0 < (kwToRectNodes onF Rf).length := by
        rw [kwToRectNodes_length]; exact kwNodeCount_pos onF
      have hrt_pos : 0 < (kwToRectNodes onT Rt).length := by
        rw [kwToRectNodes_length]; exact kwNodeCount_pos onT
      have hsolF : ∀ x y, Rf.mem x y = true →
          x.1 (onF.run x.1 y.1) = true ∧ y.1 (onF.run x.1 y.1) = false := by
        intro x y hmem
        rw [Rect.mem_eq_true_iff] at hmem
        have ⟨hRA, hbf⟩ := (Bool.and_eq_true _ _).mp hmem.1
        have hbf' : bit x.1 = false := by cases h : bit x.1 <;> simp_all
        have hs := hsol x y ((Rect.mem_eq_true_iff R x y).mpr ⟨hRA, hmem.2⟩)
        simpa [KWProtocol.run, hbf'] using hs
      have hsolT : ∀ x y, Rt.mem x y = true →
          x.1 (onT.run x.1 y.1) = true ∧ y.1 (onT.run x.1 y.1) = false := by
        intro x y hmem
        rw [Rect.mem_eq_true_iff] at hmem
        have ⟨hRA, hbt⟩ := (Bool.and_eq_true _ _).mp hmem.1
        have hs := hsol x y ((Rect.mem_eq_true_iff R x y).mpr ⟨hRA, hmem.2⟩)
        simpa [KWProtocol.run, hbt] using hs
      have hsplit : ∀ x y, R.mem x y = true → Rf.mem x y = true ∨ Rt.mem x y = true := by
        intro x y hmem
        rw [Rect.mem_eq_true_iff] at hmem
        rw [Rect.mem_eq_true_iff, Rect.mem_eq_true_iff]
        cases hb : bit x.1 with
        | false => exact Or.inl ⟨by simp [Rf, hmem.1, hb], hmem.2⟩
        | true => exact Or.inr ⟨by simp [Rt, hmem.1, hb], hmem.2⟩
      exact kwToRectNodes_branch_valid R Rf Rt (kwToRectNodes onF Rf) (kwToRectNodes onT Rt)
        hlf_pos hrt_pos (kwToRectNodes_head_rect onF Rf hlf_pos)
        (kwToRectNodes_head_rect onT Rt hrt_pos) hsplit
        (kwToRectNodes_valid onF Rf hsolF) (kwToRectNodes_valid onT Rt hsolT)
  | .bob bit onF onT, R, hsol => by
      let Rf : Rect (MonoKWYes f) (MonoKWNo f) := ⟨R.A, fun y => R.B y && !(bit y.1)⟩
      let Rt : Rect (MonoKWYes f) (MonoKWNo f) := ⟨R.A, fun y => R.B y && bit y.1⟩
      have hlf_pos : 0 < (kwToRectNodes onF Rf).length := by
        rw [kwToRectNodes_length]; exact kwNodeCount_pos onF
      have hrt_pos : 0 < (kwToRectNodes onT Rt).length := by
        rw [kwToRectNodes_length]; exact kwNodeCount_pos onT
      have hsolF : ∀ x y, Rf.mem x y = true →
          x.1 (onF.run x.1 y.1) = true ∧ y.1 (onF.run x.1 y.1) = false := by
        intro x y hmem
        rw [Rect.mem_eq_true_iff] at hmem
        have ⟨hRB, hbf⟩ := (Bool.and_eq_true _ _).mp hmem.2
        have hbf' : bit y.1 = false := by cases h : bit y.1 <;> simp_all
        have hs := hsol x y ((Rect.mem_eq_true_iff R x y).mpr ⟨hmem.1, hRB⟩)
        simpa [KWProtocol.run, hbf'] using hs
      have hsolT : ∀ x y, Rt.mem x y = true →
          x.1 (onT.run x.1 y.1) = true ∧ y.1 (onT.run x.1 y.1) = false := by
        intro x y hmem
        rw [Rect.mem_eq_true_iff] at hmem
        have ⟨hRB, hbt⟩ := (Bool.and_eq_true _ _).mp hmem.2
        have hs := hsol x y ((Rect.mem_eq_true_iff R x y).mpr ⟨hmem.1, hRB⟩)
        simpa [KWProtocol.run, hbt] using hs
      have hsplit : ∀ x y, R.mem x y = true → Rf.mem x y = true ∨ Rt.mem x y = true := by
        intro x y hmem
        rw [Rect.mem_eq_true_iff] at hmem
        rw [Rect.mem_eq_true_iff, Rect.mem_eq_true_iff]
        cases hb : bit y.1 with
        | false => exact Or.inl ⟨hmem.1, by simp [Rf, hmem.2, hb]⟩
        | true => exact Or.inr ⟨hmem.1, by simp [Rt, hmem.2, hb]⟩
      exact kwToRectNodes_branch_valid R Rf Rt (kwToRectNodes onF Rf) (kwToRectNodes onT Rt)
        hlf_pos hrt_pos (kwToRectNodes_head_rect onF Rf hlf_pos)
        (kwToRectNodes_head_rect onT Rt hrt_pos) hsplit
        (kwToRectNodes_valid onF Rf hsolF) (kwToRectNodes_valid onT Rt hsolT)

/-- Embed any tree-like `KWProtocol n` solving `mKW(f)` into a `RectDAG` of exact size
`kwNodeCount π`. -/
def kwProtocol_to_rectDAG {n : Nat} {f : Assignment n → Bool}
    (π : KWProtocol n) (hsol : π.SolvesMonoKW f) :
    RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f) where
  nodes := kwToRectNodes π (Rect.univ _ _)
  nonempty := List.ne_nil_of_length_pos (by rw [kwToRectNodes_length]; exact kwNodeCount_pos π)
  root_univ := fun x y => by
    rw [kwToRectNodes_head_rect]; rfl
  dag_valid := fun i hi => by
    have hv := kwToRectNodes_valid π (Rect.univ _ _)
      (fun x y _ => hsol x.1 y.1 x.2 (by show (!f y.1) = true; rw [y.2]; rfl)) i hi
    set nodes := kwToRectNodes π (Rect.univ _ _)
    cases hnd : nodes[i]'hi with
    | leaf r o => simpa [nodes, hnd] using hv
    | internal r l rgt => simpa [nodes, hnd] using hv

/-- `kwProtocol_to_rectDAG` preserves exact node count `kwNodeCount π`. -/
theorem kwProtocol_to_rectDAG_size {n : Nat} {f : Assignment n → Bool}
    (π : KWProtocol n) (hsol : π.SolvesMonoKW f) :
    (kwProtocol_to_rectDAG π hsol).size = kwNodeCount π :=
  kwToRectNodes_length π _

/-! ## Section 3: Triangle-DAGs, Monotone Real Circuits, & Cutting Planes Extraction -/

/-- A two-party combinatorial triangle `{(x, y) ∈ X × Y | a x < b y}` over `ℚ`
(Pudlák 2010 / Sokolov 2017 / GGKS 2018). -/
structure Triangle (X Y : Type*) where
  a : X → ℚ
  b : Y → ℚ

/-- Membership test `(x, y) ∈ T` (`a x < b y`) for a `Triangle X Y`. -/
def Triangle.mem {X Y : Type*} (T : Triangle X Y) (x : X) (y : Y) : Bool :=
  decide (T.a x < T.b y)

/-- Characterization of triangle membership `T.mem x y = true ↔ T.a x < T.b y`. -/
@[simp] theorem Triangle.mem_eq_true_iff {X Y : Type*} (T : Triangle X Y) (x : X) (y : Y) :
    T.mem x y = true ↔ T.a x < T.b y := by
  simp [Triangle.mem]

/-- Universal triangle `0 < 1` covering all of `X × Y`. -/
def Triangle.univ (X Y : Type*) : Triangle X Y where
  a := fun _ => 0
  b := fun _ => 1

/-- Empty triangle `1 < 0` containing no pairs. -/
def Triangle.empty (X Y : Type*) : Triangle X Y where
  a := fun _ => 1
  b := fun _ => 0

/-- Embed any combinatorial rectangle `R : Rect X Y` into a single `Triangle X Y` with identical
membership (`a x = if R.A x then 0 else 2`, `b y = if R.B y then 1 else -1`). -/
def Rect.toTriangle {X Y : Type*} (R : Rect X Y) : Triangle X Y where
  a := fun x => if R.A x then 0 else 2
  b := fun y => if R.B y then 1 else -1

/-- Exact membership preservation for `Rect.toTriangle`. -/
theorem Rect.toTriangle_mem {X Y : Type*} (R : Rect X Y) (x : X) (y : Y) :
    R.toTriangle.mem x y = R.mem x y := by
  apply Bool.eq_iff_iff.mpr
  rw [Triangle.mem_eq_true_iff, Rect.mem_eq_true_iff]
  dsimp only [Rect.toTriangle]
  cases R.A x <;> cases R.B y <;> norm_num

/-- Pull back a `Triangle X Y` along maps `fX : X' → X` and `fY : Y' → Y`. -/
def Triangle.pullback {X Y X' Y' : Type*} (fX : X' → X) (fY : Y' → Y)
    (T : Triangle X Y) : Triangle X' Y' where
  a := fun x' => T.a (fX x')
  b := fun y' => T.b (fY y')

/-- A single node in a **Triangle-DAG** (`TriangleDAG`). -/
inductive TriangleDAGNode (X Y Out : Type*) where
  | leaf (tri : Triangle X Y) (out : Out)
  | internal (tri : Triangle X Y) (left right : Nat)

/-- Extract the underlying `Triangle` of a `TriangleDAGNode`. -/
def TriangleDAGNode.tri {X Y Out : Type*} : TriangleDAGNode X Y Out → Triangle X Y
  | .leaf t _ => t
  | .internal t _ _ => t

/-- Predicate testing whether a `TriangleDAGNode` is internal. -/
def TriangleDAGNode.isInternal {X Y Out : Type*} : TriangleDAGNode X Y Out → Bool
  | .leaf _ _ => false
  | .internal _ _ _ => true

/-- A finite rooted **Triangle-DAG** (`TriangleDAG X Y Out S`) solving a two-party search relation
`S : X → Y → Out → Prop`:
- Node `0` covers all of `X × Y`;
- Every internal node `i` covers `T_i ⊆ T_l ∪ T_r` with `i < l, r < nodes.length`;
- Every leaf node `i` outputs `o : Out` valid for all `(x, y) ∈ T_i`. -/
structure TriangleDAG (X Y Out : Type*) (S : X → Y → Out → Prop) where
  nodes : List (TriangleDAGNode X Y Out)
  nonempty : nodes ≠ []
  root_univ : ∀ x y, (nodes[0]'(List.length_pos_of_ne_nil nonempty)).tri.mem x y = true
  dag_valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf t o => ∀ x y, t.mem x y = true → S x y o
    | .internal t l rgt =>
        ∃ (hl : i < l ∧ l < nodes.length) (hr : i < rgt ∧ rgt < nodes.length),
        ∀ x y, t.mem x y = true →
          (nodes[l]'hl.2).tri.mem x y = true ∨ (nodes[rgt]'hr.2).tri.mem x y = true

/-- Total node count (`D.nodes.length`) of a `TriangleDAG`. -/
def TriangleDAG.size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : TriangleDAG X Y Out S) : Nat :=
  D.nodes.length

/-- Number of internal (branching) nodes in a `TriangleDAG`. -/
def TriangleDAG.internalCount {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : TriangleDAG X Y Out S) : Nat :=
  (D.nodes.filter TriangleDAGNode.isInternal).length

/-- Every `TriangleDAG` satisfies `D.internalCount ≤ D.size`. -/
theorem TriangleDAG.internalCount_le_size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : TriangleDAG X Y Out S) : D.internalCount ≤ D.size :=
  List.length_filter_le _ _

/-- Zero-overhead embedding of any `RectDAG` into a `TriangleDAG` of identical size and
`internalCount`. -/
def rectDAG_to_triangleDAG {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) : TriangleDAG X Y Out S :=
  let toNode : RectDAGNode X Y Out → TriangleDAGNode X Y Out
    | .leaf r o => .leaf r.toTriangle o
    | .internal r l rgt => .internal r.toTriangle l rgt
  have htri : ∀ nd, (toNode nd).tri = nd.rect.toTriangle := fun nd => by cases nd <;> rfl
  { nodes := D.nodes.map toNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    root_univ := fun x y => by
      rw [List.getElem_map, htri, Rect.toTriangle_mem]
      exact D.root_univ x y
    dag_valid := fun i hi => by
      have hi' : i < D.nodes.length := by simpa using hi
      rw [List.getElem_map]
      have hdv := D.dag_valid i hi'
      cases hnd : D.nodes[i]'hi' with
      | leaf r o =>
          rw [hnd] at hdv
          intro x y hmem
          rw [Rect.toTriangle_mem] at hmem
          exact hdv x y hmem
      | internal r l rgt =>
          rw [hnd] at hdv
          obtain ⟨hl, hr, hcov⟩ := hdv
          refine ⟨⟨hl.1, by simpa using hl.2⟩, ⟨hr.1, by simpa using hr.2⟩, fun x y hmem => ?_⟩
          rw [Rect.toTriangle_mem] at hmem
          rw [List.getElem_map, List.getElem_map, htri, htri,
            Rect.toTriangle_mem, Rect.toTriangle_mem]
          exact hcov x y hmem }

/-- `rectDAG_to_triangleDAG` preserves `size` and `internalCount` exactly. -/
theorem rectDAG_to_triangleDAG_size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RectDAG X Y Out S) :
    (rectDAG_to_triangleDAG D).size = D.size ∧
    (rectDAG_to_triangleDAG D).internalCount = D.internalCount := by
  refine ⟨List.length_map _, ?_⟩
  dsimp only [rectDAG_to_triangleDAG, TriangleDAG.internalCount, RectDAG.internalCount]
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun nd _ => by cases nd <;> rfl

/-- Map a `TriangleDAG` contravariantly on inputs `(fX, fY)` and covariantly on outputs `fOut`. -/
def TriangleDAG.mapRelation {X Y Out X' Y' Out' : Type*}
    {S : X → Y → Out → Prop} {S' : X' → Y' → Out' → Prop}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out')
    (hred : ∀ x' y' o, S (fX x') (fY y') o → S' x' y' (fOut o))
    (D : TriangleDAG X Y Out S) : TriangleDAG X' Y' Out' S' :=
  let toNode : TriangleDAGNode X Y Out → TriangleDAGNode X' Y' Out'
    | .leaf t o => .leaf (t.pullback fX fY) (fOut o)
    | .internal t l rgt => .internal (t.pullback fX fY) l rgt
  have htri : ∀ nd, (toNode nd).tri = nd.tri.pullback fX fY := fun nd => by cases nd <;> rfl
  { nodes := D.nodes.map toNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    root_univ := fun x' y' => by
      rw [List.getElem_map, htri]
      exact D.root_univ (fX x') (fY y')
    dag_valid := fun i hi => by
      have hi' : i < D.nodes.length := by simpa using hi
      rw [List.getElem_map]
      have hdv := D.dag_valid i hi'
      cases hnd : D.nodes[i]'hi' with
      | leaf t o =>
          rw [hnd] at hdv
          exact fun x' y' hmem => hred x' y' o (hdv (fX x') (fY y') hmem)
      | internal t l rgt =>
          rw [hnd] at hdv
          obtain ⟨hl, hr, hcov⟩ := hdv
          refine ⟨⟨hl.1, by simpa using hl.2⟩, ⟨hr.1, by simpa using hr.2⟩, fun x' y' hmem => ?_⟩
          rw [List.getElem_map, List.getElem_map, htri, htri]
          exact hcov (fX x') (fY y') hmem }

/-- `TriangleDAG.mapRelation` preserves `size` and `internalCount` exactly. -/
theorem TriangleDAG.mapRelation_size {X Y Out X' Y' Out' : Type*}
    {S : X → Y → Out → Prop} {S' : X' → Y' → Out' → Prop}
    (fX : X' → X) (fY : Y' → Y) (fOut : Out → Out')
    (hred : ∀ x' y' o, S (fX x') (fY y') o → S' x' y' (fOut o))
    (D : TriangleDAG X Y Out S) :
    (D.mapRelation fX fY fOut hred).size = D.size ∧
    (D.mapRelation fX fY fOut hred).internalCount = D.internalCount := by
  refine ⟨List.length_map _, ?_⟩
  dsimp only [TriangleDAG.mapRelation, TriangleDAG.internalCount]
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun nd _ => by cases nd <;> rfl

/-! ### Exact Equivalence `TriangleDAG ↔ MonotoneRealCircuit` (Pudlák 2010 / Sokolov 2017) -/

private theorem evalMRCGates_gate_eq {n : Nat} (C : MonotoneRealCircuit n) (hWF : C.WellFormed)
    (z : Assignment n) (i : Nat) (hi : i < C.gates.length) :
    (evalMRCGates z C.gates []).getD i 0 =
      (C.gates[i]'hi).eval z (evalMRCGates z C.gates []) := by
  have hsplit : C.gates = C.gates.take i ++ [C.gates[i]'hi] ++ C.gates.drop (i + 1) := by
    have hdrop : C.gates.drop i = C.gates[i]'hi :: C.gates.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have h1 : C.gates.take i ++ C.gates.drop i = C.gates := List.take_append_drop i C.gates
    rw [hdrop] at h1
    exact h1.symm.trans (by simp)
  have htlen : (C.gates.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpre_len : (evalMRCGates z (C.gates.take i ++ [C.gates[i]'hi]) []).length = i + 1 := by
    rw [evalMRCGates_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, htlen]
  have hget1 : (evalMRCGates z C.gates []).getD i 0 =
      (evalMRCGates z (C.gates.take i ++ [C.gates[i]'hi]) []).getD i 0 := by
    conv_lhs => rw [hsplit]
    rw [evalMRCGates_append]
    exact evalMRCGates_prefix_getD z (C.gates.drop (i + 1)) _ (by omega)
  have hget2 : (evalMRCGates z (C.gates.take i ++ [C.gates[i]'hi]) []).getD i 0 =
      (C.gates[i]'hi).eval z (evalMRCGates z (C.gates.take i) []) := by
    have := evalMRCGates_snoc_getD z (C.gates.take i) (C.gates[i]'hi)
    rwa [htlen] at this
  have hgate_valid : (C.gates[i]'hi).valid (C.gates.take i).length = true := by
    rw [htlen]; exact hWF.2 i hi
  have hgate_eq : (C.gates[i]'hi).eval z (evalMRCGates z C.gates []) =
      (C.gates[i]'hi).eval z (evalMRCGates z (C.gates.take i) []) := by
    have hsplit2 : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
    cases hg : C.gates[i]'hi with
    | unary f _ w =>
        rw [hg] at hgate_valid
        dsimp only [MRCGate.eval]
        conv_lhs => rw [hsplit2]
        rw [MRCWire.eval_append z _ _ hgate_valid]
    | binary g _ wL wR =>
        rw [hg] at hgate_valid
        have hl := (Bool.and_eq_true _ _).mp hgate_valid
        dsimp only [MRCGate.eval]
        conv_lhs => rw [hsplit2]
        rw [MRCWire.eval_append z _ _ hl.1, MRCWire.eval_append z _ _ hl.2]
  rw [hget1, hget2, hgate_eq]

private def mrcWireTriangle {n : Nat} (U V : Assignment n → Bool) (C : MonotoneRealCircuit n)
    (w : MRCWire n) :
    Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true } where
  a := fun x => -(w.eval x.1 (evalMRCGates x.1 C.gates []))
  b := fun y => -(w.eval y.1 (evalMRCGates y.1 C.gates []))

private theorem mrcWireTriangle_mem_iff {n : Nat} (U V : Assignment n → Bool)
    (C : MonotoneRealCircuit n) (w : MRCWire n)
    (x : { x : Assignment n // U x = true }) (y : { y : Assignment n // V y = true }) :
    (mrcWireTriangle U V C w).mem x y = true ↔
      w.eval y.1 (evalMRCGates y.1 C.gates []) < w.eval x.1 (evalMRCGates x.1 C.gates []) := by
  rw [Triangle.mem_eq_true_iff]
  dsimp only [mrcWireTriangle]
  exact neg_lt_neg_iff

private def mrcGateLeft {n : Nat} : MRCGate n → MRCWire n
  | .unary _ _ w => w
  | .binary _ _ wL _ => wL

private def mrcGateRight {n : Nat} : MRCGate n → MRCWire n
  | .unary _ _ w => w
  | .binary _ _ _ wR => wR

private def mrcLeafNode {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneRealCircuit n) : MRCWire n →
    TriangleDAGNode { x : Assignment n // U x = true } { y : Assignment n // V y = true } (Fin n)
  | .const c => .leaf (mrcWireTriangle U V C (.const c)) ⟨0, hn⟩
  | .var v => .leaf (mrcWireTriangle U V C (.var v)) v
  | .gate _ => .leaf (Triangle.empty _ _) ⟨0, hn⟩

private theorem mrcLeafNode_valid {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneRealCircuit n) (w : MRCWire n) :
    match mrcLeafNode hn U V C w with
    | .leaf t o => ∀ x y, t.mem x y = true → monoSepRel U V x y o
    | .internal _ _ _ => True := by
  cases w with
  | const c =>
      intro x y hmem
      rw [mrcWireTriangle_mem_iff] at hmem
      exact absurd hmem (lt_irrefl c)
  | var v =>
      intro x y hmem
      rw [mrcWireTriangle_mem_iff] at hmem
      dsimp only [MRCWire.eval, boolToRat] at hmem
      dsimp only [monoSepRel]
      cases hx : x.1 v <;> cases hy : y.1 v
      · simp [hx, hy] at hmem
      · simp [hx, hy] at hmem
        exact absurd hmem (not_lt.mpr zero_le_one)
      · exact ⟨rfl, rfl⟩
      · simp [hx, hy] at hmem
  | gate _ =>
      intro x y hmem
      rw [Triangle.mem_eq_true_iff] at hmem
      dsimp only [Triangle.empty] at hmem
      exact absurd hmem (not_lt.mpr zero_le_one)

/-- **Forward Compilation (`monotoneRealCircuit_to_triangleDAG_sep`):** Every well-formed
`MonotoneRealCircuit n` strictly separating `U` from `V` (in particular, satisfying `SeparatesMRC`)
compiles to a `TriangleDAG` solving `monoSepRel U V` with `D.internalCount ≤ C.size` and
`D.size ≤ 3 * C.size + 1`. -/
def monotoneRealCircuit_to_triangleDAG_sep {n : Nat} (hn : 0 < n) (U V : Assignment n → Bool)
    (C : MonotoneRealCircuit n) (hWF : C.WellFormed)
    (hsep : StrictlySeparatesMRC C (fun x => U x = true) (fun y => V y = true)) :
    TriangleDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V) :=
  match hout : C.output with
  | .const c =>
      { nodes := [.leaf (mrcWireTriangle U V C (.const c)) ⟨0, hn⟩]
        nonempty := by simp
        root_univ := fun x y => by
          dsimp only [List.getElem_cons_zero, TriangleDAGNode.tri]
          rw [mrcWireTriangle_mem_iff]
          have hs := hsep x.1 y.1 x.2 y.2
          simpa [MonotoneRealCircuit.eval, hout] using hs
        dag_valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact mrcLeafNode_valid hn U V C (.const c) }
  | .var v =>
      { nodes := [.leaf (mrcWireTriangle U V C (.var v)) v]
        nonempty := by simp
        root_univ := fun x y => by
          dsimp only [List.getElem_cons_zero, TriangleDAGNode.tri]
          rw [mrcWireTriangle_mem_iff]
          have hs := hsep x.1 y.1 x.2 y.2
          simpa [MonotoneRealCircuit.eval, hout] using hs
        dag_valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact mrcLeafNode_valid hn U V C (.var v) }
  | .gate outIdx =>
      let m := outIdx + 1
      have hout_lt : outIdx < C.gates.length := by
        have hv := hWF.1
        rw [hout] at hv
        exact of_decide_eq_true hv
      let dfltGate : MRCGate n := .unary id (fun _ _ h => h) (.const 0)
      have hgetD_gate : ∀ (j : Nat) (hj : j < C.gates.length),
          C.gates.getD j dfltGate = C.gates[j]'hj := fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      let childIdx (k : Nat) (isRight : Bool) (w : MRCWire n) : Nat :=
        match w with
        | .gate j => outIdx - j
        | _ => m + 2 * k + (if isRight then 1 else 0)
      let mkNode (idx : Nat) :
          TriangleDAGNode { x : Assignment n // U x = true }
            { y : Assignment n // V y = true } (Fin n) :=
        if idx < m then
          let g := C.gates.getD (outIdx - idx) dfltGate
          .internal (mrcWireTriangle U V C (.gate (outIdx - idx)))
            (childIdx idx false (mrcGateLeft g))
            (childIdx idx true (mrcGateRight g))
        else
          let off := idx - m
          let k := off / 2
          let isRight := decide (off % 2 = 1)
          if k < m then
            let g := C.gates.getD (outIdx - k) dfltGate
            let w := if isRight then mrcGateRight g else mrcGateLeft g
            mrcLeafNode hn U V C w
          else
            .leaf (Triangle.empty _ _) ⟨0, hn⟩
      let nodes := (List.finRange (3 * m)).map fun i => mkNode i.val
      have hlen : nodes.length = 3 * m := by simp [nodes]
      have hget : ∀ (i : Nat) (hi : i < nodes.length), nodes[i]'hi = mkNode i := fun i hi => by
        dsimp only [nodes]; simp
      have hchild_tri : ∀ (k : Nat) (hk : k < m) (isRight : Bool) (w : MRCWire n)
          (hw_val : w.valid (outIdx - k) = true)
          (hw_gate : w = if isRight then mrcGateRight (C.gates.getD (outIdx - k) dfltGate)
                         else mrcGateLeft (C.gates.getD (outIdx - k) dfltGate)),
          ∃ hlt : k < childIdx k isRight w ∧ childIdx k isRight w < nodes.length,
            (nodes[childIdx k isRight w]'hlt.2).tri = mrcWireTriangle U V C w := by
        intro k hk isRight w hw_val hw_gate
        cases w with
        | gate j =>
            have hj : j < outIdx - k := of_decide_eq_true hw_val
            have hlt1 : k < outIdx - j := by omega
            have hlt2 : outIdx - j < m := by omega
            have hlt3 : outIdx - j < nodes.length := by rw [hlen]; omega
            refine ⟨⟨hlt1, hlt3⟩, ?_⟩
            rw [hget]
            dsimp only [mkNode, childIdx]
            simp only [hlt2, ↓reduceIte, TriangleDAGNode.tri]
            have heq : outIdx - (outIdx - j) = j := by omega
            rw [heq]
        | var v =>
            let c := m + 2 * k + (if isRight then 1 else 0)
            have hlt1 : k < c := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hlt2 : c < nodes.length := by
              dsimp only [c]; rw [hlen]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hnotm : ¬ (c < m) := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hdiv : (c - m) / 2 = k := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hmod : decide ((c - m) % 2 = 1) = isRight := by
              dsimp only [c]
              cases isRight <;>
                simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
            refine ⟨⟨hlt1, hlt2⟩, ?_⟩
            change (nodes[c]'hlt2).tri = mrcWireTriangle U V C (.var v)
            rw [hget]
            dsimp only [mkNode]
            simp only [hnotm, ↓reduceIte, hdiv, hmod, hk]
            rw [← hw_gate]
            rfl
        | const q =>
            let c := m + 2 * k + (if isRight then 1 else 0)
            have hlt1 : k < c := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hlt2 : c < nodes.length := by
              dsimp only [c]; rw [hlen]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hnotm : ¬ (c < m) := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hdiv : (c - m) / 2 = k := by
              dsimp only [c]; cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
            have hmod : decide ((c - m) % 2 = 1) = isRight := by
              dsimp only [c]
              cases isRight <;>
                simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, decide_eq_true_eq] <;> omega
            refine ⟨⟨hlt1, hlt2⟩, ?_⟩
            change (nodes[c]'hlt2).tri = mrcWireTriangle U V C (.const q)
            rw [hget]
            dsimp only [mkNode]
            simp only [hnotm, ↓reduceIte, hdiv, hmod, hk]
            rw [← hw_gate]
            rfl
      { nodes := nodes
        nonempty := List.ne_nil_of_length_pos (by rw [hlen]; omega)
        root_univ := fun x y => by
          rw [hget]
          dsimp only [mkNode]
          have hm0 : 0 < m := by omega
          simp only [hm0, ↓reduceIte, Nat.sub_zero, TriangleDAGNode.tri]
          rw [mrcWireTriangle_mem_iff]
          have hs := hsep x.1 y.1 x.2 y.2
          simpa [MonotoneRealCircuit.eval, hout] using hs
        dag_valid := fun i hi => by
          rw [hget]
          dsimp only [mkNode]
          by_cases hk : i < m
          · simp only [hk, ↓reduceIte]
            let gIdx := outIdx - i
            have hgIdx : gIdx < C.gates.length := by dsimp only [gIdx, m] at hk ⊢; omega
            have hg_eq : C.gates.getD gIdx dfltGate = C.gates[gIdx]'hgIdx := hgetD_gate gIdx hgIdx
            let g := C.gates.getD gIdx dfltGate
            have hgVal : g.valid gIdx = true := by dsimp only [g]; rw [hg_eq]; exact hWF.2 gIdx hgIdx
            have hlVal : (mrcGateLeft g).valid gIdx = true := by
              cases hg : g with
              | unary _ _ w => rw [hg] at hgVal; exact hgVal
              | binary _ _ wL _ => rw [hg] at hgVal; exact ((Bool.and_eq_true _ _).mp hgVal).1
            have hrVal : (mrcGateRight g).valid gIdx = true := by
              cases hg : g with
              | unary _ _ w => rw [hg] at hgVal; exact hgVal
              | binary _ _ _ wR => rw [hg] at hgVal; exact ((Bool.and_eq_true _ _).mp hgVal).2
            obtain ⟨hl_lt, hl_tri⟩ := hchild_tri i hk false (mrcGateLeft g) hlVal (by simp [g, gIdx])
            obtain ⟨hr_lt, hr_tri⟩ := hchild_tri i hk true (mrcGateRight g) hrVal (by simp [g, gIdx])
            refine ⟨hl_lt, hr_lt, fun x y hmem => ?_⟩
            rw [hl_tri, hr_tri, mrcWireTriangle_mem_iff, mrcWireTriangle_mem_iff]
            rw [mrcWireTriangle_mem_iff] at hmem
            dsimp only [MRCWire.eval] at hmem
            rw [evalMRCGates_gate_eq C hWF x.1 gIdx hgIdx,
              evalMRCGates_gate_eq C hWF y.1 gIdx hgIdx, ← hg_eq] at hmem
            dsimp only [g]
            cases hg : C.gates.getD gIdx dfltGate with
            | unary fn hmono w =>
                rw [hg] at hmem
                dsimp only [MRCGate.eval] at hmem
                have hlt : w.eval y.1 (evalMRCGates y.1 C.gates []) <
                    w.eval x.1 (evalMRCGates x.1 C.gates []) := by
                  by_contra hle
                  have hge := not_lt.mp hle
                  exact absurd hmem (not_lt.mpr (hmono _ _ hge))
                exact Or.inl hlt
            | binary fn hmono wL wR =>
                rw [hg] at hmem
                dsimp only [MRCGate.eval] at hmem
                by_cases hL : wL.eval y.1 (evalMRCGates y.1 C.gates []) <
                    wL.eval x.1 (evalMRCGates x.1 C.gates [])
                · exact Or.inl hL
                · by_cases hR : wR.eval y.1 (evalMRCGates y.1 C.gates []) <
                      wR.eval x.1 (evalMRCGates x.1 C.gates [])
                  · exact Or.inr hR
                  · exfalso
                    exact absurd hmem (not_lt.mpr (hmono _ _ _ _ (not_lt.mp hL) (not_lt.mp hR)))
          · simp only [hk, ↓reduceIte]
            by_cases hk' : (i - m) / 2 < m
            · simp only [hk', ↓reduceIte]
              cases hw : (if decide ((i - m) % 2 = 1) then
                  mrcGateRight (C.gates.getD (outIdx - (i - m) / 2) dfltGate)
                else mrcGateLeft (C.gates.getD (outIdx - (i - m) / 2) dfltGate)) with
              | const c => exact mrcLeafNode_valid hn U V C (.const c)
              | var v => exact mrcLeafNode_valid hn U V C (.var v)
              | gate j => exact mrcLeafNode_valid hn U V C (.gate j)
            · simp only [hk', ↓reduceIte]
              intro x y hmem
              rw [Triangle.mem_eq_true_iff] at hmem
              dsimp only [Triangle.empty] at hmem
              exact absurd hmem (not_lt.mpr zero_le_one) }

/-- Size and internal-node bounds for `monotoneRealCircuit_to_triangleDAG_sep`. -/
theorem monotoneRealCircuit_to_triangleDAG_sep_bounds {n : Nat} (hn : 0 < n)
    (U V : Assignment n → Bool) (C : MonotoneRealCircuit n) (hWF : C.WellFormed)
    (hsep : StrictlySeparatesMRC C (fun x => U x = true) (fun y => V y = true)) :
    let D := monotoneRealCircuit_to_triangleDAG_sep hn U V C hWF hsep
    D.internalCount ≤ C.size ∧ D.size ≤ 3 * C.size + 1 := by
  dsimp only [monotoneRealCircuit_to_triangleDAG_sep]
  split
  · simp [TriangleDAG.internalCount, TriangleDAG.size, TriangleDAGNode.isInternal]
  · simp [TriangleDAG.internalCount, TriangleDAG.size, TriangleDAGNode.isInternal]
  · rename_i outIdx hout
    have hout_lt : outIdx < C.gates.length := by
      have hv := hWF.1
      rw [hout] at hv
      exact of_decide_eq_true hv
    refine ⟨?_, ?_⟩
    · dsimp only [TriangleDAG.internalCount]
      rw [List.filter_map, List.length_map]
      have hleaf : ∀ w, (mrcLeafNode hn U V C w).isInternal = false := fun w => by
        cases w <;> rfl
      refine Nat.le_trans (Nat.le_of_eq (congrArg List.length
        (List.filter_congr (q := fun i => decide (i.val < outIdx + 1)) fun i _ => ?_))) ?_
      · dsimp only [Function.comp_def]
        by_cases h1 : i.val < outIdx + 1
        · simp [h1, TriangleDAGNode.isInternal]
        · simp only [h1, ↓reduceIte, decide_false]
          by_cases h2 : (i.val - (outIdx + 1)) / 2 < outIdx + 1
          · simp only [h2, ↓reduceIte, hleaf]
          · simp only [h2, ↓reduceIte, TriangleDAGNode.isInternal]
      · rw [finRange_filter_lt_length (3 * (outIdx + 1)) (outIdx + 1) (by omega)]
        dsimp only [MonotoneRealCircuit.size]
        omega
    · dsimp only [TriangleDAG.size, MonotoneRealCircuit.size]
      rw [List.length_map, List.length_finRange]
      omega

/-! ### Reverse Compilation (`TriangleDAG → MonotoneRealCircuit`) -/

private def foldMinRat {α : Type*} (xs : List α) (f : α → ℚ) (init : ℚ) : ℚ :=
  xs.foldl (fun acc x => min acc (f x)) init

private theorem foldMinRat_le_init {α : Type*} :
    ∀ (xs : List α) (f : α → ℚ) (init : ℚ), foldMinRat xs f init ≤ init
  | [], _, init => le_refl init
  | x :: xs, f, init =>
      le_trans (foldMinRat_le_init xs f (min init (f x))) (min_le_left _ _)

private theorem foldMinRat_le_mem {α : Type*} :
    ∀ (xs : List α) (f : α → ℚ) (init : ℚ) {a : α}, a ∈ xs → foldMinRat xs f init ≤ f a
  | [], _, _, _, ha => by cases ha
  | x :: xs, f, init, a, ha => by
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact le_trans (foldMinRat_le_init xs f (min init (f a))) (min_le_right _ _)
      · exact foldMinRat_le_mem xs f (min init (f x)) hxs

private def foldMaxRat {α : Type*} (xs : List α) (f : α → ℚ) (init : ℚ) : ℚ :=
  xs.foldl (fun acc x => max acc (f x)) init

private theorem foldMaxRat_ge_init {α : Type*} :
    ∀ (xs : List α) (f : α → ℚ) (init : ℚ), init ≤ foldMaxRat xs f init
  | [], _, init => le_refl init
  | x :: xs, f, init =>
      le_trans (le_max_left _ _) (foldMaxRat_ge_init xs f (max init (f x)))

private theorem foldMaxRat_ge_mem {α : Type*} :
    ∀ (xs : List α) (f : α → ℚ) (init : ℚ) {a : α}, a ∈ xs → f a ≤ foldMaxRat xs f init
  | [], _, _, _, ha => by cases ha
  | x :: xs, f, init, a, ha => by
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact le_trans (le_max_right _ _) (foldMaxRat_ge_init xs f (max init (f a)))
      · exact foldMaxRat_ge_mem xs f (max init (f x)) hxs

private theorem foldMaxRat_le_bound {α : Type*} :
    ∀ (xs : List α) (f : α → ℚ) (init B : ℚ),
      init ≤ B → (∀ x ∈ xs, f x ≤ B) → foldMaxRat xs f init ≤ B
  | [], _, _, _, hinit, _ => hinit
  | x :: xs, f, init, B, hinit, hall =>
      foldMaxRat_le_bound xs f (max init (f x)) B
        (max_le hinit (hall x List.mem_cons_self))
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private def triGateFn {n : Nat} {U V : Assignment n → Bool}
    (T : Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true })
    (gL gR : Assignment n → ℚ) (Lmin : ℚ) (xs : List (Assignment n)) (p q : ℚ) : ℚ :=
  xs.foldl (fun acc x =>
    if hx : U x = true then
      if gL x ≤ p ∧ gR x ≤ q then max acc (-(T.a ⟨x, hx⟩)) else acc
    else acc) Lmin

private theorem triGateFn_mono_aux {n : Nat} {U V : Assignment n → Bool}
    (T : Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true })
    (gL gR : Assignment n → ℚ) {p p' q q' : ℚ} (hp : p ≤ p') (hq : q ≤ q') :
    ∀ (xs : List (Assignment n)) (a₁ a₂ : ℚ), a₁ ≤ a₂ →
      xs.foldl (fun acc x =>
        if hx : U x = true then
          if gL x ≤ p ∧ gR x ≤ q then max acc (-(T.a ⟨x, hx⟩)) else acc
        else acc) a₁ ≤
      xs.foldl (fun acc x =>
        if hx : U x = true then
          if gL x ≤ p' ∧ gR x ≤ q' then max acc (-(T.a ⟨x, hx⟩)) else acc
        else acc) a₂
  | [], _, _, h12 => h12
  | x :: xs, a₁, a₂, h12 => by
      dsimp only [List.foldl_cons]
      refine triGateFn_mono_aux T gL gR hp hq xs _ _ ?_
      split_ifs with hx h1 h2 h2
      · exact max_le_max h12 (le_refl _)
      · exact absurd ⟨le_trans h1.1 hp, le_trans h1.2 hq⟩ h2
      · exact le_trans h12 (le_max_left _ _)
      · exact h12
      · exact h12

private theorem triGateFn_ge_init {n : Nat} {U V : Assignment n → Bool}
    (T : Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true })
    (gL gR : Assignment n → ℚ) (p q : ℚ) :
    ∀ (xs : List (Assignment n)) (init : ℚ),
      init ≤ xs.foldl (fun acc x =>
        if hx : U x = true then
          if gL x ≤ p ∧ gR x ≤ q then max acc (-(T.a ⟨x, hx⟩)) else acc
        else acc) init
  | [], init => le_refl init
  | x :: xs, init => by
      dsimp only [List.foldl_cons]
      refine le_trans ?_ (triGateFn_ge_init T gL gR p q xs _)
      split_ifs
      · exact le_max_left _ _
      · exact le_refl _
      · exact le_refl _

private theorem triGateFn_ge_mem {n : Nat} {U V : Assignment n → Bool}
    (T : Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true })
    (gL gR : Assignment n → ℚ) (p q : ℚ) :
    ∀ (xs : List (Assignment n)) (init : ℚ) (x : Assignment n) (hx : U x = true),
      x ∈ xs → gL x ≤ p → gR x ≤ q →
      -(T.a ⟨x, hx⟩) ≤ xs.foldl (fun acc z =>
        if hz : U z = true then
          if gL z ≤ p ∧ gR z ≤ q then max acc (-(T.a ⟨z, hz⟩)) else acc
        else acc) init
  | [], _, _, _, hmem, _, _ => by cases hmem
  | z :: xs, init, x, hx, hmem, hp, hq => by
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · simp only [hx, ↓reduceDIte, hp, hq, and_self, ↓reduceIte]
        exact le_trans (le_max_right _ _) (triGateFn_ge_init T gL gR p q xs _)
      · exact triGateFn_ge_mem T gL gR p q xs _ x hx hxs hp hq

private theorem triGateFn_le_bound {n : Nat} {U V : Assignment n → Bool}
    (T : Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true })
    (gL gR : Assignment n → ℚ) (p q B : ℚ) :
    ∀ (xs : List (Assignment n)) (init : ℚ),
      init ≤ B →
      (∀ (x : Assignment n) (hx : U x = true), x ∈ xs → gL x ≤ p → gR x ≤ q → -(T.a ⟨x, hx⟩) ≤ B) →
      xs.foldl (fun acc z =>
        if hz : U z = true then
          if gL z ≤ p ∧ gR z ≤ q then max acc (-(T.a ⟨z, hz⟩)) else acc
        else acc) init ≤ B
  | [], init, hinit, _ => hinit
  | z :: xs, init, hinit, hall => by
      dsimp only [List.foldl_cons]
      refine triGateFn_le_bound T gL gR p q B xs _ ?_
        (fun x hx hxs => hall x hx (List.mem_cons_of_mem _ hxs))
      split_ifs with hz hcond
      · exact max_le hinit (hall z hz List.mem_cons_self hcond.1 hcond.2)
      · exact hinit
      · exact hinit

private structure MRCSynthState (n : Nat) where
  gates : List (MRCGate n)
  wireOf : Nat → MRCWire n

private def mkTriBinaryGate {n : Nat} {U V : Assignment n → Bool}
    (T : Triangle { x : Assignment n // U x = true } { y : Assignment n // V y = true })
    (st : MRCSynthState n) (l r : Nat) : MRCGate n :=
  let gL : Assignment n → ℚ := fun z => (st.wireOf l).eval z (evalMRCGates z st.gates [])
  let gR : Assignment n → ℚ := fun z => (st.wireOf r).eval z (evalMRCGates z st.gates [])
  let Lmin : ℚ :=
    foldMinRat (allAssignList n) (fun y => if hy : V y = true then -(T.b ⟨y, hy⟩) else 0) 0 - 1
  .binary (triGateFn T gL gR Lmin (allAssignList n))
    (fun _ _ _ _ ha hb => triGateFn_mono_aux T gL gR ha hb (allAssignList n) Lmin Lmin (le_refl _))
    (st.wireOf l) (st.wireOf r)

private def synthTriStep {n : Nat} {U V : Assignment n → Bool}
    (D : TriangleDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V))
    (i : Nat) (st : MRCSynthState n) : MRCSynthState n :=
  if hi : i < D.nodes.length then
    match D.nodes[i]'hi with
    | .leaf _ o =>
        { gates := st.gates, wireOf := fun j => if j = i then .var o else st.wireOf j }
    | .internal T l r =>
        let idx := st.gates.length
        let g := mkTriBinaryGate T st l r
        { gates := st.gates ++ [g]
          wireOf := fun j => if j = i then .gate idx else st.wireOf j }
  else st

private def synthTriLoop {n : Nat} {U V : Assignment n → Bool}
    (D : TriangleDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) : Nat → MRCSynthState n
  | 0 => { gates := [], wireOf := fun _ => .const 0 }
  | t + 1 => synthTriStep D (D.nodes.length - 1 - t) (synthTriLoop D t)

private theorem countTriInternal_drop_step {X Y Out : Type*} (l : List (TriangleDAGNode X Y Out))
    (i : Nat) (hi : i < l.length) :
    ((l.drop i).filter TriangleDAGNode.isInternal).length =
      (if (l[i]'hi).isInternal then 1 else 0) +
        ((l.drop (i + 1)).filter TriangleDAGNode.isInternal).length := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons]
  cases (l[i]'hi).isInternal <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem synthTriLoop_spec {n : Nat} {U V : Assignment n → Bool}
    (D : TriangleDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) :
    ∀ t : Nat, t ≤ D.nodes.length →
      let st := synthTriLoop D t
      (∀ (k : Nat) (hk : k < st.gates.length), st.gates[k].valid k = true) ∧
      st.gates.length ≤ ((D.nodes.drop (D.nodes.length - t)).filter TriangleDAGNode.isInternal).length ∧
      ∀ (j : Nat) (hj : j < D.nodes.length), D.nodes.length - t ≤ j →
        (st.wireOf j).valid st.gates.length = true ∧
        ∀ (x : { x : Assignment n // U x = true }) (y : { y : Assignment n // V y = true }),
          (D.nodes[j]'hj).tri.mem x y = true →
          (st.wireOf j).eval y.1 (evalMRCGates y.1 st.gates []) <
            (st.wireOf j).eval x.1 (evalMRCGates x.1 st.gates [])
  | 0, _ => by
      refine ⟨fun k hk => by simp [synthTriLoop] at hk, Nat.zero_le _, fun j hj hge => ?_⟩
      omega
  | t + 1, ht => by
      have ih := synthTriLoop_spec D t (by omega)
      set st := synthTriLoop D t
      obtain ⟨hWF_prev, hlen_prev, hinv_prev⟩ := ih
      set i := D.nodes.length - 1 - t
      have hi : i < D.nodes.length := by dsimp only [i]; omega
      have hdrop_eq : D.nodes.length - (t + 1) = i := by dsimp only [i]; omega
      have hdrop_succ : D.nodes.length - t = i + 1 := by dsimp only [i]; omega
      have hcnt : ((D.nodes.drop (D.nodes.length - (t + 1))).filter TriangleDAGNode.isInternal).length =
          (if (D.nodes[i]'hi).isInternal then 1 else 0) +
            ((D.nodes.drop (D.nodes.length - t)).filter TriangleDAGNode.isInternal).length := by
        rw [hdrop_eq, hdrop_succ]
        exact countTriInternal_drop_step D.nodes i hi
      have hdv := D.dag_valid i hi
      cases hnd : D.nodes[i]'hi with
      | leaf T o =>
          have hstep_eq : synthTriLoop D (t + 1) =
              { gates := st.gates, wireOf := fun j => if j = i then .var o else st.wireOf j } := by
            change synthTriStep D i st = _
            dsimp only [synthTriStep]
            simp only [hi, ↓reduceDIte, hnd]
          rw [hnd] at hdv hcnt
          simp only [TriangleDAGNode.isInternal, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hcnt
          dsimp only
          rw [hstep_eq]
          dsimp only
          refine ⟨hWF_prev, by omega, fun j hj hge => ?_⟩
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, hnd, TriangleDAGNode.tri]
            refine ⟨rfl, fun x y hmem => ?_⟩
            obtain ⟨hx1, hy0⟩ := hdv x y hmem
            simp only [MRCWire.eval, boolToRat, hx1, hy0, ↓reduceIte, Bool.false_eq_true]
            exact zero_lt_one
          · simp only [hji, ↓reduceIte]
            exact hinv_prev j hj (by omega)
      | internal T l r =>
          let g := mkTriBinaryGate T st l r
          have hstep_eq : synthTriLoop D (t + 1) =
              { gates := st.gates ++ [g]
                wireOf := fun j => if j = i then .gate st.gates.length else st.wireOf j } := by
            change synthTriStep D i st = _
            dsimp only [synthTriStep, g]
            simp only [hi, ↓reduceDIte, hnd]
          rw [hnd] at hdv hcnt
          simp only [TriangleDAGNode.isInternal, ↓reduceIte] at hcnt
          dsimp only
          rw [hstep_eq]
          dsimp only
          obtain ⟨hl, hr, hcov⟩ := hdv
          obtain ⟨hwl_v, hwl_lt⟩ := hinv_prev l hl.2 (by omega)
          obtain ⟨hwr_v, hwr_lt⟩ := hinv_prev r hr.2 (by omega)
          let gL : Assignment n → ℚ := fun z => (st.wireOf l).eval z (evalMRCGates z st.gates [])
          let gR : Assignment n → ℚ := fun z => (st.wireOf r).eval z (evalMRCGates z st.gates [])
          let Lmin : ℚ :=
            foldMinRat (allAssignList n) (fun y => if hy : V y = true then -(T.b ⟨y, hy⟩) else 0) 0 - 1
          let fn : ℚ → ℚ → ℚ := triGateFn T gL gR Lmin (allAssignList n)
          refine ⟨fun k hk => ?_, by rw [List.length_append, List.length_singleton]; omega,
            fun j hj hge => ?_⟩
          · rw [List.length_append, List.length_singleton] at hk
            by_cases hkl : k < st.gates.length
            · rw [List.getElem_append_left hkl]; exact hWF_prev k hkl
            · have hkeq : k = st.gates.length := by omega
              subst hkeq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp [g, mkTriBinaryGate, MRCGate.valid, hwl_v, hwr_v]
          · by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, hnd, TriangleDAGNode.tri]
              refine ⟨by simp [MRCWire.valid], fun x y hmem => ?_⟩
              dsimp only [MRCWire.eval]
              rw [evalMRCGates_snoc_getD, evalMRCGates_snoc_getD]
              dsimp only [g, mkTriBinaryGate, MRCGate.eval]
              have hax_lt_by : T.a x < T.b y := (Triangle.mem_eq_true_iff T x y).mp hmem
              have hneg : -(T.b y) < -(T.a x) := neg_lt_neg hax_lt_by
              have hge_x : -(T.a x) ≤ fn (gL x.1) (gR x.1) :=
                triGateFn_ge_mem T gL gR (gL x.1) (gR x.1) (allAssignList n) Lmin x.1 x.2
                  (mem_allAssignList x.1) (le_refl _) (le_refl _)
              have hLmin_le : Lmin ≤ -(T.b y) := by
                have hfm := foldMinRat_le_mem (allAssignList n)
                  (fun z => if hz : V z = true then -(T.b ⟨z, hz⟩) else 0) 0 (mem_allAssignList y.1)
                simp only [y.2, ↓reduceDIte] at hfm
                dsimp only [Lmin]
                linarith
              have hle_y : fn (gL y.1) (gR y.1) ≤ -(T.b y) := by
                refine triGateFn_le_bound T gL gR (gL y.1) (gR y.1) (-(T.b y))
                  (allAssignList n) Lmin hLmin_le fun x' hx' _ hLle hRle => ?_
                have hnotT : ¬ T.mem ⟨x', hx'⟩ y = true := by
                  intro hT
                  rcases hcov ⟨x', hx'⟩ y hT with htl | htr
                  · exact not_lt.mpr hLle (hwl_lt ⟨x', hx'⟩ y htl)
                  · exact not_lt.mpr hRle (hwr_lt ⟨x', hx'⟩ y htr)
                rw [Triangle.mem_eq_true_iff] at hnotT
                have hge := not_lt.mp hnotT
                exact neg_le_neg hge
              exact lt_of_le_of_lt hle_y (lt_of_lt_of_le hneg hge_x)
            · simp only [hji, ↓reduceIte]
              obtain ⟨hwj_v, hwj_lt⟩ := hinv_prev j hj (by omega)
              refine ⟨MRCWire.valid_mono (by simp) hwj_v, fun x y hmem => ?_⟩
              rw [MRCWire.eval_append y.1 st.gates [g] hwj_v,
                MRCWire.eval_append x.1 st.gates [g] hwj_v]
              exact hwj_lt x y hmem

private def mkThresholdGate {n : Nat} (MV : ℚ) (w : MRCWire n) : MRCGate n :=
  .unary (fun t => if MV < t then 1 else 0)
    (fun a b hab => by
      split_ifs with h1 h2
      · exact le_refl 1
      · exact absurd (lt_of_lt_of_le h1 hab) h2
      · exact zero_le_one
      · exact le_refl 0)
    w

/-- **Reverse Compilation (`triangleDAG_to_monotoneRealCircuit_sep`, Pudlák 2010 / Sokolov 2017):**
Every `TriangleDAG` solving `monoSepRel U V` compiles bottom-up to a well-formed
`MonotoneRealCircuit n` satisfying `SeparatesMRC C (U · = true) (V · = true)` with
`C.size ≤ D.internalCount + 1`. -/
def triangleDAG_to_monotoneRealCircuit_sep {n : Nat} {U V : Assignment n → Bool}
    (D : TriangleDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) : MonotoneRealCircuit n :=
  if !((allAssignList n).any U) then
    { gates := [], output := .const 0 }
  else if !((allAssignList n).any V) then
    { gates := [], output := .const 1 }
  else
    let st := synthTriLoop D D.nodes.length
    let g0 : Assignment n → ℚ := fun z => (st.wireOf 0).eval z (evalMRCGates z st.gates [])
    let MV : ℚ :=
      match (allAssignList n).filter V with
      | [] => 0
      | y₀ :: ys => foldMaxRat ys g0 (g0 y₀)
    { gates := st.gates ++ [mkThresholdGate MV (st.wireOf 0)]
      output := .gate st.gates.length }

/-- Soundness (`SeparatesMRC`) and size bound (`C.size ≤ D.internalCount + 1`) for
`triangleDAG_to_monotoneRealCircuit_sep`. -/
theorem triangleDAG_to_monotoneRealCircuit_sep_spec {n : Nat} {U V : Assignment n → Bool}
    (D : TriangleDAG { x : Assignment n // U x = true } { y : Assignment n // V y = true }
      (Fin n) (monoSepRel U V)) :
    let C := triangleDAG_to_monotoneRealCircuit_sep D
    C.WellFormed ∧
    C.size ≤ D.internalCount + 1 ∧
    SeparatesMRC C (fun x => U x = true) (fun y => V y = true) := by
  dsimp only [triangleDAG_to_monotoneRealCircuit_sep]
  by_cases hUany : (allAssignList n).any U = true
  · by_cases hVany : (allAssignList n).any V = true
    · simp only [hUany, hVany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hspec := synthTriLoop_spec D D.nodes.length (Nat.le_refl _)
      obtain ⟨hWF_g, hlen, hinv⟩ := hspec
      have h0_lt : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
      obtain ⟨hw0_v, hw0_lt⟩ := hinv 0 h0_lt (by omega)
      set st := synthTriLoop D D.nodes.length
      set g0 : Assignment n → ℚ := fun z => (st.wireOf 0).eval z (evalMRCGates z st.gates [])
      have hfilt_ne : (allAssignList n).filter V ≠ [] := by
        obtain ⟨y₀, hy₀m, hy₀v⟩ := List.any_eq_true.mp hVany
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hy₀m, hy₀v⟩)
      cases hfv : (allAssignList n).filter V with
      | nil => exact absurd hfv hfilt_ne
      | cons y₀ ys =>
          have hy₀_mem : y₀ ∈ (allAssignList n).filter V := by rw [hfv]; exact List.mem_cons_self
          have hy₀V : V y₀ = true := (List.mem_filter.mp hy₀_mem).2
          set MV := foldMaxRat ys g0 (g0 y₀)
          have hMV_ge : ∀ y, V y = true → g0 y ≤ MV := by
            intro y hyV
            have hmem : y ∈ y₀ :: ys := by
              rw [← hfv]; exact List.mem_filter.mpr ⟨mem_allAssignList y, hyV⟩
            rcases List.mem_cons.mp hmem with rfl | hys
            · exact foldMaxRat_ge_init ys g0 (g0 y)
            · exact foldMaxRat_ge_mem ys g0 (g0 y₀) hys
          have hMV_lt : ∀ x, U x = true → MV < g0 x := by
            intro x hxU
            have hlt_all : ∀ y ∈ y₀ :: ys, g0 y < g0 x := fun y hy => by
              have hyV : V y = true := (List.mem_filter.mp (hfv ▸ hy)).2
              exact hw0_lt ⟨x, hxU⟩ ⟨y, hyV⟩ (D.root_univ ⟨x, hxU⟩ ⟨y, hyV⟩)
            have hlt_y₀ : g0 y₀ < g0 x := hlt_all y₀ List.mem_cons_self
            have hstrict : ∀ (l : List (Assignment n)) (init : ℚ),
                init < g0 x → (∀ y ∈ l, g0 y < g0 x) → foldMaxRat l g0 init < g0 x := by
              intro l
              induction l with
              | nil => intro init hinit _; exact hinit
              | cons z zs ih =>
                  intro init hinit hzs
                  exact ih (max init (g0 z)) (max_lt hinit (hzs z List.mem_cons_self))
                    (fun y hy => hzs y (List.mem_cons_of_mem _ hy))
            exact hstrict ys (g0 y₀) hlt_y₀ (fun y hy => hlt_all y (List.mem_cons_of_mem _ hy))
          refine ⟨⟨by simp [MRCWire.valid], fun k hk => ?_⟩, ?_, ?_, ?_⟩
          · rw [List.length_append, List.length_singleton] at hk
            by_cases hkl : k < st.gates.length
            · rw [List.getElem_append_left hkl]; exact hWF_g k hkl
            · have hkeq : k = st.gates.length := by omega
              subst hkeq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simpa [mkThresholdGate, MRCGate.valid] using hw0_v
          · rw [MonotoneRealCircuit.size, List.length_append, List.length_singleton]
            have hlen' : st.gates.length ≤ D.internalCount := by
              simpa [TriangleDAG.internalCount] using hlen
            omega
          · intro x hxU
            dsimp only [MonotoneRealCircuit.eval, MRCWire.eval]
            rw [evalMRCGates_snoc_getD]
            dsimp only [mkThresholdGate, MRCGate.eval]
            have hlt := hMV_lt x hxU
            change (1 : ℚ) ≤ if MV < g0 x then 1 else 0
            simp only [hlt, ↓reduceIte]
            exact le_refl 1
          · intro y hyV
            dsimp only [MonotoneRealCircuit.eval, MRCWire.eval]
            rw [evalMRCGates_snoc_getD]
            dsimp only [mkThresholdGate, MRCGate.eval]
            have hle := hMV_ge y hyV
            have hnot : ¬ (MV < g0 y) := not_lt.mpr hle
            change (if MV < g0 y then 1 else 0) ≤ (0 : ℚ)
            simp only [hnot, ↓reduceIte]
            exact le_refl 0
    · simp only [hUany, hVany, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨rfl, fun i hi => by simp at hi⟩, Nat.zero_le _, fun _ _ => le_refl 1, fun y hy => ?_⟩
      exact absurd (List.any_eq_true.mpr ⟨y, mem_allAssignList y, hy⟩) hVany
  · simp only [hUany, Bool.not_false, ↓reduceIte]
    refine ⟨⟨rfl, fun i hi => by simp at hi⟩, Nat.zero_le _, fun x hx => ?_, fun _ _ => le_refl 0⟩
    exact absurd (List.any_eq_true.mpr ⟨x, mem_allAssignList x, hx⟩) hUany

/-- **Exact Equivalence between `TriangleDAG` and `MonotoneRealCircuit` (Pudlák 2010 /
Sokolov 2017):** Every well-formed `MonotoneRealCircuit` separating `f⁻¹(1)` from `f⁻¹(0)` of
size `≤ s` compiles to a `TriangleDAG` solving `mKW(f)` with `≤ s` internal nodes (size `≤ 3s+1`),
and conversely every `TriangleDAG` solving `mKW(f)` with `≤ s` internal nodes compiles to a
well-formed `MonotoneRealCircuit` separating `f⁻¹(1)` from `f⁻¹(0)` of size `≤ s + 1`. -/
theorem triangleDAG_iff_monotoneRealCircuit {n : Nat} (hn : 0 < n)
    (f : Assignment n → Bool) (s : Nat) :
    ((∃ C : MonotoneRealCircuit n, C.WellFormed ∧
        SeparatesMRC C (fun x => f x = true) (fun y => f y = false) ∧ C.size ≤ s) →
      ∃ D : TriangleDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
        D.internalCount ≤ s ∧ D.size ≤ 3 * s + 1) ∧
    ((∃ D : TriangleDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
        D.internalCount ≤ s) →
      ∃ C : MonotoneRealCircuit n, C.WellFormed ∧
        SeparatesMRC C (fun x => f x = true) (fun y => f y = false) ∧ C.size ≤ s + 1) := by
  constructor
  · rintro ⟨C, hWF, hsep, hsz⟩
    have hstrict : StrictlySeparatesMRC C (fun x => f x = true) (fun y => (!f y) = true) := by
      intro x y hx hy
      have hyf : f y = false := by cases h : f y <;> simp_all
      exact strictlySeparatesMRC_of_separatesMRC hsep x y hx hyf
    let D0 := monotoneRealCircuit_to_triangleDAG_sep hn f (fun y => !f y) C hWF hstrict
    have hb := monotoneRealCircuit_to_triangleDAG_sep_bounds hn f (fun y => !f y) C hWF hstrict
    let D := D0.mapRelation (S' := mKWRel f) (fun x => x) (fun (y : MonoKWNo f) => ⟨y.1, by simp [y.2]⟩)
      (fun i => i) (fun _ _ _ h => h)
    have hms := D0.mapRelation_size (S' := mKWRel f) (fun x => x)
      (fun (y : MonoKWNo f) => ⟨y.1, by simp [y.2]⟩)
      (fun i => i) (fun _ _ _ h => h)
    exact ⟨D, by rw [hms.2]; exact Nat.le_trans hb.1 hsz,
      by rw [hms.1]; exact Nat.le_trans hb.2 (by omega)⟩
  · rintro ⟨D, hint⟩
    let D' := D.mapRelation (S' := monoSepRel f (fun y => !f y)) (fun x => x)
      (fun (y : { y : Assignment n // (!f y) = true }) =>
        ⟨y.1, by cases h : f y.1 with | false => rfl | true => have hy := y.2; rw [h] at hy; cases hy⟩)
      (fun i => i) (fun _ _ _ h => h)
    have hms := D.mapRelation_size (S' := monoSepRel f (fun y => !f y)) (fun x => x)
      (fun (y : { y : Assignment n // (!f y) = true }) =>
        ⟨y.1, by cases h : f y.1 with | false => rfl | true => have hy := y.2; rw [h] at hy; cases hy⟩)
      (fun i => i) (fun _ _ _ h => h)
    let C := triangleDAG_to_monotoneRealCircuit_sep D'
    have hs := triangleDAG_to_monotoneRealCircuit_sep_spec D'
    refine ⟨C, hs.1, ⟨hs.2.2.1, fun y hy => hs.2.2.2 y (by simp [hy])⟩, ?_⟩
    have hCsz : C.size ≤ D'.internalCount + 1 := hs.2.1
    rw [hms.2] at hCsz
    omega

/-! ### Cutting Planes, Unsat Certificates, and `MultiSimplexDAG` Extraction to `TriangleDAG` -/

/-- Partitioned falsified-clause search relation for `cnf : CNF (n₀ + n₁)`:
Alice holds `α₀ : Assignment n₀`, Bob holds `α₁ : Assignment n₁`, and the goal is to output a
clause `c ∈ cnf` falsified by `joinAssign α₀ α₁`. -/
def splitCNFSearchRel {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    Assignment n₀ → Assignment n₁ → Clause (n₀ + n₁) → Prop :=
  fun α₀ α₁ c => c ∈ cnf ∧ c.eval (joinAssign α₀ α₁) = false

private theorem intSum_map_fn {α β : Type} (l : List α) (g : α → β) (h : β → Int) :
    intSum (l.map g) h = intSum l (fun x => h (g x)) := by
  induction l with
  | nil => rfl
  | cons a as ihl => simp only [List.map_cons, intSum_cons, ihl]

private theorem intSum_finRange_add (n₀ n₁ : Nat) (f : Fin (n₀ + n₁) → Int) :
    intSum (List.finRange (n₀ + n₁)) f =
      intSum (List.finRange n₀) (fun i => f (leftVar i)) +
      intSum (List.finRange n₁) (fun j => f (rightVar j)) := by
  induction n₁ with
  | zero =>
      simp only [Nat.add_zero, List.finRange_zero, intSum_nil, Int.add_zero]
      exact intSum_congr fun i _ => rfl
  | succ k ih =>
      have hsucc : List.finRange (n₀ + (k + 1)) =
          (List.finRange (n₀ + k)).map Fin.castSucc ++ [Fin.last (n₀ + k)] :=
        List.finRange_succ_last
      have hsucc_k : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] :=
        List.finRange_succ_last
      rw [hsucc, intSum_append, intSum_map_fn, intSum_cons, intSum_nil, Int.add_zero]
      rw [ih (fun v => f v.castSucc)]
      rw [hsucc_k, intSum_append, intSum_map_fn, intSum_cons, intSum_nil, Int.add_zero]
      have hL : intSum (List.finRange n₀) (fun i => f (leftVar (n₁ := k) i).castSucc) =
          intSum (List.finRange n₀) (fun i => f (leftVar i)) :=
        intSum_congr fun i _ => by congr 1
      have hR : intSum (List.finRange k) (fun j => f (rightVar (n₀ := n₀) j).castSucc) =
          intSum (List.finRange k) (fun j => f (rightVar j.castSucc)) :=
        intSum_congr fun j _ => by congr 1
      have hlast : f (Fin.last (n₀ + k)) = f (rightVar (Fin.last k)) := by congr 1
      rw [hL, hR, hlast, Int.add_assoc]

/-- Two-party triangle expressing `l.eval (joinAssign α₀ α₁) = false` for a `CPLineq (n₀ + n₁)`. -/
def cpLineqTriangle {n₀ n₁ : Nat} (l : CPLineq (n₀ + n₁)) :
    Triangle (Assignment n₀) (Assignment n₁) where
  a := fun α₀ =>
    ((intSum (List.finRange n₀) fun i => if α₀ i then l.coeffs (leftVar i) else 0 : Int) : ℚ)
  b := fun α₁ =>
    ((l.rhs - intSum (List.finRange n₁) fun j => if α₁ j then l.coeffs (rightVar j) else 0 : Int) : ℚ)

/-- Exact characterization: `(cpLineqTriangle l).mem α₀ α₁ = true ↔ l.eval (joinAssign α₀ α₁) = false`. -/
theorem cpLineqTriangle_mem_iff {n₀ n₁ : Nat} (l : CPLineq (n₀ + n₁))
    (α₀ : Assignment n₀) (α₁ : Assignment n₁) :
    (cpLineqTriangle l).mem α₀ α₁ = true ↔ l.eval (joinAssign α₀ α₁) = false := by
  rw [Triangle.mem_eq_true_iff]
  dsimp only [cpLineqTriangle]
  rw [Int.cast_lt]
  have hlhs : l.lhs (joinAssign α₀ α₁) =
      intSum (List.finRange n₀) (fun i => if α₀ i then l.coeffs (leftVar i) else 0) +
      intSum (List.finRange n₁) (fun j => if α₁ j then l.coeffs (rightVar j) else 0) := by
    dsimp only [CPLineq.lhs]
    rw [intSum_finRange_add n₀ n₁]
    congr 1
    · exact intSum_congr fun i _ => by simp [joinAssign_left]
    · exact intSum_congr fun j _ => by simp [joinAssign_right]
  have hev : l.eval (joinAssign α₀ α₁) = false ↔ l.lhs (joinAssign α₀ α₁) < l.rhs := by
    cases h : l.eval (joinAssign α₀ α₁) with
    | false =>
        have hnot : ¬ (l.rhs ≤ l.lhs (joinAssign α₀ α₁)) := fun hle => by
          have ht := (CPLineq.eval_eq_true_iff l (joinAssign α₀ α₁)).mpr hle
          rw [ht] at h; cases h
        exact ⟨fun _ => Int.lt_of_not_ge hnot, fun _ => rfl⟩
    | true =>
        have hle := (CPLineq.eval_eq_true_iff l (joinAssign α₀ α₁)).mp h
        exact ⟨fun hc => Bool.noConfusion hc, fun hlt => by omega⟩
  rw [hev, hlhs]
  omega

private theorem cpStepsValid_getElem {n : Nat} {cnf : CNF n} :
    ∀ (prev : List (CPLineq n)) (steps : List (CPStep n)) (k : Nat) (hk : k < steps.length),
      cpStepsValid cnf prev steps = true →
      let pref := cpRun prev (steps.take k)
      (steps[k]'hk).isValid cnf pref = true ∧
      (cpRun prev steps).getD (prev.length + k) (.zero n) = (steps[k]'hk).ineq pref
  | prev, [], _, hk, _ => by simp at hk
  | prev, s :: ss, 0, _, hv => by
      dsimp only [cpStepsValid] at hv
      have ⟨hs, _⟩ := (Bool.and_eq_true _ _).mp hv
      refine ⟨hs, ?_⟩
      dsimp only [List.take, cpRun]
      rw [Nat.add_zero]
      have hlen : prev.length < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [cpRun_prefix_getD (prev ++ [s.ineq prev]) ss hlen]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  | prev, s :: ss, k + 1, hk, hv => by
      dsimp only [cpStepsValid] at hv
      have ⟨_, hss⟩ := (Bool.and_eq_true _ _).mp hv
      have hk' : k < ss.length := by simp at hk; omega
      have ih := cpStepsValid_getElem (prev ++ [s.ineq prev]) ss k hk' hss
      have hlen : (prev ++ [s.ineq prev]).length + k = prev.length + (k + 1) := by
        rw [List.length_append, List.length_singleton]; omega
      rw [hlen] at ih
      simpa [cpRun, List.take] using ih

private theorem cpAxiomNonneg_eval {n : Nat} (v : Fin n) (a : Assignment n) :
    ((CPStep.axiomNonneg v).ineq []).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPStep.ineq, CPLineq.lhs]
  have hge : ∀ (l : List (Fin n)), (0 : Int) ≤ intSum l (fun w => if a w then if w == v then 1 else 0 else 0) := by
    intro l
    induction l with
    | nil => rw [intSum_nil]
    | cons x xs ih =>
        rw [intSum_cons]
        cases a x <;> cases (x == v) <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> try omega
  exact hge (List.finRange n)

private theorem cpAxiomUpper_eval {n : Nat} (v : Fin n) (a : Assignment n) :
    ((CPStep.axiomUpper v).ineq []).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPStep.ineq, CPLineq.lhs]
  have hsum_nodup : ∀ (l : List (Fin n)), l.Nodup →
      (-1 : Int) ≤ intSum l (fun w => if a w then if w == v then -1 else 0 else 0) := by
    intro l hnd
    induction l with
    | nil => rw [intSum_nil]; decide
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
        rw [intSum_cons]
        by_cases hxv : x = v
        · subst hxv
          have h0 : intSum xs (fun w => if a w then if w == x then -1 else 0 else 0) = 0 := by
            clear ih hxs_nd hnd
            induction xs with
            | nil => exact intSum_nil _
            | cons y ys ihy =>
                have hne : y ≠ x := fun h => hx_not (h ▸ List.mem_cons_self)
                have hbeq : (y == x) = false := beq_false_of_ne hne
                rw [intSum_cons, ihy (fun hm => hx_not (List.mem_cons_of_mem _ hm))]
                cases a y <;> simp only [hbeq, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          rw [h0]
          cases a x <;> cases (x == x) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        · have hbeq : (x == v) = false := beq_false_of_ne hxv
          have ih' := ih hxs_nd
          cases a x <;> simp only [hbeq, ↓reduceIte, Bool.false_eq_true] <;> omega
  exact hsum_nodup (List.finRange n) (List.nodup_finRange n)

/-- **Cutting Planes Extraction to `TriangleDAG` (`cpProof_to_triangleDAG`):**
Every Cutting Planes refutation `π : CPProof cnf` over `n₀ + n₁` partitioned variables compiles
directly to a `TriangleDAG` of size `π.size + 1` solving `splitCNFSearchRel cnf`. -/
def cpProof_to_triangleDAG {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (π : CPProof cnf) :
    TriangleDAG (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁)) (splitCNFSearchRel cnf) :=
  let S_len := π.size
  let trace := cpRun [] π.steps
  have hS_pos : 0 < S_len := List.length_pos_of_ne_nil π.nonempty
  have hS_eq : S_len = π.steps.length := rfl
  let nodeAt (idx : Nat) : TriangleDAGNode (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁)) :=
    if _h0 : idx = 0 then
      .internal (Triangle.univ _ _) 1 1
    else
      let rev := S_len - idx
      if hrev : rev < S_len then
        let t := cpLineqTriangle (trace.getD rev (.zero _))
        match π.steps[rev]'(hS_eq ▸ hrev) with
        | .axiomNonneg _ => .leaf t []
        | .axiomUpper _ => .leaf t []
        | .axiomClause c => .leaf t c
        | .add a b => .internal t (S_len - a) (S_len - b)
        | .scale _ a => .internal t (S_len - a) (S_len - a)
        | .div _ a => .internal t (S_len - a) (S_len - a)
      else
        .leaf (Triangle.empty _ _) []
  let nodes := (List.finRange (S_len + 1)).map fun i => nodeAt i.val
  have hlen : nodes.length = S_len + 1 := by simp [nodes]
  have hget : ∀ (i : Nat) (hi : i < nodes.length), nodes[i]'hi = nodeAt i := fun i hi => by
    dsimp only [nodes]; simp
  have htri_pos : ∀ (k : Nat) (hk : 1 ≤ k ∧ k ≤ S_len),
      (nodeAt k).tri = cpLineqTriangle (trace.getD (S_len - k) (.zero _)) := by
    intro k hk
    dsimp only [nodeAt]
    have hk0 : k ≠ 0 := by omega
    have hrev : S_len - k < S_len := by omega
    simp only [hk0, ↓reduceDIte, hrev]
    cases π.steps[S_len - k]'(hS_eq ▸ hrev) <;> rfl
  { nodes := nodes
    nonempty := List.ne_nil_of_length_pos (by rw [hlen]; omega)
    root_univ := fun α₀ α₁ => by
      rw [hget]
      dsimp only [nodeAt]
      simp only [↓reduceDIte, TriangleDAGNode.tri, Triangle.univ, Triangle.mem]
      decide
    dag_valid := fun i hi => by
      rw [hget]
      by_cases hi0 : i = 0
      · subst hi0
        dsimp only [nodeAt]
        simp only [↓reduceDIte]
        have h1 : 0 < 1 ∧ 1 < nodes.length := ⟨Nat.zero_lt_one, by rw [hlen]; omega⟩
        refine ⟨h1, h1, fun α₀ α₁ _ => Or.inl ?_⟩
        rw [hget, htri_pos 1 ⟨le_refl 1, hS_pos⟩, cpLineqTriangle_mem_iff]
        exact CPLineq.isContradiction_unsat π.last_contra (joinAssign α₀ α₁)
      · have hi_le : i ≤ S_len := by rw [hlen] at hi; omega
        have hrev : S_len - i < S_len := by omega
        have hstep := cpStepsValid_getElem [] π.steps (S_len - i) (hS_eq ▸ hrev) π.valid
        obtain ⟨hval, htrace_eq⟩ := hstep
        simp only [List.length_nil, Nat.zero_add] at htrace_eq
        set pref := cpRun [] (π.steps.take (S_len - i))
        have hpref_len : pref.length = S_len - i := by
          dsimp only [pref]
          rw [cpRun_length, List.length_nil, Nat.zero_add,
            List.length_take_of_le (Nat.le_of_lt (hS_eq ▸ hrev))]
        have hpref_get : ∀ m < S_len - i, trace.getD m (.zero _) = pref.getD m (.zero _) := by
          intro m hm
          dsimp only [trace, pref]
          have hsplit : π.steps = π.steps.take (S_len - i) ++ π.steps.drop (S_len - i) :=
            (List.take_append_drop (S_len - i) π.steps).symm
          conv_lhs => rw [hsplit]
          rw [cpRun_append]
          exact cpRun_prefix_getD _ _ (by rw [hpref_len]; exact hm)
        dsimp only [nodeAt]
        simp only [hi0, ↓reduceDIte, hrev]
        cases hst : π.steps[S_len - i]'(hS_eq ▸ hrev) with
        | axiomNonneg v =>
            rw [hst] at htrace_eq
            intro α₀ α₁ hmem
            rw [cpLineqTriangle_mem_iff, htrace_eq] at hmem
            have ht := cpAxiomNonneg_eval v (joinAssign α₀ α₁)
            dsimp only [CPStep.ineq] at hmem ht
            rw [ht] at hmem; cases hmem
        | axiomUpper v =>
            rw [hst] at htrace_eq
            intro α₀ α₁ hmem
            rw [cpLineqTriangle_mem_iff, htrace_eq] at hmem
            have ht := cpAxiomUpper_eval v (joinAssign α₀ α₁)
            dsimp only [CPStep.ineq] at hmem ht
            rw [ht] at hmem; cases hmem
        | axiomClause c =>
            rw [hst] at hval htrace_eq
            intro α₀ α₁ hmem
            rw [cpLineqTriangle_mem_iff, htrace_eq] at hmem
            refine ⟨of_decide_eq_true hval, ?_⟩
            cases hc : c.eval (joinAssign α₀ α₁) with
            | false => rfl
            | true =>
                have ht := clauseToCPLineq_sound c (joinAssign α₀ α₁) hc
                dsimp only [CPStep.ineq] at hmem
                rw [ht] at hmem; cases hmem
        | add a b =>
            rw [hst] at hval htrace_eq
            have ⟨ha_lt, hb_lt⟩ := (Bool.and_eq_true _ _).mp hval
            have ha : a < S_len - i := by rw [← hpref_len]; exact of_decide_eq_true ha_lt
            have hb : b < S_len - i := by rw [← hpref_len]; exact of_decide_eq_true hb_lt
            have hlt_a : i < S_len - a ∧ S_len - a < nodes.length := ⟨by omega, by rw [hlen]; omega⟩
            have hlt_b : i < S_len - b ∧ S_len - b < nodes.length := ⟨by omega, by rw [hlen]; omega⟩
            refine ⟨hlt_a, hlt_b, fun α₀ α₁ hmem => ?_⟩
            rw [cpLineqTriangle_mem_iff, htrace_eq] at hmem
            rw [hget, hget, htri_pos (S_len - a) ⟨by omega, by omega⟩,
              htri_pos (S_len - b) ⟨by omega, by omega⟩,
              cpLineqTriangle_mem_iff, cpLineqTriangle_mem_iff]
            have ha_sub : S_len - (S_len - a) = a := by omega
            have hb_sub : S_len - (S_len - b) = b := by omega
            rw [ha_sub, hb_sub, hpref_get a ha, hpref_get b hb]
            dsimp only [CPStep.ineq] at hmem
            cases h1 : (pref.getD a (.zero _)).eval (joinAssign α₀ α₁) with
            | false => exact Or.inl rfl
            | true =>
                cases h2 : (pref.getD b (.zero _)).eval (joinAssign α₀ α₁) with
                | false => exact Or.inr rfl
                | true =>
                    have ht := CPLineq.add_sound h1 h2
                    rw [ht] at hmem; cases hmem
        | scale k a =>
            rw [hst] at hval htrace_eq
            have ha : a < S_len - i := by rw [← hpref_len]; exact of_decide_eq_true hval
            have hlt_a : i < S_len - a ∧ S_len - a < nodes.length := ⟨by omega, by rw [hlen]; omega⟩
            refine ⟨hlt_a, hlt_a, fun α₀ α₁ hmem => Or.inl ?_⟩
            rw [cpLineqTriangle_mem_iff, htrace_eq] at hmem
            rw [hget, htri_pos (S_len - a) ⟨by omega, by omega⟩, cpLineqTriangle_mem_iff]
            have ha_sub : S_len - (S_len - a) = a := by omega
            rw [ha_sub, hpref_get a ha]
            dsimp only [CPStep.ineq] at hmem
            cases h1 : (pref.getD a (.zero _)).eval (joinAssign α₀ α₁) with
            | false => rfl
            | true =>
                have ht := CPLineq.scale_sound k h1
                rw [ht] at hmem; cases hmem
        | div d a =>
            rw [hst] at hval htrace_eq
            have h1 := (Bool.and_eq_true _ _).mp hval
            have h2 := (Bool.and_eq_true _ _).mp h1.1
            have ha : a < S_len - i := by rw [← hpref_len]; exact of_decide_eq_true h2.1
            have hd_pos : 0 < d := of_decide_eq_true h2.2
            have hdiv : ∀ v ∈ List.finRange (n₀ + n₁),
                (pref.getD a (.zero _)).coeffs v % (d : Int) = 0 := fun v hv =>
              eq_of_beq (List.all_eq_true.mp h1.2 v hv)
            have hlt_a : i < S_len - a ∧ S_len - a < nodes.length := ⟨by omega, by rw [hlen]; omega⟩
            refine ⟨hlt_a, hlt_a, fun α₀ α₁ hmem => Or.inl ?_⟩
            rw [cpLineqTriangle_mem_iff, htrace_eq] at hmem
            rw [hget, htri_pos (S_len - a) ⟨by omega, by omega⟩, cpLineqTriangle_mem_iff]
            have ha_sub : S_len - (S_len - a) = a := by omega
            rw [ha_sub, hpref_get a ha]
            dsimp only [CPStep.ineq] at hmem
            cases h1' : (pref.getD a (.zero _)).eval (joinAssign α₀ α₁) with
            | false => rfl
            | true =>
                have ht := CPLineq.div_sound hd_pos hdiv h1'
                rw [ht] at hmem; cases hmem }

/-- `cpProof_to_triangleDAG` has exact size `π.size + 1`. -/
theorem cpProof_to_triangleDAG_size {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (π : CPProof cnf) :
    (cpProof_to_triangleDAG π).size = π.size + 1 := by
  dsimp only [cpProof_to_triangleDAG, TriangleDAG.size]
  rw [List.length_map, List.length_finRange]

/-- **Extraction from Hrubeš–Pudlák Monotone Real Unsatisfiability Certificates to `TriangleDAG`
(`unsatCert_to_triangleDAG`):** Any `MonotoneRealCircuit cnf.length` serving as an
`IsRealUnsatCertificate` for `cnf : CNF (n₀ + n₁)` (`0 < cnf.length`) compiles to a `TriangleDAG`
of size `≤ 3 * C.size + 1` solving `splitCNFSearchRel cnf`. -/
theorem unsatCert_to_triangleDAG {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)} (hcnf : 0 < cnf.length)
    (C : MonotoneRealCircuit cnf.length) (hcert : IsRealUnsatCertificate cnf C) :
    ∃ D : TriangleDAG (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁)) (splitCNFSearchRel cnf),
      D.internalCount ≤ C.size ∧ D.size ≤ 3 * C.size + 1 := by
  have hvecs := (isRealGammaCertificate_iff_vecs cnf (fun _ => True) (fun _ => True) C).mp hcert
  obtain ⟨hWF, h1, h0⟩ := hvecs
  let U : Assignment cnf.length → Bool := fun z => decide (1 ≤ C.eval z)
  let V : Assignment cnf.length → Bool := fun z => decide (C.eval z ≤ 0)
  have hstrict : StrictlySeparatesMRC C (fun x => U x = true) (fun y => V y = true) := by
    intro x y hx hy
    have h1x : (1 : ℚ) ≤ C.eval x := of_decide_eq_true hx
    have h0y : C.eval y ≤ 0 := of_decide_eq_true hy
    linarith
  let D0 := monotoneRealCircuit_to_triangleDAG_sep hcnf U V C hWF hstrict
  have hb := monotoneRealCircuit_to_triangleDAG_sep_bounds hcnf U V C hWF hstrict
  -- Note: `certVec1 cnf α₁` is in `U` (`≥ 1`), `certVec0 cnf α₀` is in `V` (`≤ 0`).
  -- Map `(α₀, α₁)` by swapping `(α₁, α₀)` into `(U, V)`!
  let Dswapped : TriangleDAG (Assignment n₁) (Assignment n₀) (Clause (n₀ + n₁))
      (fun α₁ α₀ c => splitCNFSearchRel cnf α₀ α₁ c) :=
    D0.mapRelation
      (fun α₁ => ⟨certVec1 cnf α₁, decide_eq_true (h1 α₁ trivial)⟩)
      (fun α₀ => ⟨certVec0 cnf α₀, decide_eq_true (h0 α₀ trivial)⟩)
      (fun i => cnf[i.val]'i.isLt)
      (fun α₁ α₀ i hi => by
        refine ⟨List.getElem_mem i.isLt, ?_⟩
        rw [clause_eval_joinAssign]
        have h1f : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ = false := by
          have hv := hi.1
          dsimp only [certVec1] at hv
          cases h : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ <;> simp_all
        have h0f : (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = false := hi.2
        rw [h0f, h1f]; rfl)
  -- Swap `X` and `Y` in `Triangle` by negating `a` and `b`: `a x < b y ↔ (-b y) < (-a x)`.
  let swapTri : Triangle (Assignment n₁) (Assignment n₀) →
      Triangle (Assignment n₀) (Assignment n₁) := fun T =>
    ⟨fun α₀ => -(T.b α₀), fun α₁ => -(T.a α₁)⟩
  let swapNode : TriangleDAGNode (Assignment n₁) (Assignment n₀) (Clause (n₀ + n₁)) →
      TriangleDAGNode (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁))
    | .leaf t o => .leaf (swapTri t) o
    | .internal t l r => .internal (swapTri t) l r
  have hstri : ∀ nd, (swapNode nd).tri = swapTri nd.tri := fun nd => by cases nd <;> rfl
  have hsmem : ∀ t α₀ α₁, (swapTri t).mem α₀ α₁ = t.mem α₁ α₀ := fun t α₀ α₁ => by
    apply Bool.eq_iff_iff.mpr
    rw [Triangle.mem_eq_true_iff, Triangle.mem_eq_true_iff]
    dsimp only [swapTri]
    exact neg_lt_neg_iff
  let D : TriangleDAG (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁))
      (splitCNFSearchRel cnf) :=
    { nodes := Dswapped.nodes.map swapNode
      nonempty := fun h => Dswapped.nonempty (List.map_eq_nil_iff.mp h)
      root_univ := fun α₀ α₁ => by
        rw [List.getElem_map, hstri, hsmem]
        exact Dswapped.root_univ α₁ α₀
      dag_valid := fun i hi => by
        have hi' : i < Dswapped.nodes.length := by simpa using hi
        rw [List.getElem_map]
        have hdv := Dswapped.dag_valid i hi'
        cases hnd : Dswapped.nodes[i]'hi' with
        | leaf t o =>
            rw [hnd] at hdv
            intro α₀ α₁ hmem
            rw [hsmem] at hmem
            exact hdv α₁ α₀ hmem
        | internal t l r =>
            rw [hnd] at hdv
            obtain ⟨hl, hr, hcov⟩ := hdv
            refine ⟨⟨hl.1, by simpa using hl.2⟩, ⟨hr.1, by simpa using hr.2⟩, fun α₀ α₁ hmem => ?_⟩
            rw [hsmem] at hmem
            rw [List.getElem_map, List.getElem_map, hstri, hstri, hsmem, hsmem]
            exact hcov α₁ α₀ hmem }
  have hms := D0.mapRelation_size (S' := fun α₁ α₀ c => splitCNFSearchRel cnf α₀ α₁ c)
    (fun α₁ => ⟨certVec1 cnf α₁, decide_eq_true (h1 α₁ trivial)⟩)
    (fun α₀ => ⟨certVec0 cnf α₀, decide_eq_true (h0 α₀ trivial)⟩)
    (fun i => cnf[i.val]'i.isLt)
    (fun α₁ α₀ i hi => by
      refine ⟨List.getElem_mem i.isLt, ?_⟩
      rw [clause_eval_joinAssign]
      have h1f : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ = false := by
        have hv := hi.1
        dsimp only [certVec1] at hv
        cases h : (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ <;> simp_all
      have h0f : (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = false := hi.2
      rw [h0f, h1f]; rfl)
  have hDsz : D.size = D0.size := by
    change (Dswapped.nodes.map swapNode).length = D0.size
    rw [List.length_map]
    exact hms.1
  have hDint : D.internalCount = D0.internalCount := by
    dsimp only [D, TriangleDAG.internalCount]
    rw [List.filter_map, List.length_map]
    have hfc : Dswapped.nodes.filter (TriangleDAGNode.isInternal ∘ swapNode) =
        Dswapped.nodes.filter TriangleDAGNode.isInternal :=
      List.filter_congr fun nd _ => by cases nd <;> rfl
    rw [hfc]
    exact hms.2
  exact ⟨D, hDint ▸ hb.1, hDsz ▸ hb.2⟩

/-- Convert a degree-`≤ 1` `MultiSimplex` into a single two-party `Triangle`. -/
def multiSimplexToTriangle {N ℓ m : Nat} (S : MultiSimplex N ℓ m) :
    Triangle (XDom N m) ((Fin N × Fin ℓ) → Fin m → Bool) :=
  match S.constraints with
  | [] => Triangle.univ _ _
  | c :: _ =>
      ⟨fun x => (c.fA x : ℚ),
       fun y => ((c.rhs - intSum (allBobs N ℓ) (fun p => c.fB p (y p)) : Int) : ℚ)⟩

private theorem multiSimplexToTriangle_mem {N ℓ m : Nat} (S : MultiSimplex N ℓ m)
    (hdeg : S.constraints.length ≤ 1)
    (x : XDom N m) (y : (Fin N × Fin ℓ) → Fin m → Bool) :
    (multiSimplexToTriangle S).mem x y = S.mem x y := by
  cases hc : S.constraints with
  | nil =>
      dsimp only [multiSimplexToTriangle, Triangle.univ, Triangle.mem, MultiSimplex.mem]
      simp only [hc, List.all_nil]
      decide
  | cons c cs =>
      rw [hc] at hdeg
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hdeg; omega)
      subst hcs
      dsimp only [multiSimplexToTriangle]
      apply Bool.eq_iff_iff.mpr
      rw [Triangle.mem_eq_true_iff, MultiSimplex.mem_iff, hc]
      simp only [List.mem_singleton, forall_eq, MultiConstraint.holds, decide_eq_true_eq,
        Int.cast_lt]
      omega

/-- **Multi-Party Simplex-DAG Embedding (`multiSimplexDAG_to_triangleDAG`):** Every degree-`≤ 1`
`SimplexDAGLiftingCore.MultiSimplexDAG` embeds with exact size preservation into a two-party
`TriangleDAG`. -/
def multiSimplexDAG_to_triangleDAG {N ℓ m : Nat} {γ : Type}
    {R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ m γ R)
    (hdeg : ∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1) :
    TriangleDAG (XDom N m) ((Fin N × Fin ℓ) → Fin m → Bool) γ R :=
  let toNode : MultiSimplexDAGNode N ℓ m γ →
      TriangleDAGNode (XDom N m) ((Fin N × Fin ℓ) → Fin m → Bool) γ
    | .leaf s g => .leaf (multiSimplexToTriangle s) g
    | .internal s l r => .internal (multiSimplexToTriangle s) l r
  have htri : ∀ nd, (toNode nd).tri = multiSimplexToTriangle nd.simplex := fun nd => by
    cases nd <;> rfl
  { nodes := D.nodes.map toNode
    nonempty := fun h => D.nonempty (List.map_eq_nil_iff.mp h)
    root_univ := fun x y => by
      have h0 : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
      rw [List.getElem_map, htri,
        multiSimplexToTriangle_mem _ (hdeg _ (List.getElem_mem h0)),
        MultiSimplex.mem_iff, D.root_empty]
      intro c hc; cases hc
    dag_valid := fun i hi => by
      have hi' : i < D.nodes.length := by simpa using hi
      rw [List.getElem_map]
      have hdv := D.dag_valid i hi'
      have hdi := hdeg _ (List.getElem_mem hi')
      cases hnd : D.nodes[i]'hi' with
      | leaf s g =>
          rw [hnd] at hdv hdi
          intro x y hmem
          rw [multiSimplexToTriangle_mem s hdi] at hmem
          exact hdv x y hmem
      | internal s l r =>
          rw [hnd] at hdv hdi
          obtain ⟨hl, hr, hcov⟩ := hdv
          refine ⟨⟨hl.1, by simpa using hl.2⟩, ⟨hr.1, by simpa using hr.2⟩, fun x y hmem => ?_⟩
          rw [multiSimplexToTriangle_mem s hdi] at hmem
          rw [List.getElem_map, List.getElem_map, htri, htri,
            multiSimplexToTriangle_mem _ (hdeg _ (List.getElem_mem hl.2)),
            multiSimplexToTriangle_mem _ (hdeg _ (List.getElem_mem hr.2))]
          exact hcov x y hmem }

/-- `multiSimplexDAG_to_triangleDAG` preserves exact node count `D.size`. -/
theorem multiSimplexDAG_to_triangleDAG_size {N ℓ m : Nat} {γ : Type}
    {R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ m γ R)
    (hdeg : ∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1) :
    (multiSimplexDAG_to_triangleDAG D hdeg).size = D.size :=
  List.length_map _

/-- **Unified Triangle-DAG / Cutting Planes / Monotone Extraction Theorem
(`triangleDAG_to_rectDAG_or_monotone`):** Packages the four-way extraction hierarchy linking
`RectDAG`, `MonotoneCircuit`, `TriangleDAG`, `MonotoneRealCircuit`, `CPProof`,
`IsRealUnsatCertificate`, and `MultiSimplexDAG`:
1. Every `RectDAG` embeds with identical size into `TriangleDAG` and compiles to a `MonotoneCircuit`
   when solving `mKW(f)`.
2. Every `TriangleDAG` solving `mKW(f)` compiles to a `MonotoneRealCircuit` separating `f⁻¹(1)`
   from `f⁻¹(0)` of size `≤ D.internalCount + 1`.
3. Every `CPProof cnf` over partitioned variables `n₀ + n₁` yields both a `TriangleDAG` of size
   `π.size + 1` solving `splitCNFSearchRel cnf` and (via `cp_extracts_monotone_real_unsat_certificate`)
   a `MonotoneRealCircuit` unsatisfiability certificate that itself compiles to a `TriangleDAG`.
4. Every degree-`≤ 1` `MultiSimplexDAG` embeds with exact size preservation into `TriangleDAG`. -/
theorem triangleDAG_to_rectDAG_or_monotone {n n₀ n₁ : Nat} (hn : 0 < n)
    (f : Assignment n → Bool) (cnf : CNF (n₀ + n₁)) :
    (∀ D : RectDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
      (∃ C : MonotoneCircuit n, C.WellFormed ∧ C.size ≤ D.internalCount ∧ ∀ z, C.eval z = f z) ∧
      (∃ T : TriangleDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
        T.size = D.size ∧ T.internalCount = D.internalCount)) ∧
    (∀ T : TriangleDAG (MonoKWYes f) (MonoKWNo f) (Fin n) (mKWRel f),
      ∃ C : MonotoneRealCircuit n, C.WellFormed ∧ C.size ≤ T.internalCount + 1 ∧
        SeparatesMRC C (fun x => f x = true) (fun y => f y = false)) ∧
    (∀ π : CPProof cnf,
      (∃ T : TriangleDAG (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁)) (splitCNFSearchRel cnf),
        T.size = π.size + 1) ∧
      (0 < cnf.length →
        ∃ (C : MonotoneRealCircuit cnf.length)
          (T : TriangleDAG (Assignment n₀) (Assignment n₁) (Clause (n₀ + n₁))
            (splitCNFSearchRel cnf)),
          IsRealUnsatCertificate cnf C ∧
          C.size ≤ π.size + 3 * cnf.length + 2 ∧
          T.internalCount ≤ C.size ∧ T.size ≤ 3 * C.size + 1)) := by
  refine ⟨fun D => ?_, fun T => ?_, fun π => ?_⟩
  · have hmc := rectDAG_to_monotoneCircuit_spec D
    have htr := rectDAG_to_triangleDAG_size D
    exact ⟨⟨rectDAG_to_monotoneCircuit D, hmc.1, hmc.2.1, hmc.2.2.2⟩,
      ⟨rectDAG_to_triangleDAG D, htr.1, htr.2⟩⟩
  · obtain ⟨C, hWF, hsep, hsz⟩ := (triangleDAG_iff_monotoneRealCircuit hn f T.internalCount).2 ⟨T, le_refl _⟩
    exact ⟨C, hWF, hsz, hsep⟩
  · refine ⟨⟨cpProof_to_triangleDAG π, cpProof_to_triangleDAG_size π⟩, fun hpos => ?_⟩
    obtain ⟨C, hCsz, hCcert⟩ := cp_extracts_monotone_real_unsat_certificate cnf π
    obtain ⟨T, hTint, hTsz⟩ := unsatCert_to_triangleDAG hpos C hCcert
    exact ⟨C, T, hCcert, hCsz, hTint, hTsz⟩

end PNP.RectangleDAGCore
