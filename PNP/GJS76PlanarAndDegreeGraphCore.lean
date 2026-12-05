/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.Fortune79SparseCoNPGraphCore

/-!
# Planar Embeddings, Degree Bounds, & Polynomial-Time Threshold Algorithms for GJS (1976)

This module establishes the foundational graph-theoretic, geometric, encoding, and tractability
infrastructure for Garey, Johnson, & Stockmeyer (1976), *"Some simplified NP-complete graph
problems"*, *Theoretical Computer Science* **1**(3):237–267 (`doi:10.1016/0304-3975(76)90059-1`;
*STOC '74*, pp. 47–63, `doi:10.1145/800119.803884`):

1. **Finite Simple Graphs & Bounded-Degree Predicates (`Section 1`):**
   - `GJSGraph n` (`SimpleGraphSpec n`), explicit edge-list constructor `graphFromEdges`, vertex
     degree `deg`, maximum degree `maxDeg`, `DegAtMost2`, `DegAtMost3`, `DegAtMost4`, and `NoK4`
     (`K₄`-freeness).
2. **Integer & Rational Straight-Line Planar Drawings (`Section 2`):**
   - Exact integer `GridPoint`, `2D` cross-product orientation `orient2`, segment intersection tests
     (`onClosedSeg`, `edgesIntersect`), `ValidDrawing`, `crossingCount`, and `PlanarEmbedding`
     (`∃ pos, ValidDrawing G pos ∧ crossingCount G pos = 0`) together with a decidable verifier
     `drawingValidBool` and common-denominator lifting `planarEmbedding_of_ratDrawing` from exact
     rational drawings (`RatPoint`).
3. **GJS Decision Problems, Prefix-Free Binary Encodings, & `NP` Verifiers (`Section 3`):**
   - Formalizes `SimpleMaxCut` (`cutSize`, `HasSimpleMaxCut`), `GJS2SAT`, `GJS3SAT`, and `MAX-2SAT`
     (`sat2Count`, `HasMax2SAT`, `IsSat2SAT`, `IsSat3SAT`), plus prefix-free binary codecs (`Word`)
     compatible with `PNP.Fortune79.PolyManyOneRed` and polynomial-time certificate verifiers
     (`NPVerifier`).
4. **Sharp Tractability Threshold Warm-Ups on the `P` Side (`Section 4`):**
   - **`twoColorDecide`:** `O(n³)` shortest-distance parity algorithm deciding `IsKColorable G 2`,
     proved exact (`twoColorDecide_eq_true_iff`).
   - **`deg2MaxIndSet` & `deg2MinVertexCover`:** exact polynomial-time algorithm solving Maximum
     Independent Set and Minimum Vertex Cover on all `Δ ≤ 2` graphs by leaf peeling and
     even/odd cycle alternation (`deg2MaxIndSet_optimal`, `deg2MinVertexCover_optimal`).
   - **`twoSATDecide`:** `O(n³)` implication-graph reachability solver deciding `2-SAT`
     (`twoSATDecide_eq_true_iff`), contrasting directly with `MAX-2SAT` NP-completeness.
-/

set_option autoImplicit false

namespace PNP.GJS76PlanarAndDegreeGraphCore

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.Fortune79

/-! ## Section 1: Finite Simple Graphs, Degree Measures, & Structural Predicates -/

/-- Canonical finite simple graph on vertex set `Fin n`, reusing `SimpleGraphSpec n`. -/
abbrev GJSGraph := SimpleGraphSpec

/-- Builds a finite simple graph on `Fin n` from an undirected list of `(Nat × Nat)` edge pairs,
automatically ignoring self-loops and symmetrizing every pair. -/
def graphFromEdges (n : Nat) (es : List (Nat × Nat)) : GJSGraph n where
  adj u v :=
    u.val ≠ v.val &&
      es.any (fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val))
  symm u v := by
    by_cases heq : u.val = v.val
    · simp [heq]
    · have hv : v.val ≠ u.val := fun h' => heq h'.symm
      simp only [ne_eq, heq, not_false_eq_true, decide_true, Bool.true_and, hv]
      have hfn :
          (fun e : Nat × Nat => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)) =
          (fun e : Nat × Nat => (e.1 == v.val && e.2 == u.val) || (e.1 == u.val && e.2 == v.val)) := by
        funext e
        exact Bool.or_comm _ _
      rw [hfn]
  irrefl u := by simp

/-- Degree of vertex `u` in `G`. -/
def deg {n : Nat} (G : GJSGraph n) (u : Fin n) : Nat :=
  (nbrs G u).length

/-- Maximum vertex degree over `Fin n` (returning `0` when `n = 0`). -/
def maxDeg {n : Nat} (G : GJSGraph n) : Nat :=
  (List.finRange n).foldl (fun acc u => max acc (deg G u)) 0

/-- Bounded maximum degree `Δ ≤ 2`. -/
abbrev DegAtMost2 {n : Nat} (G : GJSGraph n) : Prop :=
  HasMaxDeg G 2

/-- Bounded maximum degree `Δ ≤ 3`. -/
abbrev DegAtMost3 {n : Nat} (G : GJSGraph n) : Prop :=
  HasMaxDeg G 3

/-- Bounded maximum degree `Δ ≤ 4`. -/
abbrev DegAtMost4 {n : Nat} (G : GJSGraph n) : Prop :=
  HasMaxDeg G 4

/-- `NoK4 G` asserts that `G` contains no `4`-clique `K₄`. -/
def NoK4 {n : Nat} (G : GJSGraph n) : Prop :=
  ∀ a b c d : Fin n,
    G.adj a b = true → G.adj a c = true → G.adj a d = true →
    G.adj b c = true → G.adj b d = true → G.adj c d = true → False

/-- `G` is `K₃`-free (triangle-free). -/
def TriangleFree {n : Nat} (G : GJSGraph n) : Prop :=
  ∀ a b c : Fin n,
    G.adj a b = true → G.adj b c = true → G.adj a c = true → False

/-- `foldl` of `max` with initial bound `acc ≤ Δ` stays `≤ Δ` iff every element satisfies `f u ≤ Δ`. -/
private theorem foldl_max_le_iff {α : Type} (f : α → Nat) (Δ : Nat) :
    ∀ (xs : List α) (acc : Nat),
      acc ≤ Δ → (xs.foldl (fun a x => max a (f x)) acc ≤ Δ ↔ ∀ x ∈ xs, f x ≤ Δ)
  | [], acc, hacc => by simp [hacc]
  | y :: ys, acc, hacc => by
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro hfold
        have hmax : max acc (f y) ≤ Δ := by
          clear * - hfold
          have hmono : ∀ (l : List α) (b : Nat), b ≤ l.foldl (fun a x => max a (f x)) b := by
            intro l
            induction l with
            | nil => intro b; exact Nat.le_refl b
            | cons z zs ih =>
                intro b
                exact Nat.le_trans (Nat.le_max_left b (f z)) (ih _)
          exact Nat.le_trans (hmono ys (max acc (f y))) hfold
        have hy : f y ≤ Δ := Nat.le_trans (Nat.le_max_right acc (f y)) hmax
        exact ⟨hy, (foldl_max_le_iff f Δ ys (max acc (f y)) hmax).mp hfold⟩
      · rintro ⟨hy, hys⟩
        have hmax : max acc (f y) ≤ Δ := Nat.max_le.mpr ⟨hacc, hy⟩
        exact (foldl_max_le_iff f Δ ys (max acc (f y)) hmax).mpr hys

/-- `maxDeg G ≤ Δ` holds iff `HasMaxDeg G Δ`. -/
theorem maxDeg_le_iff {n : Nat} (G : GJSGraph n) (Δ : Nat) :
    maxDeg G ≤ Δ ↔ HasMaxDeg G Δ := by
  unfold maxDeg HasMaxDeg deg
  rw [foldl_max_le_iff (fun u => (nbrs G u).length) Δ (List.finRange n) 0 (Nat.zero_le Δ)]
  simp [List.mem_finRange]

/-- Computational `Bool` check for `HasMaxDeg G Δ`. -/
def hasMaxDegBool {n : Nat} (G : GJSGraph n) (Δ : Nat) : Bool :=
  (List.finRange n).all (fun u => decide (deg G u ≤ Δ))

/-- Exact reflection between `hasMaxDegBool G Δ = true` and `HasMaxDeg G Δ`. -/
theorem hasMaxDegBool_eq_true_iff {n : Nat} (G : GJSGraph n) (Δ : Nat) :
    hasMaxDegBool G Δ = true ↔ HasMaxDeg G Δ := by
  unfold hasMaxDegBool HasMaxDeg deg
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  exact ⟨fun h u => of_decide_eq_true (h u), fun h u => decide_eq_true (h u)⟩

/-- Decidability of `NoK4 G` on finite vertex sets. -/
def noK4Bool {n : Nat} (G : GJSGraph n) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      (List.finRange n).all fun c =>
        (List.finRange n).all fun d =>
          !(G.adj a b && G.adj a c && G.adj a d && G.adj b c && G.adj b d && G.adj c d)

/-- Exact reflection between `noK4Bool G = true` and `NoK4 G`. -/
theorem noK4Bool_eq_true_iff {n : Nat} (G : GJSGraph n) :
    noK4Bool G = true ↔ NoK4 G := by
  unfold noK4Bool NoK4
  simp only [List.all_eq_true, List.mem_finRange, Bool.not_eq_true', true_implies]
  constructor
  · intro h a b c d hab hac had hbc hbd hcd
    have := h a b c d
    simp [hab, hac, had, hbc, hbd, hcd] at this
  · intro h a b c d
    by_contra hfalse
    have ht : (G.adj a b && G.adj a c && G.adj a d && G.adj b c && G.adj b d && G.adj c d) = true := by
      cases hc : G.adj a b && G.adj a c && G.adj a d && G.adj b c && G.adj b d && G.adj c d <;>
        simp_all
    simp only [Bool.and_eq_true] at ht
    exact h a b c d ht.1.1.1.1.1 ht.1.1.1.1.2 ht.1.1.1.2 ht.1.1.2 ht.1.2 ht.2

/-- Edge-membership equivalence in `graphFromEdges`. -/
theorem graphFromEdges_adj_true {n : Nat} (es : List (Nat × Nat)) (u v : Fin n) :
    (graphFromEdges n es).adj u v = true ↔
      u ≠ v ∧ ∃ e ∈ es, (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) := by
  unfold graphFromEdges
  rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine and_congr ⟨fun h heq => h (congrArg Fin.val heq), fun h heq => h (Fin.ext heq)⟩ ?_
  refine exists_congr fun e => and_congr Iff.rfl ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-! ## Section 2: Combinatorial Integer & Rational Straight-Line Planar Embeddings -/

/-- Lattice point `(x, y) ∈ ℤ²` for combinatorial straight-line planar graph drawings. -/
structure GridPoint where
  -- Horizontal coordinate.
  x : Int
  -- Vertical coordinate.
  y : Int
  deriving DecidableEq, Repr

/-- Signed `2D` cross product `(b - a) × (c - a)`. Positive iff `(a, b, c)` turns left (CCW). -/
def orient2 (a b c : GridPoint) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- Returns `true` iff lattice point `c` lies on the closed straight segment `[a, b]`. -/
def onClosedSeg (a b c : GridPoint) : Bool :=
  decide (orient2 a b c = 0 ∧
    min a.x b.x ≤ c.x ∧ c.x ≤ max a.x b.x ∧
    min a.y b.y ≤ c.y ∧ c.y ≤ max a.y b.y)

/-- Returns `true` iff two rays starting from shared endpoint `s` toward `a` and `b` are collinear
in the same direction (positive dot product). -/
def segsOverlapAtShared (s a b : GridPoint) : Bool :=
  decide (orient2 s a b = 0 ∧
    0 < (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y))

/-- Returns `true` iff closed straight segments `[p₁, q₁]` and `[p₂, q₂]` (with distinct endpoint
labels) intersect anywhere in the plane (proper crossing or endpoint-on-segment). -/
def disjointSegsIntersect (p₁ q₁ p₂ q₂ : GridPoint) : Bool :=
  let boxOk :=
    decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y)
  if !boxOk then false
  else
    let d₁ := orient2 p₂ q₂ p₁
    let d₂ := orient2 p₂ q₂ q₁
    let d₃ := orient2 p₁ q₁ p₂
    let d₄ := orient2 p₁ q₁ q₂
    let proper :=
      decide (((d₁ > 0 ∧ d₂ < 0) ∨ (d₁ < 0 ∧ d₂ > 0)) ∧
        ((d₃ > 0 ∧ d₄ < 0) ∨ (d₃ < 0 ∧ d₄ > 0)))
    proper || onClosedSeg p₂ q₂ p₁ || onClosedSeg p₂ q₂ q₁ ||
      onClosedSeg p₁ q₁ p₂ || onClosedSeg p₁ q₁ q₂

/-- Tests whether two edges `e₁, e₂` intersect improperly under straight-line placement `pos`.
Shared-endpoint edges intersect improperly iff they overlap along the same ray; disjoint edges
intersect improperly iff their closed segments meet. -/
def edgesIntersect {n : Nat} (pos : Fin n → GridPoint) (e₁ e₂ : Fin n × Fin n) : Bool :=
  if e₁.1 == e₂.1 then segsOverlapAtShared (pos e₁.1) (pos e₁.2) (pos e₂.2)
  else if e₁.1 == e₂.2 then segsOverlapAtShared (pos e₁.1) (pos e₁.2) (pos e₂.1)
  else if e₁.2 == e₂.1 then segsOverlapAtShared (pos e₁.2) (pos e₁.1) (pos e₂.2)
  else if e₁.2 == e₂.2 then segsOverlapAtShared (pos e₁.2) (pos e₁.1) (pos e₂.1)
  else disjointSegsIntersect (pos e₁.1) (pos e₁.2) (pos e₂.1) (pos e₂.2)

/-- Enumerates all unordered distinct pairs `(x, y)` from a list `xs` (preserving earlier-before-later
order). -/
def allUnorderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ allUnorderedPairs xs

/-- Counts the number of improperly intersecting pairs among `orderedEdges G` under `pos`. -/
def crossingCount {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) : Nat :=
  ((allUnorderedPairs (orderedEdges G)).filter fun p => edgesIntersect pos p.1 p.2).length

/-- A `GridPoint` placement `pos` is a valid straight-line drawing of `G` when vertices occupy
distinct points and no vertex lies on the closed segment of a non-incident edge. -/
def ValidDrawing {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) : Prop :=
  (∀ u v : Fin n, u ≠ v → pos u ≠ pos v) ∧
    (∀ e ∈ orderedEdges G, ∀ w : Fin n,
      w ≠ e.1 → w ≠ e.2 → onClosedSeg (pos e.1) (pos e.2) (pos w) = false)

/-- Explicit combinatorial planar embedding predicate: `G` admits a valid straight-line lattice
drawing with zero edge crossings (`crossingCount G pos = 0`). -/
def PlanarEmbedding {n : Nat} (G : GJSGraph n) : Prop :=
  ∃ pos : Fin n → GridPoint, ValidDrawing G pos ∧ crossingCount G pos = 0

/-- Decidable `Bool` checker certifying both `ValidDrawing G pos` and `crossingCount G pos = 0`. -/
def drawingValidBool {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) : Bool :=
  (List.finRange n).all (fun u =>
    (List.finRange n).all fun v => u == v || pos u != pos v) &&
  (orderedEdges G).all (fun e =>
    (List.finRange n).all fun w =>
      w == e.1 || w == e.2 || !onClosedSeg (pos e.1) (pos e.2) (pos w)) &&
  (crossingCount G pos == 0)

/-- Certifying `drawingValidBool G pos = true` constructs `ValidDrawing G pos ∧ crossingCount G pos = 0`. -/
theorem validDrawing_of_drawingValidBool {n : Nat} (G : GJSGraph n)
    (pos : Fin n → GridPoint) (h : drawingValidBool G pos = true) :
    ValidDrawing G pos ∧ crossingCount G pos = 0 := by
  unfold drawingValidBool at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', true_implies] at h
  rcases h with ⟨⟨hinj, hvert⟩, hcross⟩
  refine ⟨⟨fun u v huv => ?_, fun e he w hw1 hw2 => ?_⟩, hcross⟩
  · rcases hinj u v with hEq | hne
    · exact False.elim (huv hEq)
    · exact hne
  · rcases hvert e he w with (h1 | h2) | hfalse
    · exact False.elim (hw1 h1)
    · exact False.elim (hw2 h2)
    · exact hfalse

/-- Derives `PlanarEmbedding G` directly from a kernel-checkable `drawingValidBool G pos = true`. -/
theorem planarEmbedding_of_drawingValidBool {n : Nat} (G : GJSGraph n)
    (pos : Fin n → GridPoint) (h : drawingValidBool G pos = true) :
    PlanarEmbedding G :=
  ⟨pos, validDrawing_of_drawingValidBool G pos h⟩

/-- Rational point `(x, y) ∈ ℚ²` used when geometric subdivisions normalize vectors before
clearing denominators to `GridPoint`. -/
structure RatPoint where
  -- Horizontal coordinate.
  x : Rat
  -- Vertical coordinate.
  y : Rat
  deriving DecidableEq, Repr

/-- Signed `2D` cross product over `ℚ`. -/
def ratOrient2 (a b c : RatPoint) : Rat :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- Returns `true` iff `c ∈ [a, b]` in `ℚ²`. -/
def ratOnClosedSeg (a b c : RatPoint) : Bool :=
  decide (ratOrient2 a b c = 0 ∧
    min a.x b.x ≤ c.x ∧ c.x ≤ max a.x b.x ∧
    min a.y b.y ≤ c.y ∧ c.y ≤ max a.y b.y)

/-- Returns `true` iff collinear rays from shared endpoint `s` point in the same direction in `ℚ²`. -/
def ratSegsOverlapAtShared (s a b : RatPoint) : Bool :=
  decide (ratOrient2 s a b = 0 ∧
    0 < (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y))

/-- Returns `true` iff disjoint-label segments `[p₁, q₁]` and `[p₂, q₂]` meet in `ℚ²`. -/
def ratDisjointSegsIntersect (p₁ q₁ p₂ q₂ : RatPoint) : Bool :=
  let boxOk :=
    decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y)
  if !boxOk then false
  else
    let d₁ := ratOrient2 p₂ q₂ p₁
    let d₂ := ratOrient2 p₂ q₂ q₁
    let d₃ := ratOrient2 p₁ q₁ p₂
    let d₄ := ratOrient2 p₁ q₁ q₂
    let proper :=
      decide (((d₁ > 0 ∧ d₂ < 0) ∨ (d₁ < 0 ∧ d₂ > 0)) ∧
        ((d₃ > 0 ∧ d₄ < 0) ∨ (d₃ < 0 ∧ d₄ > 0)))
    proper || ratOnClosedSeg p₂ q₂ p₁ || ratOnClosedSeg p₂ q₂ q₁ ||
      ratOnClosedSeg p₁ q₁ p₂ || ratOnClosedSeg p₁ q₁ q₂

/-- Rational edge intersection test corresponding to `edgesIntersect`. -/
def ratEdgesIntersect {n : Nat} (pos : Fin n → RatPoint) (e₁ e₂ : Fin n × Fin n) : Bool :=
  if e₁.1 == e₂.1 then ratSegsOverlapAtShared (pos e₁.1) (pos e₁.2) (pos e₂.2)
  else if e₁.1 == e₂.2 then ratSegsOverlapAtShared (pos e₁.1) (pos e₁.2) (pos e₂.1)
  else if e₁.2 == e₂.1 then ratSegsOverlapAtShared (pos e₁.2) (pos e₁.1) (pos e₂.2)
  else if e₁.2 == e₂.2 then ratSegsOverlapAtShared (pos e₁.2) (pos e₁.1) (pos e₂.1)
  else ratDisjointSegsIntersect (pos e₁.1) (pos e₁.2) (pos e₂.1) (pos e₂.2)

/-- Counts improperly intersecting edge pairs of `G` under rational placement `pos`. -/
def ratCrossingCount {n : Nat} (G : GJSGraph n) (pos : Fin n → RatPoint) : Nat :=
  ((allUnorderedPairs (orderedEdges G)).filter fun p => ratEdgesIntersect pos p.1 p.2).length

/-- Rational straight-line validity predicate matching `ValidDrawing`. -/
def ValidRatDrawing {n : Nat} (G : GJSGraph n) (pos : Fin n → RatPoint) : Prop :=
  (∀ u v : Fin n, u ≠ v → pos u ≠ pos v) ∧
    (∀ e ∈ orderedEdges G, ∀ w : Fin n,
      w ≠ e.1 → w ≠ e.2 → ratOnClosedSeg (pos e.1) (pos e.2) (pos w) = false)

/-- Product of denominators over a list of rational numbers (always `≥ 1`). -/
def ratCommonDenom (rs : List Rat) : Nat :=
  rs.foldl (fun acc r => acc * r.den) 1

/-- `ratCommonDenom` is always positive (`1 ≤ ratCommonDenom rs`) and divisible by every `r.den`. -/
theorem one_le_ratCommonDenom (rs : List Rat) : 1 ≤ ratCommonDenom rs := by
  unfold ratCommonDenom
  suffices h : ∀ (l : List Rat) (acc : Nat), 1 ≤ acc → 1 ≤ l.foldl (fun a r => a * r.den) acc from
    h rs 1 (by omega)
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons r tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih (acc * r.den) (Nat.mul_pos hacc r.den_nz.bot_lt)

/-- Every `r ∈ rs` has `r.den ∣ ratCommonDenom rs`. -/
theorem den_dvd_ratCommonDenom (rs : List Rat) {r : Rat} (hr : r ∈ rs) :
    r.den ∣ ratCommonDenom rs := by
  unfold ratCommonDenom
  have hdiv_acc : ∀ (l : List Rat) (acc : Nat) (d : Nat),
      d ∣ acc → d ∣ l.foldl (fun a q => a * q.den) acc := by
    intro l
    induction l with
    | nil => intro acc d hd; exact hd
    | cons q qs ih =>
        intro acc d hd
        simp only [List.foldl_cons]
        exact ih (acc * q.den) d (dvd_mul_of_dvd_left hd q.den)
  have hmem : ∀ (l : List Rat) (acc : Nat), r ∈ l →
      r.den ∣ l.foldl (fun a q => a * q.den) acc := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons q qs ih =>
        intro acc hm
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hdiv_acc qs (acc * r.den) r.den (dvd_mul_left r.den acc)
        · exact ih (acc * q.den) hm'
  exact hmem rs 1 hr

/-- Scales `r` by `D` to an exact integer when `r.den ∣ D`. -/
def scaleRatInt (D : Nat) (r : Rat) : Int :=
  r.num * Int.ofNat (D / r.den)

/-- When `r.den ∣ D`, `((scaleRatInt D r : Int) : Rat) = (D : Rat) * r`. -/
theorem scaleRatInt_coe {D : Nat} {r : Rat} (hdvd : r.den ∣ D) :
    ((scaleRatInt D r : Int) : Rat) = (D : Rat) * r := by
  unfold scaleRatInt
  have hmul : r.den * (D / r.den) = D := Nat.mul_div_cancel' hdvd
  have hden0 : (r.den : Rat) ≠ 0 := by exact_mod_cast r.den_nz
  have hrat : (r.num : Rat) = r * (r.den : Rat) := (div_eq_iff hden0).mp (Rat.num_div_den r)
  push_cast
  rw [hrat]
  have hD : ((D / r.den : Nat) : Rat) * (r.den : Rat) = (D : Rat) := by
    exact_mod_cast (by rw [Nat.mul_comm, hmul] : (D / r.den) * r.den = D)
  calc
    r * (r.den : Rat) * ((D / r.den : Nat) : Rat)
        = r * (((D / r.den : Nat) : Rat) * (r.den : Rat)) := by ring
    _ = (D : Rat) * r := by rw [hD, mul_comm]

/-- Clears common denominators across `pos : Fin n → RatPoint`, producing `Fin n → GridPoint`. -/
def ratToGridPos {n : Nat} (pos : Fin n → RatPoint) : Nat × (Fin n → GridPoint) :=
  let coords : List Rat := (List.finRange n).flatMap fun v => [(pos v).x, (pos v).y]
  let D := ratCommonDenom coords
  (D, fun v => ⟨scaleRatInt D (pos v).x, scaleRatInt D (pos v).y⟩)

/-- Scaling rational points by `D > 0` scales `orient2` by `(D : Rat)^2` and preserves all
crossing/segment Boolean predicates, yielding a valid crossing-free `ratToGridPos` drawing. -/
theorem ratToGridPos_validDrawing {n : Nat} (G : GJSGraph n)
    (pos : Fin n → RatPoint) (hval : ValidRatDrawing G pos) (hzero : ratCrossingCount G pos = 0) :
    ValidDrawing G (ratToGridPos pos).2 ∧ crossingCount G (ratToGridPos pos).2 = 0 := by
  let coords : List Rat := (List.finRange n).flatMap fun v => [(pos v).x, (pos v).y]
  let D := ratCommonDenom coords
  let posZ : Fin n → GridPoint := fun v => ⟨scaleRatInt D (pos v).x, scaleRatInt D (pos v).y⟩
  change ValidDrawing G posZ ∧ crossingCount G posZ = 0
  have hDpos : 0 < (D : Rat) := by
    exact_mod_cast one_le_ratCommonDenom coords
  have hDx : ∀ v : Fin n, ((posZ v).x : Rat) = (D : Rat) * (pos v).x := fun v => by
    apply scaleRatInt_coe
    apply den_dvd_ratCommonDenom
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩
  have hDy : ∀ v : Fin n, ((posZ v).y : Rat) = (D : Rat) * (pos v).y := fun v => by
    apply scaleRatInt_coe
    apply den_dvd_ratCommonDenom
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩
  have horient : ∀ a b c : Fin n,
      ((orient2 (posZ a) (posZ b) (posZ c) : Int) : Rat) =
        (D : Rat) * (D : Rat) * ratOrient2 (pos a) (pos b) (pos c) := by
    intro a b c
    unfold orient2 ratOrient2
    push_cast
    rw [hDx a, hDx b, hDx c, hDy a, hDy b, hDy c]
    ring
  have hD2pos : 0 < (D : Rat) * (D : Rat) := mul_pos hDpos hDpos
  have hle_iff : ∀ u v : Rat, ∀ uZ vZ : Int,
      (uZ : Rat) = (D : Rat) * u → (vZ : Rat) = (D : Rat) * v → (uZ ≤ vZ ↔ u ≤ v) := by
    intro u v uZ vZ hu hv
    have hrat : (uZ : Rat) ≤ (vZ : Rat) ↔ uZ ≤ vZ := by exact_mod_cast Iff.rfl
    rw [← hrat, hu, hv]
    exact ⟨fun h => le_of_mul_le_mul_left h hDpos,
      fun h => mul_le_mul_of_nonneg_left h hDpos.le⟩
  have honSeg_eq : ∀ a b c : Fin n,
      onClosedSeg (posZ a) (posZ b) (posZ c) = ratOnClosedSeg (pos a) (pos b) (pos c) := by
    intro a b c
    unfold onClosedSeg ratOnClosedSeg
    apply Bool.eq_iff_iff.mpr
    have ho : orient2 (posZ a) (posZ b) (posZ c) = 0 ↔ ratOrient2 (pos a) (pos b) (pos c) = 0 := by
      have h1 : ((orient2 (posZ a) (posZ b) (posZ c) : Int) : Rat) = 0 ↔
          orient2 (posZ a) (posZ b) (posZ c) = 0 := by exact_mod_cast Iff.rfl
      rw [← h1, horient a b c, mul_eq_zero]
      have hne : (D : Rat) * (D : Rat) ≠ 0 := ne_of_gt hD2pos
      simp [hne]
    have hxmin : min (posZ a).x (posZ b).x ≤ (posZ c).x ↔ min (pos a).x (pos b).x ≤ (pos c).x := by
      simp only [min_le_iff]
      rw [hle_iff _ _ _ _ (hDx a) (hDx c), hle_iff _ _ _ _ (hDx b) (hDx c)]
    have hxmax : (posZ c).x ≤ max (posZ a).x (posZ b).x ↔ (pos c).x ≤ max (pos a).x (pos b).x := by
      simp only [le_max_iff]
      rw [hle_iff _ _ _ _ (hDx c) (hDx a), hle_iff _ _ _ _ (hDx c) (hDx b)]
    have hymin : min (posZ a).y (posZ b).y ≤ (posZ c).y ↔ min (pos a).y (pos b).y ≤ (pos c).y := by
      simp only [min_le_iff]
      rw [hle_iff _ _ _ _ (hDy a) (hDy c), hle_iff _ _ _ _ (hDy b) (hDy c)]
    have hymax : (posZ c).y ≤ max (posZ a).y (posZ b).y ↔ (pos c).y ≤ max (pos a).y (pos b).y := by
      simp only [le_max_iff]
      rw [hle_iff _ _ _ _ (hDy c) (hDy a), hle_iff _ _ _ _ (hDy c) (hDy b)]
    simp only [decide_eq_true_eq, ho, hxmin, hxmax, hymin, hymax]
  have hoverlap_eq : ∀ s a b : Fin n,
      segsOverlapAtShared (posZ s) (posZ a) (posZ b) =
        ratSegsOverlapAtShared (pos s) (pos a) (pos b) := by
    intro s a b
    unfold segsOverlapAtShared ratSegsOverlapAtShared
    apply Bool.eq_iff_iff.mpr
    have ho : orient2 (posZ s) (posZ a) (posZ b) = 0 ↔ ratOrient2 (pos s) (pos a) (pos b) = 0 := by
      have h1 : ((orient2 (posZ s) (posZ a) (posZ b) : Int) : Rat) = 0 ↔
          orient2 (posZ s) (posZ a) (posZ b) = 0 := by exact_mod_cast Iff.rfl
      rw [← h1, horient s a b, mul_eq_zero]
      simp [ne_of_gt hD2pos]
    have hdot_coe : (((((posZ a).x - (posZ s).x) * ((posZ b).x - (posZ s).x) +
        ((posZ a).y - (posZ s).y) * ((posZ b).y - (posZ s).y)) : Int) : Rat) =
        (D : Rat) * (D : Rat) *
          (((pos a).x - (pos s).x) * ((pos b).x - (pos s).x) +
           ((pos a).y - (pos s).y) * ((pos b).y - (pos s).y)) := by
      push_cast; rw [hDx s, hDx a, hDx b, hDy s, hDy a, hDy b]; ring
    have hdot : 0 < ((posZ a).x - (posZ s).x) * ((posZ b).x - (posZ s).x) +
        ((posZ a).y - (posZ s).y) * ((posZ b).y - (posZ s).y) ↔
        0 < ((pos a).x - (pos s).x) * ((pos b).x - (pos s).x) +
          ((pos a).y - (pos s).y) * ((pos b).y - (pos s).y) := by
      have h1 : (0 : Rat) < (((((posZ a).x - (posZ s).x) * ((posZ b).x - (posZ s).x) +
          ((posZ a).y - (posZ s).y) * ((posZ b).y - (posZ s).y)) : Int) : Rat) ↔
          0 < ((posZ a).x - (posZ s).x) * ((posZ b).x - (posZ s).x) +
            ((posZ a).y - (posZ s).y) * ((posZ b).y - (posZ s).y) := by exact_mod_cast Iff.rfl
      rw [← h1, hdot_coe, mul_pos_iff_of_pos_left hD2pos]
    simp only [decide_eq_true_eq, ho, hdot]
  have hdisj_eq : ∀ p₁ q₁ p₂ q₂ : Fin n,
      disjointSegsIntersect (posZ p₁) (posZ q₁) (posZ p₂) (posZ q₂) =
        ratDisjointSegsIntersect (pos p₁) (pos q₁) (pos p₂) (pos q₂) := by
    intro p₁ q₁ p₂ q₂
    unfold disjointSegsIntersect ratDisjointSegsIntersect
    have hbox :
        (min (posZ p₁).x (posZ q₁).x ≤ max (posZ p₂).x (posZ q₂).x ∧
          min (posZ p₂).x (posZ q₂).x ≤ max (posZ p₁).x (posZ q₁).x ∧
          min (posZ p₁).y (posZ q₁).y ≤ max (posZ p₂).y (posZ q₂).y ∧
          min (posZ p₂).y (posZ q₂).y ≤ max (posZ p₁).y (posZ q₁).y) ↔
        (min (pos p₁).x (pos q₁).x ≤ max (pos p₂).x (pos q₂).x ∧
          min (pos p₂).x (pos q₂).x ≤ max (pos p₁).x (pos q₁).x ∧
          min (pos p₁).y (pos q₁).y ≤ max (pos p₂).y (pos q₂).y ∧
          min (pos p₂).y (pos q₂).y ≤ max (pos p₁).y (pos q₁).y) := by
      have hm1 : min (posZ p₁).x (posZ q₁).x ≤ max (posZ p₂).x (posZ q₂).x ↔
          min (pos p₁).x (pos q₁).x ≤ max (pos p₂).x (pos q₂).x := by
        simp only [min_le_iff, le_max_iff]
        rw [hle_iff _ _ _ _ (hDx p₁) (hDx p₂), hle_iff _ _ _ _ (hDx p₁) (hDx q₂),
            hle_iff _ _ _ _ (hDx q₁) (hDx p₂), hle_iff _ _ _ _ (hDx q₁) (hDx q₂)]
      have hm2 : min (posZ p₂).x (posZ q₂).x ≤ max (posZ p₁).x (posZ q₁).x ↔
          min (pos p₂).x (pos q₂).x ≤ max (pos p₁).x (pos q₁).x := by
        simp only [min_le_iff, le_max_iff]
        rw [hle_iff _ _ _ _ (hDx p₂) (hDx p₁), hle_iff _ _ _ _ (hDx p₂) (hDx q₁),
            hle_iff _ _ _ _ (hDx q₂) (hDx p₁), hle_iff _ _ _ _ (hDx q₂) (hDx q₁)]
      have hm3 : min (posZ p₁).y (posZ q₁).y ≤ max (posZ p₂).y (posZ q₂).y ↔
          min (pos p₁).y (pos q₁).y ≤ max (pos p₂).y (pos q₂).y := by
        simp only [min_le_iff, le_max_iff]
        rw [hle_iff _ _ _ _ (hDy p₁) (hDy p₂), hle_iff _ _ _ _ (hDy p₁) (hDy q₂),
            hle_iff _ _ _ _ (hDy q₁) (hDy p₂), hle_iff _ _ _ _ (hDy q₁) (hDy q₂)]
      have hm4 : min (posZ p₂).y (posZ q₂).y ≤ max (posZ p₁).y (posZ q₁).y ↔
          min (pos p₂).y (pos q₂).y ≤ max (pos p₁).y (pos q₁).y := by
        simp only [min_le_iff, le_max_iff]
        rw [hle_iff _ _ _ _ (hDy p₂) (hDy p₁), hle_iff _ _ _ _ (hDy p₂) (hDy q₁),
            hle_iff _ _ _ _ (hDy q₂) (hDy p₁), hle_iff _ _ _ _ (hDy q₂) (hDy q₁)]
      exact and_congr hm1 (and_congr hm2 (and_congr hm3 hm4))
    have hsgn_pos : ∀ a b c : Fin n,
        orient2 (posZ a) (posZ b) (posZ c) > 0 ↔ ratOrient2 (pos a) (pos b) (pos c) > 0 := by
      intro a b c
      have h1 : (0 : Rat) < ((orient2 (posZ a) (posZ b) (posZ c) : Int) : Rat) ↔
          orient2 (posZ a) (posZ b) (posZ c) > 0 := by exact_mod_cast Iff.rfl
      rw [← h1, horient a b c]
      exact mul_pos_iff_of_pos_left hD2pos
    have hsgn_neg : ∀ a b c : Fin n,
        orient2 (posZ a) (posZ b) (posZ c) < 0 ↔ ratOrient2 (pos a) (pos b) (pos c) < 0 := by
      intro a b c
      have h1 : ((orient2 (posZ a) (posZ b) (posZ c) : Int) : Rat) < 0 ↔
          orient2 (posZ a) (posZ b) (posZ c) < 0 := by exact_mod_cast Iff.rfl
      rw [← h1, horient a b c]
      exact ⟨fun h => by by_contra hle; exact absurd (mul_nonneg hD2pos.le (le_of_not_gt hle)) (not_le_of_gt h),
        fun h => mul_neg_of_pos_of_neg hD2pos h⟩
    have hbox_b :
        decide (min (posZ p₁).x (posZ q₁).x ≤ max (posZ p₂).x (posZ q₂).x ∧
          min (posZ p₂).x (posZ q₂).x ≤ max (posZ p₁).x (posZ q₁).x ∧
          min (posZ p₁).y (posZ q₁).y ≤ max (posZ p₂).y (posZ q₂).y ∧
          min (posZ p₂).y (posZ q₂).y ≤ max (posZ p₁).y (posZ q₁).y) =
        decide (min (pos p₁).x (pos q₁).x ≤ max (pos p₂).x (pos q₂).x ∧
          min (pos p₂).x (pos q₂).x ≤ max (pos p₁).x (pos q₁).x ∧
          min (pos p₁).y (pos q₁).y ≤ max (pos p₂).y (pos q₂).y ∧
          min (pos p₂).y (pos q₂).y ≤ max (pos p₁).y (pos q₁).y) :=
      Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hbox)
    rw [hbox_b]
    cases decide (min (pos p₁).x (pos q₁).x ≤ max (pos p₂).x (pos q₂).x ∧
      min (pos p₂).x (pos q₂).x ≤ max (pos p₁).x (pos q₁).x ∧
      min (pos p₁).y (pos q₁).y ≤ max (pos p₂).y (pos q₂).y ∧
      min (pos p₂).y (pos q₂).y ≤ max (pos p₁).y (pos q₁).y)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        honSeg_eq p₂ q₂ p₁, honSeg_eq p₂ q₂ q₁, honSeg_eq p₁ q₁ p₂, honSeg_eq p₁ q₁ q₂]
      have hprop :
          decide (((orient2 (posZ p₂) (posZ q₂) (posZ p₁) > 0 ∧
            orient2 (posZ p₂) (posZ q₂) (posZ q₁) < 0) ∨
            (orient2 (posZ p₂) (posZ q₂) (posZ p₁) < 0 ∧
            orient2 (posZ p₂) (posZ q₂) (posZ q₁) > 0)) ∧
            ((orient2 (posZ p₁) (posZ q₁) (posZ p₂) > 0 ∧
            orient2 (posZ p₁) (posZ q₁) (posZ q₂) < 0) ∨
            (orient2 (posZ p₁) (posZ q₁) (posZ p₂) < 0 ∧
            orient2 (posZ p₁) (posZ q₁) (posZ q₂) > 0))) =
          decide (((ratOrient2 (pos p₂) (pos q₂) (pos p₁) > 0 ∧
            ratOrient2 (pos p₂) (pos q₂) (pos q₁) < 0) ∨
            (ratOrient2 (pos p₂) (pos q₂) (pos p₁) < 0 ∧
            ratOrient2 (pos p₂) (pos q₂) (pos q₁) > 0)) ∧
            ((ratOrient2 (pos p₁) (pos q₁) (pos p₂) > 0 ∧
            ratOrient2 (pos p₁) (pos q₁) (pos q₂) < 0) ∨
            (ratOrient2 (pos p₁) (pos q₁) (pos p₂) < 0 ∧
            ratOrient2 (pos p₁) (pos q₁) (pos q₂) > 0))) :=
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hsgn_pos, hsgn_neg])
      rw [hprop]
  have hedge_eq : ∀ e₁ e₂ : Fin n × Fin n,
      edgesIntersect posZ e₁ e₂ = ratEdgesIntersect pos e₁ e₂ := by
    intro e₁ e₂
    unfold edgesIntersect ratEdgesIntersect
    split_ifs <;> simp [hoverlap_eq, hdisj_eq]
  refine ⟨⟨fun u v huv heq => ?_, fun e he w hw1 hw2 => ?_⟩, ?_⟩
  · apply hval.1 u v huv
    have hpx : (pos u).x = (pos v).x := by
      have hx : ((posZ u).x : Rat) = ((posZ v).x : Rat) := by rw [heq]
      rw [hDx u, hDx v] at hx
      exact mul_left_cancel₀ (ne_of_gt hDpos) hx
    have hpy : (pos u).y = (pos v).y := by
      have hy : ((posZ u).y : Rat) = ((posZ v).y : Rat) := by rw [heq]
      rw [hDy u, hDy v] at hy
      exact mul_left_cancel₀ (ne_of_gt hDpos) hy
    cases pu : pos u; cases pv : pos v
    simp only [pu, pv] at hpx hpy
    subst hpx hpy; rfl
  · rw [honSeg_eq e.1 e.2 w]
    exact hval.2 e he w hw1 hw2
  · unfold crossingCount
    unfold ratCrossingCount at hzero
    have hfilt : (allUnorderedPairs (orderedEdges G)).filter (fun p => edgesIntersect posZ p.1 p.2) =
        (allUnorderedPairs (orderedEdges G)).filter (fun p => ratEdgesIntersect pos p.1 p.2) := by
      congr 1; ext p; exact hedge_eq p.1 p.2
    rw [hfilt, hzero]

/-- Scaling rational points by `D > 0` yields `PlanarEmbedding G`. -/
theorem planarEmbedding_of_ratDrawing {n : Nat} (G : GJSGraph n)
    (pos : Fin n → RatPoint) (hval : ValidRatDrawing G pos) (hzero : ratCrossingCount G pos = 0) :
    PlanarEmbedding G :=
  ⟨(ratToGridPos pos).2, ratToGridPos_validDrawing G pos hval hzero⟩

/-! ## Section 3: GJS Decision Problems, Prefix-Free Codecs, & `NP` Verifiers -/

/-- Number of edges of `G` cut by bipartition `f : Fin n → Bool`. -/
def cutSize {n : Nat} (G : GJSGraph n) (f : Fin n → Bool) : Nat :=
  ((orderedEdges G).filter fun e => f e.1 != f e.2).length

/-- `HasSimpleMaxCut G k` holds iff `G` admits a bipartition cutting at least `k` edges. -/
def HasSimpleMaxCut {n : Nat} (G : GJSGraph n) (k : Nat) : Prop :=
  ∃ f : Fin n → Bool, k ≤ cutSize G f

/-- Boolean literal over variables `Fin n` (`neg = true` denotes negated literal). -/
structure GJS2Lit (n : Nat) where
  -- Variable index in `Fin n`.
  var : Fin n
  -- Negation polarity flag (`false` for positive, `true` for negated).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluates a literal `ℓ` under assignment `a : Fin n → Bool`. -/
def evalGJS2Lit {n : Nat} (a : Fin n → Bool) (ℓ : GJS2Lit n) : Bool :=
  if ℓ.neg then !(a ℓ.var) else a ℓ.var

/-- Negation of a `GJS2Lit n`. -/
def negGJS2Lit {n : Nat} (ℓ : GJS2Lit n) : GJS2Lit n :=
  ⟨ℓ.var, !ℓ.neg⟩

/-- Evaluating `negGJS2Lit` negates `evalGJS2Lit`. -/
@[simp] theorem evalGJS2Lit_neg {n : Nat} (a : Fin n → Bool) (ℓ : GJS2Lit n) :
    evalGJS2Lit a (negGJS2Lit ℓ) = !(evalGJS2Lit a ℓ) := by
  cases hneg : ℓ.neg <;> simp [evalGJS2Lit, negGJS2Lit, hneg]

/-- A `2-CNF` clause `(ℓ₁ ∨ ℓ₂)` over `Fin n`. -/
abbrev GJS2Clause (n : Nat) := GJS2Lit n × GJS2Lit n

/-- Evaluates a `2-CNF` clause `(ℓ₁ ∨ ℓ₂)`. -/
def evalGJS2Clause {n : Nat} (a : Fin n → Bool) (c : GJS2Clause n) : Bool :=
  evalGJS2Lit a c.1 || evalGJS2Lit a c.2

/-- A `2-SAT` / `MAX-2SAT` formula over `Fin n`. -/
abbrev GJS2SAT (n : Nat) := List (GJS2Clause n)

/-- Counts satisfied clauses of `φ : GJS2SAT n` under assignment `a`. -/
def sat2Count {n : Nat} (φ : GJS2SAT n) (a : Fin n → Bool) : Nat :=
  (φ.filter (evalGJS2Clause a)).length

/-- `HasMax2SAT φ k` holds iff some truth assignment satisfies at least `k` clauses of `φ`. -/
def HasMax2SAT {n : Nat} (φ : GJS2SAT n) (k : Nat) : Prop :=
  ∃ a : Fin n → Bool, k ≤ sat2Count φ a

/-- Decision `2-SAT`: all clauses of `φ` are simultaneously satisfied. -/
def IsSat2SAT {n : Nat} (φ : GJS2SAT n) : Prop :=
  ∃ a : Fin n → Bool, ∀ c ∈ φ, evalGJS2Clause a c = true

/-- `IsSat2SAT φ` holds iff `HasMax2SAT φ φ.length`. -/
theorem isSat2SAT_iff_hasMax2SAT {n : Nat} (φ : GJS2SAT n) :
    IsSat2SAT φ ↔ HasMax2SAT φ φ.length := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    unfold sat2Count
    have hfilt : φ.filter (evalGJS2Clause a) = φ := List.filter_eq_self.mpr ha
    rw [hfilt]
  · rintro ⟨a, ha⟩
    refine ⟨a, fun c hc => ?_⟩
    unfold sat2Count at ha
    by_contra hnot
    have hlen : (φ.filter (evalGJS2Clause a)).length < φ.length := by
      have := List.length_filter_lt_length_iff_exists (p := evalGJS2Clause a) (l := φ)
      exact this.mpr ⟨c, hc, by simp [hnot]⟩
    omega

/-- A `3-CNF` clause `(ℓ₁ ∨ ℓ₂ ∨ ℓ₃)` over `Fin n`. -/
abbrev GJS3Clause (n : Nat) := GJS2Lit n × GJS2Lit n × GJS2Lit n

/-- Evaluates a `3-CNF` clause `(ℓ₁ ∨ ℓ₂ ∨ ℓ₃)`. -/
def evalGJS3Clause {n : Nat} (a : Fin n → Bool) (c : GJS3Clause n) : Bool :=
  evalGJS2Lit a c.1 || evalGJS2Lit a c.2.1 || evalGJS2Lit a c.2.2

/-- A `3-SAT` instance over `Fin n`. -/
abbrev GJS3SAT (n : Nat) := List (GJS3Clause n)

/-- Satisfiability of a `3-SAT` formula `φ : GJS3SAT n`. -/
def IsSat3SAT {n : Nat} (φ : GJS3SAT n) : Prop :=
  ∃ a : Fin n → Bool, ∀ c ∈ φ, evalGJS3Clause a c = true

/-- Prefix-free encoding of a `Nat × Nat` edge pair using `Fortune79.encNat`. -/
def encNatPair (p : Nat × Nat) : Word :=
  encNat p.1 ++ encNat p.2

/-- Prefix-free decoder of a `Nat × Nat` edge pair. -/
def decNatPair (w : Word) : Option ((Nat × Nat) × Word) :=
  match decNat w with
  | some (a, r₁) =>
      match decNat r₁ with
      | some (b, r₂) => some ((a, b), r₂)
      | none => none
  | none => none

/-- Round-trip identity for `encNatPair` / `decNatPair`. -/
theorem decNatPair_encNatPair_append (p : Nat × Nat) (rest : Word) :
    decNatPair (encNatPair p ++ rest) = some (p, rest) := by
  simp [encNatPair, decNatPair, List.append_assoc, decNat_encNat_append]

/-- Prefix-free encoding of `(n, G)` via vertex count `n` and its `orderedEdges G` list. -/
def encGraph {n : Nat} (G : GJSGraph n) : Word :=
  encNat n ++ encList encNatPair ((orderedEdges G).map fun e => (e.1.val, e.2.val))

/-- Prefix-free decoding of `(n, edges)` back into `(n, graphFromEdges n edges)`. -/
def decGraphWithRest (w : Word) : Option ((Σ n : Nat, GJSGraph n) × Word) :=
  match decNat w with
  | some (n, r₁) =>
      match decList decNatPair r₁ with
      | some (es, r₂) =>
          if es.all (fun e => decide (e.1 < e.2 ∧ e.2 < n)) then
            some (⟨n, graphFromEdges n es⟩, r₂)
          else none
      | none => none
  | none => none

/-- Prefix-free encoding of a parameterized graph decision instance `(n, G, k)`. -/
def encGraphParam {n : Nat} (G : GJSGraph n) (k : Nat) : Word :=
  encGraph G ++ encNat k

/-- Prefix-free decoding of `(n, G, k)` requiring complete consumption of input bits. -/
def decGraphParam (w : Word) : Option ((Σ n : Nat, GJSGraph n) × Nat) :=
  match decGraphWithRest w with
  | some (sg, r₁) =>
      match decNat r₁ with
      | some (k, []) => some (sg, k)
      | _ => none
  | none => none

/-- Exact decoding of `encGraph` requires confirming `graphFromEdges n (orderedEdges G) = G`.
First prove `graphFromEdges` recovers `G` when given `(orderedEdges G).map ...`. -/
theorem graphFromEdges_orderedEdges_eq {n : Nat} (G : GJSGraph n) :
    graphFromEdges n ((orderedEdges G).map fun e => (e.1.val, e.2.val)) = G := by
  have mk_eq : ∀ {a₁ a₂ : Fin n → Fin n → Bool}
      {s₁ : ∀ u v, a₁ u v = a₁ v u} {i₁ : ∀ u, a₁ u u = false}
      {s₂ : ∀ u v, a₂ u v = a₂ v u} {i₂ : ∀ u, a₂ u u = false},
      a₁ = a₂ → (⟨a₁, s₁, i₁⟩ : SimpleGraphSpec n) = ⟨a₂, s₂, i₂⟩ := by
    rintro a _ s₁ i₁ s₂ i₂ rfl; rfl
  have hadj : (graphFromEdges n ((orderedEdges G).map fun e => (e.1.val, e.2.val))).adj = G.adj := by
    funext u v
    apply Bool.eq_iff_iff.mpr
    simp only [graphFromEdges, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_map, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hne, p, ⟨⟨x, y⟩, hmem, hpeq⟩, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · cases hpeq
        have hxu : x = u := Fin.ext hx
        have hyv : y = v := Fin.ext hy
        subst hxu; subst hyv
        exact ((mem_orderedEdges_iff G x y).mp hmem).2
      · cases hpeq
        have hxv : x = v := Fin.ext hx
        have hyu : y = u := Fin.ext hy
        subst hxv; subst hyu
        rw [G.symm]
        exact ((mem_orderedEdges_iff G x y).mp hmem).2
    · intro hadj
      have hne : u.val ≠ v.val := by
        intro heq
        have huv : u = v := Fin.ext heq
        subst huv
        rw [G.irrefl] at hadj
        cases hadj
      refine ⟨hne, ?_⟩
      rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
      · exact ⟨(u.val, v.val), ⟨(u, v), (mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩, rfl⟩,
          Or.inl ⟨rfl, rfl⟩⟩
      · exact False.elim (hne heq)
      · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
        exact ⟨(v.val, u.val), ⟨(v, u), (mem_orderedEdges_iff G v u).mpr ⟨hgt, hadj'⟩, rfl⟩,
          Or.inr ⟨rfl, rfl⟩⟩
  cases G with
  | mk adj symm irrefl =>
      unfold graphFromEdges at hadj ⊢
      exact mk_eq hadj

/-- Round-trip identity for `encGraph` / `decGraphWithRest`. -/
theorem decGraphWithRest_encGraph {n : Nat} (G : GJSGraph n) (rest : Word) :
    decGraphWithRest (encGraph G ++ rest) = some (⟨n, G⟩, rest) := by
  unfold decGraphWithRest encGraph
  rw [List.append_assoc, decNat_encNat_append]
  dsimp only
  rw [decList_encList_append encNatPair decNatPair decNatPair_encNatPair_append]
  dsimp only
  have hall : ((orderedEdges G).map fun e => (e.1.val, e.2.val)).all
      (fun e => decide (e.1 < e.2 ∧ e.2 < n)) = true := by
    rw [List.all_eq_true]
    rintro ⟨a, b⟩ hmem
    rcases List.mem_map.mp hmem with ⟨⟨u, v⟩, huv, hpair⟩
    cases hpair
    have hlt := ((mem_orderedEdges_iff G u v).mp huv).1
    simp [hlt, v.isLt]
  rw [hall]
  simp only [↓reduceIte, graphFromEdges_orderedEdges_eq]

/-- Round-trip identity for `encGraphParam` / `decGraphParam`. -/
theorem decGraphParam_encGraphParam {n : Nat} (G : GJSGraph n) (k : Nat) :
    decGraphParam (encGraphParam G k) = some (⟨n, G⟩, k) := by
  unfold decGraphParam encGraphParam
  rw [decGraphWithRest_encGraph]
  dsimp only
  have hk := decNat_encNat_append k []
  simp only [List.append_nil] at hk
  rw [hk]

/-- Lower bound on `(encGraph G).length`: always exceeds both `n` and `edgeCount G`. -/
theorem encGraph_length_bounds {n : Nat} (G : GJSGraph n) :
    n + 1 ≤ (encGraph G).length ∧ edgeCount G + 1 ≤ (encGraph G).length := by
  unfold encGraph edgeCount
  rw [List.length_append, encNat_length, encList, List.length_append, encNat_length,
    List.length_map]
  constructor <;> omega

/-- Upper bound on `(encGraph G).length`: quadratic-in-`(n + edgeCount G)` bit-length. -/
theorem encGraph_length_le {n : Nat} (G : GJSGraph n) :
    (encGraph G).length ≤ n + 1 + (edgeCount G + 1) + edgeCount G * (2 * n + 2) := by
  unfold encGraph edgeCount encList
  rw [List.length_append, encNat_length, List.length_append, encNat_length, List.length_map]
  suffices hflat :
      (((orderedEdges G).map fun e => (e.1.val, e.2.val)).flatMap encNatPair).length ≤
        (orderedEdges G).length * (2 * n + 2) by
    omega
  have hall : ∀ p ∈ ((orderedEdges G).map fun e => (e.1.val, e.2.val)),
      (encNatPair p).length ≤ 2 * n + 2 := by
    rintro ⟨a, b⟩ hmem
    rcases List.mem_map.mp hmem with ⟨e, _, heq⟩
    cases heq
    unfold encNatPair
    rw [List.length_append, encNat_length, encNat_length]
    have ha := e.1.isLt
    have hb := e.2.isLt
    omega
  have hsum : ∀ (f : Nat × Nat → Word) (xs : List (Nat × Nat)) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
    intro f xs B hB
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hx := hB x List.mem_cons_self
        have hxs := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
        rw [Nat.succ_mul]
        omega
  calc
    (((orderedEdges G).map fun e => (e.1.val, e.2.val)).flatMap encNatPair).length
        ≤ ((orderedEdges G).map fun e => (e.1.val, e.2.val)).length * (2 * n + 2) :=
          hsum encNatPair _ (2 * n + 2) hall
    _ = (orderedEdges G).length * (2 * n + 2) := by rw [List.length_map]

/-- Prefix-free encoding of a `GJS2Lit n`. -/
def encGJS2Lit {n : Nat} (ℓ : GJS2Lit n) : Word :=
  ℓ.neg :: encNat ℓ.var.val

/-- Prefix-free encoding of a `GJS2Clause n`. -/
def encGJS2Clause {n : Nat} (c : GJS2Clause n) : Word :=
  encGJS2Lit c.1 ++ encGJS2Lit c.2

/-- Prefix-free encoding of a `GJS3Clause n`. -/
def encGJS3Clause {n : Nat} (c : GJS3Clause n) : Word :=
  encGJS2Lit c.1 ++ encGJS2Lit c.2.1 ++ encGJS2Lit c.2.2

/-- Prefix-free encoding of `(n, φ : GJS2SAT n)` into `Word`. -/
def enc2SAT {n : Nat} (φ : GJS2SAT n) : Word :=
  encNat n ++ encList encGJS2Clause φ

/-- Prefix-free encoding of `(n, φ : GJS2SAT n, k)` (`MAX-2SAT` instance) into `Word`. -/
def encMax2SAT {n : Nat} (φ : GJS2SAT n) (k : Nat) : Word :=
  enc2SAT φ ++ encNat k

/-- Prefix-free encoding of `(n, φ : GJS3SAT n)` (`3-SAT` instance) into `Word`. -/
def enc3SAT {n : Nat} (φ : GJS3SAT n) : Word :=
  encNat n ++ encList encGJS3Clause φ

/-- Decodes a `Nat × Bool` literal pair `(var, neg)`. -/
def decRawLit : Word → Option ((Nat × Bool) × Word)
  | [] => none
  | neg :: rest =>
      match decNat rest with
      | some (v, r) => some ((v, neg), r)
      | none => none

/-- Round-trip identity for `encGJS2Lit` / `decRawLit`. -/
theorem decRawLit_encGJS2Lit_append {n : Nat} (ℓ : GJS2Lit n) (rest : Word) :
    decRawLit (encGJS2Lit ℓ ++ rest) = some ((ℓ.var.val, ℓ.neg), rest) := by
  simp [encGJS2Lit, decRawLit, decNat_encNat_append]

/-- Decodes a raw `2-CNF` clause pair. -/
def decRaw2Clause (w : Word) : Option (((Nat × Bool) × (Nat × Bool)) × Word) :=
  match decRawLit w with
  | some (l₁, r₁) =>
      match decRawLit r₁ with
      | some (l₂, r₂) => some ((l₁, l₂), r₂)
      | none => none
  | none => none

/-- Round-trip identity for `encGJS2Clause` / `decRaw2Clause`. -/
theorem decRaw2Clause_encGJS2Clause_append {n : Nat} (c : GJS2Clause n) (rest : Word) :
    decRaw2Clause (encGJS2Clause c ++ rest) =
      some (((c.1.var.val, c.1.neg), (c.2.var.val, c.2.neg)), rest) := by
  simp [encGJS2Clause, decRaw2Clause, List.append_assoc, decRawLit_encGJS2Lit_append]

/-- Decodes a raw `3-CNF` clause triple. -/
def decRaw3Clause (w : Word) : Option (((Nat × Bool) × (Nat × Bool) × (Nat × Bool)) × Word) :=
  match decRawLit w with
  | some (l₁, r₁) =>
      match decRawLit r₁ with
      | some (l₂, r₂) =>
          match decRawLit r₂ with
          | some (l₃, r₃) => some ((l₁, l₂, l₃), r₃)
          | none => none
      | none => none
  | none => none

/-- Round-trip identity for `encGJS3Clause` / `decRaw3Clause`. -/
theorem decRaw3Clause_encGJS3Clause_append {n : Nat} (c : GJS3Clause n) (rest : Word) :
    decRaw3Clause (encGJS3Clause c ++ rest) =
      some (((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
        (c.2.2.var.val, c.2.2.neg)), rest) := by
  simp [encGJS3Clause, decRaw3Clause, List.append_assoc, decRawLit_encGJS2Lit_append]

/-- Prefix-free decoder for `(n, φ : GJS2SAT n)` returning trailing bits. -/
def dec2SATWithRest (w : Word) : Option ((Σ n : Nat, GJS2SAT n) × Word) :=
  match decNat w with
  | some (n, r₁) =>
      match decList decRaw2Clause r₁ with
      | some (cs, r₂) =>
          if h : cs.all (fun c : (Nat × Bool) × (Nat × Bool) => decide (c.1.1 < n ∧ c.2.1 < n)) then
            let clauses : GJS2SAT n :=
              cs.pmap (fun (c : (Nat × Bool) × (Nat × Bool)) hc =>
                have hc' : c.1.1 < n ∧ c.2.1 < n := by
                  have := List.all_eq_true.mp h c hc
                  simpa [decide_eq_true_eq] using this
                (⟨⟨c.1.1, hc'.1⟩, c.1.2⟩, ⟨⟨c.2.1, hc'.2⟩, c.2.2⟩))
                (fun _ hc => hc)
            some (⟨n, clauses⟩, r₂)
          else none
      | none => none
  | none => none

/-- Mapping `f` then `pmap`-inverting via `g` yields the original list verbatim. -/
private theorem pmap_map_id {α β : Type} {p : β → Prop}
    (f : α → β) (g : ∀ b, p b → α) (hfg : ∀ x h, g (f x) h = x) :
    ∀ (xs : List α) (H : ∀ b ∈ xs.map f, p b), (xs.map f).pmap g H = xs
  | [], _ => rfl
  | x :: xs, H => by
      simp only [List.map_cons, List.pmap_cons]
      exact congrArg₂ (· :: ·) (hfg x (H (f x) List.mem_cons_self))
        (pmap_map_id f g hfg xs fun b hb => H b (List.mem_cons_of_mem _ hb))

/-- Round-trip identity for `enc2SAT` / `dec2SATWithRest`. -/
theorem dec2SATWithRest_enc2SAT {n : Nat} (φ : GJS2SAT n) (rest : Word) :
    dec2SATWithRest (enc2SAT φ ++ rest) = some (⟨n, φ⟩, rest) := by
  unfold dec2SATWithRest enc2SAT
  rw [List.append_assoc, decNat_encNat_append]
  dsimp only
  have hconv : encList encGJS2Clause φ =
      encList (fun c : (Nat × Bool) × (Nat × Bool) =>
        (c.1.2 :: encNat c.1.1) ++ (c.2.2 :: encNat c.2.1))
        (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.var.val, c.2.neg))) := by
    unfold encList
    rw [List.length_map, List.flatMap_map]
    rfl
  rw [hconv]
  have hdec : decList decRaw2Clause
      (encList (fun c : (Nat × Bool) × (Nat × Bool) =>
        (c.1.2 :: encNat c.1.1) ++ (c.2.2 :: encNat c.2.1))
        (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.var.val, c.2.neg))) ++ rest) =
      some (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.var.val, c.2.neg)), rest) := by
    apply decList_encList_append
    intro x r
    simp [decRaw2Clause, decRawLit, List.append_assoc, decNat_encNat_append]
  rw [hdec]
  dsimp only
  have hall : (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.var.val, c.2.neg))).all
      (fun c => decide (c.1.1 < n ∧ c.2.1 < n)) = true := by
    rw [List.all_eq_true]
    rintro x hx
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    simp [c.1.var.isLt, c.2.var.isLt]
  simp only [hall, ↓reduceDIte]
  have heq_list :
      (List.pmap
        (fun (c : (Nat × Bool) × (Nat × Bool)) hc =>
          let hc' : c.1.1 < n ∧ c.2.1 < n := by
            have := List.all_eq_true.mp hall c hc
            simpa [decide_eq_true_eq] using this
          (⟨⟨c.1.1, hc'.1⟩, c.1.2⟩, ⟨⟨c.2.1, hc'.2⟩, c.2.2⟩))
        (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.var.val, c.2.neg)))
        fun _ hc => hc) = φ := by
    apply pmap_map_id
    intro c _
    rcases c with ⟨⟨v₁, neg₁⟩, ⟨v₂, neg₂⟩⟩
    rfl
  exact congrArg (fun ps : GJS2SAT n => some ((⟨n, ps⟩ : Σ m, GJS2SAT m), rest)) heq_list

/-- Decodes `encMax2SAT φ k` requiring zero trailing bits. -/
def decMax2SAT (w : Word) : Option ((Σ n : Nat, GJS2SAT n) × Nat) :=
  match dec2SATWithRest w with
  | some (s, r₁) =>
      match decNat r₁ with
      | some (k, []) => some (s, k)
      | _ => none
  | none => none

/-- Round-trip identity for `encMax2SAT` / `decMax2SAT`. -/
theorem decMax2SAT_encMax2SAT {n : Nat} (φ : GJS2SAT n) (k : Nat) :
    decMax2SAT (encMax2SAT φ k) = some (⟨n, φ⟩, k) := by
  unfold decMax2SAT encMax2SAT
  rw [dec2SATWithRest_enc2SAT]
  dsimp only
  have hk := decNat_encNat_append k []
  simp only [List.append_nil] at hk
  rw [hk]

/-- Prefix-free decoder for `enc3SAT φ` requiring zero trailing bits. -/
def dec3SAT (w : Word) : Option (Σ n : Nat, GJS3SAT n) :=
  match decNat w with
  | some (n, r₁) =>
      match decList decRaw3Clause r₁ with
      | some (cs, []) =>
          if h : cs.all (fun c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) =>
              decide (c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n)) then
            let clauses : GJS3SAT n :=
              cs.pmap (fun (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) hc =>
                have hc' : c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n := by
                  have := List.all_eq_true.mp h c hc
                  simpa [decide_eq_true_eq] using this
                (⟨⟨c.1.1, hc'.1⟩, c.1.2⟩,
                 ⟨⟨c.2.1.1, hc'.2.1⟩, c.2.1.2⟩,
                 ⟨⟨c.2.2.1, hc'.2.2⟩, c.2.2.2⟩))
                (fun _ hc => hc)
            some ⟨n, clauses⟩
          else none
      | _ => none
  | none => none

/-- Round-trip identity for `enc3SAT` / `dec3SAT`. -/
theorem dec3SAT_enc3SAT {n : Nat} (φ : GJS3SAT n) :
    dec3SAT (enc3SAT φ) = some ⟨n, φ⟩ := by
  unfold dec3SAT enc3SAT
  have henc := decNat_encNat_append n (encList encGJS3Clause φ)
  rw [henc]
  dsimp only
  have hconv : encList encGJS3Clause φ =
      encList (fun c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) =>
        (c.1.2 :: encNat c.1.1) ++ (c.2.1.2 :: encNat c.2.1.1) ++ (c.2.2.2 :: encNat c.2.2.1))
        (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
          (c.2.2.var.val, c.2.2.neg))) := by
    unfold encList
    rw [List.length_map, List.flatMap_map]
    rfl
  rw [hconv]
  have hdec : decList decRaw3Clause
      (encList (fun c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) =>
        (c.1.2 :: encNat c.1.1) ++ (c.2.1.2 :: encNat c.2.1.1) ++ (c.2.2.2 :: encNat c.2.2.1))
        (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
          (c.2.2.var.val, c.2.2.neg)))) =
      some (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
        (c.2.2.var.val, c.2.2.neg)), []) := by
    simpa using decList_encList_append
      (fun c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) =>
        (c.1.2 :: encNat c.1.1) ++ (c.2.1.2 :: encNat c.2.1.1) ++ (c.2.2.2 :: encNat c.2.2.1))
      decRaw3Clause
      (fun x r => by simp [decRaw3Clause, decRawLit, List.append_assoc, decNat_encNat_append])
      (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
        (c.2.2.var.val, c.2.2.neg))) []
  rw [hdec]
  dsimp only
  have hall : (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
      (c.2.2.var.val, c.2.2.neg))).all
      (fun c => decide (c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n)) = true := by
    rw [List.all_eq_true]
    rintro x hx
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    simp [c.1.var.isLt, c.2.1.var.isLt, c.2.2.var.isLt]
  simp only [hall, ↓reduceDIte]
  have heq_list :
      (List.pmap
        (fun (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) hc =>
          let hc' : c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n := by
            have := List.all_eq_true.mp hall c hc
            simpa [decide_eq_true_eq] using this
          (⟨⟨c.1.1, hc'.1⟩, c.1.2⟩,
           ⟨⟨c.2.1.1, hc'.2.1⟩, c.2.1.2⟩,
           ⟨⟨c.2.2.1, hc'.2.2⟩, c.2.2.2⟩))
        (φ.map fun c => ((c.1.var.val, c.1.neg), (c.2.1.var.val, c.2.1.neg),
          (c.2.2.var.val, c.2.2.neg)))
        fun _ hc => hc) = φ := by
    apply pmap_map_id
    intro c _
    rcases c with ⟨⟨v₁, neg₁⟩, ⟨v₂, neg₂⟩, ⟨v₃, neg₃⟩⟩
    rfl
  exact congrArg (fun ps : GJS3SAT n => some (⟨n, ps⟩ : Σ m, GJS3SAT m)) heq_list

/-- Lower length bounds on `enc3SAT φ` and `encMax2SAT φ k`. -/
theorem enc3SAT_length_bounds {n : Nat} (φ : GJS3SAT n) :
    n + 1 ≤ (enc3SAT φ).length ∧ φ.length + 1 ≤ (enc3SAT φ).length := by
  unfold enc3SAT encList
  rw [List.length_append, encNat_length, List.length_append, encNat_length]
  constructor <;> omega

/-- Lower length bounds on `encMax2SAT φ k`. -/
theorem encMax2SAT_length_bounds {n : Nat} (φ : GJS2SAT n) (k : Nat) :
    n + 1 ≤ (encMax2SAT φ k).length ∧ φ.length + 1 ≤ (encMax2SAT φ k).length := by
  unfold encMax2SAT enc2SAT encList
  rw [List.length_append, List.length_append, encNat_length, List.length_append, encNat_length]
  constructor <;> omega

/-- Decidable graph 3-colorability check via explicit `drawingValidBool` position witness.
Note: `planarDeg4ThreeColorLang` uses `Classical.propDecidable` on `PlanarEmbedding` or accepts
`(n, G, pos)` certificates; for pure decision language membership on `Word`, we also expose
noncomputable `Bool` indicator via `Classical.propDecidable` alongside the explicit polynomial-time
certificate verifiers. -/
noncomputable def planarDeg4ThreeColorLang (w : Word) : Bool :=
  match decGraphWithRest w with
  | some (⟨_, G⟩, []) =>
      @decide (PlanarEmbedding G ∧ HasMaxDeg G 4 ∧ IsKColorable G 3) (Classical.propDecidable _)
  | _ => false

/-- Word-level `MAX-2SAT` decision language. -/
noncomputable def max2SATLang (w : Word) : Bool :=
  match decMax2SAT w with
  | some (⟨_, φ⟩, k) => @decide (HasMax2SAT φ k) (Classical.propDecidable _)
  | none => false

/-- Word-level `SIMPLE MAX-CUT` decision language (unweighted simple graphs). -/
noncomputable def simpleMaxCutLang (w : Word) : Bool :=
  match decGraphParam w with
  | some (⟨_, G⟩, k) => @decide (HasSimpleMaxCut G k) (Classical.propDecidable _)
  | none => false

/-- Word-level cubic (`Δ ≤ 3`) `VertexCover` decision language. -/
noncomputable def cubicVCLang (w : Word) : Bool :=
  match decGraphParam w with
  | some (⟨_, G⟩, s) =>
      if hasMaxDegBool G 3 then @decide (HasVertexCover G s) (Classical.propDecidable _)
      else false
  | none => false

/-- Word-level cubic (`Δ ≤ 3`) `IndependentSet` decision language. -/
noncomputable def cubicIndSetLang (w : Word) : Bool :=
  match decGraphParam w with
  | some (⟨_, G⟩, k) =>
      if hasMaxDegBool G 3 then @decide (HasIndSet G k) (Classical.propDecidable _)
      else false
  | none => false

/-- Word-level `3-SAT` decision language. -/
noncomputable def threeSATLang (w : Word) : Bool :=
  match dec3SAT w with
  | some ⟨_, φ⟩ => @decide (IsSat3SAT φ) (Classical.propDecidable _)
  | none => false

/-- Polynomial-time executable certificate verifier bundle for a binary language `L`: specifies
a computable verifier `verify : Word → Word → Bool`, polynomial witness length `certLen`, and
polynomial verification runtime `timeBound` (witnessing `NP` membership structurally). -/
structure NPVerifier (L : Word → Bool) where
  -- Computable polynomial-time certificate verifier `(instance, witness) ↦ Bool`.
  verify : Word → Word → Bool
  -- Polynomial bound on valid certificate length `|w| ≤ certLen(|x|)`.
  certLen : PolyBound
  -- Polynomial bound on verification steps.
  timeBound : PolyBound
  -- Exact completeness and soundness of `verify` over bounded-length certificates.
  correct : ∀ x : Word, L x = true ↔
    ∃ w : Word, w.length ≤ certLen.eval x.length ∧ verify x w = true

/-- Helper to decode a Boolean assignment `Fin n → Bool` from the first `n` bits of a word
(padding missing bits with `false`). -/
def decodeBoolAssign (n : Nat) (w : Word) : Fin n → Bool :=
  fun i => w[i.val]?.getD false

/-- Helper to encode a Boolean assignment `a : Fin n → Bool` as a word of exact length `n`. -/
def encodeBoolAssign (n : Nat) (a : Fin n → Bool) : Word :=
  (List.finRange n).map a

/-- Round-trip identity for `decodeBoolAssign` on `encodeBoolAssign`. -/
theorem decodeBoolAssign_encodeBoolAssign {n : Nat} (a : Fin n → Bool) (i : Fin n) :
    decodeBoolAssign n (encodeBoolAssign n a) i = a i := by
  unfold decodeBoolAssign encodeBoolAssign
  have hlen : i.val < ((List.finRange n).map a).length := by simp [i.isLt]
  rw [List.getElem?_eq_getElem hlen]
  simp [List.getElem_map, List.getElem_finRange]

/-- Length of `encodeBoolAssign n a` equals `n`. -/
theorem encodeBoolAssign_length {n : Nat} (a : Fin n → Bool) :
    (encodeBoolAssign n a).length = n := by
  simp [encodeBoolAssign]

/-- `NPVerifier` witness for `threeSATLang` using direct `n`-bit truth-table witnesses. -/
def threeSAT_npVerifier : NPVerifier threeSATLang where
  verify x w :=
    match dec3SAT x with
    | some ⟨n, φ⟩ =>
        let a := decodeBoolAssign n w
        φ.all (evalGJS3Clause a)
    | none => false
  certLen := PolyBound.linear
  timeBound := ⟨4, 2⟩
  correct x := by
    cases hx : dec3SAT x with
    | none => simp [threeSATLang, hx]
    | some s =>
        rcases s with ⟨n, φ⟩
        have hx_len : n + 1 ≤ x.length := by
          unfold dec3SAT at hx
          cases hdn : decNat x with
          | none => simp [hdn] at hx
          | some p =>
              rcases p with ⟨n', r₁⟩
              rw [hdn] at hx
              dsimp only at hx
              have hn_eq : n' = n := by
                cases hdl : decList decRaw3Clause r₁ with
                | none => simp [hdl] at hx
                | some q =>
                    rcases q with ⟨cs, r₂⟩
                    cases r₂ with
                    | nil =>
                        rw [hdl] at hx
                        dsimp only at hx
                        split at hx
                        · simp only [Option.some.injEq, Sigma.mk.inj_iff] at hx
                          exact hx.1
                        · cases hx
                    | cons _ _ => simp [hdl] at hx
              subst hn_eq
              have hle : ∀ (w : Word) (m : Nat) (rest : Word),
                  decNat w = some (m, rest) → m + 1 ≤ w.length := by
                intro w
                induction w with
                | nil => intro _ _ h; cases h
                | cons b bs ih =>
                    intro m rest h
                    cases b with
                    | false =>
                        simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, _⟩
                        simp
                    | true =>
                        simp only [decNat] at h
                        cases hd : decNat bs with
                        | none => simp [hd] at h
                        | some p =>
                            rcases p with ⟨m', r'⟩
                            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, _⟩
                            have := ih m' r' hd
                            simp only [List.length_cons]
                            omega
              exact hle x n' r₁ hdn
        have hlang : threeSATLang x = true ↔ IsSat3SAT φ := by
          unfold threeSATLang
          rw [hx]
          dsimp only
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [hlang]
        unfold IsSat3SAT
        simp only [List.all_eq_true]
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨encodeBoolAssign n a, ?_, ?_⟩
          · rw [encodeBoolAssign_length, PolyBound.eval_linear]
            omega
          · intro c hc
            have heval : evalGJS3Clause (decodeBoolAssign n (encodeBoolAssign n a)) c =
                evalGJS3Clause a c := by
              unfold evalGJS3Clause evalGJS2Lit
              simp only [decodeBoolAssign_encodeBoolAssign]
            rw [heval]
            exact ha c hc
        · rintro ⟨w, _, hw⟩
          exact ⟨decodeBoolAssign n w, hw⟩

/-! ## Section 4: Sharp Tractability Threshold Warm-Ups (`P` Side of GJS Dichotomy) -/

/-! ### 4.1 Polynomial-Time `2-COLOR` (Bipartiteness via Shortest-Walk Parity) -/

/-- Flips a color in `Fin 2`. -/
def flipFin2 (c : Fin 2) : Fin 2 :=
  ⟨1 - c.val, by omega⟩

/-- `flipFin2` swaps `0` and `1` and matches `c₁ ≠ c₂` on `Fin 2`. -/
private theorem ne_fin2_iff_eq_flip {c₁ c₂ : Fin 2} : c₁ ≠ c₂ ↔ c₂ = flipFin2 c₁ := by
  fin_cases c₁ <;> fin_cases c₂ <;> decide

/-- `flipFin2` is an involution. -/
@[simp] private theorem flipFin2_flipFin2 (c : Fin 2) : flipFin2 (flipFin2 c) = c := by
  fin_cases c <;> decide

/-- One BFS-frontier parity relaxation step across all source-target pairs `(s, v)`. -/
def relaxParityStep {n : Nat} (G : GJSGraph n)
    (cur : Fin n → Fin n → Option Bool) : Fin n → Fin n → Option Bool :=
  fun s v =>
    match cur s v with
    | some b => some b
    | none =>
        match (nbrs G v).find? (fun u => (cur s u).isSome) with
        | some u => (cur s u).map (! ·)
        | none => none

/-- Computes `2`-coloring parity from every seed `s` up to walk length `k` (`O(n³)` total work
at `k = n`). -/
def allPairsParity {n : Nat} (G : GJSGraph n) : Nat → (Fin n → Fin n → Option Bool)
  | 0 => fun s v => if s == v then some false else none
  | k + 1 => relaxParityStep G (allPairsParity G k)

/-- Smallest vertex `r : Fin n` reaching `u` within `n` steps (canonical component root). -/
def compRoot {n : Nat} (G : GJSGraph n) (u : Fin n) : Fin n :=
  match (List.finRange n).find? (fun r => (allPairsParity G n r u).isSome) with
  | some r => r
  | none => u

/-- Deterministic `Fin 2` coloring assigning parity relative to `compRoot G u`. -/
def twoColorCandidate {n : Nat} (G : GJSGraph n) (u : Fin n) : Fin 2 :=
  match allPairsParity G n (compRoot G u) u with
  | some true => ⟨1, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Polynomial-time (`O(n³)`) decider for graph `2`-colorability (`2-COLOR ∈ P`). -/
def twoColorDecide {n : Nat} (G : GJSGraph n) : Bool :=
  (orderedEdges G).all fun e => twoColorCandidate G e.1 != twoColorCandidate G e.2

/-- Soundness helper: `allPairsParity G k s s = some false` for all `k`. -/
private theorem allPairsParity_self {n : Nat} (G : GJSGraph n) (s : Fin n) :
    ∀ k : Nat, allPairsParity G k s s = some false
  | 0 => by simp [allPairsParity]
  | k + 1 => by simp [allPairsParity, relaxParityStep, allPairsParity_self G s k]

/-- Monotonicity of `allPairsParity`: once `some b`, all later steps stay `some b`. -/
private theorem allPairsParity_mono {n : Nat} (G : GJSGraph n) (s v : Fin n) (b : Bool) :
    ∀ k m : Nat, k ≤ m → allPairsParity G k s v = some b → allPairsParity G m s v = some b
  | k, m, hkm, hk => by
      induction m generalizing k with
      | zero =>
          have : k = 0 := by omega
          subst this; exact hk
      | succ m ih =>
          rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
          · exact hk
          · have hm := ih k (by omega) hk
            simp [allPairsParity, relaxParityStep, hm]

/-- Reachability monotonicity by 1 edge: if `(allPairsParity G k s u).isSome` and `G.adj u v = true`,
then `(allPairsParity G (k + 1) s v).isSome = true`. -/
private theorem allPairsParity_step_edge {n : Nat} (G : GJSGraph n) (k : Nat)
    {s u v : Fin n} (hs : (allPairsParity G k s u).isSome = true) (hadj : G.adj u v = true) :
    (allPairsParity G (k + 1) s v).isSome = true := by
  simp only [allPairsParity, relaxParityStep]
  cases hv : allPairsParity G k s v with
  | some b => simp
  | none =>
      have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      have hu_mem : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr hadj'
      have hfind_isSome :
          ((nbrs G v).find? (fun w => (allPairsParity G k s w).isSome)).isSome = true :=
        List.find?_isSome.mpr ⟨u, hu_mem, hs⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hfind_isSome
      have hws : (allPairsParity G k s w).isSome = true := by
        have := List.find?_some (p := fun z => (allPairsParity G k s z).isSome) hw
        simpa using this
      obtain ⟨bw, hbw⟩ := Option.isSome_iff_exists.mp hws
      simp [hw, hbw]

/-- Any `allPairsParity G k s v = some b` implies existence of a walk of length `≤ k + 1`
from `s` to `v`. -/
private theorem allPairsParity_to_walk {n : Nat} (G : GJSGraph n) (s : Fin n) :
    ∀ (k : Nat) (v : Fin n) (b : Bool),
      allPairsParity G k s v = some b →
      ∃ w : List (Fin n), ∃ hne : w ≠ [],
        IsWalk G w ∧ w.head hne = s ∧ w.getLast hne = v
  | 0, v, b, h => by
      simp only [allPairsParity] at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq; subst heq
        exact ⟨[s], List.cons_ne_nil _ _, by simp [IsWalk], rfl, rfl⟩
      · cases h
  | k + 1, v, b, h => by
      simp only [allPairsParity, relaxParityStep] at h
      cases hprev : allPairsParity G k s v with
      | some b' =>
          simp only [hprev, Option.some.injEq] at h; subst h
          exact allPairsParity_to_walk G s k v b' hprev
      | none =>
          simp only [hprev] at h
          cases hfind : (nbrs G v).find? (fun u => (allPairsParity G k s u).isSome) with
          | none => simp [hfind] at h
          | some u =>
              simp only [hfind, Option.map_eq_some_iff] at h
              rcases h with ⟨bu, hbu, _⟩
              have hu_mem : u ∈ nbrs G v := List.mem_of_find?_eq_some hfind
              have hadj : G.adj u v = true := by rw [G.symm]; exact (mem_nbrs_iff G v u).mp hu_mem
              obtain ⟨w, hne, hwalk, hhead, hlast⟩ := allPairsParity_to_walk G s k u bu hbu
              refine ⟨w ++ [v], List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil v []), ?_, ?_, ?_⟩
              · clear * - hwalk hlast hadj hne
                induction w with
                | nil => exact False.elim (hne rfl)
                | cons x xs ih =>
                    cases xs with
                    | nil =>
                        simp only [List.getLast_singleton] at hlast; subst hlast
                        simp [IsWalk, hadj]
                    | cons y ys =>
                        simp only [IsWalk] at hwalk
                        have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
                        have hlast' : (y :: ys).getLast hne' = u := by
                          simpa [List.getLast_cons hne'] using hlast
                        simp only [List.cons_append, IsWalk, hwalk.1, true_and]
                        exact ih hne' hwalk.2 hlast'
              · cases w with
                | nil => exact False.elim (hne rfl)
                | cons x xs => simpa using hhead
              · simp

/-- Extending a non-empty walk on the right by an adjacent vertex preserves `IsWalk`. -/
private theorem isWalk_append_singleton {n : Nat} (G : GJSGraph n) :
    ∀ (xs : List (Fin n)) (hne : xs ≠ []) (v : Fin n),
      IsWalk G xs → G.adj (xs.getLast hne) v = true → IsWalk G (xs ++ [v])
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [x], _, v, _, hadj => by
      simp only [List.getLast_singleton] at hadj
      simp [IsWalk, hadj]
  | x :: y :: ys, _, v, hwalk, hadj => by
      simp only [IsWalk] at hwalk
      have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
      have hlast' : (y :: ys).getLast hne' = (x :: y :: ys).getLast (List.cons_ne_nil _ _) :=
        (List.getLast_cons hne').symm
      simp only [List.cons_append, IsWalk, hwalk.1, true_and]
      exact isWalk_append_singleton G (y :: ys) hne' v hwalk.2 (by rwa [hlast'])

/-- Prefix extraction of `IsWalk` from `w ++ [v]` for non-empty `w`. -/
private theorem isWalk_of_append_singleton {n : Nat} (G : GJSGraph n) :
    ∀ (w : List (Fin n)) (v : Fin n), w ≠ [] → IsWalk G (w ++ [v]) → IsWalk G w
  | [], _, hne => fun _ => False.elim (hne rfl)
  | [_], _, _ => fun _ => trivial
  | _ :: b :: bs, v, _ => fun h =>
      ⟨h.1, isWalk_of_append_singleton G (b :: bs) v (List.cons_ne_nil _ _) h.2⟩

/-- Adjacency of the final edge in `w ++ [v]` under `IsWalk`. -/
private theorem walk_last_adj {n : Nat} (G : GJSGraph n) :
    ∀ (w : List (Fin n)) (hne : w ≠ []) (v : Fin n),
      IsWalk G (w ++ [v]) → G.adj (w.getLast hne) v = true
  | [], hne, _ => fun _ => False.elim (hne rfl)
  | [_], _, _ => fun h => by simpa [IsWalk] using h.1
  | _ :: b :: bs, _, v => fun h => by
      simpa [List.getLast_cons (List.cons_ne_nil b bs)] using
        walk_last_adj G (b :: bs) (List.cons_ne_nil b bs) v h.2

/-- Any non-empty walk `w` makes `(allPairsParity G (w.length - 1) w.head w.getLast).isSome = true`. -/
private theorem isSome_allPairsParity_of_walk {n : Nat} (G : GJSGraph n) :
    ∀ (w : List (Fin n)) (hne : w ≠ []),
      IsWalk G w → (allPairsParity G (w.length - 1) (w.head hne) (w.getLast hne)).isSome = true := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro hne; exact False.elim (hne rfl)
  | append_singleton xs v ih =>
      intro hne hwalk
      cases xs with
      | nil => simp [allPairsParity_self]
      | cons y ys =>
          have hne_xs : y :: ys ≠ [] := List.cons_ne_nil _ _
          have hwalk_xs :=
            isWalk_of_append_singleton G (y :: ys) v (List.cons_ne_nil _ _) hwalk
          have hadj := walk_last_adj G (y :: ys) hne_xs v hwalk
          have ih_res := ih hne_xs hwalk_xs
          have hstep := allPairsParity_step_edge G ((y :: ys).length - 1) ih_res hadj
          have hlen : (y :: ys ++ [v]).length - 1 = (y :: ys).length - 1 + 1 := by
            simp [List.length_cons]
          have hhead : (y :: ys ++ [v]).head hne = (y :: ys).head hne_xs := rfl
          have hlast : (y :: ys ++ [v]).getLast hne = v := by simp
          rw [hlen, hhead, hlast]
          exact hstep

/-- Drops prefix of `xs` up to first occurrence of `x`. -/
def trimCycle {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | y :: ys => if x == y then y :: ys else trimCycle x ys

/-- Deduplicates a walk on `Fin n` by excising repeated-vertex cycles while keeping endpoints
and walk validity unchanged. -/
def dedupWalk {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs =>
      let xs' := dedupWalk xs
      if x ∈ xs' then trimCycle x xs' else x :: xs'

/-- `trimCycle x xs` starts with `x`, is non-empty, preserves `getLast`, is a suffix (`IsWalk`,
`Nodup`), whenever `x ∈ xs`. -/
private theorem trimCycle_props {n : Nat} (G : GJSGraph n) (x : Fin n) :
    ∀ (xs : List (Fin n)) (hx : x ∈ xs),
      IsWalk G xs → xs.Nodup →
      ∃ hne : trimCycle x xs ≠ [],
        (trimCycle x xs).head hne = x ∧
        (trimCycle x xs).getLast hne = xs.getLast (List.ne_nil_of_mem hx) ∧
        IsWalk G (trimCycle x xs) ∧ (trimCycle x xs).Nodup
  | [], hx, _, _ => by cases hx
  | y :: ys, hx, hwalk, hnd => by
      by_cases hxy : x = y
      · subst hxy
        have htc : trimCycle x (x :: ys) = x :: ys := by simp [trimCycle]
        refine ⟨by simp [htc], by simp [htc], by simp [htc],
          by simpa [htc] using hwalk, by simpa [htc] using hnd⟩
      · have hxy_b : (x == y) = false := beq_false_of_ne hxy
        have htc : trimCycle x (y :: ys) = trimCycle x ys := by simp [trimCycle, hxy_b]
        have hx' : x ∈ ys := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact False.elim (hxy rfl)
          · exact hmem
        have hwalk' : IsWalk G ys := by
          cases ys with
          | nil => cases hx'
          | cons z zs => exact hwalk.2
        have hnd' : ys.Nodup := (List.nodup_cons.mp hnd).2
        obtain ⟨hne, hhead, hlast, hw, hnd_t⟩ := trimCycle_props G x ys hx' hwalk' hnd'
        refine ⟨by simpa [htc] using hne, by simpa [htc] using hhead, ?_,
          by simpa [htc] using hw, by simpa [htc] using hnd_t⟩
        have hne_ys : ys ≠ [] := List.ne_nil_of_mem hx'
        simpa [htc, List.getLast_cons hne_ys] using hlast

/-- Core properties of `dedupWalk`: non-emptiness, endpoints, walk validity, and `Nodup`. -/
private theorem dedupWalk_props {n : Nat} (G : GJSGraph n) :
    ∀ (w : List (Fin n)) (hne : w ≠ []),
      IsWalk G w →
      ∃ hne' : dedupWalk w ≠ [],
        (dedupWalk w).head hne' = w.head hne ∧
        (dedupWalk w).getLast hne' = w.getLast hne ∧
        IsWalk G (dedupWalk w) ∧ (dedupWalk w).Nodup
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, _ =>
      ⟨List.cons_ne_nil _ _, by simp [dedupWalk], by simp [dedupWalk],
       by simp [dedupWalk, IsWalk], by simp [dedupWalk]⟩
  | x :: y :: ys, _, hwalk => by
      have hne_y : y :: ys ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hne', hhead', hlast', hw', hnd'⟩ := dedupWalk_props G (y :: ys) hne_y hwalk.2
      have hstep : dedupWalk (x :: y :: ys) =
          if x ∈ dedupWalk (y :: ys) then trimCycle x (dedupWalk (y :: ys))
          else x :: dedupWalk (y :: ys) := rfl
      by_cases hmem : x ∈ dedupWalk (y :: ys)
      · have hdw_eq : dedupWalk (x :: y :: ys) = trimCycle x (dedupWalk (y :: ys)) := by
          simpa [hmem] using hstep
        obtain ⟨hnt, hht, hlt, hwt, hndt⟩ :=
          trimCycle_props G x (dedupWalk (y :: ys)) hmem hw' hnd'
        refine ⟨by simpa [hdw_eq] using hnt, by simpa [hdw_eq] using hht, ?_,
          by simpa [hdw_eq] using hwt, by simpa [hdw_eq] using hndt⟩
        simp only [hdw_eq, hlt, hlast', List.getLast_cons hne_y]
      · have hdw_eq : dedupWalk (x :: y :: ys) = x :: dedupWalk (y :: ys) := by
          simpa [hmem] using hstep
        refine ⟨by simp [hdw_eq], by simp [hdw_eq], ?_, ?_, ?_⟩
        · simp only [hdw_eq, List.getLast_cons hne', hlast', List.getLast_cons hne_y]
        · cases hdw : dedupWalk (y :: ys) with
          | nil => exact False.elim (hne' hdw)
          | cons z zs =>
              have hzy : z = y := by
                have := hhead'
                simp only [hdw, List.head_cons] at this
                exact this
              subst hzy
              rw [hdw_eq, hdw]
              exact ⟨hwalk.1, by simpa [hdw] using hw'⟩
        · rw [hdw_eq]
          exact List.nodup_cons.mpr ⟨hmem, hnd'⟩

/-- Every `Nodup` list of `Fin n` has length `≤ n`. -/
private theorem nodup_fin_length_le {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    l.length ≤ n := by
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have h2 : l.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
  rw [Finset.card_fin] at h2
  omega

/-- Any walk between `s` and `v` implies `(allPairsParity G n s v).isSome = true`. -/
private theorem isSome_allPairsParity_of_any_walk {n : Nat} (G : GJSGraph n)
    {w : List (Fin n)} (hne : w ≠ []) (hwalk : IsWalk G w) :
    (allPairsParity G n (w.head hne) (w.getLast hne)).isSome = true := by
  obtain ⟨hne', hhead', hlast', hw', hnd'⟩ := dedupWalk_props G w hne hwalk
  have hlen : (dedupWalk w).length - 1 ≤ n := by
    have := nodup_fin_length_le (dedupWalk w) hnd'
    omega
  have hsome := isSome_allPairsParity_of_walk G (dedupWalk w) hne' hw'
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  rw [hhead', hlast'] at hb
  have hm := allPairsParity_mono G (w.head hne) (w.getLast hne) b ((dedupWalk w).length - 1) n hlen hb
  simp [hm]

/-- Reversing a walk preserves `IsWalk`. -/
private theorem isWalk_reverse {n : Nat} (G : GJSGraph n) :
    ∀ w : List (Fin n), IsWalk G w → IsWalk G w.reverse
  | [] => fun h => False.elim h
  | [x] => fun _ => by simp [IsWalk]
  | x :: y :: ys => fun hwalk => by
      simp only [IsWalk] at hwalk
      have ih := isWalk_reverse G (y :: ys) hwalk.2
      have hne_rev : (y :: ys).reverse ≠ [] := by simp
      have hlast : (y :: ys).reverse.getLast hne_rev = y := by simp
      have hadj : G.adj ((y :: ys).reverse.getLast hne_rev) x = true := by
        rw [hlast, G.symm]; exact hwalk.1
      simpa using isWalk_append_singleton G (y :: ys).reverse hne_rev x ih hadj

/-- Reachability within `allPairsParity G n` is symmetric across endpoints. -/
private theorem allPairsParity_symm {n : Nat} (G : GJSGraph n) {s v : Fin n}
    (h : (allPairsParity G n s v).isSome = true) :
    (allPairsParity G n v s).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨w, hne, hwalk, hhead, hlast⟩ := allPairsParity_to_walk G s n v b hb
  have hrev_ne : w.reverse ≠ [] := by simp [hne]
  have hrev_walk := isWalk_reverse G w hwalk
  have hsome := isSome_allPairsParity_of_any_walk G hrev_ne hrev_walk
  have hrh : w.reverse.head hrev_ne = v := by simp [List.head_reverse, hlast]
  have hrl : w.reverse.getLast hrev_ne = s := by simp [List.getLast_reverse, hhead]
  rwa [hrh, hrl] at hsome

/-- Concatenating walks matching at midpoint preserves `IsWalk`. -/
private theorem isWalk_append_join {n : Nat} (G : GJSGraph n) :
    ∀ (w₁ : List (Fin n)) (hne₁ : w₁ ≠ []) (w₂ : List (Fin n)) (hne₂ : w₂ ≠ []),
      IsWalk G w₁ → IsWalk G w₂ → w₁.getLast hne₁ = w₂.head hne₂ →
      IsWalk G (w₁ ++ w₂.tail)
  | [], hne₁, _, _, _, _, _ => False.elim (hne₁ rfl)
  | [x], _, [], hne₂, _, _, _ => False.elim (hne₂ rfl)
  | [x], _, [y], _, _, _, hmid => by simp [IsWalk]
  | [x], _, y :: z :: zs, _, _, hw₂, hmid => by
      simp only [List.getLast_singleton, List.head_cons] at hmid
      subst hmid
      simpa [List.tail_cons] using hw₂
  | x :: y :: ys, _, w₂, hne₂, hw₁, hw₂, hmid => by
      simp only [IsWalk] at hw₁
      have hne₁' : y :: ys ≠ [] := List.cons_ne_nil _ _
      have hmid' : (y :: ys).getLast hne₁' = w₂.head hne₂ := by
        simpa [List.getLast_cons hne₁'] using hmid
      simp only [List.cons_append, IsWalk, hw₁.1, true_and]
      exact isWalk_append_join G (y :: ys) hne₁' w₂ hne₂ hw₁.2 hw₂ hmid'

/-- Reachability within `allPairsParity G n` is transitive. -/
private theorem allPairsParity_trans {n : Nat} (G : GJSGraph n) {a b c : Fin n}
    (hab : (allPairsParity G n a b).isSome = true)
    (hbc : (allPairsParity G n b c).isSome = true) :
    (allPairsParity G n a c).isSome = true := by
  obtain ⟨ba, hba⟩ := Option.isSome_iff_exists.mp hab
  obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp hbc
  obtain ⟨w₁, hne₁, hw₁, hh₁, hl₁⟩ := allPairsParity_to_walk G a n b ba hba
  obtain ⟨w₂, hne₂, hw₂, hh₂, hl₂⟩ := allPairsParity_to_walk G b n c bb hbb
  have hmid : w₁.getLast hne₁ = w₂.head hne₂ := by rw [hl₁, hh₂]
  have hw_join := isWalk_append_join G w₁ hne₁ w₂ hne₂ hw₁ hw₂ hmid
  have hne_join : w₁ ++ w₂.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ _
  have hsome := isSome_allPairsParity_of_any_walk G hne_join hw_join
  have hh_join : (w₁ ++ w₂.tail).head hne_join = a := by
    cases w₁ with
    | nil => exact False.elim (hne₁ rfl)
    | cons x xs => simpa using hh₁
  have hl_join : (w₁ ++ w₂.tail).getLast hne_join = c := by
    cases w₂ with
    | nil => exact False.elim (hne₂ rfl)
    | cons y ys =>
        cases ys with
        | nil =>
            simp only [List.tail_cons, List.append_nil]
            simp only [List.getLast_singleton] at hl₂
            rw [hl₁, ← hl₂]; exact hh₂.symm
        | cons z zs =>
            simp only [List.tail_cons]
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hl₂
  rwa [hh_join, hl_join] at hsome

/-- Adjacent vertices share the exact same component root `compRoot`. -/
private theorem compRoot_adj_eq {n : Nat} (G : GJSGraph n) {u v : Fin n}
    (hadj : G.adj u v = true) : compRoot G u = compRoot G v := by
  have huv : (allPairsParity G n u v).isSome = true := by
    have h := isSome_allPairsParity_of_any_walk G (w := [u, v]) (List.cons_ne_nil _ _)
      (by simp [IsWalk, hadj])
    exact h
  have hvu : (allPairsParity G n v u).isSome = true := allPairsParity_symm G huv
  have hpred : (fun r : Fin n => (allPairsParity G n r u).isSome) =
      (fun r : Fin n => (allPairsParity G n r v).isSome) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hr => allPairsParity_trans G hr huv, fun hr => allPairsParity_trans G hr hvu⟩
  unfold compRoot
  rw [hpred]
  have hu_ex : ((List.finRange n).find? (fun r => (allPairsParity G n r v).isSome)).isSome = true :=
    List.find?_isSome.mpr ⟨v, List.mem_finRange v, by simp [allPairsParity_self]⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hu_ex
  simp [hr]

/-- `allPairsParity G n (compRoot G u) u` is always `some b`. -/
private theorem allPairsParity_compRoot_isSome {n : Nat} (G : GJSGraph n) (u : Fin n) :
    (allPairsParity G n (compRoot G u) u).isSome = true := by
  unfold compRoot
  have hu_ex : ((List.finRange n).find? (fun r => (allPairsParity G n r u).isSome)).isSome = true :=
    List.find?_isSome.mpr ⟨u, List.mem_finRange u, by simp [allPairsParity_self]⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hu_ex
  simp only [hr]
  have := List.find?_some (p := fun z => (allPairsParity G n z u).isSome) hr
  simpa using this

/-- Every proper `2`-coloring `χ` agrees with `allPairsParity` up to seed color. -/
private theorem allPairsParity_agrees {n : Nat} (G : GJSGraph n) {χ : Fin n → Fin 2}
    (hχ : IsProperKColoring G 2 χ) :
    ∀ (k : Nat) (s v : Fin n) (b : Bool),
      allPairsParity G k s v = some b → χ v = (if b then flipFin2 (χ s) else χ s)
  | 0, s, v, b, h => by
      simp only [allPairsParity] at h
      split at h
      · rename_i heq
        simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.some.injEq] at h; subst h
        rfl
      · cases h
  | k + 1, s, v, b, h => by
      simp only [allPairsParity, relaxParityStep] at h
      cases hprev : allPairsParity G k s v with
      | some b' =>
          simp only [hprev, Option.some.injEq] at h; subst h
          exact allPairsParity_agrees G hχ k s v b' hprev
      | none =>
          simp only [hprev] at h
          cases hfind : (nbrs G v).find? (fun u => (allPairsParity G k s u).isSome) with
          | none => simp [hfind] at h
          | some u =>
              simp only [hfind, Option.map_eq_some_iff] at h
              rcases h with ⟨bu, hbu, hnot⟩
              subst hnot
              have ih_u := allPairsParity_agrees G hχ k s u bu hbu
              have hu_mem : u ∈ nbrs G v := List.mem_of_find?_eq_some hfind
              have hadj : G.adj u v = true := by rw [G.symm]; exact (mem_nbrs_iff G v u).mp hu_mem
              have hne : χ u ≠ χ v := hχ u v hadj
              have hv_flip := ne_fin2_iff_eq_flip.mp hne
              rw [hv_flip, ih_u]
              cases bu <;> simp

/-- **Polynomial-Time `2-COLOR` Exactness (`2-COLOR ∈ P`):** `twoColorDecide G = true` iff `G`
is `2`-colorable. -/
theorem twoColorDecide_eq_true_iff {n : Nat} (G : GJSGraph n) :
    twoColorDecide G = true ↔ IsKColorable G 2 := by
  constructor
  · intro h
    refine ⟨twoColorCandidate G, fun u v hadj => ?_⟩
    unfold twoColorDecide at h
    simp only [List.all_eq_true, bne_iff_ne] at h
    rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact h (u, v) ((mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩)
    · have huv : u = v := Fin.ext heq
      subst huv; rw [G.irrefl] at hadj; cases hadj
    · have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      exact (h (v, u) ((mem_orderedEdges_iff G v u).mpr ⟨hgt, hadj'⟩)).symm
  · rintro ⟨χ, hχ⟩
    unfold twoColorDecide
    simp only [List.all_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ he
    have hadj : G.adj u v = true := ((mem_orderedEdges_iff G u v).mp he).2
    have hroot : compRoot G u = compRoot G v := compRoot_adj_eq G hadj
    obtain ⟨bu, hbu⟩ := Option.isSome_iff_exists.mp (allPairsParity_compRoot_isSome G u)
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp (allPairsParity_compRoot_isSome G v)
    have hcu := allPairsParity_agrees G hχ n (compRoot G u) u bu hbu
    have hcv := allPairsParity_agrees G hχ n (compRoot G u) v bv (by rwa [hroot])
    have hne : χ u ≠ χ v := hχ u v hadj
    have hbu_ne_bv : bu ≠ bv := by
      intro heq
      apply hne
      rw [hcu, hcv, heq]
    unfold twoColorCandidate
    dsimp only
    rw [hbu, hbv]
    cases bu <;> cases bv <;> simp_all

/-! ### 4.2 Polynomial-Time `Δ ≤ 2` Maximum Independent Set & Minimum Vertex Cover -/

/-- Neighbors of `u` lying inside the active vertex subset `alive`. -/
def aliveNbrs {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => v ∈ alive ∧ G.adj u v = true

/-- Membership characterization for `aliveNbrs`. -/
@[simp] private theorem mem_aliveNbrs {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n))
    (u v : Fin n) :
    v ∈ aliveNbrs G alive u ↔ v ∈ alive ∧ G.adj u v = true := by
  simp [aliveNbrs]

/-- In any graph with `HasMaxDeg G Δ`, `aliveNbrs G alive u` has cardinality `≤ Δ`. -/
private theorem aliveNbrs_card_le {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n)) (u : Fin n)
    {Δ : Nat} (hΔ : HasMaxDeg G Δ) :
    (aliveNbrs G alive u).card ≤ Δ := by
  have hsub : aliveNbrs G alive u ⊆ (nbrs G u).toFinset := by
    intro v hv
    simp only [mem_aliveNbrs] at hv
    exact List.mem_toFinset.mpr ((mem_nbrs_iff G u v).mpr hv.2)
  calc
    (aliveNbrs G alive u).card ≤ (nbrs G u).toFinset.card := Finset.card_le_card hsub
    _ = (nbrs G u).length := List.toFinset_card_of_nodup (nodup_nbrs G u)
    _ ≤ Δ := hΔ u

/-- Picks the next neighbor along a `2`-regular cycle in `alive` excluding `prev`. -/
def nextCycleNbr {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n))
    (prev cur : Fin n) : Fin n :=
  match (List.finRange n).find? (fun w => decide (w ∈ alive ∧ G.adj cur w = true ∧ w ≠ prev)) with
  | some w => w
  | none => cur

/-- Builds a reversed walk along a `2`-regular connected cycle starting from `revWalk = [v₁, v₀]`
until closing back at `v₀`, returning the forward cycle list `[v₀, v₁, ..., v_{k-1}]`. -/
def buildCycleRec {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n))
    (v₀ : Fin n) : Nat → List (Fin n) → List (Fin n)
  | 0, revWalk => revWalk.reverse
  | fuel + 1, revWalk =>
      match revWalk with
      | [] => []
      | [_] => revWalk.reverse
      | cur :: prev :: _ =>
          let nxt := nextCycleNbr G alive prev cur
          if nxt == v₀ then revWalk.reverse
          else buildCycleRec G alive v₀ fuel (nxt :: revWalk)

/-- Selects alternating even-indexed elements of a cycle `cyc`, never including the last element. -/
def cycleEvens {α : Type} : List α → List α
  | a :: _ :: rest => a :: cycleEvens rest
  | _ => []

/-- Length of `cycleEvens l` is `l.length / 2`. -/
private theorem cycleEvens_length {α : Type} :
    ∀ l : List α, (cycleEvens l).length = l.length / 2
  | [] => by simp [cycleEvens]
  | [_] => by simp [cycleEvens]
  | _ :: _ :: rest => by
      simp only [cycleEvens, List.length_cons, cycleEvens_length rest]
      omega

/-- Every element of `cycleEvens l` belongs to `l`. -/
private theorem mem_of_mem_cycleEvens {α : Type} :
    ∀ {l : List α} {x : α}, x ∈ cycleEvens l → x ∈ l
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | a :: b :: rest, x, h => by
      simp only [cycleEvens, List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (mem_of_mem_cycleEvens h'))

/-- If `l.Nodup`, then `(cycleEvens l).Nodup`. -/
private theorem cycleEvens_nodup {α : Type} :
    ∀ {l : List α}, l.Nodup → (cycleEvens l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | a :: b :: rest, hnd => by
      have ha : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      refine List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_cons_of_mem b (mem_of_mem_cycleEvens hmem)), ?_⟩
      exact cycleEvens_nodup hnd_rest

/-- Exact fuel-bounded solver for Maximum Independent Set on `Δ ≤ 2` graphs (`O(n²)` steps).
Peels degree-`≤ 1` vertices whenever present, and otherwise alternates along an entire `2`-regular
cycle component (`cycleEvens`). -/
def deg2MaxIndSetFuel {n : Nat} (G : GJSGraph n) :
    Nat → Finset (Fin n) → Finset (Fin n)
  | 0, _ => ∅
  | fuel + 1, alive =>
      match (List.finRange n).find? (fun v => decide (v ∈ alive ∧ (aliveNbrs G alive v).card ≤ 1)) with
      | some v =>
          insert v (deg2MaxIndSetFuel G fuel (alive \ insert v (aliveNbrs G alive v)))
      | none =>
          match (List.finRange n).find? (fun v => decide (v ∈ alive)) with
          | none => ∅
          | some v₀ =>
              if hasMaxDegBool G 2 then
                match (List.finRange n).find? (fun w => decide (w ∈ alive ∧ G.adj v₀ w = true)) with
                | none => insert v₀ (deg2MaxIndSetFuel G fuel (alive \ {v₀}))
                | some v₁ =>
                    let cyc := buildCycleRec G alive v₀ alive.card [v₁, v₀]
                    (cycleEvens cyc).toFinset ∪ deg2MaxIndSetFuel G fuel (alive \ cyc.toFinset)
              else
                insert v₀ (deg2MaxIndSetFuel G fuel (alive \ insert v₀ (aliveNbrs G alive v₀)))

/-- Polynomial-time exact Maximum Independent Set algorithm for `Δ ≤ 2` graphs. -/
def deg2MaxIndSet {n : Nat} (G : GJSGraph n) : Finset (Fin n) :=
  deg2MaxIndSetFuel G n Finset.univ

/-- Polynomial-time exact Minimum Vertex Cover algorithm for `Δ ≤ 2` graphs (via Gallai complement
of `deg2MaxIndSet G`). -/
def deg2MinVertexCover {n : Nat} (G : GJSGraph n) : Finset (Fin n) :=
  Finset.univ \ deg2MaxIndSet G

/-- Helper: every independent set `T` intersects a `Nodup` walk `p` in at most `(p.length + 1) / 2`
vertices. -/
private theorem indSet_walk_card_le {n : Nat} (G : GJSGraph n) {T : Finset (Fin n)}
    (hT : IsIndSet G T) :
    ∀ p : List (Fin n), p.Nodup → IsWalk G p → (T ∩ p.toFinset).card ≤ (p.length + 1) / 2
  | [], _, _ => by simp
  | [a], _, _ => by
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      by_cases ha : a ∈ T <;> simp [ha]
  | a :: b :: rest, hnd, hwalk => by
      simp only [IsWalk] at hwalk
      have hpair : (T ∩ ({a, b} : Finset (Fin n))).card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (T ∩ ({a, b} : Finset (Fin n))).card := by omega
        have hab_card : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have heq_set : T ∩ ({a, b} : Finset (Fin n)) = {a, b} := by
          apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          omega
        have ha_mem : a ∈ T := (Finset.mem_inter.mp (heq_set ▸ Finset.mem_insert_self a {b})).1
        have hb_mem : b ∈ T :=
          (Finset.mem_inter.mp (heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
        have hf := hT a ha_mem b hb_mem
        rw [hwalk.1] at hf
        cases hf
      cases rest with
      | nil =>
          have hsub : T ∩ ([a, b] : List (Fin n)).toFinset ⊆ T ∩ ({a, b} : Finset (Fin n)) := by
            intro x hx
            simpa [Finset.mem_inter, List.mem_toFinset] using hx
          have hle1 := Nat.le_trans (Finset.card_le_card hsub) hpair
          simp only [List.length_cons, List.length_nil]
          omega
      | cons c cs =>
          have hnd_rest : (c :: cs).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
          have ih := indSet_walk_card_le G hT (c :: cs) hnd_rest hwalk.2.2
          have hsplit : (T ∩ (a :: b :: c :: cs).toFinset) ⊆
              (T ∩ ({a, b} : Finset (Fin n))) ∪ (T ∩ (c :: cs).toFinset) := by
            intro x hx
            simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, Finset.mem_union,
              Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨hxT, rfl | rfl | hxrest⟩
            · exact Or.inl ⟨hxT, Or.inl rfl⟩
            · exact Or.inl ⟨hxT, Or.inr rfl⟩
            · exact Or.inr ⟨hxT, hxrest⟩
          have hcard : (T ∩ (a :: b :: c :: cs).toFinset).card ≤
              (T ∩ ({a, b} : Finset (Fin n))).card + (T ∩ (c :: cs).toFinset).card :=
            Nat.le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
          simp only [List.length_cons] at ih ⊢
          omega

/-- Helper splitting any non-empty list as `mid ++ [last]`. -/
private theorem list_eq_append_singleton {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ m x, l = m ++ [x]
  | [] => fun h => False.elim (h rfl)
  | [x] => fun _ => ⟨[], x, rfl⟩
  | a :: b :: bs => fun _ => by
      obtain ⟨m, x, hm⟩ := list_eq_append_singleton (b :: bs) (List.cons_ne_nil _ _)
      exact ⟨a :: m, x, by simp [hm]⟩

/-- On any cycle `cyc` (`cyc.Nodup`, `3 ≤ cyc.length`, `IsWalk G cyc`, `G.adj cyc.getLast cyc.head`),
every independent set `T` satisfies `(T ∩ cyc.toFinset).card ≤ cyc.length / 2`. -/
private theorem indSet_cycle_card_le {n : Nat} (G : GJSGraph n) {T : Finset (Fin n)}
    (hT : IsIndSet G T) {cyc : List (Fin n)} (hnd : cyc.Nodup) (hlen : 3 ≤ cyc.length)
    (hwalk : IsWalk G cyc)
    (hclose : ∀ hne : cyc ≠ [], G.adj (cyc.getLast hne) (cyc.head hne) = true) :
    (T ∩ cyc.toFinset).card ≤ cyc.length / 2 := by
  cases cyc with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest₂ =>
          have hne_c : a :: b :: rest₂ ≠ [] := List.cons_ne_nil _ _
          have hclose' : G.adj ((a :: b :: rest₂).getLast hne_c) a = true := hclose hne_c
          by_cases ha : a ∈ T
          · have hrest_ne : rest₂ ≠ [] := by
              intro hnil; subst hnil; simp at hlen
            obtain ⟨mid, last, hrest₂_rev⟩ := list_eq_append_singleton rest₂ hrest_ne
            have hnd_mid : mid.Nodup := by
              have h1 : (b :: rest₂).Nodup := (List.nodup_cons.mp hnd).2
              have h2 : rest₂.Nodup := (List.nodup_cons.mp h1).2
              rw [hrest₂_rev] at h2
              exact (List.nodup_append.mp h2).1
            have hb_adj : G.adj a b = true := hwalk.1
            have hlast_adj : G.adj last a = true := by
              have hne_r : b :: (mid ++ [last]) ≠ [] := List.cons_ne_nil _ _
              have hne_m : mid ++ [last] ≠ [] :=
                List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              have hlast_eq :
                  (a :: b :: (mid ++ [last])).getLast (List.cons_ne_nil _ _) = last := by
                rw [List.getLast_cons hne_r, List.getLast_cons hne_m]
                simp
              rw [← hlast_eq]
              simpa [hrest₂_rev] using hclose'
            have hb_not : b ∉ T := fun hb => by
              have hf := hT a ha b hb; rw [hb_adj] at hf; cases hf
            have hlast_not : last ∉ T := fun hl => by
              have hf := hT last hl a ha; rw [hlast_adj] at hf; cases hf
            have hsub : T ∩ (a :: b :: rest₂).toFinset ⊆ insert a (T ∩ mid.toFinset) := by
              intro x hx
              simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons, hrest₂_rev,
                List.mem_append, Finset.mem_insert] at hx ⊢
              rcases hx with ⟨hxT, rfl | rfl | hm | hlast_mem⟩
              · exact Or.inl rfl
              · exact False.elim (hb_not hxT)
              · exact Or.inr ⟨hxT, hm⟩
              · have : x = last := by simpa using hlast_mem
                subst this
                exact False.elim (hlast_not hxT)
            have hcard := Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
            have him : (T ∩ mid.toFinset).card ≤ (mid.length + 1) / 2 := by
              cases mid with
              | nil => simp
              | cons m ms =>
                  have hw1 : IsWalk G (b :: ((m :: ms) ++ [last])) := by
                    simpa [hrest₂_rev] using hwalk.2
                  have hwalk_m : IsWalk G (m :: ms) :=
                    isWalk_of_append_singleton G (m :: ms) last (List.cons_ne_nil _ _) hw1.2
                  exact indSet_walk_card_le G hT (m :: ms) hnd_mid hwalk_m
            have hlen_eq : (a :: b :: rest₂).length = mid.length + 3 := by
              rw [hrest₂_rev]; simp [List.length_cons]
            rw [hlen_eq]
            omega
          · have hnd_r : (b :: rest₂).Nodup := (List.nodup_cons.mp hnd).2
            have hwalk_r : IsWalk G (b :: rest₂) := hwalk.2
            have hsub : T ∩ (a :: b :: rest₂).toFinset ⊆ T ∩ (b :: rest₂).toFinset := by
              intro x hx
              simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons] at hx ⊢
              rcases hx with ⟨hxT, rfl | hmem⟩
              · exact False.elim (ha hxT)
              · exact ⟨hxT, hmem⟩
            have hcard := Nat.le_trans (Finset.card_le_card hsub)
              (indSet_walk_card_le G hT (b :: rest₂) hnd_r hwalk_r)
            simp only [List.length_cons] at hcard ⊢
            omega

/-- Every `x ∈ revWalk` (`revWalk` non-empty) produces `revWalk` properties under `buildCycleRec`:
when every `u ∈ alive` has `(aliveNbrs G alive u).card = 2`, `buildCycleRec` produces a valid,
`Nodup`, closed cycle of length `≥ 3` containing `v₀` and closed under `aliveNbrs`. -/
private theorem buildCycleRec_props {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n))
    (h2 : ∀ u ∈ alive, (aliveNbrs G alive u).card = 2)
    (v₀ v₁ : Fin n) (hv₀ : v₀ ∈ alive) (hv₁ : v₁ ∈ alive) (hadj01 : G.adj v₀ v₁ = true) :
    let cyc := buildCycleRec G alive v₀ alive.card [v₁, v₀]
    cyc.Nodup ∧ 3 ≤ cyc.length ∧ IsWalk G cyc ∧
      (∀ u ∈ cyc, u ∈ alive) ∧
      (∀ u ∈ cyc, aliveNbrs G alive u ⊆ cyc.toFinset) ∧
      (∀ hne : cyc ≠ [], G.adj (cyc.getLast hne) (cyc.head hne) = true) := by
  have hne01 : v₀ ≠ v₁ := fun h => by subst h; rw [G.irrefl] at hadj01; cases hadj01
  -- Prove generalized invariant for `buildCycleRec G alive v₀ fuel revWalk`
  have hgen :
      ∀ (fuel : Nat) (revWalk : List (Fin n)),
        revWalk.Nodup →
        ∀ (hlen2 : 2 ≤ revWalk.length),
        revWalk.length + fuel ≥ alive.card + 2 →
        (∀ u ∈ revWalk, u ∈ alive) →
        IsWalk G revWalk →
        (∃ hne : revWalk ≠ [], revWalk.getLast hne = v₀) →
        (∀ y ∈ revWalk.drop 2,
          y ≠ v₀ →
          ∃ a b : Fin n, a ∈ revWalk ∧ b ∈ revWalk ∧ a ≠ b ∧
            a ≠ revWalk.head (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hlen2)) ∧
            b ≠ revWalk.head (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hlen2)) ∧
            G.adj y a = true ∧ G.adj y b = true) →
        let cyc := buildCycleRec G alive v₀ fuel revWalk
        cyc.Nodup ∧ 3 ≤ cyc.length ∧ IsWalk G cyc ∧
          (∀ u ∈ cyc, u ∈ alive) ∧
          (∀ u ∈ cyc, aliveNbrs G alive u ⊆ cyc.toFinset) ∧
          (∀ hne : cyc ≠ [], G.adj (cyc.getLast hne) (cyc.head hne) = true) := by
    intro fuel
    induction fuel with
    | zero =>
        intro revWalk hnd hlen2 hfuel halive _ _ _
        exfalso
        have hcard : revWalk.toFinset.card ≤ alive.card := by
          apply Finset.card_le_card
          intro u hu
          exact halive u (List.mem_toFinset.mp hu)
        have heq := List.toFinset_card_of_nodup hnd
        omega
    | succ f ih =>
        intro revWalk hnd hlen2 hfuel halive hwalk hlast hinter
        cases revWalk with
        | nil => simp at hlen2
        | cons cur rest =>
            cases rest with
            | nil => simp at hlen2
            | cons prev tail =>
                set nxt := nextCycleNbr G alive prev cur
                have hcur_alive : cur ∈ alive := halive cur List.mem_cons_self
                have hprev_alive : prev ∈ alive :=
                  halive prev (List.mem_cons_of_mem _ List.mem_cons_self)
                have hcur_prev_adj : G.adj cur prev = true := hwalk.1
                have hcur_deg2 : (aliveNbrs G alive cur).card = 2 := h2 cur hcur_alive
                have hex_other : ∃ w : Fin n,
                    w ∈ alive ∧ G.adj cur w = true ∧ w ≠ prev := by
                  have hsub_ne : (aliveNbrs G alive cur \ {prev}).Nonempty := by
                    rw [Finset.nonempty_iff_ne_empty]
                    intro hemp
                    have hsub : aliveNbrs G alive cur ⊆ {prev} :=
                      Finset.sdiff_eq_empty_iff_subset.mp hemp
                    have hle := Finset.card_le_card hsub
                    simp [hcur_deg2] at hle
                  rcases hsub_ne with ⟨w, hw⟩
                  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_aliveNbrs] at hw
                  exact ⟨w, hw.1.1, hw.1.2, hw.2⟩
                have hfind_some :
                    ((List.finRange n).find?
                      (fun w => decide (w ∈ alive ∧ G.adj cur w = true ∧ w ≠ prev))).isSome = true := by
                  rcases hex_other with ⟨w, hw1, hw2, hw3⟩
                  exact List.find?_isSome.mpr ⟨w, List.mem_finRange w, by simp [hw1, hw2, hw3]⟩
                obtain ⟨w_found, hw_found⟩ := Option.isSome_iff_exists.mp hfind_some
                have hnxt_eq : nxt = w_found := by dsimp only [nxt, nextCycleNbr]; rw [hw_found]
                have hnxt_prop : nxt ∈ alive ∧ G.adj cur nxt = true ∧ nxt ≠ prev := by
                  have := List.find?_some
                    (p := fun w => decide (w ∈ alive ∧ G.adj cur w = true ∧ w ≠ prev)) hw_found
                  rw [← hnxt_eq] at this
                  simpa using this
                have hnxt_alive : nxt ∈ alive := hnxt_prop.1
                have hcur_nxt_adj : G.adj cur nxt = true := hnxt_prop.2.1
                have hnxt_ne_prev : nxt ≠ prev := hnxt_prop.2.2
                have hnxt_ne_cur : nxt ≠ cur := fun heq => by
                  rw [heq, G.irrefl] at hcur_nxt_adj; cases hcur_nxt_adj
                let goalPred : List (Fin n) → Prop := fun cyc =>
                  cyc.Nodup ∧ 3 ≤ cyc.length ∧ IsWalk G cyc ∧
                    (∀ u ∈ cyc, u ∈ alive) ∧
                    (∀ u ∈ cyc, aliveNbrs G alive u ⊆ cyc.toFinset) ∧
                    (∀ hne : cyc ≠ [], G.adj (cyc.getLast hne) (cyc.head hne) = true)
                by_cases hclose_v₀ : nxt = v₀
                · have hclose_b : (nxt == v₀) = true := beq_iff_eq.mpr hclose_v₀
                  have hstep_t : buildCycleRec G alive v₀ (f + 1) (cur :: prev :: tail) =
                      (cur :: prev :: tail).reverse := by
                    simp [buildCycleRec, hclose_b, nxt]
                  change goalPred (buildCycleRec G alive v₀ (f + 1) (cur :: prev :: tail))
                  rw [hstep_t]
                  have hlen3 : 3 ≤ (cur :: prev :: tail).length := by
                    cases tail with
                    | nil =>
                        simp only [List.getLast_cons (List.cons_ne_nil _ _),
                          List.getLast_singleton] at hlast
                        rcases hlast with ⟨_, hlast_eq⟩
                        rw [hlast_eq] at hnxt_ne_prev
                        exact False.elim (hnxt_ne_prev hclose_v₀)
                    | cons _ _ => simp [List.length_cons]
                  refine ⟨List.nodup_reverse.mpr hnd, by simpa using hlen3,
                    isWalk_reverse G _ hwalk, fun u hu => halive u (List.mem_reverse.mp hu),
                    fun u hu => ?_, fun hne_rev => ?_⟩
                  · have hu' : u ∈ cur :: prev :: tail := List.mem_reverse.mp hu
                    have hcyc_deg : ∀ v ∈ cur :: prev :: tail,
                        ∃ x y : Fin n, x ∈ cur :: prev :: tail ∧ y ∈ cur :: prev :: tail ∧
                          x ≠ y ∧ G.adj v x = true ∧ G.adj v y = true := by
                      intro v hv
                      rcases List.mem_cons.mp hv with rfl | hv_rest
                      · refine ⟨prev, v₀, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_,
                          hcur_prev_adj, hclose_v₀ ▸ hcur_nxt_adj⟩
                        · rcases hlast with ⟨hne_r, hl_r⟩
                          rw [← hl_r]
                          exact List.getLast_mem hne_r
                        · exact fun heq => hnxt_ne_prev (hclose_v₀.trans heq.symm)
                      · by_cases hv0 : v = v₀
                        · have hrev_walk := isWalk_reverse G _ hwalk
                          cases hrev : (cur :: prev :: tail).reverse with
                          | nil => simp at hrev
                          | cons r₀ rrest =>
                              have hr₀ : r₀ = v₀ := by
                                have hhr :
                                    (cur :: prev :: tail).reverse.head? = (cur :: prev :: tail).getLast? :=
                                  List.head?_reverse
                                rw [hrev] at hhr
                                obtain ⟨hne_r, hl_r⟩ := hlast
                                rw [List.getLast?_eq_some_getLast hne_r, hl_r, List.head?_cons] at hhr
                                exact Option.some.inj hhr
                              cases rrest with
                              | nil =>
                                  have hlen1 := congrArg List.length hrev
                                  simp at hlen1
                              | cons r₁ rtail =>
                                  rw [hrev] at hrev_walk
                                  have hadj_r0_r1 : G.adj v₀ r₁ = true := by
                                    rw [← hr₀]; exact hrev_walk.1
                                  have hr1_mem : r₁ ∈ cur :: prev :: tail :=
                                    List.mem_reverse.mp
                                      (by rw [hrev]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                                  have hcur_mem : cur ∈ cur :: prev :: tail := List.mem_cons_self
                                  have hcur_ne_r1 : cur ≠ r₁ := by
                                    intro heq
                                    have hnd_r := List.nodup_reverse.mpr hnd
                                    rw [hrev] at hnd_r
                                    have hl_r : (r₀ :: r₁ :: rtail).length ≥ 3 := by
                                      rw [← hrev, List.length_reverse]; exact hlen3
                                    have heq_last :
                                        (r₀ :: r₁ :: rtail).getLast (List.cons_ne_nil _ _) = cur := by
                                      have hrev2 : (r₀ :: r₁ :: rtail).reverse = cur :: prev :: tail := by
                                        rw [← hrev, List.reverse_reverse]
                                      have hhl :
                                          (r₀ :: r₁ :: rtail).reverse.head
                                            (by rw [hrev2]; exact List.cons_ne_nil _ _) =
                                          (r₀ :: r₁ :: rtail).getLast (List.cons_ne_nil _ _) :=
                                        List.head_reverse _
                                      rw [← hhl]
                                      simp only [hrev2, List.head_cons]
                                    rw [← heq_last] at heq
                                    have hmem_tail :
                                        (r₀ :: r₁ :: rtail).getLast (List.cons_ne_nil _ _) ∈ rtail := by
                                      cases rtail with
                                      | nil => simp at hl_r
                                      | cons z zs =>
                                          simp only [List.getLast_cons (List.cons_ne_nil _ _)]
                                          exact List.getLast_mem (List.cons_ne_nil z zs)
                                    have hnd1 := (List.nodup_cons.mp hnd_r).2
                                    exact (List.nodup_cons.mp hnd1).1 (heq ▸ hmem_tail)
                                  refine ⟨cur, r₁, hcur_mem, hr1_mem, hcur_ne_r1, ?_, ?_⟩
                                  · rw [hv0, G.symm, ← hclose_v₀]; exact hcur_nxt_adj
                                  · rw [hv0]; exact hadj_r0_r1
                        · rcases List.mem_cons.mp hv_rest with rfl | hv_tail
                          · cases tail with
                            | nil =>
                                simp only [List.getLast_cons (List.cons_ne_nil _ _),
                                  List.getLast_singleton] at hlast
                                rcases hlast with ⟨_, hl_r⟩
                                exact False.elim (hv0 hl_r)
                            | cons z zs =>
                                have hcz : cur ≠ z := by
                                  intro heq; subst heq
                                  exact (List.nodup_cons.mp hnd).1
                                    (List.mem_cons_of_mem _ List.mem_cons_self)
                                refine ⟨cur, z, List.mem_cons_self,
                                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                                  hcz, ?_, hwalk.2.1⟩
                                rw [G.symm]; exact hcur_prev_adj
                          · obtain ⟨a, b, ha, hb, hab, _, _, hya, hyb⟩ :=
                              hinter v hv_tail hv0
                            exact ⟨a, b, ha, hb, hab, hya, hyb⟩
                    obtain ⟨x, y, hx, hy, hxy, hux, huy⟩ := hcyc_deg u hu'
                    have hsub_u : ({x, y} : Finset (Fin n)) ⊆ aliveNbrs G alive u := by
                      intro z hz
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl
                      · exact (mem_aliveNbrs G alive u z).mpr ⟨halive z hx, hux⟩
                      · exact (mem_aliveNbrs G alive u z).mpr ⟨halive z hy, huy⟩
                    have hcard_pair : ({x, y} : Finset (Fin n)).card = 2 :=
                      Finset.card_pair hxy
                    have hcard_nbrs : (aliveNbrs G alive u).card = 2 := h2 u (halive u hu')
                    have heq_set : ({x, y} : Finset (Fin n)) = aliveNbrs G alive u :=
                      Finset.eq_of_subset_of_card_le hsub_u (by omega)
                    rw [← heq_set]
                    intro z hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    simp only [List.mem_toFinset, List.mem_reverse]
                    rcases hz with rfl | rfl <;> assumption
                  · have hget : (cur :: prev :: tail).reverse.getLast hne_rev = cur := by simp
                    have hhead : (cur :: prev :: tail).reverse.head hne_rev = v₀ := by
                      obtain ⟨hne_r, hl_r⟩ := hlast
                      rw [List.head_reverse, hl_r]
                    rw [hget, hhead, ← hclose_v₀]
                    exact hcur_nxt_adj
                · have hclose_b : (nxt == v₀) = false := beq_false_of_ne hclose_v₀
                  have hstep_f : buildCycleRec G alive v₀ (f + 1) (cur :: prev :: tail) =
                      buildCycleRec G alive v₀ f (nxt :: cur :: prev :: tail) := by
                    simp [buildCycleRec, hclose_b, nxt]
                  change goalPred (buildCycleRec G alive v₀ (f + 1) (cur :: prev :: tail))
                  rw [hstep_f]
                  have hnxt_not_mem : nxt ∉ cur :: prev :: tail := by
                    intro hmem
                    rcases List.mem_cons.mp hmem with heq | hrest
                    · exact hnxt_ne_cur heq
                    · rcases List.mem_cons.mp hrest with heq | htail
                      · exact hnxt_ne_prev heq
                      · obtain ⟨a, b, ha, hb, hab, hac, hbc, hadja, hadjb⟩ :=
                          hinter nxt htail hclose_v₀
                        have h3 : (insert cur ({a, b} : Finset (Fin n))) ⊆ aliveNbrs G alive nxt := by
                          intro z hz
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with rfl | rfl | rfl
                          · exact (mem_aliveNbrs G alive nxt z).mpr
                              ⟨hcur_alive, by rw [G.symm]; exact hcur_nxt_adj⟩
                          · exact (mem_aliveNbrs G alive nxt z).mpr ⟨halive z ha, hadja⟩
                          · exact (mem_aliveNbrs G alive nxt z).mpr ⟨halive z hb, hadjb⟩
                        have hcard3 : (insert cur ({a, b} : Finset (Fin n))).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
                          simp only [Finset.mem_insert, Finset.mem_singleton]
                          rintro (rfl | rfl)
                          · exact hac rfl
                          · exact hbc rfl
                        have hle2 := h2 nxt hnxt_alive
                        have hle3 := Finset.card_le_card h3
                        omega
                  have hnd' : (nxt :: cur :: prev :: tail).Nodup :=
                    List.nodup_cons.mpr ⟨hnxt_not_mem, hnd⟩
                  have hlen2' : 2 ≤ (nxt :: cur :: prev :: tail).length := by
                    simp [List.length_cons]
                  have hfuel' : (nxt :: cur :: prev :: tail).length + f ≥ alive.card + 2 := by
                    simp [List.length_cons] at hfuel ⊢; omega
                  have halive' : ∀ u ∈ nxt :: cur :: prev :: tail, u ∈ alive := by
                    intro u hu
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact hnxt_alive
                    · exact halive u hu'
                  have hwalk' : IsWalk G (nxt :: cur :: prev :: tail) :=
                    ⟨by rw [G.symm]; exact hcur_nxt_adj, hwalk⟩
                  have hlast' : ∃ hne : nxt :: cur :: prev :: tail ≠ [],
                      (nxt :: cur :: prev :: tail).getLast hne = v₀ := by
                    obtain ⟨hne_r, hl_r⟩ := hlast
                    refine ⟨List.cons_ne_nil _ _, ?_⟩
                    rw [List.getLast_cons hne_r]
                    exact hl_r
                  have hinter' : ∀ y ∈ (nxt :: cur :: prev :: tail).drop 2,
                      y ≠ v₀ →
                      ∃ a b : Fin n, a ∈ nxt :: cur :: prev :: tail ∧
                        b ∈ nxt :: cur :: prev :: tail ∧ a ≠ b ∧ a ≠ nxt ∧ b ≠ nxt ∧
                        G.adj y a = true ∧ G.adj y b = true := by
                    intro y hy hy_ne_v₀
                    simp only [List.drop_succ_cons, List.drop_zero] at hy
                    rcases List.mem_cons.mp hy with rfl | hy_tail
                    · cases tail with
                      | nil =>
                          simp only [List.getLast_cons (List.cons_ne_nil _ _),
                            List.getLast_singleton] at hlast
                          rcases hlast with ⟨_, hl_r⟩
                          exact False.elim (hy_ne_v₀ hl_r)
                      | cons z zs =>
                          have hcz : cur ≠ z := by
                            intro heq; subst heq
                            exact (List.nodup_cons.mp hnd).1
                              (List.mem_cons_of_mem _ List.mem_cons_self)
                          have hne_cn : cur ≠ nxt := hnxt_ne_cur.symm
                          have hne_zn : z ≠ nxt := fun heq => hnxt_not_mem (heq ▸
                            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                          refine ⟨cur, z, List.mem_cons_of_mem _ List.mem_cons_self,
                            List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self)),
                            hcz, hne_cn, hne_zn, ?_, hwalk.2.1⟩
                          rw [G.symm]; exact hcur_prev_adj
                    · obtain ⟨a, b, ha, hb, hab, _, _, hadja, hadjb⟩ :=
                        hinter y hy_tail hy_ne_v₀
                      refine ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb,
                        hab, ?_, ?_, hadja, hadjb⟩
                      · exact fun h => hnxt_not_mem (h ▸ ha)
                      · exact fun h => hnxt_not_mem (h ▸ hb)
                  exact ih (nxt :: cur :: prev :: tail) hnd' hlen2' hfuel' halive' hwalk' hlast' hinter'
  exact hgen alive.card [v₁, v₀]
    (List.nodup_cons.mpr ⟨fun h => hne01 (List.mem_singleton.mp h).symm, List.nodup_singleton _⟩)
    (by simp) (by simp [Nat.add_comm])
    (fun u hu => by
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hnil
      · exact hv₁
      · exact hv₀
      · cases hnil)
    ⟨by rw [G.symm]; exact hadj01, by simp [IsWalk]⟩
    ⟨List.cons_ne_nil _ _, rfl⟩
    (fun y hy _ => by cases hy)

/-- Index-membership characterization of `cycleEvens l`: every member has an even index `2 * j`
with `2 * j + 1 < l.length`. -/
private theorem mem_cycleEvens_iff {α : Type} :
    ∀ (l : List α) (x : α),
      x ∈ cycleEvens l ↔ ∃ (j : Nat) (hj : 2 * j + 1 < l.length), l[2 * j]'(by omega) = x
  | [], x => by simp [cycleEvens]
  | [a], x => by simp [cycleEvens]
  | a :: b :: rest, x => by
      simp only [cycleEvens, List.mem_cons]
      constructor
      · rintro (rfl | hmem)
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨j, hj, hget⟩ := (mem_cycleEvens_iff rest x).mp hmem
          refine ⟨j + 1, by simp [List.length_cons]; omega, ?_⟩
          simpa [Nat.mul_add] using hget
      · rintro ⟨j, hj, hget⟩
        cases j with
        | zero =>
            simp only [Nat.mul_zero, List.getElem_cons_zero] at hget
            exact Or.inl hget.symm
        | succ k =>
            right
            apply (mem_cycleEvens_iff rest x).mpr
            refine ⟨k, by simp [List.length_cons] at hj; omega, ?_⟩
            simpa [Nat.mul_add] using hget

/-- Any adjacent step in `IsWalk G l` satisfies `G.adj l[i] l[i+1] = true`. -/
private theorem isWalk_getElem_adj {n : Nat} (G : GJSGraph n) :
    ∀ (l : List (Fin n)), IsWalk G l → ∀ (i : Nat) (hi : i + 1 < l.length),
      G.adj (l[i]'(by omega)) (l[i + 1]'hi) = true
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | _ :: b :: bs, hwalk, 0, _ => hwalk.1
  | _ :: b :: bs, hwalk, i + 1, hi => by
      simp only [List.getElem_cons_succ]
      have hi' : i + 1 < (b :: bs).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      exact isWalk_getElem_adj G (b :: bs) hwalk.2 i hi'

/-- In a closed `Nodup` cycle `cyc` whose `aliveNbrs` all have cardinality `2` and lie inside `cyc`,
`cycleEvens cyc` is an independent set in `G`. -/
private theorem isIndSet_cycleEvens {n : Nat} (G : GJSGraph n) (alive : Finset (Fin n))
    (h2 : ∀ u ∈ alive, (aliveNbrs G alive u).card = 2)
    {cyc : List (Fin n)} (hnd : cyc.Nodup) (hlen : 3 ≤ cyc.length)
    (halive : ∀ u ∈ cyc, u ∈ alive) (hwalk : IsWalk G cyc)
    (hclose : ∀ hne : cyc ≠ [], G.adj (cyc.getLast hne) (cyc.head hne) = true) :
    IsIndSet G (cycleEvens cyc).toFinset := by
  intro x hx y hy
  by_contra hadj_ne
  have hadj : G.adj x y = true := Bool.eq_true_of_not_eq_false hadj_ne
  have hx_mem : x ∈ cycleEvens cyc := List.mem_toFinset.mp hx
  have hy_mem : y ∈ cycleEvens cyc := List.mem_toFinset.mp hy
  obtain ⟨j, hj, hx_eq⟩ := (mem_cycleEvens_iff cyc x).mp hx_mem
  obtain ⟨k, hk, hy_eq⟩ := (mem_cycleEvens_iff cyc y).mp hy_mem
  let L := cyc.length
  have hL : 3 ≤ L := hlen
  let ip := (2 * j + L - 1) % L
  let inxt := 2 * j + 1
  have hip_lt : ip < L := Nat.mod_lt _ (by omega)
  have hinxt_lt : inxt < L := hk.trans_le (Nat.le_refl _) |> fun _ => hj
  have hip_ne_inxt : ip ≠ inxt := by
    dsimp only [ip, inxt]
    cases j with
    | zero =>
        rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        omega
    | succ j' =>
        have h1 : 2 * (j' + 1) + L - 1 = (2 * (j' + 1) - 1) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * (j' + 1) - 1 < L)]
        omega
  have hadj_ip : G.adj x (cyc[ip]'hip_lt) = true := by
    cases hj0 : j with
    | zero =>
        have hx0 : cyc[0]'(by omega) = x := by simpa [hj0] using hx_eq
        have hip_eq : ip = L - 1 := by
          dsimp only [ip]; rw [hj0, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hne : cyc ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hhead : cyc[0]'(by omega) = cyc.head hne := (List.head_eq_getElem hne).symm
        have hlast : cyc[L - 1]'(by omega) = cyc.getLast hne := (List.getLast_eq_getElem hne).symm
        have hget : cyc[ip]'hip_lt = cyc[L - 1]'(by omega) := by congr 1
        rw [← hx0, hhead, hget, hlast, G.symm]
        exact hclose hne
    | succ j' =>
        have hxj : cyc[2 * (j' + 1)]'(by omega) = x := by simpa [hj0] using hx_eq
        have hip_eq : ip = 2 * (j' + 1) - 1 := by
          dsimp only [ip]
          have h1 : 2 * (j' + 1) + L - 1 = (2 * (j' + 1) - 1) + L := by omega
          rw [hj0, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hstep := isWalk_getElem_adj G cyc hwalk (2 * (j' + 1) - 1) (by omega)
        have hget1 : cyc[ip]'hip_lt = cyc[2 * (j' + 1) - 1]'(by omega) := by congr 1
        have hget2 : cyc[2 * (j' + 1)]'(by omega) = cyc[(2 * (j' + 1) - 1) + 1]'(by omega) :=
          by congr 1
        rw [← hxj, hget1, hget2, G.symm]
        exact hstep
  have hadj_inxt : G.adj x (cyc[inxt]'hinxt_lt) = true := by
    rw [← hx_eq]
    exact isWalk_getElem_adj G cyc hwalk (2 * j) hj
  let getIdx : Fin cyc.length → Fin n := fun idx => cyc[idx]
  have hgetIdx_inj : Function.Injective getIdx := List.nodup_iff_injective_getElem.mp hnd
  have hnd_inj : ∀ {u v : Nat} (hu : u < cyc.length) (hv : v < cyc.length),
      cyc[u]'hu = cyc[v]'hv → u = v := fun {u v} hu hv heq =>
    congrArg Fin.val (hgetIdx_inj (by exact heq : getIdx ⟨u, hu⟩ = getIdx ⟨v, hv⟩))
  have hpair_ne : cyc[ip]'hip_lt ≠ cyc[inxt]'hinxt_lt := by
    intro heq
    exact hip_ne_inxt (hnd_inj hip_lt hinxt_lt heq)
  have hsub_nbrs : ({cyc[ip]'hip_lt, cyc[inxt]'hinxt_lt} : Finset (Fin n)) ⊆
      aliveNbrs G alive x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_aliveNbrs G alive x _).mpr ⟨halive _ (List.getElem_mem hip_lt), hadj_ip⟩
    · exact (mem_aliveNbrs G alive x _).mpr ⟨halive _ (List.getElem_mem hinxt_lt), hadj_inxt⟩
  have hcard2 : (aliveNbrs G alive x).card = 2 := h2 x (halive x (mem_of_mem_cycleEvens hx_mem))
  have heq_nbrs : ({cyc[ip]'hip_lt, cyc[inxt]'hinxt_lt} : Finset (Fin n)) =
      aliveNbrs G alive x :=
    Finset.eq_of_subset_of_card_le hsub_nbrs (by rw [Finset.card_pair hpair_ne, hcard2])
  have hy_in_nbrs : y ∈ aliveNbrs G alive x :=
    (mem_aliveNbrs G alive x y).mpr ⟨halive y (mem_of_mem_cycleEvens hy_mem), hadj⟩
  rw [← heq_nbrs, Finset.mem_insert, Finset.mem_singleton] at hy_in_nbrs
  rcases hy_in_nbrs with hy_ip | hy_inxt
  · have hk_eq : 2 * k = ip := hnd_inj (by omega) hip_lt (hy_eq.trans hy_ip)
    dsimp only [ip] at hk_eq
    cases hj0 : j with
    | zero =>
        rw [hj0, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hk_eq
        omega
    | succ j' =>
        have h1 : 2 * (j' + 1) + L - 1 = (2 * (j' + 1) - 1) + L := by omega
        rw [hj0, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * (j' + 1) - 1 < L)] at hk_eq
        omega
  · have hk_eq : 2 * k = inxt := hnd_inj (by omega) hinxt_lt (hy_eq.trans hy_inxt)
    dsimp only [inxt] at hk_eq
    omega

/-- Main inductive invariant for `deg2MaxIndSetFuel`:
1. For ALL graphs `G` and `alive ⊆ univ`, `deg2MaxIndSetFuel G fuel alive ⊆ alive` and is `IsIndSet G`.
2. When `HasMaxDeg G 2` and `alive.card ≤ fuel`, every `T ⊆ alive` with `IsIndSet G T` satisfies
   `T.card ≤ (deg2MaxIndSetFuel G fuel alive).card`. -/
private theorem deg2MaxIndSetFuel_spec {n : Nat} (G : GJSGraph n) :
    ∀ (fuel : Nat) (alive : Finset (Fin n)),
      deg2MaxIndSetFuel G fuel alive ⊆ alive ∧
      IsIndSet G (deg2MaxIndSetFuel G fuel alive) ∧
      (HasMaxDeg G 2 → alive.card ≤ fuel →
        ∀ T : Finset (Fin n), T ⊆ alive → IsIndSet G T →
          T.card ≤ (deg2MaxIndSetFuel G fuel alive).card)
  | 0, alive => by
      refine ⟨Finset.empty_subset _, (fun _ h _ _ => by cases h), fun _ hle T hT _ => ?_⟩
      have h0 : alive.card = 0 := by omega
      have hTe := Finset.card_le_card hT
      omega
  | fuel + 1, alive => by
      simp only [deg2MaxIndSetFuel]
      cases hleaf :
          (List.finRange n).find? (fun v => decide (v ∈ alive ∧ (aliveNbrs G alive v).card ≤ 1)) with
      | some v =>
          have hv_prop : v ∈ alive ∧ (aliveNbrs G alive v).card ≤ 1 := by
            have := List.find?_some
              (p := fun x => decide (x ∈ alive ∧ (aliveNbrs G alive x).card ≤ 1)) hleaf
            simpa using this
          let Nv := insert v (aliveNbrs G alive v)
          let rest := alive \ Nv
          have hcard_lt : rest.card < alive.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
            exact ⟨v, hv_prop.1, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v _)⟩
          obtain ⟨ih_sub, ih_ind, ih_opt⟩ := deg2MaxIndSetFuel_spec G fuel rest
          refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun hΔ hle T hTsub hTind => ?_⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx_r
            · exact hv_prop.1
            · exact (Finset.mem_sdiff.mp (ih_sub hx_r)).1
          · by_contra hadj_ne
            have hadj : G.adj x y = true := Bool.eq_true_of_not_eq_false hadj_ne
            rcases Finset.mem_insert.mp hx with rfl | hx_r
            · rcases Finset.mem_insert.mp hy with rfl | hy_r
              · rw [G.irrefl] at hadj; cases hadj
              · have hy_rest := ih_sub hy_r
                simp only [rest, Nv, Finset.mem_sdiff, Finset.mem_insert, mem_aliveNbrs,
                  not_or, not_and] at hy_rest
                exact hy_rest.2.2 hy_rest.1 hadj
            · rcases Finset.mem_insert.mp hy with rfl | hy_r
              · have hx_rest := ih_sub hx_r
                simp only [rest, Nv, Finset.mem_sdiff, Finset.mem_insert, mem_aliveNbrs,
                  not_or, not_and] at hx_rest
                rw [G.symm] at hadj
                exact hx_rest.2.2 hx_rest.1 hadj
              · have hf := ih_ind x hx_r y hy_r
                rw [hadj] at hf; cases hf
          · have hNv_hit : (T ∩ Nv).card ≤ 1 := by
              by_contra hgt
              have h2 : 2 ≤ (T ∩ Nv).card := by omega
              have hv_T : v ∈ T := by
                by_contra hv_not
                have hsub : T ∩ Nv ⊆ aliveNbrs G alive v := by
                  intro z hz
                  simp only [Finset.mem_inter, Nv, Finset.mem_insert] at hz
                  rcases hz.2 with rfl | hz_n
                  · exact False.elim (hv_not hz.1)
                  · exact hz_n
                have hle1 := Nat.le_trans (Finset.card_le_card hsub) hv_prop.2
                omega
              have hsub_ex : (T ∩ aliveNbrs G alive v).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have hsub : T ∩ Nv ⊆ {v} := by
                  intro z hz
                  simp only [Finset.mem_inter, Nv, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz.2 with rfl | hz_n
                  · rfl
                  · have : z ∈ T ∩ aliveNbrs G alive v := Finset.mem_inter.mpr ⟨hz.1, hz_n⟩
                    rw [hemp] at this
                    cases this
                have hle1 := Finset.card_le_card hsub
                simp at hle1
                omega
              rcases hsub_ex with ⟨w, hw⟩
              simp only [Finset.mem_inter, mem_aliveNbrs] at hw
              have hf := hTind v hv_T w hw.1
              rw [hw.2.2] at hf; cases hf
            have hT_split : T.card = (T ∩ Nv).card + (T \ Nv).card :=
              (Finset.card_inter_add_card_sdiff T Nv).symm
            have hT_rest_sub : T \ Nv ⊆ rest :=
              Finset.sdiff_subset_sdiff hTsub (Finset.Subset.refl _)
            have hT_rest_ind : IsIndSet G (T \ Nv) := fun x hx y hy =>
              hTind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
            have ih_T := ih_opt hΔ (by omega) (T \ Nv) hT_rest_sub hT_rest_ind
            have hv_not_rest : v ∉ deg2MaxIndSetFuel G fuel rest := fun hmem =>
              (Finset.mem_sdiff.mp (ih_sub hmem)).2 (Finset.mem_insert_self v _)
            rw [Finset.card_insert_of_notMem hv_not_rest]
            omega
      | none =>
          have hdeg_ge2 : ∀ u ∈ alive, 2 ≤ (aliveNbrs G alive u).card := by
            intro u hu
            by_contra hlt
            have hle1 : (aliveNbrs G alive u).card ≤ 1 := by omega
            have hsome : ((List.finRange n).find?
                (fun v => decide (v ∈ alive ∧ (aliveNbrs G alive v).card ≤ 1))).isSome = true :=
              List.find?_isSome.mpr ⟨u, List.mem_finRange u, by simp [hu, hle1]⟩
            rw [hleaf] at hsome
            cases hsome
          cases hany : (List.finRange n).find? (fun v => decide (v ∈ alive)) with
          | none =>
              have hemp : alive = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro u hu
                have hsome : ((List.finRange n).find? (fun v => decide (v ∈ alive))).isSome = true :=
                  List.find?_isSome.mpr ⟨u, List.mem_finRange u, by simp [hu]⟩
                rw [hany] at hsome
                cases hsome
              subst hemp
              refine ⟨Finset.empty_subset _, (fun _ h _ _ => by cases h), fun _ _ T hT _ => ?_⟩
              have hT0 : T = ∅ := Finset.subset_empty.mp hT
              simp [hT0]
          | some v₀ =>
              have hv₀ : v₀ ∈ alive := by
                have := List.find?_some (p := fun v => decide (v ∈ alive)) hany
                simpa using this
              by_cases hmax2 : hasMaxDegBool G 2 = true
              · simp only [hmax2, ↓reduceIte]
                have hΔ : HasMaxDeg G 2 := (hasMaxDegBool_eq_true_iff G 2).mp hmax2
                have h2 : ∀ u ∈ alive, (aliveNbrs G alive u).card = 2 := fun u hu =>
                  Nat.le_antisymm (aliveNbrs_card_le G alive u hΔ) (hdeg_ge2 u hu)
                have hex_v₁ : ((List.finRange n).find?
                    (fun w => decide (w ∈ alive ∧ G.adj v₀ w = true))).isSome = true := by
                  have hne : (aliveNbrs G alive v₀).Nonempty := by
                    rw [← Finset.card_pos, h2 v₀ hv₀]; decide
                  rcases hne with ⟨w, hw⟩
                  simp only [mem_aliveNbrs] at hw
                  exact List.find?_isSome.mpr ⟨w, List.mem_finRange w, by simp [hw]⟩
                obtain ⟨v₁, hv₁_find⟩ := Option.isSome_iff_exists.mp hex_v₁
                simp only [hv₁_find]
                have hv₁_prop : v₁ ∈ alive ∧ G.adj v₀ v₁ = true := by
                  have := List.find?_some (p := fun w => decide (w ∈ alive ∧ G.adj v₀ w = true))
                    hv₁_find
                  simpa using this
                let cyc := buildCycleRec G alive v₀ alive.card [v₁, v₀]
                have ⟨hnd, hlen3, hwalk, hcyc_alive, hcyc_closed, hclose⟩ :=
                  buildCycleRec_props G alive h2 v₀ v₁ hv₀ hv₁_prop.1 hv₁_prop.2
                let rest := alive \ cyc.toFinset
                have hne_c : cyc ≠ [] :=
                  List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hlen3)
                have hcard_lt : rest.card < alive.card := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
                  refine ⟨cyc.head hne_c, hcyc_alive _ (List.head_mem hne_c), fun h =>
                    (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.head_mem hne_c))⟩
                obtain ⟨ih_sub, ih_ind, ih_opt⟩ := deg2MaxIndSetFuel_spec G fuel rest
                have hevens_ind : IsIndSet G (cycleEvens cyc).toFinset :=
                  isIndSet_cycleEvens G alive h2 hnd hlen3 hcyc_alive hwalk hclose
                have hdisj_ev_rest :
                    Disjoint (cycleEvens cyc).toFinset (deg2MaxIndSetFuel G fuel rest) := by
                  rw [Finset.disjoint_left]
                  intro x hx_ev hx_r
                  have hx_cyc : x ∈ cyc.toFinset :=
                    List.mem_toFinset.mpr (mem_of_mem_cycleEvens (List.mem_toFinset.mp hx_ev))
                  exact (Finset.mem_sdiff.mp (ih_sub hx_r)).2 hx_cyc
                refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun _ hle T hTsub hTind => ?_⟩
                · rcases Finset.mem_union.mp hx with hx_ev | hx_r
                  · exact hcyc_alive x (mem_of_mem_cycleEvens (List.mem_toFinset.mp hx_ev))
                  · exact (Finset.mem_sdiff.mp (ih_sub hx_r)).1
                · by_contra hadj_ne
                  have hadj : G.adj x y = true := Bool.eq_true_of_not_eq_false hadj_ne
                  rcases Finset.mem_union.mp hx with hx_ev | hx_r
                  · rcases Finset.mem_union.mp hy with hy_ev | hy_r
                    · have hf := hevens_ind x hx_ev y hy_ev; rw [hadj] at hf; cases hf
                    · have hx_cyc : x ∈ cyc := mem_of_mem_cycleEvens (List.mem_toFinset.mp hx_ev)
                      have hy_r' := ih_sub hy_r
                      have hy_alive := (Finset.mem_sdiff.mp hy_r').1
                      have hy_not_cyc := (Finset.mem_sdiff.mp hy_r').2
                      have hy_nbr : y ∈ aliveNbrs G alive x :=
                        (mem_aliveNbrs G alive x y).mpr ⟨hy_alive, hadj⟩
                      exact hy_not_cyc (hcyc_closed x hx_cyc hy_nbr)
                  · rcases Finset.mem_union.mp hy with hy_ev | hy_r
                    · have hy_cyc : y ∈ cyc := mem_of_mem_cycleEvens (List.mem_toFinset.mp hy_ev)
                      have hx_r' := ih_sub hx_r
                      have hx_alive := (Finset.mem_sdiff.mp hx_r').1
                      have hx_not_cyc := (Finset.mem_sdiff.mp hx_r').2
                      rw [G.symm] at hadj
                      have hx_nbr : x ∈ aliveNbrs G alive y :=
                        (mem_aliveNbrs G alive y x).mpr ⟨hx_alive, hadj⟩
                      exact hx_not_cyc (hcyc_closed y hy_cyc hx_nbr)
                    · have hf := ih_ind x hx_r y hy_r; rw [hadj] at hf; cases hf
                · have hT_split : T.card = (T ∩ cyc.toFinset).card + (T \ cyc.toFinset).card :=
                    (Finset.card_inter_add_card_sdiff T cyc.toFinset).symm
                  have hT_cyc_le := indSet_cycle_card_le G hTind hnd hlen3 hwalk hclose
                  have hT_rest_sub : T \ cyc.toFinset ⊆ rest :=
                    Finset.sdiff_subset_sdiff hTsub (Finset.Subset.refl _)
                  have hT_rest_ind : IsIndSet G (T \ cyc.toFinset) := fun x hx y hy =>
                    hTind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
                  have ih_T := ih_opt hΔ (by omega) (T \ cyc.toFinset) hT_rest_sub hT_rest_ind
                  have hev_card : (cycleEvens cyc).toFinset.card = cyc.length / 2 := by
                    rw [List.toFinset_card_of_nodup (cycleEvens_nodup hnd), cycleEvens_length]
                  rw [Finset.card_union_of_disjoint hdisj_ev_rest, hev_card]
                  dsimp only [cyc, rest] at hT_split hT_cyc_le ih_T hcard_lt ⊢
                  omega
              · have hmax2_b : hasMaxDegBool G 2 = false := Bool.eq_false_iff.mpr hmax2
                simp only [hmax2_b, Bool.false_eq_true, ↓reduceIte]
                have hcard_lt : (alive \ insert v₀ (aliveNbrs G alive v₀)).card < alive.card := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
                  exact ⟨v₀, hv₀, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v₀ _)⟩
                obtain ⟨ih_sub, ih_ind, ih_opt⟩ :=
                  deg2MaxIndSetFuel_spec G fuel (alive \ insert v₀ (aliveNbrs G alive v₀))
                refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun hΔ => ?_⟩
                · rcases Finset.mem_insert.mp hx with rfl | hx_r
                  · exact hv₀
                  · exact (Finset.mem_sdiff.mp (ih_sub hx_r)).1
                · by_contra hadj_ne
                  have hadj : G.adj x y = true := Bool.eq_true_of_not_eq_false hadj_ne
                  rcases Finset.mem_insert.mp hx with rfl | hx_r
                  · rcases Finset.mem_insert.mp hy with rfl | hy_r
                    · rw [G.irrefl] at hadj; cases hadj
                    · have hy_r' := ih_sub hy_r
                      simp only [Finset.mem_sdiff, Finset.mem_insert, mem_aliveNbrs,
                        not_or, not_and] at hy_r'
                      exact hy_r'.2.2 hy_r'.1 hadj
                  · rcases Finset.mem_insert.mp hy with rfl | hy_r
                    · have hx_r' := ih_sub hx_r
                      simp only [Finset.mem_sdiff, Finset.mem_insert, mem_aliveNbrs,
                        not_or, not_and] at hx_r'
                      rw [G.symm] at hadj
                      exact hx_r'.2.2 hx_r'.1 hadj
                    · have hf := ih_ind x hx_r y hy_r; rw [hadj] at hf; cases hf
                · exfalso; exact hmax2 ((hasMaxDegBool_eq_true_iff G 2).mpr hΔ)

/-- `deg2MaxIndSet G` always produces a valid independent set of `G`. -/
theorem deg2MaxIndSet_isIndSet {n : Nat} (G : GJSGraph n) :
    IsIndSet G (deg2MaxIndSet G) :=
  (deg2MaxIndSetFuel_spec G n Finset.univ).2.1

/-- **Polynomial-Time Exactness of `deg2MaxIndSet` (`Δ ≤ 2`):** on every graph with `HasMaxDeg G 2`,
no independent set has larger cardinality than `deg2MaxIndSet G`. -/
theorem deg2MaxIndSet_optimal {n : Nat} (G : GJSGraph n) (hΔ : HasMaxDeg G 2) :
    ∀ S : Finset (Fin n), IsIndSet G S → S.card ≤ (deg2MaxIndSet G).card :=
  fun S hS =>
    (deg2MaxIndSetFuel_spec G n Finset.univ).2.2 hΔ (by simp) S (Finset.subset_univ S) hS

/-- `deg2MinVertexCover G` always produces a valid vertex cover of `G`. -/
theorem deg2MinVertexCover_isVertexCover {n : Nat} (G : GJSGraph n) :
    IsVertexCover G (deg2MinVertexCover G) := by
  rw [vertexCover_iff_indSet_complement]
  have hcomp : Finset.univ \ deg2MinVertexCover G = deg2MaxIndSet G := by
    unfold deg2MinVertexCover
    ext x
    simp
  rw [hcomp]
  exact deg2MaxIndSet_isIndSet G

/-- **Polynomial-Time Exactness of `deg2MinVertexCover` (`Δ ≤ 2`):** on every graph with
`HasMaxDeg G 2`, every vertex cover `C` has `(deg2MinVertexCover G).card ≤ C.card` (`O(n²)`). -/
theorem deg2MinVertexCover_optimal {n : Nat} (G : GJSGraph n) (hΔ : HasMaxDeg G 2) :
    ∀ C : Finset (Fin n), IsVertexCover G C → (deg2MinVertexCover G).card ≤ C.card := by
  intro C hC
  have hSC : IsIndSet G (Finset.univ \ C) := (vertexCover_iff_indSet_complement G C).mp hC
  have hopt := deg2MaxIndSet_optimal G hΔ (Finset.univ \ C) hSC
  have hc1 : (deg2MinVertexCover G).card + (deg2MaxIndSet G).card = n := by
    unfold deg2MinVertexCover
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) (deg2MaxIndSet G)
    simp only [Finset.univ_inter] at this
    simpa [Finset.card_fin] using this
  have hc2 : C.card + (Finset.univ \ C).card = n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) C
    simp only [Finset.univ_inter] at this
    rw [Nat.add_comm] at this
    simpa [Finset.card_fin] using this
  omega

/-- Exact decision procedure for `Δ ≤ 2` Vertex Cover (`HasVertexCover G s`). -/
def deg2VertexCoverDecide {n : Nat} (G : GJSGraph n) (s : Nat) : Bool :=
  decide ((deg2MinVertexCover G).card ≤ s)

/-- Exact correctness of `deg2VertexCoverDecide` on all `Δ ≤ 2` graphs (`VC(Δ ≤ 2) ∈ P`). -/
theorem deg2VertexCoverDecide_eq_true_iff {n : Nat} (G : GJSGraph n) (hΔ : HasMaxDeg G 2)
    (s : Nat) :
    deg2VertexCoverDecide G s = true ↔ HasVertexCover G s := by
  unfold deg2VertexCoverDecide HasVertexCover
  rw [decide_eq_true_eq]
  constructor
  · intro hle
    exact ⟨deg2MinVertexCover G, hle, deg2MinVertexCover_isVertexCover G⟩
  · rintro ⟨C, hCle, hC⟩
    exact Nat.le_trans (deg2MinVertexCover_optimal G hΔ C hC) hCle

/-! ### 4.3 Polynomial-Time `2-SAT` Solver (`O(n³)` Implication-Graph Reachability) -/

/-- Encodes a literal `ℓ` over `Fin n` as a vertex in `Fin (2 * n)` (`2 * v + polarity`). -/
def litToVert {n : Nat} (ℓ : GJS2Lit n) : Fin (2 * n) :=
  ⟨2 * ℓ.var.val + if ℓ.neg then 1 else 0, by
    have := ℓ.var.isLt
    have hb : (if ℓ.neg then 1 else 0) ≤ 1 := by
      by_cases h : ℓ.neg = true
      · simp [h]
      · simp [h]
    omega⟩

/-- Flips the polarity bit of an implication-graph vertex `u : Fin (2 * n)`. -/
def flipVert {n : Nat} (u : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (u.val / 2) + (1 - u.val % 2), by have := u.isLt; omega⟩

/-- Positive literal vertex for variable `i : Fin n`. -/
def posVert {n : Nat} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- Negative literal vertex for variable `i : Fin n`. -/
def negVert {n : Nat} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- `flipVert` is an involution. -/
@[simp] private theorem flipVert_flipVert {n : Nat} (u : Fin (2 * n)) :
    flipVert (flipVert u) = u := by
  ext
  unfold flipVert
  dsimp only
  omega

/-- `litToVert (negGJS2Lit ℓ) = flipVert (litToVert ℓ)`. -/
@[simp] private theorem litToVert_neg {n : Nat} (ℓ : GJS2Lit n) :
    litToVert (negGJS2Lit ℓ) = flipVert (litToVert ℓ) := by
  ext
  rcases ℓ with ⟨v, neg⟩
  unfold litToVert negGJS2Lit flipVert
  cases neg
  · simp
  · simp; omega

/-- `flipVert (posVert i) = negVert i` and `flipVert (negVert i) = posVert i`. -/
@[simp] private theorem flipVert_posVert {n : Nat} (i : Fin n) :
    flipVert (posVert i) = negVert i := by
  ext; unfold flipVert posVert negVert; dsimp only; omega

@[simp] private theorem flipVert_negVert {n : Nat} (i : Fin n) :
    flipVert (negVert i) = posVert i := by
  ext; unfold flipVert posVert negVert; dsimp only; omega

/-- Evaluates an implication-graph vertex `u : Fin (2 * n)` under assignment `a : Fin n → Bool`. -/
def evalVert {n : Nat} (a : Fin n → Bool) (u : Fin (2 * n)) : Bool :=
  if h : u.val / 2 < n then
    let b := a ⟨u.val / 2, h⟩
    if u.val % 2 == 1 then !b else b
  else false

/-- Evaluating `litToVert ℓ` agrees with `evalGJS2Lit a ℓ`. -/
private theorem evalVert_litToVert {n : Nat} (a : Fin n → Bool) (ℓ : GJS2Lit n) :
    evalVert a (litToVert ℓ) = evalGJS2Lit a ℓ := by
  rcases ℓ with ⟨v, neg⟩
  unfold evalVert litToVert evalGJS2Lit
  have hi := v.isLt
  cases neg with
  | false =>
      simp [hi]
  | true =>
      have hdiv : (2 * v.val + 1) / 2 = v.val := by omega
      have hmod : (2 * v.val + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, hi]

/-- Evaluating `flipVert u` negates `evalVert a u`. -/
@[simp] private theorem evalVert_flipVert {n : Nat} (a : Fin n → Bool) (u : Fin (2 * n)) :
    evalVert a (flipVert u) = !(evalVert a u) := by
  unfold evalVert flipVert
  have hu := u.isLt
  have h1 : (2 * (u.val / 2) + (1 - u.val % 2)) / 2 = u.val / 2 := by omega
  have h2 : (u.val / 2) < n := by omega
  have hmod : (2 * (u.val / 2) + (1 - u.val % 2)) % 2 = 1 - u.val % 2 := by omega
  simp only [h1, h2, hmod, ↓reduceDIte]
  by_cases hm : u.val % 2 = 1
  · simp [hm]
  · have hm0 : u.val % 2 = 0 := by omega
    simp [hm0]

/-- Directed implication edge `(u → v)` in the `2 * n`-vertex implication graph of `φ`. -/
def impAdj {n : Nat} (φ : GJS2SAT n) (u v : Fin (2 * n)) : Bool :=
  φ.any fun c =>
    (u == litToVert (negGJS2Lit c.1) && v == litToVert c.2) ||
    (u == litToVert (negGJS2Lit c.2) && v == litToVert c.1)

/-- Contrapositive symmetry of `impAdj`: `impAdj φ u v = impAdj φ (flipVert v) (flipVert u)`. -/
private theorem impAdj_skew {n : Nat} (φ : GJS2SAT n) (u v : Fin (2 * n)) :
    impAdj φ u v = impAdj φ (flipVert v) (flipVert u) := by
  unfold impAdj
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨c, hc, h⟩
  · refine ⟨c, hc, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; simp [flipVert_flipVert]
    · left; simp [flipVert_flipVert]
  · refine ⟨c, hc, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have hv : v = litToVert c.1 := by
        simpa [flipVert_flipVert] using congrArg flipVert h1
      have hu : u = litToVert (negGJS2Lit c.2) := by
        have := congrArg flipVert h2
        simpa [flipVert_flipVert] using this
      exact ⟨hu, hv⟩
    · left
      have hv : v = litToVert c.2 := by
        simpa [flipVert_flipVert] using congrArg flipVert h1
      have hu : u = litToVert (negGJS2Lit c.1) := by
        have := congrArg flipVert h2
        simpa [flipVert_flipVert] using this
      exact ⟨hu, hv⟩

/-- Computes reachability matrix up to `k` directed implication steps in `O(n³)` total operations. -/
def impReach {n : Nat} (φ : GJS2SAT n) : Nat → Fin (2 * n) → Fin (2 * n) → Bool
  | 0 => fun u v => u == v
  | k + 1 =>
      let prev := impReach φ k
      fun u v => prev u v || (List.finRange (2 * n)).any (fun w => prev u w && impAdj φ w v)

/-- Polynomial-time (`O(n³)`) decider for `2-SAT` (`2-SAT ∈ P`). -/
def twoSATDecide {n : Nat} (φ : GJS2SAT n) : Bool :=
  let reach := impReach φ (2 * n)
  (List.finRange n).all fun i => !(reach (posVert i) (negVert i) && reach (negVert i) (posVert i))

/-- Reflexivity of `impReach`. -/
private theorem impReach_refl {n : Nat} (φ : GJS2SAT n) (u : Fin (2 * n)) :
    ∀ k : Nat, impReach φ k u u = true
  | 0 => by simp [impReach]
  | k + 1 => by simp [impReach, impReach_refl φ u k]

/-- Monotonicity of `impReach` in step count `k`. -/
private theorem impReach_mono {n : Nat} (φ : GJS2SAT n) {u v : Fin (2 * n)} :
    ∀ {k m : Nat}, k ≤ m → impReach φ k u v = true → impReach φ m u v = true := by
  intro k m
  induction m generalizing k with
  | zero =>
      intro hkm hk
      have : k = 0 := by omega
      subst this; exact hk
  | succ m ih =>
      intro hkm hk
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · exact hk
      · have hm := ih (Nat.lt_succ_iff.mp hlt) hk
        simp [impReach, hm]

/-- Single forward edge step for `impReach`. -/
private theorem impReach_step {n : Nat} (φ : GJS2SAT n) {k : Nat} {u w v : Fin (2 * n)}
    (huw : impReach φ k u w = true) (hwv : impAdj φ w v = true) :
    impReach φ (k + 1) u v = true := by
  simp only [impReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  right
  exact ⟨w, List.mem_finRange w, huw, hwv⟩

/-- Directed implication walk in the `2 * n`-vertex implication graph of `φ`. -/
def IsDirWalk {n : Nat} (φ : GJS2SAT n) : List (Fin (2 * n)) → Prop
  | [] => True
  | [_] => True
  | a :: b :: bs => impAdj φ a b = true ∧ IsDirWalk φ (b :: bs)

/-- Appending an adjacent vertex on the right preserves `IsDirWalk`. -/
private theorem isDirWalk_append_singleton {n : Nat} (φ : GJS2SAT n) :
    ∀ (xs : List (Fin (2 * n))) (hne : xs ≠ []) (v : Fin (2 * n)),
      IsDirWalk φ xs → impAdj φ (xs.getLast hne) v = true → IsDirWalk φ (xs ++ [v])
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [x], _, v, _, hadj => by
      simp only [List.getLast_singleton] at hadj
      exact ⟨hadj, trivial⟩
  | x :: y :: ys, _, v, hwalk, hadj => by
      simp only [IsDirWalk] at hwalk
      have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
      have hlast' : (y :: ys).getLast hne' = (x :: y :: ys).getLast (List.cons_ne_nil _ _) :=
        (List.getLast_cons hne').symm
      simp only [List.cons_append, IsDirWalk, hwalk.1, true_and]
      exact isDirWalk_append_singleton φ (y :: ys) hne' v hwalk.2 (by rwa [hlast'])

/-- Prefix extraction of `IsDirWalk` from `w ++ [v]`. -/
private theorem isDirWalk_of_append_singleton {n : Nat} (φ : GJS2SAT n) :
    ∀ (w : List (Fin (2 * n))) (v : Fin (2 * n)),
      IsDirWalk φ (w ++ [v]) → IsDirWalk φ w
  | [], _ => fun _ => trivial
  | [_], _ => fun _ => trivial
  | _ :: b :: bs, v => fun h =>
      ⟨h.1, isDirWalk_of_append_singleton φ (b :: bs) v h.2⟩

/-- Adjacency of the final edge in `w ++ [v]` under `IsDirWalk`. -/
private theorem dirWalk_last_adj {n : Nat} (φ : GJS2SAT n) :
    ∀ (w : List (Fin (2 * n))) (hne : w ≠ []) (v : Fin (2 * n)),
      IsDirWalk φ (w ++ [v]) → impAdj φ (w.getLast hne) v = true
  | [], hne, _ => fun _ => False.elim (hne rfl)
  | [_], _, _ => fun h => by simpa [IsDirWalk] using h.1
  | _ :: b :: bs, _, v => fun h => by
      simpa [List.getLast_cons (List.cons_ne_nil b bs)] using
        dirWalk_last_adj φ (b :: bs) (List.cons_ne_nil b bs) v h.2

/-- Every `impReach φ k u v = true` yields a directed walk from `u` to `v`. -/
private theorem impReach_to_dirWalk {n : Nat} (φ : GJS2SAT n) :
    ∀ (k : Nat) (u v : Fin (2 * n)),
      impReach φ k u v = true →
      ∃ w : List (Fin (2 * n)), ∃ hne : w ≠ [],
        IsDirWalk φ w ∧ w.head hne = u ∧ w.getLast hne = v
  | 0, u, v, huv => by
      simp only [impReach, beq_iff_eq] at huv; subst huv
      exact ⟨[u], List.cons_ne_nil _ _, trivial, rfl, rfl⟩
  | k + 1, u, v, huv => by
      simp only [impReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at huv
      rcases huv with huv' | ⟨w, _, huw, hwv⟩
      · exact impReach_to_dirWalk φ k u v huv'
      · obtain ⟨ws, hne, hwalk, hhead, hlast⟩ := impReach_to_dirWalk φ k u w huw
        refine ⟨ws ++ [v], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          isDirWalk_append_singleton φ ws hne v hwalk (by rwa [hlast]), ?_, by simp⟩
        cases ws with
        | nil => exact False.elim (hne rfl)
        | cons x xs => simpa using hhead

/-- Any directed walk `w` makes `impReach φ (w.length - 1) w.head w.getLast = true`. -/
private theorem impReach_of_dirWalk_len {n : Nat} (φ : GJS2SAT n) :
    ∀ (w : List (Fin (2 * n))) (hne : w ≠ []),
      IsDirWalk φ w → impReach φ (w.length - 1) (w.head hne) (w.getLast hne) = true := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro hne; exact False.elim (hne rfl)
  | append_singleton xs v ih =>
      intro hne hwalk
      cases xs with
      | nil => simp [impReach_refl]
      | cons y ys =>
          have hne_xs : y :: ys ≠ [] := List.cons_ne_nil _ _
          have hwalk_xs := isDirWalk_of_append_singleton φ (y :: ys) v hwalk
          have hadj := dirWalk_last_adj φ (y :: ys) hne_xs v hwalk
          have ih_res := ih hne_xs hwalk_xs
          have hstep := impReach_step φ ih_res hadj
          have hlen : (y :: ys ++ [v]).length - 1 = (y :: ys).length - 1 + 1 := by
            simp [List.length_cons]
          have hhead : (y :: ys ++ [v]).head hne = (y :: ys).head hne_xs := rfl
          have hlast : (y :: ys ++ [v]).getLast hne = v := by simp
          rw [hlen, hhead, hlast]
          exact hstep

/-- `trimCycle` on directed implication walks preserves `IsDirWalk` and `Nodup`. -/
private theorem trimDirCycle_props {n : Nat} (φ : GJS2SAT n) (x : Fin (2 * n)) :
    ∀ (xs : List (Fin (2 * n))) (hx : x ∈ xs),
      IsDirWalk φ xs → xs.Nodup →
      ∃ hne : trimCycle x xs ≠ [],
        (trimCycle x xs).head hne = x ∧
        (trimCycle x xs).getLast hne = xs.getLast (List.ne_nil_of_mem hx) ∧
        IsDirWalk φ (trimCycle x xs) ∧ (trimCycle x xs).Nodup
  | [], hx, _, _ => by cases hx
  | y :: ys, hx, hwalk, hnd => by
      by_cases hxy : x = y
      · subst hxy
        have htc : trimCycle x (x :: ys) = x :: ys := by simp [trimCycle]
        refine ⟨by simp [htc], by simp [htc], by simp [htc],
          by simpa [htc] using hwalk, by simpa [htc] using hnd⟩
      · have hxy_b : (x == y) = false := beq_false_of_ne hxy
        have htc : trimCycle x (y :: ys) = trimCycle x ys := by simp [trimCycle, hxy_b]
        have hx' : x ∈ ys := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact False.elim (hxy rfl)
          · exact hmem
        have hwalk' : IsDirWalk φ ys := by
          cases ys with
          | nil => cases hx'
          | cons _ _ => exact hwalk.2
        have hnd' : ys.Nodup := (List.nodup_cons.mp hnd).2
        obtain ⟨hne, hhead, hlast, hw, hnd_t⟩ := trimDirCycle_props φ x ys hx' hwalk' hnd'
        refine ⟨by simpa [htc] using hne, by simpa [htc] using hhead, ?_,
          by simpa [htc] using hw, by simpa [htc] using hnd_t⟩
        have hne_ys : ys ≠ [] := List.ne_nil_of_mem hx'
        simpa [htc, List.getLast_cons hne_ys] using hlast

/-- `dedupWalk` preserves directed walk validity, endpoints, and `Nodup`. -/
private theorem dedupDirWalk_props {n : Nat} (φ : GJS2SAT n) :
    ∀ (w : List (Fin (2 * n))) (hne : w ≠ []),
      IsDirWalk φ w →
      ∃ hne' : dedupWalk w ≠ [],
        (dedupWalk w).head hne' = w.head hne ∧
        (dedupWalk w).getLast hne' = w.getLast hne ∧
        IsDirWalk φ (dedupWalk w) ∧ (dedupWalk w).Nodup
  | [], hne, _ => False.elim (hne rfl)
  | [_], _, _ =>
      ⟨List.cons_ne_nil _ _, by simp [dedupWalk], by simp [dedupWalk],
       by simp [dedupWalk, IsDirWalk], by simp [dedupWalk]⟩
  | x :: y :: ys, _, hwalk => by
      have hne_y : y :: ys ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hne', hhead', hlast', hw', hnd'⟩ := dedupDirWalk_props φ (y :: ys) hne_y hwalk.2
      have hstep : dedupWalk (x :: y :: ys) =
          if x ∈ dedupWalk (y :: ys) then trimCycle x (dedupWalk (y :: ys))
          else x :: dedupWalk (y :: ys) := rfl
      by_cases hmem : x ∈ dedupWalk (y :: ys)
      · have hdw_eq : dedupWalk (x :: y :: ys) = trimCycle x (dedupWalk (y :: ys)) := by
          simpa [hmem] using hstep
        obtain ⟨hnt, hht, hlt, hwt, hndt⟩ :=
          trimDirCycle_props φ x (dedupWalk (y :: ys)) hmem hw' hnd'
        refine ⟨by simpa [hdw_eq] using hnt, by simpa [hdw_eq] using hht, ?_,
          by simpa [hdw_eq] using hwt, by simpa [hdw_eq] using hndt⟩
        simp only [hdw_eq, hlt, hlast', List.getLast_cons hne_y]
      · have hdw_eq : dedupWalk (x :: y :: ys) = x :: dedupWalk (y :: ys) := by
          simpa [hmem] using hstep
        refine ⟨by simp [hdw_eq], by simp [hdw_eq], ?_, ?_, ?_⟩
        · simp only [hdw_eq, List.getLast_cons hne', hlast', List.getLast_cons hne_y]
        · cases hdw : dedupWalk (y :: ys) with
          | nil => exact False.elim (hne' hdw)
          | cons z zs =>
              have hzy : z = y := by
                have := hhead'; simp only [hdw, List.head_cons] at this; exact this
              subst hzy
              rw [hdw_eq, hdw]
              exact ⟨hwalk.1, by simpa [hdw] using hw'⟩
        · rw [hdw_eq]
          exact List.nodup_cons.mpr ⟨hmem, hnd'⟩

/-- Any directed walk implies `impReach φ (2 * n)` (`length ≤ 2 * n`). -/
private theorem impReach_of_any_dirWalk {n : Nat} (φ : GJS2SAT n)
    {w : List (Fin (2 * n))} (hne : w ≠ []) (hwalk : IsDirWalk φ w) :
    impReach φ (2 * n) (w.head hne) (w.getLast hne) = true := by
  obtain ⟨hne', hhead', hlast', hw', hnd'⟩ := dedupDirWalk_props φ w hne hwalk
  have hlen : (dedupWalk w).length - 1 ≤ 2 * n := by
    have := nodup_fin_length_le (dedupWalk w) hnd'
    omega
  have hr := impReach_of_dirWalk_len φ (dedupWalk w) hne' hw'
  rw [hhead', hlast'] at hr
  exact impReach_mono φ hlen hr

/-- Transitivity of `impReach φ (2 * n)`. -/
private theorem impReach_trans {n : Nat} (φ : GJS2SAT n) {a b c : Fin (2 * n)}
    (hab : impReach φ (2 * n) a b = true) (hbc : impReach φ (2 * n) b c = true) :
    impReach φ (2 * n) a c = true := by
  obtain ⟨w₁, hne₁, hw₁, hh₁, hl₁⟩ := impReach_to_dirWalk φ (2 * n) a b hab
  obtain ⟨w₂, hne₂, hw₂, hh₂, hl₂⟩ := impReach_to_dirWalk φ (2 * n) b c hbc
  have hmid : w₁.getLast hne₁ = w₂.head hne₂ := by rw [hl₁, hh₂]
  have hw_join : IsDirWalk φ (w₁ ++ w₂.tail) := by
    clear * - hw₁ hw₂ hmid
    induction w₁ with
    | nil => exact False.elim (hne₁ rfl)
    | cons x xs ih =>
        cases xs with
        | nil =>
            cases w₂ with
            | nil => exact False.elim (hne₂ rfl)
            | cons y ys =>
                cases ys with
                | nil => trivial
                | cons z zs =>
                    simp only [List.getLast_singleton, List.head_cons] at hmid
                    subst hmid; simpa using hw₂
        | cons x' xs' =>
            have hne' : x' :: xs' ≠ [] := List.cons_ne_nil _ _
            have hmid' : (x' :: xs').getLast hne' = w₂.head hne₂ := by
              simpa [List.getLast_cons hne'] using hmid
            exact ⟨hw₁.1, ih hne' hw₁.2 hmid'⟩
  have hne_join : w₁ ++ w₂.tail ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ _
  have hr := impReach_of_any_dirWalk φ hne_join hw_join
  have hh_join : (w₁ ++ w₂.tail).head hne_join = a := by
    cases w₁ with
    | nil => exact False.elim (hne₁ rfl)
    | cons x xs => simpa using hh₁
  have hl_join : (w₁ ++ w₂.tail).getLast hne_join = c := by
    cases w₂ with
    | nil => exact False.elim (hne₂ rfl)
    | cons y ys =>
        cases ys with
        | nil =>
            simp only [List.tail_cons, List.append_nil]
            simp only [List.getLast_singleton] at hl₂
            rw [hl₁, ← hl₂]; exact hh₂.symm
        | cons z zs =>
            simp only [List.tail_cons]
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hl₂
  rwa [hh_join, hl_join] at hr

/-- Contrapositive skew symmetry of `impReach φ (2 * n)`: `u →* v` iff `¬v →* ¬u`. -/
private theorem impReach_skew {n : Nat} (φ : GJS2SAT n) (u v : Fin (2 * n)) :
    impReach φ (2 * n) u v = impReach φ (2 * n) (flipVert v) (flipVert u) := by
  have hdir : ∀ a b : Fin (2 * n),
      impReach φ (2 * n) a b = true → impReach φ (2 * n) (flipVert b) (flipVert a) = true := by
    intro a b hab
    obtain ⟨w, hne, hwalk, hhead, hlast⟩ := impReach_to_dirWalk φ (2 * n) a b hab
    have hrev_walk : IsDirWalk φ (w.reverse.map flipVert) := by
      clear * - hwalk
      induction w with
      | nil => trivial
      | cons x xs ih =>
          cases xs with
          | nil => simp [IsDirWalk]
          | cons y ys =>
              have ih' := ih hwalk.2
              have hne_r : ((y :: ys).reverse.map flipVert) ≠ [] := by simp
              have hlast_r : ((y :: ys).reverse.map flipVert).getLast hne_r = flipVert y := by simp
              have hadj_r : impAdj φ (flipVert y) (flipVert x) = true := by
                rw [← impAdj_skew]; exact hwalk.1
              simpa [List.reverse_cons, List.map_append] using
                isDirWalk_append_singleton φ _ hne_r (flipVert x) ih' (by rwa [hlast_r])
    have hne_rw : w.reverse.map flipVert ≠ [] := by simp [hne]
    have hr := impReach_of_any_dirWalk φ hne_rw hrev_walk
    have hh_rw : (w.reverse.map flipVert).head hne_rw = flipVert b := by
      simp [List.head_reverse, hlast]
    have hl_rw : (w.reverse.map flipVert).getLast hne_rw = flipVert a := by
      simp [List.getLast_reverse, hhead]
    rwa [hh_rw, hl_rw] at hr
  apply Bool.eq_iff_iff.mpr
  refine ⟨hdir u v, fun h => ?_⟩
  simpa [flipVert_flipVert] using hdir (flipVert v) (flipVert u) h

/-- Soundness of implication reachability under any satisfying assignment `a`. -/
private theorem impReach_sound {n : Nat} (φ : GJS2SAT n) {a : Fin n → Bool}
    (ha : ∀ c ∈ φ, evalGJS2Clause a c = true) :
    ∀ (k : Nat) (u v : Fin (2 * n)),
      impReach φ k u v = true → evalVert a u = true → evalVert a v = true
  | 0, u, v, huv, hu => by
      simp only [impReach, beq_iff_eq] at huv
      subst huv; exact hu
  | k + 1, u, v, huv, hu => by
      simp only [impReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at huv
      rcases huv with huv' | ⟨w, _, huw, hwv⟩
      · exact impReach_sound φ ha k u v huv' hu
      · have hw := impReach_sound φ ha k u w huw hu
        unfold impAdj at hwv
        simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hwv
        rcases hwv with ⟨c, hc, hce⟩
        have hcl := ha c hc
        unfold evalGJS2Clause at hcl
        rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [evalVert_litToVert]
          rw [litToVert_neg, evalVert_flipVert, evalVert_litToVert] at hw
          cases h1 : evalGJS2Lit a c.1 <;> simp_all
        · rw [evalVert_litToVert]
          rw [litToVert_neg, evalVert_flipVert, evalVert_litToVert] at hw
          cases h2 : evalGJS2Lit a c.2 <;> simp_all

/-- Iterative closed-set construction for `2-SAT` completeness: processes variables `0..m-1`
keeping assigned literal set `A` upward-closed under `reach := impReach φ (2 * n)` and
consistent (`∀ u ∈ A, flipVert u ∉ A`). -/
def twoSATCloseStep {n : Nat} (reach : Fin (2 * n) → Fin (2 * n) → Bool)
    (A : Finset (Fin (2 * n))) (i : Fin n) : Finset (Fin (2 * n)) :=
  if posVert i ∈ A ∨ negVert i ∈ A then A
  else
    let seed := if reach (posVert i) (negVert i) then negVert i else posVert i
    A ∪ Finset.univ.filter (fun v => reach seed v = true)

/-- **Polynomial-Time `2-SAT` Exactness (`2-SAT ∈ P`):** `twoSATDecide φ = true ↔ IsSat2SAT φ`. -/
theorem twoSATDecide_eq_true_iff {n : Nat} (φ : GJS2SAT n) :
    twoSATDecide φ = true ↔ IsSat2SAT φ := by
  let reach := impReach φ (2 * n)
  constructor
  · intro hdec
    have hno_contra : ∀ i : Fin n,
        ¬(reach (posVert i) (negVert i) = true ∧ reach (negVert i) (posVert i) = true) := by
      intro i ⟨hp, hn⟩
      unfold twoSATDecide at hdec
      simp only [List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
        Bool.and_eq_false_iff, true_implies] at hdec
      rcases hdec i with h1 | h2
      · exact Bool.false_ne_true (h1 ▸ hp)
      · exact Bool.false_ne_true (h2 ▸ hn)
    -- Fold `twoSATCloseStep` over `List.finRange n` starting from `∅`!
    let Afinal : Finset (Fin (2 * n)) :=
      (List.finRange n).foldl (twoSATCloseStep reach) ∅
    have hstep_inv : ∀ (A : Finset (Fin (2 * n))) (i : Fin n),
        (∀ u v, u ∈ A → reach u v = true → v ∈ A) →
        (∀ u ∈ A, flipVert u ∉ A) →
        (∀ u v, u ∈ twoSATCloseStep reach A i → reach u v = true →
          v ∈ twoSATCloseStep reach A i) ∧
        (∀ u ∈ twoSATCloseStep reach A i, flipVert u ∉ twoSATCloseStep reach A i) ∧
        (posVert i ∈ twoSATCloseStep reach A i ∨ negVert i ∈ twoSATCloseStep reach A i) ∧
        (∀ x ∈ A, x ∈ twoSATCloseStep reach A i) := by
      intro A i hcl hcon
      by_cases hmem : posVert i ∈ A ∨ negVert i ∈ A
      · have hst : twoSATCloseStep reach A i = A := by simp [twoSATCloseStep, hmem]
        rw [hst]
        exact ⟨hcl, hcon, hmem, fun x hx => hx⟩
      · have hmem_pn := not_or.mp hmem
        have hcore : ∀ (seed : Fin (2 * n)),
            reach seed (flipVert seed) = false → flipVert seed ∉ A →
            let S := A ∪ Finset.univ.filter (fun v => reach seed v = true)
            (∀ u v, u ∈ S → reach u v = true → v ∈ S) ∧
            (∀ u ∈ S, flipVert u ∉ S) ∧
            seed ∈ S ∧
            (∀ x ∈ A, x ∈ S) := by
          intro seed hseed_ok hseed_not_mem S
          refine ⟨?_, ?_, ?_, fun x hx => Finset.mem_union_left _ hx⟩
          · intro u v hu huv
            rcases Finset.mem_union.mp hu with huA | huS
            · exact Finset.mem_union_left _ (hcl u v huA huv)
            · have hsu : reach seed u = true := (Finset.mem_filter.mp huS).2
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ v, impReach_trans φ hsu huv⟩)
          · intro u hu hfu
            rcases Finset.mem_union.mp hu with huA | huS <;>
            rcases Finset.mem_union.mp hfu with hfuA | hfuS
            · exact hcon u huA hfuA
            · have hs_fu : reach seed (flipVert u) = true := (Finset.mem_filter.mp hfuS).2
              have hu_fs : reach u (flipVert seed) = true := by
                change impReach φ (2 * n) u (flipVert seed) = true
                rw [impReach_skew φ u (flipVert seed), flipVert_flipVert]
                exact hs_fu
              exact hseed_not_mem (hcl u (flipVert seed) huA hu_fs)
            · have hsu : reach seed u = true := (Finset.mem_filter.mp huS).2
              have hfu_fs : reach (flipVert u) (flipVert seed) = true := by
                change impReach φ (2 * n) (flipVert u) (flipVert seed) = true
                rw [impReach_skew φ (flipVert u) (flipVert seed),
                  flipVert_flipVert, flipVert_flipVert]
                exact hsu
              exact hseed_not_mem (hcl (flipVert u) (flipVert seed) hfuA hfu_fs)
            · have hsu : reach seed u = true := (Finset.mem_filter.mp huS).2
              have hs_fu : reach seed (flipVert u) = true := (Finset.mem_filter.mp hfuS).2
              have hu_fs : reach u (flipVert seed) = true := by
                change impReach φ (2 * n) u (flipVert seed) = true
                rw [impReach_skew φ u (flipVert seed), flipVert_flipVert]
                exact hs_fu
              have hcontra : reach seed (flipVert seed) = true := impReach_trans φ hsu hu_fs
              rw [hseed_ok] at hcontra; cases hcontra
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, impReach_refl φ seed (2 * n)⟩)
        by_cases hpn : reach (posVert i) (negVert i) = true
        · have hstep_eq : twoSATCloseStep reach A i =
              A ∪ Finset.univ.filter (fun v => reach (negVert i) v = true) := by
            simp [twoSATCloseStep, hmem, hpn]
          have hnp : reach (negVert i) (posVert i) = false := by
            by_contra h
            exact hno_contra i ⟨hpn, Bool.eq_true_of_not_eq_false h⟩
          obtain ⟨h1, h2, h3, h4⟩ := hcore (negVert i)
            (by simpa [flipVert_negVert] using hnp)
            (by simpa [flipVert_negVert] using hmem_pn.1)
          rw [hstep_eq]
          exact ⟨h1, h2, Or.inr h3, h4⟩
        · have hstep_eq : twoSATCloseStep reach A i =
              A ∪ Finset.univ.filter (fun v => reach (posVert i) v = true) := by
            simp [twoSATCloseStep, hmem, hpn]
          have hpn_f : reach (posVert i) (negVert i) = false := Bool.eq_false_iff.mpr hpn
          obtain ⟨h1, h2, h3, h4⟩ := hcore (posVert i)
            (by simpa [flipVert_posVert] using hpn_f)
            (by simpa [flipVert_posVert] using hmem_pn.2)
          rw [hstep_eq]
          exact ⟨h1, h2, Or.inl h3, h4⟩
    have hfold_inv :
        ∀ (is : List (Fin n)) (A₀ : Finset (Fin (2 * n))),
          (∀ u v, u ∈ A₀ → reach u v = true → v ∈ A₀) →
          (∀ u ∈ A₀, flipVert u ∉ A₀) →
          let A' := is.foldl (twoSATCloseStep reach) A₀
          (∀ u v, u ∈ A' → reach u v = true → v ∈ A') ∧
          (∀ u ∈ A', flipVert u ∉ A') ∧
          (∀ x ∈ A₀, x ∈ A') ∧
          (∀ i ∈ is, posVert i ∈ A' ∨ negVert i ∈ A') := by
      intro is
      induction is with
      | nil =>
          intro A₀ hcl hcon
          exact ⟨hcl, hcon, fun _ hx => hx, fun _ hi => by cases hi⟩
      | cons i rest ih =>
          intro A₀ hcl hcon
          obtain ⟨hcl1, hcon1, hcov1, hsub1⟩ := hstep_inv A₀ i hcl hcon
          obtain ⟨hclf, hconf, hsubf, hcovf⟩ := ih (twoSATCloseStep reach A₀ i) hcl1 hcon1
          refine ⟨hclf, hconf, fun x hx => hsubf x (hsub1 x hx), fun j hj => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · rcases hcov1 with hp | hn
            · exact Or.inl (hsubf _ hp)
            · exact Or.inr (hsubf _ hn)
          · exact hcovf j hj'
    obtain ⟨hAf_cl, hAf_con, _, hAf_cov⟩ :=
      hfold_inv (List.finRange n) ∅ (fun _ _ h => by cases h) (fun _ h => by cases h)
    let a : Fin n → Bool := fun i => decide (posVert i ∈ Afinal)
    refine ⟨a, fun c hc => ?_⟩
    have hl_mem : ∀ ℓ : GJS2Lit n,
        (evalGJS2Lit a ℓ = true ↔ litToVert ℓ ∈ Afinal) := by
      intro ℓ
      unfold evalGJS2Lit
      have hcov_l := hAf_cov ℓ.var (List.mem_finRange ℓ.var)
      cases hneg : ℓ.neg with
      | false =>
          have hv : litToVert ℓ = posVert ℓ.var := by
            ext; unfold litToVert posVert; simp [hneg]
          rw [hv]
          simp [a]
      | true =>
          have hv : litToVert ℓ = negVert ℓ.var := by
            ext; unfold litToVert negVert; simp [hneg]
          rw [hv]
          simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, a]
          constructor
          · intro hp_not
            rcases hcov_l with hp | hn
            · exact False.elim (hp_not hp)
            · exact hn
          · intro hn hp
            exact hAf_con (posVert ℓ.var) hp (by simpa [flipVert_posVert] using hn)
    have himp1 : impAdj φ (litToVert (negGJS2Lit c.1)) (litToVert c.2) = true := by
      unfold impAdj
      exact List.any_eq_true.mpr ⟨c, hc, by simp⟩
    have hreach1 : reach (litToVert (negGJS2Lit c.1)) (litToVert c.2) = true := by
      have hr1 := impReach_step φ (impReach_refl φ (litToVert (negGJS2Lit c.1)) 0) himp1
      exact impReach_mono φ (by have := c.1.var.isLt; omega) hr1
    unfold evalGJS2Clause
    by_cases h1 : evalGJS2Lit a c.1 = true
    · simp [h1]
    · have hc1_false : evalGJS2Lit a c.1 = false := Bool.eq_false_iff.mpr h1
      have hneg1 : evalGJS2Lit a (negGJS2Lit c.1) = true := by simp [hc1_false]
      have hmem1 : litToVert (negGJS2Lit c.1) ∈ Afinal := (hl_mem (negGJS2Lit c.1)).mp hneg1
      have hmem2 : litToVert c.2 ∈ Afinal := hAf_cl _ _ hmem1 hreach1
      have hc2 : evalGJS2Lit a c.2 = true := (hl_mem c.2).mpr hmem2
      simp [hc2]
  · rintro ⟨a, ha⟩
    unfold twoSATDecide
    simp only [List.all_eq_true, List.mem_finRange, Bool.not_eq_true', Bool.and_eq_false_iff,
      true_implies]
    intro i
    by_cases hp : evalVert a (posVert i) = true
    · left
      by_contra hpn
      have hpn' : impReach φ (2 * n) (posVert i) (negVert i) = true :=
        Bool.eq_true_of_not_eq_false hpn
      have hn := impReach_sound φ ha (2 * n) (posVert i) (negVert i) hpn' hp
      rw [← flipVert_posVert, evalVert_flipVert, hp] at hn
      cases hn
    · right
      have hn : evalVert a (negVert i) = true := by
        rw [← flipVert_posVert, evalVert_flipVert]
        simp [Bool.eq_false_iff.mpr hp]
      by_contra hnp
      have hnp' : impReach φ (2 * n) (negVert i) (posVert i) = true :=
        Bool.eq_true_of_not_eq_false hnp
      have hp' := impReach_sound φ ha (2 * n) (negVert i) (posVert i) hnp' hn
      exact hp hp'

end PNP.GJS76PlanarAndDegreeGraphCore

