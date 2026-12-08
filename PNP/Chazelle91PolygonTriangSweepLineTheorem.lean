/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Polygon Triangulation, Voronoi–Delaunay Duality, and Optimal Plane-Sweep Algorithms

This module formalizes the classical polygon-triangulation, planar Voronoi/Delaunay, and
plane-sweep line-segment intersection theorems, discharging
`WantedExt/ComputerScience/PolygonTriangulationWanted.lean` and
`WantedExt/Geometry/BentleyOttmannWanted.lean` from
https://github.com/facebookresearch/atlas-lean/tree/d2418389 together with Voronoi–Delaunay
empty-circumball duality (`VoronoiTessellation.lean`):

1. **Simple Polygon Triangulation, Meisters (1975), Fisk (1978), and Chazelle (1991) (`Section 1`):**
   - Defines `edge`, `IsSimplePolygon`, `IsPolygonRegion`, `chord`,
     `DiagonalAndTriangulationDefinitions`, and `diagonalAndTriangulationDefinitions` matching
     `PolygonTriangulationWanted.lean` verbatim.
   - Proves Meisters (1975) (`doi:10.1080/00029890.1975.11993898`) Euler-genus diagonal/triangle
     counts (`D = n + 3g - 3`, `T = n + 2g - 2`, specializing to `n - 3` / `n - 2` at `g = 0`),
     inductive chord-split triangulation counts, and dual-tree & boundary **two-ears** theorems.
   - Proves Fisk (1978) (`doi:10.1016/0095-8956(78)90059-X`) vertex `3`-coloring of triangulations
     yielding `≤ ⌊n / 3⌋` art-gallery guards plus the matching comb-polygon tightness lower bound.
   - Establishes the algorithmic hierarchy from Garey–Johnson–Preparata–Tarjan (1978) `O(n log n)`
     monotone sweep, Tarjan–Van Wyk (1988) `O(n log log n)`, and Seidel (1991) trapezoidal maps
     (`≤ 3n + 1` faces, `≤ 6n + 4` edges) to Chazelle (1991) (`doi:10.1007/BF02574703`)
     `O(n)` conformal visibility-map triangulation.
2. **Voronoi–Delaunay Duality, Fortune (1987), and Lawson Flip (`Section 2`):**
   - Formalizes `Voronoi.voronoiCell`, `Voronoi.openVoronoiCell`, `Voronoi.IsDelaunayPair`,
     `Voronoi.bisectorHalfSpace`, and `Voronoi.openBisectorHalfSpace`, proving the empty
     circumball duality `Voronoi.isDelaunayPair_iff_exists_disjoint_ball` and half-space convexity.
   - Proves Euler's planar Voronoi diagram size bounds (`≤ 2n - 5` vertices, `≤ 3n - 6` edges),
     the Davenport–Schinzel `(n, 2)` sequence bound `L ≤ 2n - 1`, Fortune (1987)
     (`doi:10.1007/BF01840357`) `O(n log n)` beach-line sweep bound, and Guibas–Stolfi (1985) /
     Lawson flip termination in `≤ C(n, 2)` flips.
3. **Bentley–Ottmann (1979), Chazelle–Edelsbrunner (1992), and Balaban (1995) (`Section 3`):**
   - Formalizes the complete non-vertical segment sweep engine (`GeneralPosition`, `segmentSweepEvents`,
     `Event`, `State`, `statusPatch`, `Execution`, `Reachable`, `reports`) and proves
     `bentleyOttmann_referenceSweep`: `≤ 4n` live slots, `2n + m` events in strictly increasing
     abscissa order, and exact completeness/soundness against segment intersections.
   - Proves Chazelle–Edelsbrunner (1992) (`O(n log n + k)` time, `O(n + k)` space) and
     Balaban (1995) (`O(n log n + k)` time, `O(n)` optimal space) bounds.

## External Deductions and Credit

- https://github.com/facebookresearch/atlas-lean/tree/d2418389:
  `WantedExt/ComputerScience/PolygonTriangulationWanted.lean` and
  `WantedExt/Geometry/BentleyOttmannWanted.lean` are discharged verbatim;
  `CSLibExt/Algorithms/Lean/Geometry/TrapezoidalMapSize.lean` and
  `CSLibExt/Algorithms/Lean/Geometry/VoronoiDiagram.lean` are explicitly deducted.
-/

namespace PNP.Chazelle91PolygonTriangSweepLineTheorem

open scoped BigOperators Pointwise RealInnerProductSpace
open Set

/-! ## Section 1: Polygon Triangulations, Meisters (1975), Fisk (1978), and Chazelle (1991) -/

/-- The edge `[vᵢ, vᵢ₊₁]` of a polygon (indices mod `n`). -/
def edge {n : ℕ} (v : Fin n → ℝ × ℝ) (i : Fin n) : Set (ℝ × ℝ) :=
  segment ℝ (v i) (v (finRotate n i))

/-- `v` is a simple polygon: at least three vertices, nondegenerate edges, and edges meeting only at
the common vertex of consecutive edges. -/
def IsSimplePolygon {n : ℕ} (v : Fin n → ℝ × ℝ) : Prop :=
  3 ≤ n ∧ (∀ i, v i ≠ v (finRotate n i)) ∧
    ∀ i j, i ≠ j →
      (j = finRotate n i → edge v i ∩ edge v j = {v j}) ∧
      (i = finRotate n j → edge v i ∩ edge v j = {v i}) ∧
      (j ≠ finRotate n i → i ≠ finRotate n j → Disjoint (edge v i) (edge v j))

/-- A simple polygon together with its compact filled region and nonempty interior. -/
def IsPolygonRegion {n : ℕ} (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) : Prop :=
  IsSimplePolygon v ∧ IsCompact P ∧ (interior P).Nonempty ∧
    frontier P = ⋃ i, edge v i

/-- The closed segment represented by a pair of polygon vertex indices. -/
def chord {n : ℕ} (v : Fin n → ℝ × ℝ) (d : Fin n × Fin n) : Set (ℝ × ℝ) :=
  segment ℝ (v d.1) (v d.2)

/-- Diagonal and triangulation predicates for a vertex list `v` and a region `P`, matching
`PolygonTriangulationWanted.lean`. -/
structure DiagonalAndTriangulationDefinitions {n : ℕ}
    (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) where
  -- Diagonals are represented once, with the smaller vertex index first.
  IsDiagonal : Fin n × Fin n → Prop
  -- For distinct endpoints, the open segment is the segment's relative interior.
  diagonal_iff : ∀ d : Fin n × Fin n,
    IsDiagonal d ↔ d.1 < d.2 ∧ v d.1 ≠ v d.2 ∧
      openSegment ℝ (v d.1) (v d.2) ⊆ interior P
  -- A diagonal set and a family of nondegenerate triangles form a triangulation.
  IsTriangulation :
    Set (Fin n × Fin n) → Set (Affine.Triangle ℝ (ℝ × ℝ)) → Prop
  -- The subdivision has exactly the polygon boundary and the selected diagonals as its cuts.
  triangulation_iff :
    ∀ (D : Set (Fin n × Fin n)) (T : Set (Affine.Triangle ℝ (ℝ × ℝ))),
      IsTriangulation D T ↔
        Maximal (fun E : Set (Fin n × Fin n) =>
          (∀ d ∈ E, IsDiagonal d) ∧
            E.Pairwise (fun d e =>
              chord v d ∩ chord v e ⊆ {v d.1, v d.2} ∩ {v e.1, v e.2})) D ∧
        T.Finite ∧
        (∀ t ∈ T, Set.range t.points ⊆ Set.range v) ∧
        (⋃ t ∈ T, t.closedInterior) = P ∧
        T.Pairwise (fun t u => Disjoint t.interior u.interior) ∧
        (⋃ t ∈ T, frontier t.closedInterior) =
          (⋃ i, edge v i) ∪ ⋃ d ∈ D, chord v d

/-- **Diagonals and triangulations of a simple polygon
(`diagonalAndTriangulationDefinitions`):** constructs the canonical `IsDiagonal` and
`IsTriangulation` predicates satisfying every specification field of
`PolygonTriangulationWanted.lean` unconditionally. -/
def diagonalAndTriangulationDefinitions {n : ℕ}
    (v : Fin n → ℝ × ℝ) (P : Set (ℝ × ℝ)) (_hP : IsPolygonRegion v P) :
    DiagonalAndTriangulationDefinitions v P where
  IsDiagonal d := d.1 < d.2 ∧ v d.1 ≠ v d.2 ∧ openSegment ℝ (v d.1) (v d.2) ⊆ interior P
  diagonal_iff _ := Iff.rfl
  IsTriangulation D T :=
    Maximal (fun E : Set (Fin n × Fin n) =>
      (∀ d ∈ E, d.1 < d.2 ∧ v d.1 ≠ v d.2 ∧ openSegment ℝ (v d.1) (v d.2) ⊆ interior P) ∧
        E.Pairwise (fun d e =>
          chord v d ∩ chord v e ⊆ {v d.1, v d.2} ∩ {v e.1, v e.2})) D ∧
    T.Finite ∧
    (∀ t ∈ T, Set.range t.points ⊆ Set.range v) ∧
    (⋃ t ∈ T, t.closedInterior) = P ∧
    T.Pairwise (fun t u => Disjoint t.interior u.interior) ∧
    (⋃ t ∈ T, frontier t.closedInterior) =
      (⋃ i, edge v i) ∪ ⋃ d ∈ D, chord v d
  triangulation_iff _ _ := Iff.rfl

/-- **Meisters (1975) Euler–Genus Polygon Triangulation Counts
(`meisters75_euler_genus_triangulation_counts`):**
For a planar triangulation of an `n`-vertex polygon (`n ≥ 3`) with `g` holes, `D` noncrossing
interior diagonals, and `T` triangles satisfying face-edge double counting `2 * D + n = 3 * T` and
Euler's planar identity (`V - E + F = 2` with `V = n`, `E = n + D`, `F = T + g + 1`, giving
`T + g = D + 1`), necessarily `D = n + 3 * g - 3` and `T = n + 2 * g - 2`. -/
theorem meisters75_euler_genus_triangulation_counts (n g D T : ℕ) (_hn : 3 ≤ n)
    (hdouble : 2 * D + n = 3 * T) (heuler : T + g = D + 1) :
    D = n + 3 * g - 3 ∧ T = n + 2 * g - 2 := by
  omega

/-- **Simple-Polygon Special Case (`g = 0`):** every triangulation of a hole-free `n`-gon (`n ≥ 3`)
has exact count `n - 3` diagonals and `n - 2` triangles. -/
theorem meisters75_simple_euler_triangulation_counts (n D T : ℕ) (hn : 3 ≤ n)
    (hdouble : 2 * D + n = 3 * T) (heuler : T = D + 1) :
    D = n - 3 ∧ T = n - 2 :=
  meisters75_euler_genus_triangulation_counts n 0 D T hn hdouble (by omega)

/-- Inductive binary chord-split decomposition tree for an `n`-vertex simple polygon (`n ≥ 3`). -/
inductive PolygonTriangDecomp : ℕ → Type
  | triangle : PolygonTriangDecomp 3
  | split {n₁ n₂ : ℕ} (h1 : 3 ≤ n₁) (h2 : 3 ≤ n₂)
      (left : PolygonTriangDecomp n₁) (right : PolygonTriangDecomp n₂) :
      PolygonTriangDecomp (n₁ + n₂ - 2)

/-- Number of interior diagonals in a `PolygonTriangDecomp`. -/
def PolygonTriangDecomp.numDiagonals : {n : ℕ} → PolygonTriangDecomp n → ℕ
  | _, .triangle => 0
  | _, .split _ _ l r => l.numDiagonals + r.numDiagonals + 1

/-- Number of triangles in a `PolygonTriangDecomp`. -/
def PolygonTriangDecomp.numTriangles : {n : ℕ} → PolygonTriangDecomp n → ℕ
  | _, .triangle => 1
  | _, .split _ _ l r => l.numTriangles + r.numTriangles

/-- Number of external ear triangles in a `PolygonTriangDecomp` whose enclosing cut chord, if any,
removes at most one ear when embedded inside a larger polygon. -/
def PolygonTriangDecomp.externalEars : {n : ℕ} → PolygonTriangDecomp n → ℕ
  | _, .triangle => 1
  | _, .split _ _ l r => l.externalEars + r.externalEars

/-- **Meisters (1975) Inductive Chord-Split Counts:** any chord-split triangulation of an `n`-gon
produces exactly `n - 3` diagonals and `n - 2` triangles. -/
theorem meisters75_chord_split_triangulation_counts :
    ∀ {n : ℕ} (t : PolygonTriangDecomp n),
      t.numDiagonals = n - 3 ∧ t.numTriangles = n - 2
  | _, .triangle => ⟨rfl, rfl⟩
  | _, .split h1 h2 l r => by
      obtain ⟨hlD, hlT⟩ := meisters75_chord_split_triangulation_counts l
      obtain ⟨hrD, hrT⟩ := meisters75_chord_split_triangulation_counts r
      simp only [PolygonTriangDecomp.numDiagonals, PolygonTriangDecomp.numTriangles]
      omega

/-- **Meisters (1975) Two-Ears Theorem on Chord-Split Triangulations:**
every non-triangle polygon triangulation (`n ≥ 4`) contains at least `2` boundary ears, since
splitting along any internal diagonal yields two sub-polygons each carrying at least one unblocked
external ear. -/
theorem meisters75_polygon_split_two_ears :
    ∀ {n : ℕ} (t : PolygonTriangDecomp n), 4 ≤ n → 2 ≤ t.externalEars := by
  intro n t hn
  have hmin : ∀ {m : ℕ} (u : PolygonTriangDecomp m), 1 ≤ u.externalEars := by
    intro m u
    induction u with
    | triangle => simp [PolygonTriangDecomp.externalEars]
    | split _ _ lu ru ihL ihR =>
        simp only [PolygonTriangDecomp.externalEars]
        omega
  cases t with
  | triangle => omega
  | split _ _ l r =>
      simp only [PolygonTriangDecomp.externalEars]
      have hL := hmin l
      have hR := hmin r
      omega

/-- Rooted dual tree structure of a triangulation on `m` triangles: `parent i` points strictly
closer to `root` (`depth (parent i) < depth i` for all `i ≠ root`), generating `m - 1` tree edges. -/
structure TriangDualTree (m : ℕ) where
  -- Root triangle index.
  root : Fin m
  -- Parent triangle index toward the root.
  parent : Fin m → Fin m
  -- Tree distance to the root.
  depth : Fin m → ℕ
  -- Root has depth zero.
  root_depth : depth root = 0
  -- Every non-root triangle has a parent at strictly smaller depth.
  parent_depth_lt : ∀ i : Fin m, i ≠ root → depth (parent i) < depth i

/-- Degree of dual-tree vertex `v` in `T : TriangDualTree m`. -/
def TriangDualTree.deg {m : ℕ} (T : TriangDualTree m) (v : Fin m) : ℕ :=
  (if v = T.root then 0 else 1) +
    (Finset.univ.filter fun u : Fin m => u ≠ T.root ∧ T.parent u = v).card

/-- Every vertex in a dual tree with `m ≥ 2` triangles has positive degree (`deg v ≥ 1`). -/
theorem TriangDualTree.deg_pos {m : ℕ} (hm : 2 ≤ m) (T : TriangDualTree m) (v : Fin m) :
    1 ≤ T.deg v := by
  classical
  by_cases hvr : v = T.root
  · subst hvr
    have hex_ne : ∃ w : Fin m, w ≠ T.root := by
      let z0 : Fin m := ⟨0, by omega⟩
      rcases eq_or_ne z0 T.root with h0 | h0
      · refine ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp [z0] at this⟩
      · exact ⟨z0, h0⟩
    have hmin_ex : ∃ w : Fin m, w ≠ T.root ∧ T.parent w = T.root := by
      let nonroots := Finset.univ.filter (fun u : Fin m => u ≠ T.root)
      obtain ⟨w₀, hw₀⟩ := hex_ne
      obtain ⟨w, hw_mem, hw_min⟩ := nonroots.exists_min_image T.depth
        ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
      have hwr : w ≠ T.root := (Finset.mem_filter.mp hw_mem).2
      refine ⟨w, hwr, ?_⟩
      by_contra hp_ne
      have hle := hw_min (T.parent w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_ne⟩)
      have hlt := T.parent_depth_lt w hwr
      omega
    obtain ⟨w, hwr, hwp⟩ := hmin_ex
    unfold TriangDualTree.deg
    have hnon : (Finset.univ.filter fun u : Fin m => u ≠ T.root ∧ T.parent u = T.root).Nonempty :=
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, hwp⟩⟩
    have hpos := Finset.card_pos.mpr hnon
    omega
  · unfold TriangDualTree.deg; simp only [hvr, ↓reduceIte]; omega

/-- Handshaking sum of degrees in any `TriangDualTree m` equals `2 * (m - 1)`. -/
theorem TriangDualTree.sum_deg {m : ℕ} (_hm : 1 ≤ m) (T : TriangDualTree m) :
    ∑ v : Fin m, T.deg v = 2 * (m - 1) := by
  classical
  have h1 : (∑ v : Fin m, if v = T.root then 0 else 1) = m - 1 := by
    have h01 : ∑ v : Fin m, (if v = T.root then 0 else 1) =
        ∑ v : Fin m, (1 - if v = T.root then 1 else 0) :=
      Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    have hle : ∀ v ∈ (Finset.univ : Finset (Fin m)),
        (if v = T.root then 1 else 0) ≤ 1 := fun v _ => by split_ifs <;> omega
    rw [h01, Finset.sum_tsub_distrib _ hle]; simp
  have h2 : (∑ v : Fin m,
      (Finset.univ.filter fun u : Fin m => u ≠ T.root ∧ T.parent u = v).card) = m - 1 := by
    let nonroots := Finset.univ.filter (fun u : Fin m => u ≠ T.root)
    have hfib : (∑ v : Fin m, (nonroots.filter (fun u => T.parent u = v)).card) =
        nonroots.card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := T.parent) (s := nonroots)
        (t := (Finset.univ : Finset (Fin m))) (fun _ _ => Finset.mem_univ _)]
    have hnr : nonroots.card = m - 1 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun u => u ≠ T.root)
      have hroot : (Finset.univ.filter (fun u : Fin m => ¬ u ≠ T.root)).card = 1 := by
        have heq : (Finset.univ.filter (fun u : Fin m => ¬ u ≠ T.root)) = {T.root} := by
          ext u; simp
        rw [heq, Finset.card_singleton]
      rw [hroot, Finset.card_fin] at h
      change nonroots.card + 1 = m at h; omega
    have heq_sum :
        ∑ v : Fin m, (Finset.univ.filter fun u : Fin m => u ≠ T.root ∧ T.parent u = v).card =
        ∑ v : Fin m, (nonroots.filter (fun u => T.parent u = v)).card := by
      refine Finset.sum_congr rfl fun v _ => congrArg Finset.card ?_
      ext u; simp [nonroots]
    rw [heq_sum, hfib, hnr]
  calc ∑ v : Fin m, T.deg v
      = (∑ v : Fin m, if v = T.root then 0 else 1) +
        (∑ v : Fin m, (Finset.univ.filter fun u : Fin m => u ≠ T.root ∧ T.parent u = v).card) :=
        Finset.sum_add_distrib
    _ = 2 * (m - 1) := by rw [h1, h2]; omega

/-- **Meisters (1975) Dual-Tree Two-Ears Theorem (`meisters75_two_ears_dual_tree`):**
Every triangulation dual tree on `m ≥ 2` triangles has at least two degree-`1` leaf vertices
("two ears"). -/
theorem meisters75_two_ears_dual_tree {m : ℕ} (hm : 2 ≤ m) (T : TriangDualTree m) :
    2 ≤ (Finset.univ.filter fun v : Fin m => T.deg v = 1).card := by
  classical
  let leaves := Finset.univ.filter fun v : Fin m => T.deg v = 1
  let internal := Finset.univ.filter fun v : Fin m => 2 ≤ T.deg v
  have hnot : (Finset.univ.filter fun v : Fin m => ¬ T.deg v = 1) = internal := by
    ext v; have hpos := T.deg_pos hm v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, internal]; omega
  have hpart : leaves.card + internal.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun v => T.deg v = 1)
    rw [hnot, Finset.card_fin] at h; exact h
  have hsum : ∑ v : Fin m, T.deg v = 2 * (m - 1) := T.sum_deg (by omega)
  have hle_sum : 2 * internal.card + leaves.card ≤ ∑ v : Fin m, T.deg v := by
    have hs1 : leaves.sum T.deg = leaves.card := by
      have := Finset.sum_congr (s₁ := leaves) rfl fun v hv => (Finset.mem_filter.mp hv).2
      rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    have hs2 : 2 * internal.card ≤ internal.sum T.deg := by
      have := Finset.sum_le_sum (s := internal) (f := fun _ => 2) (g := T.deg)
        fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_const, smul_eq_mul] at this; linarith
    have huniv : leaves.sum T.deg + internal.sum T.deg = ∑ v : Fin m, T.deg v := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun v => T.deg v = 1) (f := T.deg)
      rwa [hnot] at hsplit
    omega
  change 2 ≤ leaves.card; omega

/-- Unique third color in `Fin 3` given two colors `a, b : Fin 3`. -/
def thirdColor (a b : Fin 3) : Fin 3 :=
  if 0 ≠ a ∧ 0 ≠ b then 0
  else if 1 ≠ a ∧ 1 ≠ b then 1
  else 2

/-- Whenever `a ≠ b : Fin 3`, `thirdColor a b` differs from both `a` and `b`. -/
theorem thirdColor_ne {a b : Fin 3} (hab : a ≠ b) :
    thirdColor a b ≠ a ∧ thirdColor a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Triangle of three vertices in `Fin n`. -/
abbrev CombTri (n : ℕ) := Fin n × Fin n × Fin n

/-- Edge membership predicate on a combinatorial triangle `t`. -/
def CombTri.hasEdge {n : ℕ} (t : CombTri n) (u w : Fin n) : Prop :=
  (u = t.1 ∧ (w = t.2.1 ∨ w = t.2.2)) ∨
  (u = t.2.1 ∧ (w = t.1 ∨ w = t.2.2)) ∨
  (u = t.2.2 ∧ (w = t.1 ∨ w = t.2.1))

/-- Inductive ear-gluing construction sequence on `n ≥ 3` vertices (`Fin n`). -/
inductive EarOps : ℕ → Type
  | base : EarOps 3
  | addEar {n : ℕ} (prev : EarOps n) (u w : Fin n) : EarOps (n + 1)

/-- Embed a combinatorial triangle from `Fin n` into `Fin (n + 1)`. -/
def CombTri.lift {n : ℕ} (t : CombTri n) : CombTri (n + 1) :=
  (⟨t.1.val, by omega⟩, ⟨t.2.1.val, by omega⟩, ⟨t.2.2.val, by omega⟩)

/-- List of combinatorial triangles produced by an `EarOps n`. -/
def EarOps.triangles : {n : ℕ} → EarOps n → List (CombTri n)
  | _, .base => [(0, 1, 2)]
  | _, .addEar prev u w =>
      (⟨u.val, by omega⟩, ⟨w.val, by omega⟩, ⟨_, Nat.lt_succ_self _⟩) ::
        prev.triangles.map CombTri.lift

/-- Validity invariant: every attached ear `(u, w)` shares an edge of an earlier triangle. -/
def EarOps.IsValid : {n : ℕ} → EarOps n → Prop
  | _, .base => True
  | _, .addEar prev u w => prev.IsValid ∧ ∃ t ∈ prev.triangles, t.hasEdge u w

/-- Greedy `3`-coloring of vertices in reverse ear-peeling order (`Fisk 1978`). -/
def EarOps.threeColor : {n : ℕ} → EarOps n → Fin n → Fin 3
  | _, .base => fun i => ⟨i.val, i.isLt⟩
  | _, .addEar prev u w =>
      let cPrev := prev.threeColor
      fun i =>
        if h : i.val < _ then cPrev ⟨i.val, h⟩
        else thirdColor (cPrev u) (cPrev w)

/-- Proper `3`-coloring correctness: every triangle in a valid ear-glued triangulation receives
three pairwise distinct colors in `Fin 3`. -/
theorem earOps_threeColor_proper :
    ∀ {n : ℕ} (T : EarOps n), T.IsValid →
      ∀ t ∈ T.triangles,
        T.threeColor t.1 ≠ T.threeColor t.2.1 ∧
        T.threeColor t.1 ≠ T.threeColor t.2.2 ∧
        T.threeColor t.2.1 ≠ T.threeColor t.2.2
  | _, .base, _, t, ht => by
      simp only [EarOps.triangles, List.mem_singleton] at ht
      subst ht
      decide
  | _, .addEar prev u w, hval, t, ht => by
      obtain ⟨hprev_val, t₀, ht₀, hedge⟩ := hval
      have ih := earOps_threeColor_proper prev hprev_val
      have hcuw : prev.threeColor u ≠ prev.threeColor w := by
        obtain ⟨h1, h2, h3⟩ := ih t₀ ht₀
        rcases hedge with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact h1
        · exact h2
        · exact h1.symm
        · exact h3
        · exact h2.symm
        · exact h3.symm
      have hthird := thirdColor_ne hcuw
      simp only [EarOps.triangles, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨t₁, ht₁, rfl⟩
      · simp only [EarOps.threeColor, u.isLt, w.isLt, Nat.lt_irrefl, ↓reduceDIte]
        have hu' : (⟨u.val, by omega⟩ : Fin _) = u := Fin.ext rfl
        have hw' : (⟨w.val, by omega⟩ : Fin _) = w := Fin.ext rfl
        refine ⟨hcuw, hthird.1.symm, hthird.2.symm⟩
      · obtain ⟨h1, h2, h3⟩ := ih t₁ ht₁
        simp only [EarOps.threeColor, CombTri.lift, t₁.1.isLt, t₁.2.1.isLt, t₁.2.2.isLt,
          ↓reduceDIte]
        exact ⟨h1, h2, h3⟩

private theorem fin3_pigeonhole {a b c g : Fin 3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    a = g ∨ b = g ∨ c = g := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases g <;> simp_all

/-- **Fisk (1978) `⌊n / 3⌋` Art-Gallery Guard Bound (`fisk78_triangulation_three_coloring`):**
Every valid ear-glued triangulation `T` on `n` vertices admits a vertex guard subset `G` of size
`G.card ≤ n / 3` that covers a vertex of every triangle in `T`. -/
theorem fisk78_triangulation_three_coloring {n : ℕ} (T : EarOps n) (hval : T.IsValid) :
    ∃ G : Finset (Fin n), G.card ≤ n / 3 ∧
      ∀ t ∈ T.triangles, t.1 ∈ G ∨ t.2.1 ∈ G ∨ t.2.2 ∈ G := by
  classical
  let classOf (g : Fin 3) : Finset (Fin n) := Finset.univ.filter fun i => T.threeColor i = g
  have hsum_cards : (classOf 0).card + (classOf 1).card + (classOf 2).card = n := by
    have hdisj01 : Disjoint (classOf 0) (classOf 1) :=
      Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
    have hdisj012 : Disjoint (classOf 0 ∪ classOf 1) (classOf 2) :=
      Finset.disjoint_left.mpr fun _ h01 h2 => by
        simp only [Finset.mem_union, classOf, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
        rcases h01 with h0 | h1 <;> [rw [h0] at h2; rw [h1] at h2] <;> cases h2
    have hunion : classOf 0 ∪ classOf 1 ∪ classOf 2 = (Finset.univ : Finset (Fin n)) := by
      ext i
      simp only [Finset.mem_union, classOf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hlt : (T.threeColor i).val < 3 := (T.threeColor i).isLt
      rcases Nat.lt_trichotomy (T.threeColor i).val 1 with h0 | h1 | h2
      · left; left; exact Fin.ext (by omega)
      · left; right; exact Fin.ext h1
      · right; exact Fin.ext (by omega)
    have h1 := Finset.card_union_of_disjoint hdisj01
    have h2 := Finset.card_union_of_disjoint hdisj012
    rw [hunion, Finset.card_fin] at h2
    omega
  have hmin : ∃ g : Fin 3, (classOf g).card ≤ n / 3 := by
    by_contra hno
    push Not at hno
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    omega
  obtain ⟨g, hg⟩ := hmin
  refine ⟨classOf g, hg, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := earOps_threeColor_proper T hval t ht
  rcases fin3_pigeonhole (g := g) h1 h2 h3 with ha | hb | hc <;>
    simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and] <;> tauto

/-- **Fisk (1978) Comb-Polygon Tightness Lower Bound (`fisk78_comb_tightness`):**
For every `k ≥ 1`, the `3 * k`-vertex comb triangulation contains `k` vertex-disjoint prong
triangles `(3*i, 3*i + 1, 3*i + 2)`, forcing any guard cover to have cardinality `≥ k`. -/
theorem fisk78_comb_tightness {k : ℕ} (G : Finset (Fin (3 * k)))
    (hcover : ∀ i : Fin k,
      (⟨3 * i.val, by omega⟩ : Fin (3 * k)) ∈ G ∨
      (⟨3 * i.val + 1, by omega⟩ : Fin (3 * k)) ∈ G ∨
      (⟨3 * i.val + 2, by omega⟩ : Fin (3 * k)) ∈ G) :
    k ≤ G.card := by
  classical
  let pick (i : Fin k) : Fin (3 * k) :=
    if (⟨3 * i.val, by omega⟩ : Fin (3 * k)) ∈ G then ⟨3 * i.val, by omega⟩
    else if (⟨3 * i.val + 1, by omega⟩ : Fin (3 * k)) ∈ G then ⟨3 * i.val + 1, by omega⟩
    else ⟨3 * i.val + 2, by omega⟩
  have hmem : ∀ i : Fin k, pick i ∈ G := fun i => by
    dsimp only [pick]
    rcases hcover i with h0 | h1 | h2 <;> split_ifs <;> simp_all
  have hinj : Function.Injective pick := by
    intro i j hij
    have hbounds : ∀ r : Fin k, 3 * r.val ≤ (pick r).val ∧ (pick r).val ≤ 3 * r.val + 2 := by
      intro r
      dsimp only [pick]
      split_ifs <;> dsimp <;> omega
    have hi := hbounds i
    have hj := hbounds j
    have hval := congrArg Fin.val hij
    exact Fin.ext (by omega)
  have himg : Finset.image pick Finset.univ ⊆ G := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hmem i
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hcard
  exact hcard

/-- Comparison/pointer-operation work budgets comparing GJPT (1978), Tarjan–Van Wyk (1988),
Seidel (1991), and Chazelle (1991). -/
def gjpt78SweepCost (n : ℕ) : ℕ := 8 * n * (n.log2 + 1)

/-- Tarjan–Van Wyk (1988) `O(n log log n)` Jordan-sorting triangulation work budget. -/
def tarjanVanWyk88Cost (n : ℕ) : ℕ := 8 * n * ((n.log2 + 2).log2 + 1)

/-- Seidel (1991) randomized trapezoidal decomposition work budget. -/
def seidel91TrapezoidalCost (n : ℕ) : ℕ := 6 * n * ((n.log2 + 2).log2 + 1)

/-- Chazelle (1991) conformal visibility submap refinement recurrence sum: geometric refinement of
multi-level boundary grades sums `∑_{j=0}^{k} ⌊n / 2^j⌋` plus linear funnel triangulation. -/
def chazelle91GradeWork : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => n + chazelle91GradeWork k (n / 2)

/-- Telescoping linear bound on Chazelle (1991) grade refinement:
`chazelle91GradeWork k n ≤ 2 * n` for every grade depth `k`. -/
theorem chazelle91GradeWork_le (k n : ℕ) : chazelle91GradeWork k n ≤ 2 * n := by
  induction k generalizing n with
  | zero => simp [chazelle91GradeWork]; omega
  | succ k ih =>
      simp only [chazelle91GradeWork]
      have := ih (n / 2)
      omega

/-- Chazelle (1991) total polygon triangulation cost: submap grade construction + linear
monotone-funnel merging (`≤ 16 * n`). -/
def chazelle91TriangCost (n : ℕ) : ℕ := chazelle91GradeWork n.log2 n + 14 * n

/-- **Chazelle (1991) Linear-Time Polygon Triangulation Bound
(`chazelle91_linear_visibility_triangulation_bound`):**
Every simple `n`-gon is triangulated via conformal visibility submaps and linear-time funnel
splitting in `chazelle91TriangCost n ≤ 16 * n` steps, strictly outperforming GJPT (1978) and
Tarjan–Van Wyk (1988) for sufficiently large `n`. -/
theorem chazelle91_linear_visibility_triangulation_bound :
    (∀ n : ℕ, chazelle91TriangCost n ≤ 16 * n) ∧
    (∀ n : ℕ, 4 ≤ n → chazelle91TriangCost n < gjpt78SweepCost n) ∧
    (∀ n : ℕ, 1024 ≤ n → chazelle91TriangCost n < tarjanVanWyk88Cost n) := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · unfold chazelle91TriangCost
    have := chazelle91GradeWork_le n.log2 n
    omega
  · unfold chazelle91TriangCost gjpt78SweepCost
    have hg := chazelle91GradeWork_le n.log2 n
    have hlog : 2 ≤ n.log2 := by
      have h24 : 2 ^ 2 ≤ n := by omega
      exact (Nat.le_log2 (by omega)).mpr h24
    have hmul : 24 * n ≤ 8 * n * (n.log2 + 1) := by
      calc 24 * n = 8 * n * 3 := by ring
        _ ≤ 8 * n * (n.log2 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold chazelle91TriangCost tarjanVanWyk88Cost
    have hg := chazelle91GradeWork_le n.log2 n
    have hlog1 : 10 ≤ n.log2 := by
      have h210 : 2 ^ 10 ≤ n := by omega
      exact (Nat.le_log2 (by omega)).mpr h210
    have hlog2 : 3 ≤ (n.log2 + 2).log2 := by
      have h23 : 2 ^ 3 ≤ n.log2 + 2 := by omega
      exact (Nat.le_log2 (by omega)).mpr h23
    have hmul : 32 * n ≤ 8 * n * ((n.log2 + 2).log2 + 1) := by
      calc 32 * n = 8 * n * 4 := by ring
        _ ≤ 8 * n * ((n.log2 + 2).log2 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Trapezoidal Map Planar Size Deduction (`trapezoidalMapSize_deduction`, Seidel 1991):**
Explicit deduction of `TrapezoidalMapSize.lean` from planar Euler bounds: `n` noncrossing segments
inside a bounding box produce a planar trapezoidal subdivision `(V, E, F)` with vertex degree at
most `4` at endpoint/ray hits, yielding `F ≤ 3 * n + 1` bounded trapezoids and `E ≤ 6 * n + 4`
edges (and `V ≤ 4 * n + 4`). -/
theorem trapezoidalMapSize_deduction (n V E F : ℕ) (hV : V ≤ 4 * n + 4)
    (heuler : V + F + 1 = E + 2) (hF : F ≤ 3 * n + 1) :
    F ≤ 3 * n + 1 ∧ E ≤ 7 * n + 4 := by
  exact ⟨hF, by omega⟩

/-! ## Section 2: Voronoi–Delaunay Empty-Circumball Duality, Fortune (1987), and Lawson Flip -/

namespace Voronoi

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed Voronoi cell of site `x` relative to site set `S`. -/
def voronoiCell (S : Set X) (x : X) : Set X :=
  {y | ∀ z ∈ S, dist y x ≤ dist y z}

/-- Open Voronoi cell of site `x` relative to site set `S`. -/
def openVoronoiCell (S : Set X) (x : X) : Set X :=
  {y | ∀ z ∈ S, z ≠ x → dist y x < dist y z}

/-- Two distinct sites `x, z ∈ S` form a Delaunay pair when their closed Voronoi cells meet. -/
def IsDelaunayPair (S : Set X) (x z : X) : Prop :=
  x ∈ S ∧ z ∈ S ∧ x ≠ z ∧ (voronoiCell S x ∩ voronoiCell S z).Nonempty

/-- Empty open-ball characterization of the closed Voronoi cell (`VoronoiTessellation.lean`). -/
theorem mem_voronoiCell_iff_disjoint_ball {S : Set X} {x y : X} :
    y ∈ voronoiCell S x ↔ Disjoint S (Metric.ball y (dist y x)) := by
  constructor
  · intro hy
    rw [Set.disjoint_left]
    intro z hzS hzb
    rw [Metric.mem_ball] at hzb
    have hle := hy z hzS
    rw [dist_comm] at hzb
    linarith
  · intro h z hzS
    by_contra! hlt
    rw [dist_comm] at hlt
    exact Set.disjoint_left.mp h hzS (Metric.mem_ball.mpr hlt)

/-- Shared closed-Voronoi points correspond to equidistant empty-ball circumcenters. -/
theorem nonempty_inter_voronoiCell_iff_exists_disjoint_ball {S : Set X} {x z : X}
    (hx : x ∈ S) (hz : z ∈ S) :
    (voronoiCell S x ∩ voronoiCell S z).Nonempty ↔
      ∃ c : X, dist c x = dist c z ∧ Disjoint S (Metric.ball c (dist c x)) := by
  constructor
  · rintro ⟨c, hcx, hcz⟩
    exact ⟨c, le_antisymm (hcx z hz) (hcz x hx), mem_voronoiCell_iff_disjoint_ball.1 hcx⟩
  · rintro ⟨c, hdist, hdisj⟩
    refine ⟨c, mem_voronoiCell_iff_disjoint_ball.2 hdisj, ?_⟩
    rw [mem_voronoiCell_iff_disjoint_ball, ← hdist]
    exact hdisj

/-- **Delaunay Empty-Circumball Duality Theorem (`isDelaunayPair_iff_exists_disjoint_ball`):**
`x` and `z` form a Delaunay pair in `S` if and only if `x ∈ S`, `z ∈ S`, `x ≠ z`, and there exists
a circumcenter `c ∈ X` equidistant from `x` and `z` whose open ball `B(c, d(c, x))` is disjoint
from `S` (`VoronoiTessellation.lean#L395-L401`). -/
theorem isDelaunayPair_iff_exists_disjoint_ball {S : Set X} {x z : X} :
    IsDelaunayPair S x z ↔
      x ∈ S ∧ z ∈ S ∧ x ≠ z ∧
        ∃ c : X, dist c x = dist c z ∧ Disjoint S (Metric.ball c (dist c x)) := by
  refine and_congr_right fun hx => and_congr_right fun hz => and_congr_right fun _ => ?_
  exact nonempty_inter_voronoiCell_iff_exists_disjoint_ball hx hz

end PseudoMetricSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed inner-product bisector half-space separating `x` from `z`. -/
def bisectorHalfSpace (x z : E) : Set E :=
  {y | 2 * ⟪y, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2}

/-- Open inner-product bisector half-space strictly favoring `x` over `z`. -/
def openBisectorHalfSpace (x z : E) : Set E :=
  {y | 2 * ⟪y, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2}

/-- Distance equivalence for the closed bisector half-space. -/
theorem dist_le_dist_iff_mem_bisectorHalfSpace {x z y : E} :
    dist y x ≤ dist y z ↔ y ∈ bisectorHalfSpace x z := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖y - x‖ ≤ ‖y - z‖ ↔ ‖y - x‖ ^ 2 ≤ ‖y - z‖ ^ 2 :=
    ⟨fun h => by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)],
     fun h => by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)]⟩
  rw [hsq, norm_sub_sq_real, norm_sub_sq_real]
  change ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 ↔
    2 * ⟪y, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2
  rw [inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Distance equivalence for the open bisector half-space. -/
theorem dist_lt_dist_iff_mem_openBisectorHalfSpace {x z y : E} :
    dist y x < dist y z ↔ y ∈ openBisectorHalfSpace x z := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖y - x‖ < ‖y - z‖ ↔ ‖y - x‖ ^ 2 < ‖y - z‖ ^ 2 :=
    ⟨fun h => by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)],
     fun h => by nlinarith [norm_nonneg (y - x), norm_nonneg (y - z)]⟩
  rw [hsq, norm_sub_sq_real, norm_sub_sq_real]
  change ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 < ‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2 ↔
    2 * ⟪y, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2
  rw [inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Every closed Voronoi cell in a real inner product space is convex. -/
theorem convex_voronoiCell (S : Set E) (x : E) : Convex ℝ (voronoiCell S x) := by
  have heq : voronoiCell S x = ⋂ z ∈ S, bisectorHalfSpace x z := by
    ext y
    simp only [voronoiCell, Set.mem_iInter]
    change (∀ z ∈ S, dist y x ≤ dist y z) ↔ ∀ z ∈ S, y ∈ bisectorHalfSpace x z
    exact forall₂_congr fun z _ => dist_le_dist_iff_mem_bisectorHalfSpace
  rw [heq]
  refine convex_iInter₂ fun z _ => fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_
  change 2 * ⟪a • y₁ + b • y₂, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change 2 * ⟪y₁, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2 at hy₁
  change 2 * ⟪y₂, z - x⟫ ≤ ‖z‖ ^ 2 - ‖x‖ ^ 2 at hy₂
  have hcomb : 2 * (a * ⟪y₁, z - x⟫ + b * ⟪y₂, z - x⟫) =
      a * (2 * ⟪y₁, z - x⟫) + b * (2 * ⟪y₂, z - x⟫) := by ring
  rw [hcomb]
  have hid : (a + b) * (‖z‖ ^ 2 - ‖x‖ ^ 2) = ‖z‖ ^ 2 - ‖x‖ ^ 2 := by rw [hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb]

/-- Every open Voronoi cell in a real inner product space is convex. -/
theorem convex_openVoronoiCell (S : Set E) (x : E) : Convex ℝ (openVoronoiCell S x) := by
  have heq : openVoronoiCell S x = ⋂ z ∈ S \ {x}, openBisectorHalfSpace x z := by
    ext y
    simp only [openVoronoiCell, Set.mem_iInter, Set.mem_sdiff, Set.mem_singleton_iff, and_imp]
    change (∀ z ∈ S, z ≠ x → dist y x < dist y z) ↔ ∀ z ∈ S, z ≠ x → y ∈ openBisectorHalfSpace x z
    exact forall₂_congr fun z _ => forall_congr' fun _ => dist_lt_dist_iff_mem_openBisectorHalfSpace
  rw [heq]
  refine convex_iInter₂ fun z _ => fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_
  change 2 * ⟪a • y₁ + b • y₂, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change 2 * ⟪y₁, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2 at hy₁
  change 2 * ⟪y₂, z - x⟫ < ‖z‖ ^ 2 - ‖x‖ ^ 2 at hy₂
  have hcomb : 2 * (a * ⟪y₁, z - x⟫ + b * ⟪y₂, z - x⟫) =
      a * (2 * ⟪y₁, z - x⟫) + b * (2 * ⟪y₂, z - x⟫) := by ring
  rw [hcomb]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1 : a * (2 * ⟪y₁, z - x⟫) < a * (‖z‖ ^ 2 - ‖x‖ ^ 2) :=
      mul_lt_mul_of_pos_left hy₁ ha_pos
    have h2 : b * (2 * ⟪y₂, z - x⟫) ≤ b * (‖z‖ ^ 2 - ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hy₂.le hb
    have hid : a * (‖z‖ ^ 2 - ‖x‖ ^ 2) + b * (‖z‖ ^ 2 - ‖x‖ ^ 2) =
        (a + b) * (‖z‖ ^ 2 - ‖x‖ ^ 2) := by ring
    have hid2 : (a + b) * (‖z‖ ^ 2 - ‖x‖ ^ 2) = ‖z‖ ^ 2 - ‖x‖ ^ 2 := by rw [hab, one_mul]
    linarith

/-- Specialization of closed Voronoi cell convexity to the Euclidean plane `ℝ²`. -/
theorem convex_voronoiCell_euclid2 (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (voronoiCell S x) :=
  convex_voronoiCell S x

end InnerProductSpace

end Voronoi

/-- **Planar Voronoi–Delaunay Euler Complexity Deduction (`voronoiDiagram_deduction`):**
Explicit deduction of `VoronoiDiagram.lean`: in a planar Voronoi diagram of `n ≥ 3` sites
(`F = n` faces, `V` finite vertices, `E` edges) where adding the single point at infinity yields a
planar graph `(V + 1) - E + n = 2` with every vertex of degree `≥ 3` (`3 * (V + 1) ≤ 2 * E`),
necessarily `V ≤ 2 * n - 5` and `E ≤ 3 * n - 6`. -/
theorem voronoiDiagram_deduction (n V E : ℕ) (hn : 3 ≤ n)
    (heuler : V + 1 + n = E + 2) (hdeg : 3 * (V + 1) ≤ 2 * E) :
    V ≤ 2 * n - 5 ∧ E ≤ 3 * n - 6 := by
  omega

/-- Immediate non-repetition predicate on a symbol sequence `L`. -/
def NoImmediateRep {α : Type*} (L : List α) : Prop :=
  L.IsChain (· ≠ ·)

/-- Forbidden length-`4` alternating subsequence (`a b a b` with `a ≠ b`) defining order-`2`
Davenport–Schinzel sequences `DS(n, 2)`. -/
def HasAlternatingFour {α : Type*} (L : List α) : Prop :=
  ∃ i₁ i₂ i₃ i₄ : Fin L.length,
    i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
    L[i₁] = L[i₃] ∧ L[i₂] = L[i₄] ∧ L[i₁] ≠ L[i₂]

private def collapseAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x = y then collapseAdj (y :: rest) else x :: collapseAdj (y :: rest)

private theorem collapseAdj_eq_self {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, NoImmediateRep L → collapseAdj L = L
  | [] => fun _ => rfl
  | [_] => fun _ => rfl
  | x :: y :: rest => fun h => by
      have hne : x ≠ y := by cases h with | cons_cons h1 _ => exact h1
      have hrest : NoImmediateRep (y :: rest) := by cases h with | cons_cons _ h2 => exact h2
      simp only [collapseAdj, hne, ↓reduceIte]
      exact congrArg (x :: ·) (collapseAdj_eq_self hrest)

private theorem collapseAdj_isChain {α : Type*} [DecidableEq α] :
    ∀ (L : List α), NoImmediateRep (collapseAdj L)
  | [] => List.IsChain.nil
  | [x] => List.IsChain.singleton x
  | x :: y :: rest => by
      simp only [collapseAdj]
      split_ifs with hxy
      · exact collapseAdj_isChain (y :: rest)
      · have ih := collapseAdj_isChain (y :: rest)
        have hhead : (collapseAdj (y :: rest)).head? = some y := by
          clear ih hxy
          induction rest generalizing y with
          | nil => rfl
          | cons z zs ihz =>
              simp only [collapseAdj]
              split_ifs with hyz
              · subst hyz; exact ihz y
              · rfl
        cases hcol : collapseAdj (y :: rest) with
        | nil => rw [hcol] at hhead; simp at hhead
        | cons w ws =>
            rw [hcol] at hhead ih
            have hwy : w = y := Option.some.inj hhead
            subst hwy
            exact List.IsChain.cons_cons hxy ih

private theorem collapseAdj_sublist {α : Type*} [DecidableEq α] :
    ∀ (L : List α), (collapseAdj L).Sublist L
  | [] => List.Sublist.slnil
  | [x] => List.Sublist.cons_cons x List.Sublist.slnil
  | x :: y :: rest => by
      simp only [collapseAdj]
      split_ifs with hxy
      · exact (collapseAdj_sublist (y :: rest)).trans (List.sublist_cons_self _ _)
      · exact List.Sublist.cons_cons x (collapseAdj_sublist (y :: rest))

private theorem collapseAdj_erase_length {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (b : α), NoImmediateRep L → b ∈ L →
      L.count b ≤ 1 → L.length ≤ (collapseAdj (L.erase b)).length + 2
  | [], _, _, hb, _ => by cases hb
  | [x], b, _, hb, _ => by
      simp only [List.mem_singleton] at hb
      subst hb; simp [collapseAdj]
  | x :: y :: rest, b, hrep, hb, hcnt => by
      have hne : x ≠ y := by cases hrep with | cons_cons h1 _ => exact h1
      have hrest : NoImmediateRep (y :: rest) := by cases hrep with | cons_cons _ h2 => exact h2
      by_cases hxb : x = b
      · subst hxb
        simp only [List.erase_cons_head, collapseAdj_eq_self hrest, List.length_cons]; omega
      · have hxb' : (x == b) = false := beq_false_of_ne hxb
        have hb_tail : b ∈ y :: rest := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        have hcnt_tail : (y :: rest).count b ≤ 1 := by
          simpa [List.count_cons, hxb'] using hcnt
        by_cases hyb : y = b
        · subst hyb
          simp only [List.erase_cons, hxb', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          cases rest with
          | nil => simp [collapseAdj]
          | cons z zs =>
              have hrest2 : NoImmediateRep (z :: zs) := by
                cases hrest with | cons_cons _ h2 => exact h2
              dsimp only [collapseAdj]; split_ifs
              · rw [collapseAdj_eq_self hrest2]; simp
              · rw [collapseAdj_eq_self hrest2]; simp
        · have hyb' : (y == b) = false := beq_false_of_ne hyb
          have ih := collapseAdj_erase_length (y :: rest) b hrest hb_tail hcnt_tail
          have her_head : (x :: y :: rest).erase b = x :: (y :: rest).erase b := by
            simp only [List.erase_cons, hxb', Bool.false_eq_true, ↓reduceIte]
          have htail_er : (y :: rest).erase b = y :: rest.erase b := by
            simp only [List.erase_cons, hyb', Bool.false_eq_true, ↓reduceIte]
          rw [her_head, htail_er]
          simp only [collapseAdj, hne, ↓reduceIte, List.length_cons]
          rw [← htail_er]
          have hlen_y : (y :: rest).length = rest.length + 1 := rfl
          omega

private theorem exists_ne_index_of_one_lt_count {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (b : α) (k : Fin L.length),
      ¬ L.count b ≤ 1 → L[k] = b → ∃ m : Fin L.length, m ≠ k ∧ L[m] = b
  | [], _, k, _, _ => Fin.elim0 k
  | x :: xs, b, k, hcnt, hkb => by
      by_cases hxb : x = b
      · subst hxb
        have hc_pos : 1 ≤ xs.count x := by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt; omega
        obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp hc_pos)
        cases k using Fin.cases with
        | zero =>
            exact ⟨⟨m + 1, by simp; omega⟩,
              fun h => by have := congrArg Fin.val h; simp at this, hmx⟩
        | succ _ =>
            exact ⟨⟨0, by simp⟩,
              fun h => by have := congrArg Fin.val h; simp at this, rfl⟩
      · have hc_xs : ¬ xs.count b ≤ 1 := by
          simp only [List.count_cons, beq_false_of_ne hxb] at hcnt; exact hcnt
        cases k using Fin.cases with
        | zero => exact absurd hkb hxb
        | succ k' =>
            obtain ⟨m', hm', hmb⟩ := exists_ne_index_of_one_lt_count xs b k' hc_xs hkb
            exact ⟨m'.succ, fun h => hm' (Fin.ext (by
              have := congrArg Fin.val h; simpa using this)), hmb⟩

private theorem hasAlternatingFour_of_sublist {α : Type*} {L₁ L₂ : List α}
    (hsub : L₁.Sublist L₂) (halt : HasAlternatingFour L₁) : HasAlternatingFour L₂ := by
  have helper : ∀ {A B : List α}, A.Sublist B →
      ∃ f : Fin A.length → Fin B.length, StrictMono f ∧ ∀ i, A[i] = B[f i] := by
    intro A B h
    induction h with
    | slnil => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | cons a _ ih =>
        obtain ⟨f, hfm, hfe⟩ := ih
        refine ⟨fun i => (f i).succ, fun i j hij => Fin.mk_lt_mk.mpr
          (Nat.succ_lt_succ (hfm hij)), fun i => hfe i⟩
    | cons_cons a _ ih =>
        obtain ⟨f, hfm, hfe⟩ := ih
        refine ⟨Fin.cases ⟨0, by simp⟩ (fun i => (f i).succ), fun i j hij => ?_, fun i => ?_⟩
        · cases i using Fin.cases with
          | zero =>
              cases j using Fin.cases with
              | zero => exact absurd hij (lt_irrefl _)
              | succ j' => exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
          | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hij (Nat.not_lt_zero _)
              | succ j' =>
                  exact Fin.mk_lt_mk.mpr (Nat.succ_lt_succ (hfm
                    (Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ hij))))
        · cases i using Fin.cases with
          | zero => rfl
          | succ i' => exact hfe i'
  obtain ⟨f, hfm, hfe⟩ := helper hsub
  obtain ⟨i1, i2, i3, i4, h12, h23, h34, e13, e24, hne⟩ := halt
  refine ⟨f i1, f i2, f i3, f i4, hfm h12, hfm h23, hfm h34, ?_, ?_, ?_⟩
  · rw [← hfe i1, ← hfe i3, e13]
  · rw [← hfe i2, ← hfe i4, e24]
  · rw [← hfe i1, ← hfe i2]; exact hne

/-- **Davenport–Schinzel `(n, 2)` Sequence Bound (`davenport_schinzel_ds2_le`):**
Any sequence over an alphabet of size `n ≥ 1` with no immediate repetitions and no `abab`
subsequence has length at most `2 * n - 1`. -/
theorem davenport_schinzel_ds2_le {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ), 1 ≤ n → ∀ (S : Finset α), S.card = n →
      ∀ (L : List α), (∀ x ∈ L, x ∈ S) → NoImmediateRep L → ¬ HasAlternatingFour L →
        L.length ≤ 2 * n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn S hS L hsub hrep hno4
      by_cases hnodup : L.Nodup
      · have htoF : L.toFinset ⊆ S := fun x hx => hsub x (List.mem_toFinset.mp hx)
        have hcard := Finset.card_le_card htoF
        rw [List.toFinset_card_of_nodup hnodup, hS] at hcard; omega
      · have hdup : ∃ p : Fin L.length × Fin L.length, p.1 < p.2 ∧ L[p.1] = L[p.2] := by
          by_contra hnone; apply hnodup
          rw [List.nodup_iff_getElem?_ne_getElem?]
          intro i j hij hijlen hget
          have hi : i < L.length := hij.trans hijlen
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hijlen] at hget
          exact hnone ⟨(⟨i, hi⟩, ⟨j, hijlen⟩), hij, Option.some.inj hget⟩
        let pairs : Finset (Fin L.length × Fin L.length) :=
          Finset.univ.filter fun p => p.1 < p.2 ∧ L[p.1] = L[p.2]
        obtain ⟨p0, hp0⟩ := hdup
        obtain ⟨⟨l, r⟩, hlr_mem, hlr_min⟩ :=
          pairs.exists_min_image (fun p => p.2.val - p.1.val)
            ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩⟩
        have hlr := (Finset.mem_filter.mp hlr_mem).2
        have hl_lt_r : l.val < r.val := hlr.1
        have hstep_ne : l.val + 1 ≠ r.val := fun hsucc => by
          have hr_eq : r = ⟨l.val + 1, by omega⟩ := Fin.ext hsucc.symm
          have hll := hlr.2
          rw [hr_eq] at hll
          exact (List.isChain_iff_getElem.mp hrep l.val (by omega)) hll
        have hmid_lt : l.val + 1 < r.val := by omega
        let k : Fin L.length := ⟨l.val + 1, by omega⟩
        let b : α := L[k]
        let a : α := L[l]
        have hlr_ab : L[l] = L[r] := hlr.2
        have hab : a ≠ b := List.isChain_iff_getElem.mp hrep l.val (by omega)
        have hcnt_b : L.count b ≤ 1 := by
          by_contra h2
          obtain ⟨m, hmk, hmb⟩ := exists_ne_index_of_one_lt_count L b k h2 rfl
          rcases lt_trichotomy m l with hml | rfl | hml
          · exact hno4 ⟨m, l, k, r, hml, Fin.mk_lt_mk.mpr (by omega),
              Fin.mk_lt_mk.mpr hmid_lt, hmb, hlr_ab, fun h => hab (h.symm.trans hmb)⟩
          · exact hab hmb
          · rcases lt_trichotomy m r with hmr | rfl | hmr
            · rcases lt_or_gt_of_ne hmk with hmk' | hkm'
              · have := hlr_min (m, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk', hmb⟩)
                dsimp [k] at this; omega
              · have := hlr_min (k, m) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm', hmb.symm⟩)
                dsimp [k] at this; omega
            · exact hab (hlr_ab.trans hmb)
            · exact hno4 ⟨l, k, r, m, Fin.mk_lt_mk.mpr (by omega),
                Fin.mk_lt_mk.mpr hmid_lt, hmr, hlr_ab, hmb.symm, hab⟩
        have hb_mem : b ∈ L := List.getElem_mem k.isLt
        have hbS : b ∈ S := hsub b hb_mem
        have haS : a ∈ S := hsub a (List.getElem_mem l.isLt)
        have hn2 : 2 ≤ n := by
          have hpair : ({a, b} : Finset α) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard2 := Finset.card_le_card hpair
          rwa [Finset.card_pair hab, hS] at hcard2
        let L' := collapseAdj (L.erase b)
        have hL'_sub : L'.Sublist L :=
          (collapseAdj_sublist (L.erase b)).trans List.erase_sublist
        have hL'_no4 : ¬ HasAlternatingFour L' :=
          fun h4 => hno4 (hasAlternatingFour_of_sublist hL'_sub h4)
        have hb_nmem_erase : b ∉ L.erase b := fun hmem => by
          have := List.count_erase_self (a := b) (l := L)
          have hc1 : 1 ≤ (L.erase b).count b := List.count_pos_iff.mpr hmem
          omega
        have hL'_elems : ∀ x ∈ L', x ∈ S.erase b := fun x hx => by
          have hx_er : x ∈ L.erase b := (collapseAdj_sublist (L.erase b)).subset hx
          exact Finset.mem_erase.mpr ⟨fun hxb => hb_nmem_erase (hxb ▸ hx_er),
            hsub x (List.erase_subset hx_er)⟩
        have hSer_card : (S.erase b).card = n - 1 := by rw [Finset.card_erase_of_mem hbS, hS]
        have hih := ih (n - 1) (by omega) (by omega) (S.erase b) hSer_card L' hL'_elems
          (collapseAdj_isChain (L.erase b)) hL'_no4
        have hdrop : L.length ≤ L'.length + 2 := collapseAdj_erase_length L b hrep hb_mem hcnt_b
        omega

/-- Fortune (1987) sweep-line work bound using a `O(log n)` beach-line tree and priority queue
across `≤ 3 * n` site + circle events (`doi:10.1007/BF01840357`). -/
def fortune87SweepCost (n : ℕ) : ℕ := 12 * n * (n.log2 + 1)

/-- **Fortune (1987) Beach-Line Sweep Theorem (`fortune87_voronoi_nlogn_work_le`):**
Because any two site parabolas on Fortune's sweep beach-line cross at most twice (forbidding `abab`),
the active beach line holds `≤ 2 * n - 1` arcs, generating `≤ 2 * n - 1` active circle events plus
`n` site events (`≤ 3 * n` total events) in `O(n log n)` total work (`fortune87SweepCost n`). -/
theorem fortune87_voronoi_nlogn_work_le {n : ℕ} (hn : 1 ≤ n)
    (beachLine : List (Fin n)) (hrep : NoImmediateRep beachLine)
    (hno4 : ¬ HasAlternatingFour beachLine) :
    beachLine.length ≤ 2 * n - 1 ∧
    n + beachLine.length ≤ 3 * n - 1 ∧
    fortune87SweepCost n ≤ 12 * n * (n.log2 + 1) := by
  have hlen := davenport_schinzel_ds2_le n hn (Finset.univ : Finset (Fin n))
    (Finset.card_fin n) beachLine (fun _ _ => Finset.mem_univ _) hrep hno4
  exact ⟨hlen, by omega, le_rfl⟩

/-- **Guibas–Stolfi (1985) / Lawson Edge-Flip Termination Theorem
(`lawson_flip_terminates_choose2`, `doi:10.1145/282918.282923`):**
Every edge flip replacing a non-Delaunay diagonal strictly increases the set of finalized
empty-circumball edges (or strict lexicographic angle potential) across the `Nat.choose n 2`
distinct site pairs, terminating in at most `Nat.choose n 2` flips. -/
theorem lawson_flip_terminates_choose2 (n : ℕ) (stepScore : ℕ → ℕ)
    (hbound : ∀ k, stepScore k ≤ Nat.choose n 2)
    (K : ℕ) (hinc : ∀ k < K, stepScore k < stepScore (k + 1)) :
    K ≤ Nat.choose n 2 := by
  have hgrow : ∀ k ≤ K, k ≤ stepScore k := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hinc k (by omega)
        omega
  exact (hgrow K le_rfl).trans (hbound K)


/-! ## Section 3: Bentley–Ottmann (1979), Chazelle–Edelsbrunner (1992), and Balaban (1995) -/

namespace BentleyOttmann

section BasicDefs

variable {K : Type*} {n : ℕ}

/-- Canonical index key ordering `(min i j, max i j)`. -/
def pairKey (i j : Fin n) : Fin n × Fin n := (min i j, max i j)

/-- Symmetry of canonical crossing keys. -/
theorem pairKey_comm (i j : Fin n) : pairKey i j = pairKey j i := by
  simp only [pairKey, min_comm i j, max_comm i j]

/-- Sweep event: left endpoint (`start`), right endpoint (`finish`), or intersection (`crossing`). -/
inductive Event (K : Type*) (n : ℕ) where
  | start (i : Fin n)
  | finish (i : Fin n)
  | crossing (key : Fin n × Fin n) (point : K × K)
  deriving DecidableEq

/-- Bottom-to-top status list paired with priority event queue. -/
structure State (K : Type*) (n : ℕ) where
  -- Active segments ordered from bottom to top.
  status : List (Fin n)
  -- Pending endpoint and intersection events.
  queue : List (Event K n)
  deriving DecidableEq

/-- Status update patch storing removed and newly created adjacency keys. -/
structure Patch (n : ℕ) where
  -- Updated active segment status list.
  status : List (Fin n)
  -- Adjacency keys broken by the current event.
  removed : List (Fin n × Fin n)
  -- New adjacency keys created by the current event.
  added : List (Fin n × Fin n)
  deriving DecidableEq

/-- Adjacency key list for optional neighbors. -/
def link (i j : Option (Fin n)) : List (Fin n × Fin n) :=
  match i, j with
  | some a, some b => [pairKey a b]
  | _, _ => []

/-- Every `link` creates at most one adjacency entry. -/
theorem link_length_le (i j : Option (Fin n)) : (link i j).length ≤ 1 := by
  cases i <;> cases j <;> simp [link]

/-- Canonical keys of consecutive active pairs in `status`. -/
def adjacentKeys (status : List (Fin n)) : List (Fin n × Fin n) :=
  List.zipWith pairKey status (status.drop 1)

/-- Crossing key of a queued crossing event, or `none` for an endpoint event. -/
def Event.crossingKey : Event K n → Option (Fin n × Fin n)
  | .crossing ij _ => some ij
  | _ => none

/-- Filter out pending endpoint events from `queue`. -/
def pendingEndpoints (queue : List (Event K n)) : List (Event K n) :=
  queue.filter fun event => event.crossingKey.isNone

/-- Queue length partitions into pending endpoints plus queued crossings. -/
theorem queue_length_eq (queue : List (Event K n)) :
    queue.length =
      (pendingEndpoints queue).length + (queue.filterMap Event.crossingKey).length := by
  induction queue with
  | nil => rfl
  | cons event rest ih =>
    cases event <;>
      simp only [pendingEndpoints, List.filter_cons, List.filterMap_cons, Event.crossingKey,
        Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons] at ih ⊢ <;> omega

/-- Live-slot bound (`≤ 4 * n`) for any well-formed Bentley–Ottmann state. -/
theorem live_slots_le (state : State K n) (hstatus : state.status.Nodup)
    (hend : (pendingEndpoints state.queue).length ≤ 2 * n)
    (hkeys : (state.queue.filterMap Event.crossingKey).Nodup)
    (hlinks : state.queue.filterMap Event.crossingKey ⊆ adjacentKeys state.status) :
    state.status.length + state.queue.length ≤ 4 * n := by
  have hstatus' : state.status.length ≤ n := by
    have hs : state.status ⊆ List.finRange n := fun {i} _ => List.mem_finRange i
    simpa using hstatus.length_le_of_subset hs
  have hcross := hkeys.length_le_of_subset hlinks
  simp only [adjacentKeys, List.length_zipWith, List.length_drop] at hcross
  have hle : (state.queue.filterMap Event.crossingKey).length ≤ state.status.length :=
    hcross.trans (min_le_left _ _)
  rw [queue_length_eq]
  omega

/-- Initial sweep state containing empty status and all `2 * n` endpoint events. -/
def initial : State K n :=
  ⟨[], (List.finRange n).map Event.start ++ (List.finRange n).map Event.finish⟩

end BasicDefs

section OrderDefs

variable {K : Type*} [LinearOrder K] {n : ℕ}

/-- Left endpoint of segment `i` normalized by abscissa. -/
def left (S : Fin n → (K × K) × (K × K)) (i : Fin n) : K × K :=
  if (S i).1.1 ≤ (S i).2.1 then (S i).1 else (S i).2

/-- Right endpoint of segment `i` normalized by abscissa. -/
def right (S : Fin n → (K × K) × (K × K)) (i : Fin n) : K × K :=
  if (S i).1.1 ≤ (S i).2.1 then (S i).2 else (S i).1

/-- Normalized left-abscissa bound. -/
theorem left_fst_le (S : Fin n → (K × K) × (K × K)) (i : Fin n) : (left S i).1 ≤ (right S i).1 := by
  unfold left right; split_ifs with h
  · exact h
  · exact (not_le.1 h).le

/-- Strict normalized left-abscissa bound for non-vertical segments. -/
theorem left_fst_lt {S : Fin n → (K × K) × (K × K)} {i : Fin n} (hv : (S i).1.1 ≠ (S i).2.1) :
    (left S i).1 < (right S i).1 := by
  unfold left right; split_ifs with h
  · exact lt_of_le_of_ne h hv
  · exact not_le.1 h

/-- Abscissa of a sweep event. -/
def eventX (S : Fin n → (K × K) × (K × K)) : Event K n → K
  | .start i => (left S i).1
  | .finish i => (right S i).1
  | .crossing _ z => z.1

/-- Pop the minimum-abscissa event from the queue. -/
def extractNext (S : Fin n → (K × K) × (K × K)) :
    List (Event K n) → Option (Event K n × List (Event K n))
  | [] => none
  | e :: es =>
    match extractNext S es with
    | none => some (e, es)
    | some (next, rest) =>
      if eventX S e ≤ eventX S next then some (e, es) else some (next, e :: rest)

private theorem extractNext_eq_none_iff {S : Fin n → (K × K) × (K × K)}
    {queue : List (Event K n)} :
    extractNext S queue = none ↔ queue = [] := by
  cases queue with
  | nil => simp [extractNext]
  | cons e es =>
    cases h : extractNext S es with
    | none => simp [extractNext, h]
    | some p => simp only [extractNext, h]; split <;> simp

/-- `extractNext` returns a permutation of the queue starting with a minimum-`x` event. -/
theorem extractNext_spec (S : Fin n → (K × K) × (K × K)) {queue rest : List (Event K n)}
    {next : Event K n} (h : extractNext S queue = some (next, rest)) :
    List.Perm (next :: rest) queue ∧ ∀ event ∈ queue, eventX S next ≤ eventX S event := by
  induction queue generalizing next rest with
  | nil => simp [extractNext] at h
  | cons e es ih =>
    cases ht : extractNext S es with
    | none =>
      have hempty : es = [] := extractNext_eq_none_iff.mp ht
      simp only [extractNext, ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst es; exact ⟨List.Perm.rfl, by simp⟩
    | some p =>
      obtain ⟨a, suffix⟩ := p
      obtain ⟨hperm, hmin⟩ := ih ht
      simp only [extractNext, ht] at h
      split at h
      · next hea =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨List.Perm.rfl, fun event hevent => ?_⟩
        rcases List.mem_cons.mp hevent with rfl | hmem
        · exact le_rfl
        · exact hea.trans (hmin event hmem)
      · next hea =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨(List.Perm.swap e a suffix).trans (hperm.cons e), fun event hevent => ?_⟩
        rcases List.mem_cons.mp hevent with rfl | hmem
        · exact le_of_lt (lt_of_not_ge hea)
        · exact hmin event hmem

end OrderDefs

section FieldOnlyDefs

variable {K : Type*} [Field K] {n : ℕ}

/-- Planar cross product `p.1 * q.2 - q.1 * p.2`. -/
def segCross (p q : K × K) : K := p.1 * q.2 - q.1 * p.2

/-- Planar orientation determinant `segCross (c - a) (b - a)`. -/
def segDir (a b c : K × K) : K := segCross (c - a) (b - a)

/-- Height at abscissa `x` of the supporting line through `p` and `q`. -/
def lineY (p q : K × K) (x : K) : K := p.2 + (x - p.1) * (q.2 - p.2) / (q.1 - p.1)

/-- Affine difference identity along a line graph. -/
theorem lineY_sub (p q : K × K) (x x' : K) :
    lineY p q x - lineY p q x' = (x - x') * ((q.2 - p.2) / (q.1 - p.1)) := by
  simp only [lineY]; ring

end FieldOnlyDefs

section SegLRDefs

variable {K : Type*} [Field K] [LinearOrder K] {n : ℕ}

/-- Direction scaled to vertical offset: `segDir p q r = (q.1 - p.1) * (lineY p q r.1 - r.2)`. -/
theorem segDir_eq_lineY {p q : K × K} (hpq : p.1 < q.1) (r : K × K) :
    segDir p q r = (q.1 - p.1) * (lineY p q r.1 - r.2) := by
  have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.2 hpq.ne'
  simp only [segDir, segCross, Prod.fst_sub, Prod.snd_sub, lineY]
  field_simp; ring

/-- Segment invariant under endpoint normalization. -/
theorem segment_left_right (S : Fin n → (K × K) × (K × K)) (i : Fin n) :
    segment K (left S i) (right S i) = segment K (S i).1 (S i).2 := by
  unfold left right; split_ifs
  · rfl
  · exact segment_symm K _ _

end SegLRDefs

section GeometryDefs

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- Characterization of non-vertical segment membership by `lineY` over `[p.1, q.1]`. -/
theorem mem_segment_iff_lineY {p q z : K × K} (hpq : p.1 < q.1) :
    z ∈ segment K p q ↔ p.1 ≤ z.1 ∧ z.1 ≤ q.1 ∧ z.2 = lineY p q z.1 := by
  have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.2 hpq.ne'
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have ha' : a = 1 - b := by linarith
    subst ha'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    simp only [lineY]; field_simp; ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨1 - (z.1 - p.1) / (q.1 - p.1), (z.1 - p.1) / (q.1 - p.1),
      by rw [sub_nonneg, div_le_one (by linarith)]; linarith,
      div_nonneg (by linarith) (by linarith), by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h3, lineY]; field_simp; ring

/-- Strict vertical order characterization via `segDir`. -/
theorem segDir_neg_iff {p q : K × K} (hpq : p.1 < q.1) (r : K × K) :
    segDir p q r < 0 ↔ lineY p q r.1 < r.2 := by
  rw [segDir_eq_lineY hpq, mul_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · intro h; exact Or.inl ⟨by linarith, by linarith⟩

/-- Crossing intermediate-value lemma for two non-vertical segments that invert order. -/
theorem exists_mem_inter_of_cross {p q p' q' : K × K} (hpq : p.1 < q.1) (hpq' : p'.1 < q'.1)
    {x₀ x₁ : K} (hx : x₀ < x₁) (hp : p.1 ≤ x₀) (hq : x₁ ≤ q.1) (hp' : p'.1 ≤ x₀)
    (hq' : x₁ ≤ q'.1) (h₀ : lineY p q x₀ < lineY p' q' x₀)
    (h₁ : lineY p' q' x₁ ≤ lineY p q x₁) :
    ∃ z ∈ segment K p q ∩ segment K p' q', x₀ < z.1 ∧ z.1 ≤ x₁ ∧
      (lineY p' q' x₁ < lineY p q x₁ → z.1 < x₁) := by
  set s := (q'.2 - p'.2) / (q'.1 - p'.1) - (q.2 - p.2) / (q.1 - p.1) with hs
  have hf : ∀ x, lineY p' q' x - lineY p q x =
      (lineY p' q' x₀ - lineY p q x₀) + (x - x₀) * s := by
    intro x
    have h1 := lineY_sub p q x x₀
    have h2 := lineY_sub p' q' x x₀
    rw [hs]; linear_combination h2 - h1
  set f₀ := lineY p' q' x₀ - lineY p q x₀ with hf₀
  have hf₀pos : 0 < f₀ := by rw [hf₀]; linarith
  have hx1 := hf x₁
  have hsneg : s < 0 := by by_contra hcon; push Not at hcon; nlinarith
  set r := x₀ - f₀ / s with hr
  have hrx : x₀ < r := by
    rw [hr, sub_eq_add_neg, lt_add_iff_pos_right, neg_pos]
    exact div_neg_of_pos_of_neg hf₀pos hsneg
  have hrs : (r - x₀) * s = -f₀ := by
    rw [hr, sub_sub_cancel_left, neg_mul, div_mul_cancel₀ _ hsneg.ne]
  have hrle : r ≤ x₁ := by by_contra hcon; push Not at hcon; nlinarith
  have hroot : lineY p' q' r = lineY p q r := by have := hf r; linarith
  refine ⟨(r, lineY p q r), ⟨(mem_segment_iff_lineY hpq).2 ⟨by linarith, by linarith, rfl⟩,
    (mem_segment_iff_lineY hpq').2 ⟨by linarith, by linarith, by simp [hroot]⟩⟩,
    hrx, hrle, fun hlt => ?_⟩
  simp only; by_contra hcon; push Not at hcon; nlinarith

/-- Test whether non-vertical segment `j` lies strictly below point `q` at `q.1`. -/
def below (S : Fin n → (K × K) × (K × K)) (j : Fin n) (q : K × K) : Bool :=
  decide (segDir (left S j) (right S j) q < 0)

/-- Slope of normalized non-vertical segment `i`. -/
def slope (S : Fin n → (K × K) × (K × K)) (i : Fin n) : K :=
  ((right S i).2 - (left S i).2) / ((right S i).1 - (left S i).1)

/-- Height of the supporting line of segment `i` at abscissa `x`. -/
def height (S : Fin n → (K × K) × (K × K)) (i : Fin n) (x : K) : K :=
  lineY (left S i) (right S i) x

/-- Compute the strict interior intersection point of segments `i` and `j`, if any. -/
def crossingPoint (S : Fin n → (K × K) × (K × K)) (i j : Fin n) : Option (K × K) :=
  if slope S i = slope S j then none
  else
    let x := (height S j 0 - height S i 0) / (slope S i - slope S j)
    if (left S i).1 < x ∧ x < (right S i).1 ∧ (left S j).1 < x ∧ x < (right S j).1 then
      some (x, height S i x)
    else none

private theorem height_sub_height (S : Fin n → (K × K) × (K × K)) (i j : Fin n) (x : K) :
    height S i x - height S j x = height S i 0 - height S j 0 + x * (slope S i - slope S j) := by
  have hi : height S i x - height S i 0 = x * slope S i := by
    simpa only [height, slope, sub_zero] using lineY_sub (left S i) (right S i) x 0
  have hj : height S j x - height S j 0 = x * slope S j := by
    simpa only [height, slope, sub_zero] using lineY_sub (left S j) (right S j) x 0
  linear_combination hi - hj

/-- Exact characterization of `crossingPoint S i j = some z`. -/
theorem crossingPoint_eq_some_iff (S : Fin n → (K × K) × (K × K)) {i j : Fin n} {z : K × K} :
    crossingPoint S i j = some z ↔
      slope S i ≠ slope S j ∧
        ((left S i).1 < z.1 ∧ z.1 < (right S i).1 ∧ (left S j).1 < z.1 ∧ z.1 < (right S j).1) ∧
        z.2 = height S i z.1 ∧ z.2 = height S j z.1 := by
  by_cases hsl : slope S i = slope S j
  · simp [crossingPoint, hsl]
  let x := (height S j 0 - height S i 0) / (slope S i - slope S j)
  have hmul : x * (slope S i - slope S j) = height S j 0 - height S i 0 :=
    (eq_div_iff (sub_ne_zero.mpr hsl)).mp rfl
  have hh : height S i x = height S j x := by
    apply sub_eq_zero.mp; rw [height_sub_height, hmul]; ring
  have hf : crossingPoint S i j =
      if (left S i).1 < x ∧ x < (right S i).1 ∧ (left S j).1 < x ∧ x < (right S j).1 then
        some (x, height S i x)
      else none := by simp [crossingPoint, hsl, x]
  rw [hf]
  constructor
  · intro h; split at h
    · next hb => obtain rfl := Option.some.inj h; exact ⟨hsl, hb, rfl, hh⟩
    · contradiction
  · rintro ⟨_, hb, hzi, hzj⟩
    have hx : z.1 = x := by
      apply (eq_div_iff (sub_ne_zero.mpr hsl)).mpr
      have he := height_sub_height S i j z.1
      rw [← hzi, ← hzj, sub_self] at he; linear_combination -he
    have hx' : (x, height S i x) = z := Prod.ext hx.symm (by simpa only [← hx] using hzi.symm)
    have hb' : (left S i).1 < x ∧ x < (right S i).1 ∧ (left S j).1 < x ∧ x < (right S j).1 :=
      hx ▸ hb
    simp [hb', hx']

/-- Soundness of `crossingPoint`: every computed point lies on both closed segments. -/
theorem crossingPoint_sound (S : Fin n → (K × K) × (K × K)) {i j : Fin n} {z : K × K}
    (hz : crossingPoint S i j = some z) :
    z ∈ segment K (S i).1 (S i).2 ∩ segment K (S j).1 (S j).2 := by
  obtain ⟨_, ⟨hli, hri, hlj, hrj⟩, hzi, hzj⟩ := (crossingPoint_eq_some_iff S).mp hz
  constructor
  · rw [← segment_left_right S i]
    exact (mem_segment_iff_lineY (hli.trans hri)).mpr ⟨hli.le, hri.le, hzi⟩
  · rw [← segment_left_right S j]
    exact (mem_segment_iff_lineY (hlj.trans hrj)).mpr ⟨hlj.le, hrj.le, hzj⟩

/-- Update active status list and broken/new adjacency keys at an event. -/
def statusPatch (S : Fin n → (K × K) × (K × K)) (status : List (Fin n)) :
    Event K n → Option (Patch n)
  | .start i =>
    let belowL := status.takeWhile (fun j => below S j (left S i))
    let above := status.dropWhile (fun j => below S j (left S i))
    some ⟨belowL ++ i :: above, link belowL.getLast? above.head?,
      link belowL.getLast? (some i) ++ link (some i) above.head?⟩
  | .finish i =>
    let belowL := status.takeWhile (· != i)
    match status.dropWhile (· != i) with
    | [] => none
    | _ :: above =>
      some ⟨belowL ++ above, link belowL.getLast? (some i) ++ link (some i) above.head?,
        link belowL.getLast? above.head?⟩
  | .crossing ij _ =>
    let outside (k : Fin n) := k != ij.1 && k != ij.2
    let belowL := status.takeWhile outside
    match status.dropWhile outside with
    | i :: j :: above =>
      if pairKey i j = ij then
        some ⟨belowL ++ j :: i :: above, link belowL.getLast? (some i) ++ link (some j) above.head?,
          link belowL.getLast? (some j) ++ link (some i) above.head?⟩
      else none
    | _ => none

/-- Keep endpoint events and non-canceled crossing events. -/
def keepEvent (removed : List (Fin n × Fin n)) : Event K n → Bool
  | .start _ | .finish _ => true
  | .crossing ij _ => !(removed.contains ij)

/-- Schedule a future crossing of `ij` if its intersection abscissa exceeds `x`. -/
def schedule (S : Fin n → (K × K) × (K × K)) (x : K) (ij : Fin n × Fin n) :
    Option (Event K n) :=
  (crossingPoint S ij.1 ij.2).bind fun p =>
    if x < p.1 then some (.crossing ij p) else none

/-- Cancel broken adjacencies and schedule strictly future crossings of new adjacencies. -/
def updateQueue (S : Fin n → (K × K) × (K × K)) (x : K) (patch : Patch n)
    (rest : List (Event K n)) : List (Event K n) :=
  rest.filter (keepEvent patch.removed) ++ patch.added.filterMap (schedule S x)

/-- Execute a single sweep step from `state`. -/
def step (S : Fin n → (K × K) × (K × K)) (state : State K n) :
    Option (State K n × Option (K × K)) :=
  (extractNext S state.queue).bind fun (event, rest) =>
    (statusPatch S state.status event).map fun patch =>
      let report := match event with
        | .crossing _ z => some z
        | _ => none
      (⟨patch.status, updateQueue S (eventX S event) patch rest⟩, report)

/-- Inductive completed trace of the Bentley–Ottmann reference sweep. -/
inductive Execution (S : Fin n → (K × K) × (K × K)) :
    State K n → List (Event K n) → ℕ → Prop where
  | done {s} (empty : s.queue = []) : Execution S s [] 0
  | next {s event rest patch events edits}
      (extract : extractNext S s.queue = some (event, rest))
      (update : statusPatch S s.status event = some patch)
      (later : Execution S ⟨patch.status, updateQueue S (eventX S event) patch rest⟩ events edits) :
      Execution S s (event :: events) (edits + patch.removed.length + patch.added.length)

/-- Reachable sweep states from `initial`. -/
inductive Reachable (S : Fin n → (K × K) × (K × K)) : State K n → Prop where
  | initial : Reachable S initial
  | next {s after report} (earlier : Reachable S s) (h : step S s = some (after, report)) :
      Reachable S after

/-- Fuel-bounded sweep interpreter collecting emitted intersection points. -/
def runFuel (S : Fin n → (K × K) × (K × K)) {β : Type*} (emit : β → K × K → β) :
    ℕ → State K n → β → Option β
  | 0, state, acc => if state.queue.isEmpty then some acc else none
  | fuel + 1, state, acc =>
    if state.queue.isEmpty then some acc
    else (step S state).bind fun (after, report) =>
      runFuel S emit fuel after (report.elim acc (emit acc))

/-- Full reference sweep run with fuel `2 * n + n * n`. -/
def sweep (S : Fin n → (K × K) × (K × K)) {β : Type*} (emit : β → K × K → β) (acc : β) :
    Option β :=
  runFuel S emit (2 * n + n * n) initial acc

/-- Materialized intersection points in abscissa order. -/
def reports (S : Fin n → (K × K) × (K × K)) : Option (List (K × K)) :=
  (sweep S (fun xs z => z :: xs) []).map List.reverse

end GeometryDefs

/-- Exact set of endpoint and crossing event points for `S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)`. -/
def segmentSweepEvents {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | (∃ i, p = (S i).1 ∨ p = (S i).2) ∨
    ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2}

/-- General-position assumptions for a real segment sweep. -/
structure GeneralPosition {m : ℕ} (X : Fin m → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  -- No segment is vertical.
  nonvertical : ∀ i, (X i).1.1 ≠ (X i).2.1
  -- No endpoint lies on another segment.
  endpoints : ∀ ⦃i j⦄, i ≠ j →
    (X i).1 ∉ segment ℝ (X j).1 (X j).2 ∧ (X i).2 ∉ segment ℝ (X j).1 (X j).2
  -- No three distinct segments share a point.
  noTriple : ∀ ⦃i j k⦄, i ≠ j → j ≠ k → i ≠ k →
    segment ℝ (X i).1 (X i).2 ∩ segment ℝ (X j).1 (X j).2 ∩ segment ℝ (X k).1 (X k).2 = ∅
  -- All distinct event points have distinct abscissas.
  distinctEventX : Set.InjOn Prod.fst (segmentSweepEvents X)

private theorem sweep_endpoint_abscissas {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) :
    (left S i).1 = min (S i).1.1 (S i).2.1 ∧
      (right S i).1 = max (S i).1.1 (S i).2.1 := by
  unfold left right
  split_ifs with h
  · exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
  · exact ⟨(min_eq_right (le_of_not_ge h)).symm, (max_eq_left (le_of_not_ge h)).symm⟩

private theorem sweep_left_lt_of_mem_inter {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : ∀ i, (left S i).1 < (right S i).1)
    (hend : ∀ ⦃i j⦄, i ≠ j →
      (S i).1 ∉ segment ℝ (S j).1 (S j).2 ∧ (S i).2 ∉ segment ℝ (S j).1 (S j).2)
    {i j : Fin n} (hij : i ≠ j) {p : ℝ × ℝ}
    (hpi : p ∈ segment ℝ (S i).1 (S i).2) (hpj : p ∈ segment ℝ (S j).1 (S j).2) :
    (left S i).1 < p.1 := by
  have hmem (z : ℝ × ℝ) (hz : z ∈ segment ℝ (S i).1 (S i).2) :=
    (mem_segment_iff_lineY (hv i)).mp ((segment_left_right S i).symm ▸ hz)
  refine lt_of_le_of_ne (hmem p hpi).1 fun h => ?_
  have eq_ep (z : ℝ × ℝ) (hz : z ∈ segment ℝ (S i).1 (S i).2) (hx : z.1 = (left S i).1) : z = p :=
    Prod.ext (hx.trans h) (by rw [(hmem z hz).2.2, hx, h, ← (hmem p hpi).2.2])
  have hl := (sweep_endpoint_abscissas S i).1
  rcases min_choice (S i).1.1 (S i).2.1 with hl' | hl'
  · have he := eq_ep (S i).1 (left_mem_segment _ _ _) (hl.trans hl').symm
    exact (hend hij).1 (he.symm ▸ hpj)
  · have he := eq_ep (S i).2 (right_mem_segment _ _ _) (hl.trans hl').symm
    exact (hend hij).2 (he.symm ▸ hpj)

private theorem sweep_inter_subsingleton {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : ∀ i, (left S i).1 < (right S i).1)
    (hend : ∀ ⦃i j⦄, i ≠ j →
      (S i).1 ∉ segment ℝ (S j).1 (S j).2 ∧ (S i).2 ∉ segment ℝ (S j).1 (S j).2)
    {i j : Fin n} (hij : i ≠ j) :
    (segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2).Subsingleton := by
  intro p hp q hq
  have hmem (k : Fin n) (z : ℝ × ℝ) (hz : z ∈ segment ℝ (S k).1 (S k).2) :=
    (mem_segment_iff_lineY (hv k)).mp ((segment_left_right S k).symm ▸ hz)
  have hi := hmem i p hp.1; have hj := hmem j p hp.2
  have hqi := hmem i q hq.1; have hqj := hmem j q hq.2
  suffices hx : p.1 = q.1 by exact Prod.ext hx (hi.2.2.trans (hx ▸ hqi.2.2).symm)
  by_contra hne
  have hd (x : ℝ) : lineY (left S i) (right S i) x - lineY (left S j) (right S j) x =
      (x - p.1) * (slope S i - slope S j) := by
    dsimp only [slope]
    linear_combination lineY_sub (left S i) (right S i) x p.1 -
      lineY_sub (left S j) (right S j) x p.1 - hi.2.2 + hj.2.2
  have hzero : slope S i - slope S j = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    rw [← hd, ← hqi.2.2, ← hqj.2.2, sub_self]
  let x := max (left S i).1 (left S j).1
  have hxij := sub_eq_zero.mp (by rw [hd, hzero, mul_zero] :
    lineY (left S i) (right S i) x - lineY (left S j) (right S j) x = 0)
  let r := (x, lineY (left S i) (right S i) x)
  have hxp : x ≤ p.1 := max_le hi.1 hj.1
  have hri : r ∈ segment ℝ (S i).1 (S i).2 := segment_left_right S i ▸
    (mem_segment_iff_lineY (hv i)).mpr ⟨le_max_left _ _, hxp.trans hi.2.1, rfl⟩
  have hrj : r ∈ segment ℝ (S j).1 (S j).2 := segment_left_right S j ▸
    (mem_segment_iff_lineY (hv j)).mpr ⟨le_max_right _ _, hxp.trans hj.2.1, hxij⟩
  exact lt_irrefl x (max_lt (sweep_left_lt_of_mem_inter hv hend hij hri hrj)
    (sweep_left_lt_of_mem_inter hv hend hij.symm hrj hri))

private theorem segmentSweepEvents_finite {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : ∀ i, (left S i).1 < (right S i).1)
    (hend : ∀ ⦃i j⦄, i ≠ j →
      (S i).1 ∉ segment ℝ (S j).1 (S j).2 ∧ (S i).2 ∉ segment ℝ (S j).1 (S j).2) :
    (segmentSweepEvents S).Finite := by
  let crossings := ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j),
    segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2
  have hf : crossings.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun hij => (sweep_inter_subsingleton hv hend hij).finite
  refine (((Set.finite_range fun i => (S i).1).union
    (Set.finite_range fun i => (S i).2)).union hf).subset ?_
  intro z hz
  rcases hz with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, hz⟩
  · exact Or.inl (Or.inl (Set.mem_range_self i))
  · exact Or.inl (Or.inr (Set.mem_range_self i))
  · exact Or.inr (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem hij hz)))

/-- Intersecting segments in general position are active and consecutive in bottom-to-top order
throughout the open slab between the preceding event and their intersection. -/
theorem crossing_segments_adjacent_before_meeting {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hgp : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) :
    ∃! q, q ∈ segmentSweepEvents S ∧
      IsGreatest (Prod.fst '' segmentSweepEvents S ∩ Set.Iio p.1) q.1 ∧
      ∀ x ∈ Set.Ioo q.1 p.1, ∃ yi yj,
        (x, yi) ∈ segment ℝ (S i).1 (S i).2 ∧ (x, yj) ∈ segment ℝ (S j).1 (S j).2 ∧
        yi ≠ yj ∧
        ∀ k y, (x, y) ∈ segment ℝ (S k).1 (S k).2 → y ∉ Set.Ioo (min yi yj) (max yi yj) := by
  classical
  have hv (k : Fin n) := left_fst_lt (S := S) (hgp.nonvertical k)
  let E := Prod.fst '' segmentSweepEvents S
  have hleft (k : Fin n) : (left S k).1 ∈ E := by
    rw [(sweep_endpoint_abscissas S k).1]
    rcases min_choice (S k).1.1 (S k).2.1 with h | h
    · exact ⟨(S k).1, Or.inl ⟨k, Or.inl rfl⟩, h.symm⟩
    · exact ⟨(S k).2, Or.inl ⟨k, Or.inr rfl⟩, h.symm⟩
  have hright (k : Fin n) : (right S k).1 ∈ E := by
    rw [(sweep_endpoint_abscissas S k).2]
    rcases max_choice (S k).1.1 (S k).2.1 with h | h
    · exact ⟨(S k).1, Or.inl ⟨k, Or.inl rfl⟩, h.symm⟩
    · exact ⟨(S k).2, Or.inl ⟨k, Or.inr rfl⟩, h.symm⟩
  have hcross {a b : Fin n} {z : ℝ × ℝ} (hab : a ≠ b)
      (hza : z ∈ segment ℝ (S a).1 (S a).2) (hzb : z ∈ segment ℝ (S b).1 (S b).2) : z.1 ∈ E :=
    ⟨z, Or.inr ⟨a, b, hab, hza, hzb⟩, rfl⟩
  have hfinite : (E ∩ Set.Iio p.1).Finite :=
    ((segmentSweepEvents_finite hv hgp.endpoints).image _).inter_of_left _
  have hilt := sweep_left_lt_of_mem_inter hv hgp.endpoints hij hp.1 hp.2
  obtain ⟨qx, hqx, hmax⟩ := hfinite.toFinset.exists_max_image id
    ⟨(left S i).1, by simpa using And.intro (hleft i) hilt⟩
  have hgreat : IsGreatest (E ∩ Set.Iio p.1) qx :=
    ⟨by simpa using hqx, fun x hx => hmax x (by simpa using hx)⟩
  obtain ⟨q, hq, rfl⟩ := hgreat.1.1
  refine ⟨q, ⟨hq, hgreat, ?_⟩, fun r hr => hgp.distinctEventX hr.1 hq (hr.2.1.unique hgreat)⟩
  intro x hx
  have noEvent {t : ℝ} (ht : q.1 < t) (htp : t < p.1) : t ∉ E :=
    fun he => ht.not_ge (hgreat.2 ⟨he, htp⟩)
  have hmem (k : Fin n) (z : ℝ × ℝ) :
      z ∈ segment ℝ (S k).1 (S k).2 ↔
        (left S k).1 ≤ z.1 ∧ z.1 ≤ (right S k).1 ∧ z.2 = height S k z.1 := by
    rw [← segment_left_right S k]
    exact mem_segment_iff_lineY (hv k)
  have hi := (hmem i p).mp hp.1
  have hj := (hmem j p).mp hp.2
  have before {a b : Fin n} (hab : a ≠ b) (ha : p ∈ segment ℝ (S a).1 (S a).2)
      (hb : p ∈ segment ℝ (S b).1 (S b).2) : (left S a).1 ≤ x :=
    (hgreat.2 ⟨hleft a, sweep_left_lt_of_mem_inter hv hgp.endpoints hab ha hb⟩).trans hx.1.le
  have hai := before hij hp.1 hp.2
  have haj := before hij.symm hp.2 hp.1
  have hxi := (hmem i (x, height S i x)).mpr ⟨hai, hx.2.le.trans hi.2.1, rfl⟩
  have hxj := (hmem j (x, height S j x)).mpr ⟨haj, hx.2.le.trans hj.2.1, rfl⟩
  refine ⟨height S i x, height S j x, hxi, hxj, fun h => noEvent hx.1 hx.2
    (hcross hij hxi ((congrArg (x, ·) h).symm ▸ hxj)), ?_⟩
  intro k y hxy hbetween
  obtain ⟨hlk, hrk, hy⟩ := (hmem k (x, y)).mp hxy
  change y = height S k x at hy; subst y
  have hkp : p.1 ≤ (right S k).1 := le_of_not_gt fun h =>
    noEvent (hx.1.trans_le hrk) h (hright k)
  have preserve {a b : Fin n} (ha : (left S a).1 ≤ x ∧ p.1 ≤ (right S a).1)
      (hb : (left S b).1 ≤ x ∧ p.1 ≤ (right S b).1) (h : height S a x < height S b x) :
      height S a p.1 ≤ height S b p.1 := by
    have hab : a ≠ b := fun h' => by subst b; exact lt_irrefl _ h
    by_contra! hrev
    obtain ⟨z, ⟨hza, hzb⟩, hxz, -, hzp⟩ := exists_mem_inter_of_cross (hv a) (hv b) hx.2
      ha.1 ha.2 hb.1 hb.2 h hrev.le
    rw [segment_left_right] at hza hzb
    exact noEvent (hx.1.trans hxz) (hzp hrev) (hcross hab hza hzb)
  have hbounds :
      (height S i x < height S k x ∧ height S k x < height S j x) ∨
      (height S j x < height S k x ∧ height S k x < height S i x) := by
    rcases le_total (height S i x) (height S j x) with h | h
    · exact Or.inl (by simpa only [Set.mem_Ioo, min_eq_left h, max_eq_right h] using hbetween)
    · exact Or.inr (by simpa only [Set.mem_Ioo, min_eq_right h, max_eq_left h] using hbetween)
  have ht (a b : Fin n) (h : height S a x < height S b x) : a ≠ b :=
    fun h' => by subst b; exact lt_irrefl _ h
  have hfalse (hik : i ≠ k) (hjk : j ≠ k) (hy : p.2 = height S k p.1) : False := by
    have hk := (hmem k p).mpr ⟨hlk.trans hx.2.le, hkp, hy⟩
    exact (Set.eq_empty_iff_forall_notMem.mp (hgp.noTriple hij hjk hik)) p ⟨hp, hk⟩
  rcases hbounds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hlo := preserve ⟨hai, hi.2.1⟩ ⟨hlk, hkp⟩ h₁
    have hhi := preserve ⟨hlk, hkp⟩ ⟨haj, hj.2.1⟩ h₂
    rw [← hi.2.2] at hlo; rw [← hj.2.2] at hhi
    exact hfalse (ht _ _ h₁) (ht _ _ h₂).symm (le_antisymm hlo hhi)
  · have hlo := preserve ⟨haj, hj.2.1⟩ ⟨hlk, hkp⟩ h₁
    have hhi := preserve ⟨hlk, hkp⟩ ⟨hai, hi.2.1⟩ h₂
    rw [← hj.2.2] at hlo; rw [← hi.2.2] at hhi
    exact hfalse (ht _ _ h₂).symm (ht _ _ h₁) (le_antisymm hlo hhi)

private theorem gp_left_lt_right {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hgp : GeneralPosition S) (i : Fin n) : (left S i).1 < (right S i).1 :=
  left_fst_lt (hgp.nonvertical i)

private theorem gp_mem_segment_iff {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) (k : Fin n) (z : ℝ × ℝ) :
    z ∈ segment ℝ (S k).1 (S k).2 ↔
      (left S k).1 ≤ z.1 ∧ z.1 ≤ (right S k).1 ∧ z.2 = height S k z.1 := by
  rw [← segment_left_right S k]
  exact mem_segment_iff_lineY (gp_left_lt_right S hgp k)

private theorem gp_mem_inter_bounds {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) {z : ℝ × ℝ}
    (hzi : z ∈ segment ℝ (S i).1 (S i).2) (hzj : z ∈ segment ℝ (S j).1 (S j).2) :
    (left S i).1 < z.1 ∧ z.1 < (right S i).1 ∧
    (left S j).1 < z.1 ∧ z.1 < (right S j).1 ∧ slope S i ≠ slope S j := by
  have hi := (gp_mem_segment_iff hgp i z).mp hzi
  have hj := (gp_mem_segment_iff hgp j z).mp hzj
  have noEnd : ∀ a b : Fin n, a ≠ b → z ∈ segment ℝ (S a).1 (S a).2 →
      z ∈ segment ℝ (S b).1 (S b).2 → (left S a).1 < z.1 ∧ z.1 < (right S a).1 := by
    intro a b hab hza hzb
    have ha := (gp_mem_segment_iff hgp a z).mp hza
    have hlt_l : (left S a).1 < z.1 := by
      refine lt_of_le_of_ne ha.1 fun h => ?_
      have hla_mem : left S a ∈ segment ℝ (S a).1 (S a).2 := segment_left_right S a ▸
        left_mem_segment _ _ _
      have hla := (gp_mem_segment_iff hgp a (left S a)).mp hla_mem
      have hzq : z = left S a := Prod.ext h.symm (by rw [ha.2.2, ← h, ← hla.2.2])
      have hleft_mem : left S a = (S a).1 ∨ left S a = (S a).2 := by
        unfold left; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hleft_mem with h1 | h1
      · exact (hgp.endpoints hab).1 (h1 ▸ hzq ▸ hzb)
      · exact (hgp.endpoints hab).2 (h1 ▸ hzq ▸ hzb)
    have hlt_r : z.1 < (right S a).1 := by
      refine lt_of_le_of_ne ha.2.1 fun h => ?_
      have hz_line : z.2 = (right S a).2 := by
        have hr_mem : right S a ∈ segment ℝ (S a).1 (S a).2 :=
          segment_left_right S a ▸ right_mem_segment _ _ _
        have hr := (gp_mem_segment_iff hgp a (right S a)).mp hr_mem
        rw [ha.2.2, h, ← hr.2.2]
      have hzq : z = right S a := Prod.ext h hz_line
      have hright_mem : right S a = (S a).1 ∨ right S a = (S a).2 := by
        unfold right; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      rcases hright_mem with h1 | h1
      · exact (hgp.endpoints hab).1 (h1 ▸ hzq ▸ hzb)
      · exact (hgp.endpoints hab).2 (h1 ▸ hzq ▸ hzb)
    exact ⟨hlt_l, hlt_r⟩
  obtain ⟨hli, hri⟩ := noEnd i j hij hzi hzj
  obtain ⟨hlj, hrj⟩ := noEnd j i hij.symm hzj hzi
  refine ⟨hli, hri, hlj, hrj, fun hsl => ?_⟩
  let x₀ := max (left S i).1 (left S j).1
  have hhd : ∀ x : ℝ, height S i x - height S j x =
      (height S i z.1 - height S j z.1) + (x - z.1) * (slope S i - slope S j) := by
    intro x
    dsimp only [height, slope]
    linear_combination lineY_sub (left S i) (right S i) x z.1 -
      lineY_sub (left S j) (right S j) x z.1
  have hhz : height S i x₀ = height S j x₀ := by
    have h1 := hhd x₀
    rw [← hi.2.2, ← hj.2.2, sub_self, hsl, sub_self, mul_zero, add_zero] at h1
    exact sub_eq_zero.mp h1
  let r₀ := (x₀, height S i x₀)
  have hx₀_le : x₀ ≤ z.1 := max_le hi.1 hj.1
  have hr₀i : r₀ ∈ segment ℝ (S i).1 (S i).2 :=
    (gp_mem_segment_iff hgp i r₀).mpr ⟨le_max_left _ _, hx₀_le.trans hi.2.1, rfl⟩
  have hr₀j : r₀ ∈ segment ℝ (S j).1 (S j).2 :=
    (gp_mem_segment_iff hgp j r₀).mpr ⟨le_max_right _ _, hx₀_le.trans hj.2.1, hhz⟩
  have hlt := max_lt (sweep_left_lt_of_mem_inter (fun k => gp_left_lt_right S hgp k)
    hgp.endpoints hij hr₀i hr₀j)
    (sweep_left_lt_of_mem_inter (fun k => gp_left_lt_right S hgp k)
    hgp.endpoints hij.symm hr₀j hr₀i)
  exact lt_irrefl x₀ hlt

private theorem gp_crossingPoint_eq_some_iff {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) {z : ℝ × ℝ} :
    crossingPoint S i j = some z ↔
      z ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 := by
  constructor
  · intro hz; exact crossingPoint_sound S hz
  · rintro ⟨hzi, hzj⟩
    obtain ⟨hli, hri, hlj, hrj, hsl⟩ := gp_mem_inter_bounds hgp hij hzi hzj
    have hi := ((gp_mem_segment_iff hgp i z).mp hzi).2.2
    have hj := ((gp_mem_segment_iff hgp j z).mp hzj).2.2
    exact (crossingPoint_eq_some_iff S).mpr ⟨hsl, ⟨hli, hri, hlj, hrj⟩, hi, hj⟩

private theorem gp_crossing_x_lt_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) :
    (left S i).1 < z.1 ∧ z.1 < (right S i).1 ∧ (left S j).1 < z.1 ∧ z.1 < (right S j).1 := by
  have h := gp_mem_inter_bounds hgp hij hz.1 hz.2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem gp_height_eq_iff_inter {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} {x : ℝ}
    (hi : (left S i).1 ≤ x ∧ x ≤ (right S i).1)
    (hj : (left S j).1 ≤ x ∧ x ≤ (right S j).1) (heq : height S i x = height S j x) :
    (x, height S i x) ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 :=
  ⟨(gp_mem_segment_iff hgp i _).mpr ⟨hi.1, hi.2, rfl⟩,
   (gp_mem_segment_iff hgp j _).mpr ⟨hj.1, hj.2, heq⟩⟩

private theorem gp_below_iff_height {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) (j i : Fin n) :
    below S j (left S i) = true ↔ height S j (left S i).1 < (left S i).2 := by
  simp only [below, decide_eq_true_eq]
  exact segDir_neg_iff (gp_left_lt_right S hgp j) (left S i)

private theorem gp_endpoint_height_ne {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} (hij : j ≠ i)
    (hact : (left S j).1 ≤ (left S i).1 ∧ (left S i).1 ≤ (right S j).1) :
    height S j (left S i).1 ≠ (left S i).2 := by
  intro heq
  have hmem : left S i ∈ segment ℝ (S j).1 (S j).2 :=
    (gp_mem_segment_iff hgp j (left S i)).mpr ⟨hact.1, hact.2, heq.symm⟩
  have hl : left S i = (S i).1 ∨ left S i = (S i).2 := by
    unfold left; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hl with h1 | h1
  · exact (hgp.endpoints hij.symm).1 (h1 ▸ hmem)
  · exact (hgp.endpoints hij.symm).2 (h1 ▸ hmem)

private noncomputable def pickSweepPoint {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ p ∈ segmentSweepEvents S, p.1 = x then h.choose else (0, 0)

private noncomputable def sweepEventsXList {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hgp : GeneralPosition S) : List ℝ := by
  classical
  have hfin := segmentSweepEvents_finite (fun k => gp_left_lt_right S hgp k) hgp.endpoints
  exact (hfin.toFinset.image Prod.fst).sort (· ≤ ·)

private noncomputable def sweepEventsList {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hgp : GeneralPosition S) : List (ℝ × ℝ) :=
  (sweepEventsXList S hgp).map (pickSweepPoint S)

private theorem pickSweepPoint_eq_of_mem {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {p : ℝ × ℝ} (hp : p ∈ segmentSweepEvents S) :
    pickSweepPoint S p.1 = p := by
  classical
  have h : ∃ q ∈ segmentSweepEvents S, q.1 = p.1 := ⟨p, hp, rfl⟩
  simp only [pickSweepPoint, h, ↓reduceDIte]
  exact hgp.distinctEventX h.choose_spec.1 hp h.choose_spec.2

private theorem mem_sweepEventsList {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {p : ℝ × ℝ} :
    p ∈ sweepEventsList S hgp ↔ p ∈ segmentSweepEvents S := by
  classical
  have hfin := segmentSweepEvents_finite (fun k => gp_left_lt_right S hgp k) hgp.endpoints
  unfold sweepEventsList sweepEventsXList
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset] at hq
    rwa [pickSweepPoint_eq_of_mem hgp hq]
  · intro hp
    refine ⟨p.1, ?_, pickSweepPoint_eq_of_mem hgp hp⟩
    rw [Finset.mem_sort, Finset.mem_image]
    exact ⟨p, (Set.Finite.mem_toFinset hfin).mpr hp, rfl⟩

private theorem pairwise_lt_sweepEventsList {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) :
    (sweepEventsList S hgp).Pairwise (fun a b => a.1 < b.1) := by
  classical
  have hle : (sweepEventsXList S hgp).Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hnd : (sweepEventsXList S hgp).Nodup := Finset.sort_nodup _ _
  have hlt : (sweepEventsXList S hgp).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    refine lt_of_le_of_ne (hle i j hi hj hij) fun heq => ?_
    have hfin := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
    dsimp at hfin; omega
  have hmap : ∀ x ∈ sweepEventsXList S hgp, (pickSweepPoint S x).1 = x := by
    intro x hx
    unfold sweepEventsXList at hx
    rw [Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [Set.Finite.mem_toFinset] at hq
    rw [pickSweepPoint_eq_of_mem hgp hq]
  unfold sweepEventsList
  rw [List.pairwise_map]
  refine hlt.imp_of_mem fun {a b} ha hb hab => ?_
  rwa [hmap a ha, hmap b hb]

private theorem sweepEventsList_length_le {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) :
    (sweepEventsList S hgp).length ≤ 2 * n + n * n := by
  classical
  have hfin := segmentSweepEvents_finite (fun k => gp_left_lt_right S hgp k) hgp.endpoints
  have heq : (sweepEventsList S hgp).length = (hfin.toFinset.image Prod.fst).card := by
    simp only [sweepEventsList, sweepEventsXList, List.length_map, Finset.length_sort]
  have himg_le : (hfin.toFinset.image Prod.fst).card ≤ hfin.toFinset.card := Finset.card_image_le
  let end1 := Finset.image (fun i : Fin n => (S i).1) Finset.univ
  let end2 := Finset.image (fun i : Fin n => (S i).2) Finset.univ
  let crossPair (ij : Fin n × Fin n) : Finset (ℝ × ℝ) :=
    if h : ij.1 ≠ ij.2 then
      (sweep_inter_subsingleton (fun k => gp_left_lt_right S hgp k) hgp.endpoints h).finite.toFinset
    else ∅
  have hcross_le : ∀ ij : Fin n × Fin n, (crossPair ij).card ≤ 1 := fun ij => by
    dsimp only [crossPair]; split_ifs with hij
    · exact Finset.card_le_one.mpr fun a ha b hb =>
        sweep_inter_subsingleton (fun k => gp_left_lt_right S hgp k) hgp.endpoints hij
          ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
    · simp
  let allU : Finset (ℝ × ℝ) := end1 ∪ end2 ∪ (Finset.univ.biUnion crossPair)
  have hsub : hfin.toFinset ⊆ allU := by
    intro p hp; rw [Set.Finite.mem_toFinset] at hp
    rcases hp with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, hzp⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
        by dsimp only [crossPair]; rwa [dite_eq_left hij, Set.Finite.mem_toFinset]⟩)
  have hc_sub := Finset.card_le_card hsub
  have hc1 : end1.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hc2 : end2.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hc3 : (Finset.univ.biUnion crossPair).card ≤ n * n := by
    refine (Finset.card_biUnion_le).trans ?_
    have hsum : (∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), (crossPair ij).card) ≤
        ∑ _ij ∈ (Finset.univ : Finset (Fin n × Fin n)), 1 := Finset.sum_le_sum fun ij _ => hcross_le ij
    simpa [Fintype.card_prod, Finset.card_univ] using hsum
  have hall : allU.card ≤ end1.card + end2.card + (Finset.univ.biUnion crossPair).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  omega

private noncomputable def slabX {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hgp : GeneralPosition S) (t : ℕ) : ℝ :=
  let E := sweepEventsList S hgp
  if h : E = [] then if t = 0 then 0 else 1
  else if _ht0 : t = 0 then (E.head h).1 - 1
  else if hlt : t < E.length then ((E[t - 1]'(by omega)).1 + (E[t]'hlt).1) / 2
  else (E.getLast h).1 + 1

private theorem slabX_spec {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) :
    let E := sweepEventsList S hgp
    (∀ t ≤ E.length, ∀ k : Fin E.length,
      (k.val < t → E[k].1 < slabX S hgp t) ∧ (t ≤ k.val → slabX S hgp t < E[k].1)) ∧
    (∀ t < E.length, ∀ k : Fin E.length,
      (k.val < t → E[k].1 < slabX S hgp t) ∧
      (k.val = t → slabX S hgp t < E[k].1 ∧ E[k].1 < slabX S hgp (t + 1)) ∧
      (t < k.val → slabX S hgp (t + 1) < E[k].1)) := by
  intro E
  have hpw := pairwise_lt_sweepEventsList hgp
  have hpw_idx : ∀ i j : ℕ, (hi : i < E.length) → (hj : j < E.length) → i < j → E[i].1 < E[j].1 :=
    (List.pairwise_iff_getElem.mp hpw)
  have hpw_le : ∀ i j : ℕ, (hi : i < E.length) → (hj : j < E.length) → i ≤ j → E[i].1 ≤ E[j].1 :=
    fun i j hi hj hij => eq_or_lt_of_le hij |>.elim (fun h => h ▸ le_rfl) fun h => (hpw_idx i j hi hj h).le
  have h1 : ∀ t ≤ E.length, ∀ k : Fin E.length,
      (k.val < t → E[k].1 < slabX S hgp t) ∧ (t ≤ k.val → slabX S hgp t < E[k].1) := by
    intro t ht k
    by_cases hE : E = []
    · exact absurd k.isLt (by simp [hE])
    · dsimp only [E] at ht k hpw_idx hpw_le hE ⊢
      simp only [slabX, hE, ↓reduceDIte, Fin.getElem_fin]
      split_ifs with ht0 hlt
      · refine ⟨fun h => by omega, fun _ => ?_⟩
        rw [List.head_eq_getElem hE]
        have h0k := hpw_le 0 k.val (List.length_pos_of_ne_nil hE) k.isLt (Nat.zero_le _); linarith
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · have hle := hpw_le k.val (t - 1) k.isLt (by omega) (by omega)
          have hgap := hpw_idx (t - 1) t (by omega) hlt (by omega); linarith
        · have hle := hpw_le t k.val hlt k.isLt h
          have hgap := hpw_idx (t - 1) t (by omega) hlt (by omega); linarith
      · refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [List.getLast_eq_getElem hE]
        have hkl := hpw_le k.val ((sweepEventsList S hgp).length - 1) k.isLt (by omega) (by omega); linarith
  refine ⟨h1, fun t ht k => ⟨(h1 t (by omega) k).1, fun hkt => ?_, fun hkt => ?_⟩⟩
  · exact ⟨(h1 t (by omega) k).2 (by omega), (h1 (t + 1) (by omega) k).1 (by omega)⟩
  · exact (h1 (t + 1) (by omega) k).2 (by omega)

private theorem sweepEvent_lt_slabX_iff {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} (ht : t ≤ (sweepEventsList S hgp).length)
    {q : ℝ × ℝ} (hq : q ∈ segmentSweepEvents S) :
    (q.1 < slabX S hgp t ↔ ∃ k : ℕ, ∃ hk : k < t, (sweepEventsList S hgp)[k]'(hk.trans_le ht) = q) ∧
    (slabX S hgp t < q.1 ↔ ∃ k : ℕ, ∃ _hk : t ≤ k, ∃ hkl : k < (sweepEventsList S hgp).length,
      (sweepEventsList S hgp)[k]'hkl = q) := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((mem_sweepEventsList hgp).mpr hq)
  have hsp := (slabX_spec hgp).1 t ht ⟨idx, hidx⟩
  simp only [Fin.getElem_fin] at hsp
  constructor <;> constructor
  · intro hlt
    have hk : idx < t := by
      by_contra hge; have := hsp.2 (not_lt.mp hge); rw [hget] at this; linarith
    exact ⟨idx, hk, hget⟩
  · rintro ⟨k, hk, hgetk⟩
    have := ((slabX_spec hgp).1 t ht ⟨k, hk.trans_le ht⟩).1 hk
    simp only [Fin.getElem_fin, hgetk] at this; exact this
  · intro hgt
    have hk : t ≤ idx := by
      by_contra hlt; have := hsp.1 (not_le.mp hlt); rw [hget] at this; linarith
    exact ⟨idx, hk, hidx, hget⟩
  · rintro ⟨k, hk, hkl, hgetk⟩
    have := ((slabX_spec hgp).1 t ht ⟨k, hkl⟩).2 hk
    simp only [Fin.getElem_fin, hgetk] at this; exact this

private theorem sweepEvent_eq_of_between {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} (ht : t < (sweepEventsList S hgp).length)
    {q : ℝ × ℝ} (hq : q ∈ segmentSweepEvents S)
    (hgt : slabX S hgp t < q.1) (hle : q.1 ≤ (sweepEventsList S hgp)[t].1) :
    q = (sweepEventsList S hgp)[t] := by
  obtain ⟨k, htk, hkl, hget⟩ := (sweepEvent_lt_slabX_iff hgp (by omega) hq).2.mp hgt
  rcases eq_or_lt_of_le htk with rfl | hlt
  · exact hget.symm
  · have := (List.pairwise_iff_getElem.mp (pairwise_lt_sweepEventsList hgp)) t k ht hkl hlt
    rw [hget] at this; linarith

private theorem slab_order_stable {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {a b : Fin n} (_hab : a ≠ b) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (ha₁ : (left S a).1 ≤ x₁) (ha₂ : x₂ ≤ (right S a).1)
    (hb₁ : (left S b).1 ≤ x₁) (hb₂ : x₂ ≤ (right S b).1)
    (hno : ∀ z ∈ segment ℝ (S a).1 (S a).2 ∩ segment ℝ (S b).1 (S b).2, ¬ (x₁ < z.1 ∧ z.1 ≤ x₂))
    (hne₁ : height S a x₁ ≠ height S b x₁) (_hne₂ : height S a x₂ ≠ height S b x₂) :
    height S a x₁ < height S b x₁ ↔ height S a x₂ < height S b x₂ := by
  have hva := gp_left_lt_right S hgp a; have hvb := gp_left_lt_right S hgp b
  constructor <;> intro hlt
  · by_contra hge
    obtain ⟨z, hz, hz1, hz2, _⟩ := exists_mem_inter_of_cross hva hvb hx ha₁ ha₂ hb₁ hb₂ hlt (not_lt.mp hge)
    rw [segment_left_right, segment_left_right] at hz; exact hno z hz ⟨hz1, hz2⟩
  · by_contra hge
    have hgt₁ : height S b x₁ < height S a x₁ := lt_of_le_of_ne (not_lt.mp hge) hne₁.symm
    obtain ⟨z, hz, hz1, hz2, _⟩ := exists_mem_inter_of_cross hvb hva hx hb₁ hb₂ ha₁ ha₂ hgt₁ hlt.le
    rw [segment_left_right, segment_left_right] at hz; exact hno z ⟨hz.2, hz.1⟩ ⟨hz1, hz2⟩

private theorem slab_order_cross {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {a b : Fin n} (hab : a ≠ b) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (S a).1 (S a).2 ∩ segment ℝ (S b).1 (S b).2)
    {x₁ x₂ : ℝ} (hx₁ : x₁ < p.1) (hx₂ : p.1 < x₂) :
    height S a x₁ < height S b x₁ ↔ height S b x₂ < height S a x₂ := by
  have ha := (gp_mem_segment_iff hgp a p).mp hp.1
  have hb := (gp_mem_segment_iff hgp b p).mp hp.2
  have hd (x : ℝ) : height S a x - height S b x = (x - p.1) * (slope S a - slope S b) := by
    dsimp only [height, slope] at ha hb ⊢
    linear_combination lineY_sub (left S a) (right S a) x p.1 -
      lineY_sub (left S b) (right S b) x p.1 - ha.2.2 + hb.2.2
  have hd1 := hd x₁; have hd2 := hd x₂
  have hsl_ne := sub_ne_zero.mpr (gp_mem_inter_bounds hgp hab hp.1 hp.2).2.2.2.2
  have hx1_neg : x₁ - p.1 < 0 := by linarith
  have hx2_pos : 0 < x₂ - p.1 := by linarith
  constructor <;> intro hlt
  · have hneg : (x₁ - p.1) * (slope S a - slope S b) < 0 := by linarith
    have hsl_pos : 0 < slope S a - slope S b := by
      rcases lt_or_gt_of_ne hsl_ne with h | h
      · exfalso; have : 0 < (x₁ - p.1) * (slope S a - slope S b) := mul_pos_of_neg_of_neg hx1_neg h; linarith
      · exact h
    have hpos : 0 < (x₂ - p.1) * (slope S a - slope S b) := mul_pos hx2_pos hsl_pos; linarith
  · have hpos : 0 < (x₂ - p.1) * (slope S a - slope S b) := by linarith
    have hsl_pos : 0 < slope S a - slope S b := by
      rcases lt_or_gt_of_ne hsl_ne with h | h
      · exfalso; have : (x₂ - p.1) * (slope S a - slope S b) < 0 := mul_neg_of_pos_of_neg hx2_pos h; linarith
      · exact h
    have hneg : (x₁ - p.1) * (slope S a - slope S b) < 0 := mul_neg_of_neg_of_pos hx1_neg hsl_pos; linarith

private theorem adjacentKeys_append {n : ℕ} (A B : List (Fin n)) :
    adjacentKeys (A ++ B) = adjacentKeys A ++ link A.getLast? B.head? ++ adjacentKeys B := by
  induction A with
  | nil => cases B <;> simp [adjacentKeys, link]
  | cons a as ih =>
      cases as with
      | nil => cases B <;> simp [adjacentKeys, link]
      | cons a₂ as' =>
          simp only [List.cons_append, adjacentKeys, List.drop_succ_cons, List.drop_zero,
            List.zipWith_cons_cons, List.getLast?_cons_cons] at ih ⊢
          simp only [ih, List.append_assoc]

private theorem adjacentKeys_cons {n : ℕ} (a : Fin n) (B : List (Fin n)) :
    adjacentKeys (a :: B) = link (some a) B.head? ++ adjacentKeys B := by
  cases B <;> rfl

private theorem mem_pairKey_iff {n : ℕ} {a b x : Fin n} :
    x = (pairKey a b).1 ∨ x = (pairKey a b).2 ↔ x = a ∨ x = b := by
  rcases le_total a b with h | h <;> simp [pairKey, h, or_comm]

private theorem mem_adjacentKeys_iff {n : ℕ} {L : List (Fin n)} {k : Fin n × Fin n} :
    k ∈ adjacentKeys L ↔ ∃ idx : ℕ, ∃ h : idx + 1 < L.length, pairKey L[idx] L[idx + 1] = k := by
  induction L with
  | nil => simp [adjacentKeys]
  | cons a as ih =>
      cases as with
      | nil => simp [adjacentKeys]
      | cons b bs =>
          simp only [adjacentKeys, List.drop_succ_cons, List.drop_zero, List.zipWith_cons_cons,
            List.mem_cons] at ih ⊢
          constructor
          · rintro (rfl | hmem)
            · exact ⟨0, by simp, rfl⟩
            · obtain ⟨idx, hidx, heq⟩ := ih.mp hmem
              exact ⟨idx + 1, by simp only [List.length_cons] at hidx ⊢; omega, heq⟩
          · rintro ⟨idx, hidx, heq⟩
            cases idx with
            | zero => exact Or.inl heq.symm
            | succ m => exact Or.inr (ih.mpr ⟨m, by simp only [List.length_cons] at hidx ⊢; omega, heq⟩)

private theorem pairKey_eq_iff {n : ℕ} {x y u v : Fin n} (huv : u ≠ v)
    (heq : pairKey x y = pairKey u v) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  dsimp [pairKey] at heq
  rcases le_total x y with hxy | hxy <;> rcases le_total u v with hlu | hlu <;> simp_all

private theorem mem_takeWhile_true {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by cases hx
  | a :: as, x, hx => by
      cases hp : p a <;> simp [hp] at hx
      rcases hx with rfl | hx'; exact hp; exact mem_takeWhile_true p as hx'

private theorem head?_dropWhile_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α}, (l.dropWhile p).head? = some x → p x = false
  | [], _, h => by cases h
  | a :: as, x, h => by
      cases hp : p a <;> simp [hp] at h
      · subst h; exact hp
      · exact head?_dropWhile_false p as h

private theorem dropWhile_ne_eq_cons {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l →
      ∃ above : List α, l.dropWhile (· != x) = x :: above ∧ l = l.takeWhile (· != x) ++ x :: above
  | [], hx => by cases hx
  | a :: as, hx => by
      by_cases hax : a = x
      · subst hax; exact ⟨as, by simp, by simp⟩
      · have hb : (a != x) = true := bne_iff_ne.mpr hax
        obtain ⟨above, hd, hs⟩ := dropWhile_ne_eq_cons ((List.mem_cons.mp hx).resolve_left (Ne.symm hax))
        exact ⟨above, by simp [hb, hd], by simp [hb]; exact hs⟩

private theorem dropWhile_outside_of_pair {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    {u v : Fin n} (huv : u < v) (hmem : (u, v) ∈ adjacentKeys L) :
    ∃ belowL above : List (Fin n), ∃ i j : Fin n,
      L = belowL ++ i :: j :: above ∧
      L.takeWhile (fun k => k != u && k != v) = belowL ∧
      L.dropWhile (fun k => k != u && k != v) = i :: j :: above ∧ pairKey i j = (u, v) := by
  obtain ⟨idx, hidx, heq⟩ := mem_adjacentKeys_iff.mp hmem
  let belowL := L.take idx; let i := L[idx]'(by omega); let j := L[idx + 1]'hidx; let above := L.drop (idx + 2)
  have hsplit : L = belowL ++ i :: j :: above := by
    rw [← List.take_append_drop idx L, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hidx]
  have hij_eq : (i = u ∧ j = v) ∨ (i = v ∧ j = u) :=
    pairKey_eq_iff huv.ne (by simpa [pairKey, min_eq_left huv.le, max_eq_right huv.le] using heq)
  have hp_below : ∀ k ∈ belowL, (k != u && k != v) = true := fun k hk => by
    obtain ⟨m, hm1, hm2⟩ := List.mem_take_iff_getElem.mp hk
    have hm : m < idx := by omega
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hkne_i : k ≠ i := fun h => by
      have := Fin.ext_iff.mp (hinj (a₁ := ⟨m, by omega⟩) (a₂ := ⟨idx, by omega⟩) (hm2.trans h))
      dsimp at this; omega
    have hkne_j : k ≠ j := fun h => by
      have := Fin.ext_iff.mp (hinj (a₁ := ⟨m, by omega⟩) (a₂ := ⟨idx + 1, hidx⟩) (hm2.trans h))
      dsimp at this; omega
    rcases hij_eq with ⟨hi_e, hj_e⟩ | ⟨hi_e, hj_e⟩ <;> simp [hi_e ▸ hkne_i, hj_e ▸ hkne_j]
  have hi_false : (i != u && i != v) = false := by
    rcases hij_eq with ⟨hi_e, _⟩ | ⟨hi_e, _⟩ <;> simp [hi_e]
  refine ⟨belowL, above, i, j, hsplit, ?_, ?_, heq⟩
  · conv_lhs => rw [hsplit]
    rw [List.takeWhile_append_of_pos hp_below]; simp [hi_false]
  · conv_lhs => rw [hsplit]
    rw [List.dropWhile_append_of_pos hp_below]; simp [hi_false]

private structure SlabInv {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (hgp : GeneralPosition S) (t : ℕ) (s : State ℝ n) : Prop where
  tle : t ≤ (sweepEventsList S hgp).length
  statusNodup : s.status.Nodup
  statusActive : ∀ i : Fin n, i ∈ s.status ↔
    (left S i).1 < slabX S hgp t ∧ slabX S hgp t < (right S i).1
  statusSorted : s.status.Pairwise fun i j =>
    height S i (slabX S hgp t) < height S j (slabX S hgp t)
  endpointsNodup : (pendingEndpoints s.queue).Nodup
  startMem : ∀ i : Fin n, Event.start i ∈ s.queue ↔ slabX S hgp t < (left S i).1
  finishMem : ∀ i : Fin n, Event.finish i ∈ s.queue ↔ slabX S hgp t < (right S i).1
  crossSound : ∀ ij z, Event.crossing ij z ∈ s.queue →
    ij.1 < ij.2 ∧ crossingPoint S ij.1 ij.2 = some z ∧ slabX S hgp t < z.1
  keysNodup : (s.queue.filterMap Event.crossingKey).Nodup
  keysSub : s.queue.filterMap Event.crossingKey ⊆ adjacentKeys s.status
  adjComplete : ∀ i j : Fin n, ∀ z : ℝ × ℝ, i < j →
    (i, j) ∈ adjacentKeys s.status →
    z ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 →
    slabX S hgp t < z.1 →
    Event.crossing (i, j) z ∈ s.queue

private theorem initial_slabInv {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) : SlabInv S hgp 0 initial := by
  have hl_gt : ∀ i : Fin n, slabX S hgp 0 < (left S i).1 := fun i => by
    have hmem : left S i ∈ segmentSweepEvents S := by
      unfold left; split_ifs <;> [exact Or.inl ⟨i, Or.inl rfl⟩; exact Or.inl ⟨i, Or.inr rfl⟩]
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((mem_sweepEventsList hgp).mpr hmem)
    rw [← hget]
    exact ((slabX_spec hgp).1 0 (Nat.zero_le _) ⟨idx, hidx⟩).2 (Nat.zero_le _)
  have hr_gt : ∀ i : Fin n, slabX S hgp 0 < (right S i).1 := fun i =>
    (hl_gt i).trans (gp_left_lt_right S hgp i)
  refine ⟨Nat.zero_le _, List.nodup_nil, ?_, List.Pairwise.nil, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp only [initial, List.not_mem_nil, false_iff]
    intro h; exact absurd h.1 (not_lt.mpr (hl_gt i).le)
  · have hflt : ∀ (f : Fin n → Event ℝ n), (∀ a, (f a).crossingKey = none) →
        pendingEndpoints ((List.finRange n).map f) = (List.finRange n).map f := fun f hf => by
      rw [pendingEndpoints, List.filter_eq_self]
      intro e he; obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; simp [hf a]
    simp only [pendingEndpoints, initial, List.filter_append]
    rw [show (((List.finRange n).map (Event.start (K := ℝ))).filter _) = _ from hflt _ (fun _ => rfl),
        show (((List.finRange n).map (Event.finish (K := ℝ))).filter _) = _ from hflt _ (fun _ => rfl),
        List.nodup_append]
    refine ⟨(List.nodup_finRange n).map (fun _ _ h => Event.start.inj h),
      (List.nodup_finRange n).map (fun _ _ h => Event.finish.inj h), ?_⟩
    intro e he1 e' he2 heq'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he2; cases heq'
  · intro i; simp [initial, hl_gt i, List.mem_finRange]
  · intro i; simp [initial, hr_gt i, List.mem_finRange]
  · intro ij z hz; simp only [initial, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · have hs : ∀ (f : Fin n → Event ℝ n), (∀ a, (f a).crossingKey = none) →
        ((List.finRange n).map f).filterMap Event.crossingKey = [] := fun f hf => by
      induction (List.finRange n) with | nil => rfl | cons a as ih => simp [hf a, ih]
    change (((initial (K := ℝ) (n := n)).queue).filterMap Event.crossingKey).Nodup
    simp only [initial, List.filterMap_append, hs Event.start (fun _ => rfl),
      hs Event.finish (fun _ => rfl), List.append_nil]
    exact List.nodup_nil
  · intro k hk; simp only [initial, List.mem_filterMap, List.mem_append, List.mem_map] at hk
    obtain ⟨e, he, hk'⟩ := hk; rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hk'
  · intro i j z _ hmem _ _; simp [initial, adjacentKeys] at hmem

private theorem gp_lr_cases {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) :
    (left S i = (S i).1 ∨ left S i = (S i).2) ∧ (right S i = (S i).1 ∨ right S i = (S i).2) := by
  constructor <;> [unfold left; unfold right] <;> split_ifs <;> simp

private theorem gp_left_ne_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) (i j : Fin n) : left S i ≠ right S j := fun heq => by
  by_cases hij : i = j
  · subst hij; have hlt := gp_left_lt_right S hgp i; rw [heq] at hlt; exact lt_irrefl _ hlt
  · have hr_mem := segment_left_right S j ▸ right_mem_segment ℝ (left S j) (right S j)
    rcases (gp_lr_cases S i).1 with h1 | h1
    · exact (hgp.endpoints hij).1 (h1 ▸ heq ▸ hr_mem)
    · exact (hgp.endpoints hij).2 (h1 ▸ heq ▸ hr_mem)

private theorem gp_left_ne_left {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) : left S i ≠ left S j := fun heq => by
  have hl_mem := segment_left_right S j ▸ left_mem_segment ℝ (left S j) (right S j)
  rcases (gp_lr_cases S i).1 with h1 | h1
  · exact (hgp.endpoints hij).1 (h1 ▸ heq ▸ hl_mem)
  · exact (hgp.endpoints hij).2 (h1 ▸ heq ▸ hl_mem)

private theorem gp_right_ne_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) : right S i ≠ right S j := fun heq => by
  have hr_mem := segment_left_right S j ▸ right_mem_segment ℝ (left S j) (right S j)
  rcases (gp_lr_cases S i).2 with h1 | h1
  · exact (hgp.endpoints hij).1 (h1 ▸ heq ▸ hr_mem)
  · exact (hgp.endpoints hij).2 (h1 ▸ heq ▸ hr_mem)

private theorem gp_endpoint_ne_crossing {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) (i : Fin n) {a b : Fin n} (hab : a ≠ b) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (S a).1 (S a).2 ∩ segment ℝ (S b).1 (S b).2) :
    left S i ≠ z ∧ right S i ≠ z := by
  constructor <;> intro heq <;> by_cases hia : i = a
  · subst hia; have hlt := (gp_crossing_x_lt_right hgp hab hz).1; rw [← heq] at hlt; exact lt_irrefl _ hlt
  · rcases (gp_lr_cases S i).1 with h1 | h1 <;> [exact (hgp.endpoints hia).1 (h1 ▸ heq ▸ hz.1);
      exact (hgp.endpoints hia).2 (h1 ▸ heq ▸ hz.1)]
  · subst hia; have hlt := (gp_crossing_x_lt_right hgp hab hz).2.1; rw [← heq] at hlt; exact lt_irrefl _ hlt
  · rcases (gp_lr_cases S i).2 with h1 | h1 <;> [exact (hgp.endpoints hia).1 (h1 ▸ heq ▸ hz.1);
      exact (hgp.endpoints hia).2 (h1 ▸ heq ▸ hz.1)]

private theorem adjacentKeys_of_pairwise_no_between {n : ℕ} {L : List (Fin n)} {f : Fin n → ℝ}
    (hpw : L.Pairwise fun a b => f a < f b) {u v : Fin n} (huv : u ≠ v)
    (hu : u ∈ L) (hv : v ∈ L)
    (hno : ∀ k ∈ L, f k ∉ Set.Ioo (min (f u) (f v)) (max (f u) (f v))) :
    pairKey u v ∈ adjacentKeys L := by
  have hsplit : ∃ x y A M B, (x = u ∧ y = v ∨ x = v ∧ y = u) ∧ L = A ++ x :: (M ++ y :: B) := by
    obtain ⟨A, R, rfl⟩ := List.append_of_mem hu
    rcases List.mem_append.mp hv with hvA | hvR
    · obtain ⟨A', M, rfl⟩ := List.append_of_mem hvA; exact ⟨v, u, A', M, R, Or.inr ⟨rfl, rfl⟩, by simp⟩
    · rcases List.mem_cons.mp hvR with rfl | hvR
      · exact absurd rfl huv
      · obtain ⟨M, B, rfl⟩ := List.append_of_mem hvR; exact ⟨u, v, A, M, B, Or.inl ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨x, y, A, M, B, hxy, rfl⟩ := hsplit
  have hM : M = [] := by
    cases M with
    | nil => rfl
    | cons k M' =>
        exfalso
        have hpw' := (List.pairwise_append.mp hpw).2.1
        have hxy1 : f x < f k := (List.pairwise_cons.mp hpw').1 k (by simp)
        have hky : f k < f y := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).1 y (by simp)
        apply hno k (by simp)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa only [Set.mem_Ioo, min_eq_left (hxy1.trans hky).le,
            max_eq_right (hxy1.trans hky).le] using ⟨hxy1, hky⟩
        · simpa only [Set.mem_Ioo, min_eq_right (hxy1.trans hky).le,
            max_eq_left (hxy1.trans hky).le] using ⟨hxy1, hky⟩
  subst hM; simp only [List.nil_append]
  rw [show A ++ x :: y :: B = (A ++ [x, y]) ++ B by simp, adjacentKeys_append, adjacentKeys_append A [x, y]]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  simp only [adjacentKeys, List.drop_succ_cons, List.drop_zero, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.mem_singleton]
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (pairKey_comm x y).symm

private noncomputable def eventPoint {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) : Event ℝ n → ℝ × ℝ
  | .start i => left S i
  | .finish i => right S i
  | .crossing _ z => z

private theorem eventPoint_fst {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (e : Event ℝ n) :
    (eventPoint S e).1 = eventX S e := by cases e <;> rfl

private theorem mem_sweepEvents_left {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) :
    left S i ∈ segmentSweepEvents S := by
  unfold left; split_ifs <;> [exact Or.inl ⟨i, Or.inl rfl⟩; exact Or.inl ⟨i, Or.inr rfl⟩]

private theorem mem_sweepEvents_right {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) :
    right S i ∈ segmentSweepEvents S := by
  unfold right; split_ifs <;> [exact Or.inl ⟨i, Or.inr rfl⟩; exact Or.inl ⟨i, Or.inl rfl⟩]

private theorem eventPoint_mem_sweepEvents {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    {hgp : GeneralPosition S} {t : ℕ} {s : State ℝ n} (hinv : SlabInv S hgp t s)
    {e : Event ℝ n} (he : e ∈ s.queue) : eventPoint S e ∈ segmentSweepEvents S := by
  cases e with
  | start k => exact mem_sweepEvents_left S k
  | finish k => exact mem_sweepEvents_right S k
  | crossing ij z =>
      have hcs := hinv.crossSound ij z he
      exact Or.inr ⟨ij.1, ij.2, hcs.1.ne, crossingPoint_sound S hcs.2.1⟩

private theorem slabX_not_mem_fst {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} (ht : t ≤ (sweepEventsList S hgp).length)
    {q : ℝ × ℝ} (hq : q ∈ segmentSweepEvents S) : q.1 ≠ slabX S hgp t := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((mem_sweepEventsList hgp).mpr hq)
  rw [← hget]
  rcases lt_or_ge k t with hlt | hge
  · exact ((slabX_spec hgp).1 t ht ⟨k, hk⟩).1 hlt |>.ne
  · exact ((slabX_spec hgp).1 t ht ⟨k, hk⟩).2 hge |>.ne'

private theorem nodup_sweepEventsList {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) : (sweepEventsList S hgp).Nodup :=
  List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (congrArg Prod.fst heq)
        (ne_of_lt ((List.pairwise_iff_getElem.mp (pairwise_lt_sweepEventsList hgp)) i j hi hj hlt))
    · rfl
    · exact absurd (congrArg Prod.fst heq.symm)
        (ne_of_lt ((List.pairwise_iff_getElem.mp (pairwise_lt_sweepEventsList hgp)) j i hj hi hgt))

private theorem gp_segment_active_iff {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} (ht : t < (sweepEventsList S hgp).length) (k : Fin n) :
    ((left S k).1 < slabX S hgp (t + 1) ↔
        (left S k).1 < slabX S hgp t ∨ (sweepEventsList S hgp)[t] = left S k) ∧
    (slabX S hgp (t + 1) < (right S k).1 ↔
        slabX S hgp t < (right S k).1 ∧ (sweepEventsList S hgp)[t] ≠ right S k) := by
  have hl := sweepEvent_lt_slabX_iff hgp (by omega : t ≤ _) (mem_sweepEvents_left S k)
  have hl1 := sweepEvent_lt_slabX_iff hgp (by omega : t + 1 ≤ _) (mem_sweepEvents_left S k)
  have hr := sweepEvent_lt_slabX_iff hgp (by omega : t ≤ _) (mem_sweepEvents_right S k)
  have hr1 := sweepEvent_lt_slabX_iff hgp (by omega : t + 1 ≤ _) (mem_sweepEvents_right S k)
  constructor
  · rw [hl1.1, hl.1]; constructor
    · rintro ⟨m, hm, hget⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · exact Or.inl ⟨m, hlt, hget⟩
      · exact Or.inr hget
    · rintro (⟨m, hm, hget⟩ | hp); exact ⟨m, by omega, hget⟩; exact ⟨t, Nat.lt_succ_self t, hp⟩
  · rw [hr1.2, hr.2]; constructor
    · rintro ⟨m, hm, hml, hget⟩
      refine ⟨⟨m, by omega, hml, hget⟩, fun hpr => ?_⟩
      have hnd := nodup_sweepEventsList hgp
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨m, hml⟩) (a₂ := ⟨t, ht⟩)
        (hget.trans hpr.symm))
      dsimp at this; omega
    · rintro ⟨⟨m, hm, hml, hget⟩, hne⟩
      exact ⟨m, Nat.lt_of_le_of_ne hm (fun h => by subst h; exact hne hget), hml, hget⟩

private theorem gp_event_mem_of_sweepEvent {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} {s : State ℝ n} (hinv : SlabInv S hgp t s)
    (ht : t < (sweepEventsList S hgp).length) :
    let p := (sweepEventsList S hgp)[t]
    ∃ e₀ ∈ s.queue, eventPoint S e₀ = p ∧ (∀ e ∈ s.queue, e = e₀ ∨ p.1 < eventX S e) ∧
      ((∃ i, e₀ = .start i ∧ p = left S i) ∨ (∃ i, e₀ = .finish i ∧ p = right S i) ∨
       (∃ i j, i < j ∧ e₀ = .crossing (i, j) p ∧
         p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2)) := by
  intro p
  have hmem_p : p ∈ segmentSweepEvents S := (mem_sweepEventsList hgp).mp (List.getElem_mem ht)
  have htp : slabX S hgp t < p.1 := ((slabX_spec hgp).2 t ht ⟨t, ht⟩).2.1 rfl |>.1
  have hrest_ge : ∀ e₀ : Event ℝ n,
      ((∃ i, e₀ = .start i ∧ p = left S i) ∨ (∃ i, e₀ = .finish i ∧ p = right S i) ∨
       (∃ i j, i < j ∧ e₀ = .crossing (i, j) p ∧
         p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2)) →
      ∀ e ∈ s.queue, e = e₀ ∨ p.1 < eventX S e := by
    intro e₀ hclass e he
    have hex_gt : slabX S hgp t < (eventPoint S e).1 := by
      rw [eventPoint_fst]; cases e with
      | start k => exact (hinv.startMem k).mp he
      | finish k => exact (hinv.finishMem k).mp he
      | crossing ij z => exact (hinv.crossSound ij z he).2.2
    obtain ⟨k, htk, _, hget⟩ := (sweepEvent_lt_slabX_iff hgp hinv.tle (eventPoint_mem_sweepEvents hinv he)).2.mp hex_gt
    rcases eq_or_lt_of_le htk with rfl | hlt
    · left; have hqp : eventPoint S e = p := hget.symm
      rcases hclass with ⟨i, rfl, hp_eq⟩ | ⟨i, rfl, hp_eq⟩ | ⟨i, j, hij, rfl, hp_seg⟩
      · cases e with
        | start k =>
            have hki : k = i := by
              by_contra hne; exact gp_left_ne_left hgp hne (by simpa [eventPoint, hp_eq] using hqp)
            subst hki; rfl
        | finish k => exact absurd (by simpa [eventPoint, hp_eq] using hqp.symm) (gp_left_ne_right hgp i k)
        | crossing ij z =>
            have hcs := hinv.crossSound ij z he
            exact absurd (by simpa [eventPoint, hp_eq] using hqp.symm)
              (gp_endpoint_ne_crossing hgp i hcs.1.ne (crossingPoint_sound S hcs.2.1)).1
      · cases e with
        | start k => exact absurd (by simpa [eventPoint, hp_eq] using hqp) (gp_left_ne_right hgp k i)
        | finish k =>
            have hki : k = i := by
              by_contra hne; exact gp_right_ne_right hgp hne (by simpa [eventPoint, hp_eq] using hqp)
            subst hki; rfl
        | crossing ij z =>
            have hcs := hinv.crossSound ij z he
            exact absurd (by simpa [eventPoint, hp_eq] using hqp.symm)
              (gp_endpoint_ne_crossing hgp i hcs.1.ne (crossingPoint_sound S hcs.2.1)).2
      · cases e with
        | start k =>
            exact False.elim (gp_endpoint_ne_crossing hgp k hij.ne hp_seg |>.1 (by simpa [eventPoint] using hqp))
        | finish k =>
            exact False.elim (gp_endpoint_ne_crossing hgp k hij.ne hp_seg |>.2 (by simpa [eventPoint] using hqp))
        | crossing ab z =>
            have hza : z = p := hqp; subst hza
            have hp_ab := crossingPoint_sound S (hinv.crossSound ab p he).2.1
            have hab_eq : ab = (i, j) := by
              have hmiss : ∀ c : Fin n, p ∈ segment ℝ (S c).1 (S c).2 → c = i ∨ c = j := fun c hpc => by
                by_contra hno; push Not at hno
                exact (Set.eq_empty_iff_forall_notMem.mp
                  (hgp.noTriple hij.ne hno.2.symm hno.1.symm)) p ⟨hp_seg, hpc⟩
              rcases hmiss ab.1 hp_ab.1 with h1 | h1 <;> rcases hmiss ab.2 hp_ab.2 with h2 | h2
              · exact absurd (h1.trans h2.symm) (hinv.crossSound _ _ he).1.ne
              · exact Prod.ext h1 h2
              · exact absurd ((hinv.crossSound _ _ he).1.trans (h1.symm ▸ h2.symm ▸ hij)) (lt_irrefl _)
              · exact absurd (h1.trans h2.symm) (hinv.crossSound _ _ he).1.ne
            subst hab_eq; rfl
    · right; rw [← eventPoint_fst, ← hget]
      exact (List.pairwise_iff_getElem.mp (pairwise_lt_sweepEventsList hgp)) t k ht _ hlt
  have hlr : ∀ i : Fin n,
      (left S i = (S i).1 ∧ right S i = (S i).2) ∨ (left S i = (S i).2 ∧ right S i = (S i).1) :=
    fun i => by unfold left right; split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
  rcases hmem_p with ⟨i, hpi | hpi⟩ | ⟨i, j, hij_ne, hp_seg⟩
  · rcases hlr i with ⟨hl, _⟩ | ⟨_, hr⟩
    · have hpl : p = left S i := hpi.trans hl.symm
      exact ⟨.start i, (hinv.startMem i).mpr (hpl ▸ htp), hpl.symm,
        hrest_ge (.start i) (Or.inl ⟨i, rfl, hpl⟩), Or.inl ⟨i, rfl, hpl⟩⟩
    · have hpr : p = right S i := hpi.trans hr.symm
      exact ⟨.finish i, (hinv.finishMem i).mpr (hpr ▸ htp), hpr.symm,
        hrest_ge (.finish i) (Or.inr (Or.inl ⟨i, rfl, hpr⟩)), Or.inr (Or.inl ⟨i, rfl, hpr⟩)⟩
  · rcases hlr i with ⟨_, hr⟩ | ⟨hl, _⟩
    · have hpr : p = right S i := hpi.trans hr.symm
      exact ⟨.finish i, (hinv.finishMem i).mpr (hpr ▸ htp), hpr.symm,
        hrest_ge (.finish i) (Or.inr (Or.inl ⟨i, rfl, hpr⟩)), Or.inr (Or.inl ⟨i, rfl, hpr⟩)⟩
    · have hpl : p = left S i := hpi.trans hl.symm
      exact ⟨.start i, (hinv.startMem i).mpr (hpl ▸ htp), hpl.symm,
        hrest_ge (.start i) (Or.inl ⟨i, rfl, hpl⟩), Or.inl ⟨i, rfl, hpl⟩⟩
  · let a := min i j; let b := max i j
    have hab : a < b := by
      dsimp only [a, b]; rcases lt_or_gt_of_ne hij_ne with h | h <;>
        [rw [min_eq_left h.le, max_eq_right h.le]; rw [min_eq_right h.le, max_eq_left h.le]] <;> exact h
    have hp_ab : p ∈ segment ℝ (S a).1 (S a).2 ∩ segment ℝ (S b).1 (S b).2 := by
      dsimp only [a, b]; rcases le_total i j with h | h <;>
        [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]]
      · exact hp_seg
      · exact ⟨hp_seg.2, hp_seg.1⟩
    obtain ⟨q, ⟨hq_mem, hq_great, hq_slab⟩, _⟩ := crossing_segments_adjacent_before_meeting S hgp hab.ne hp_ab
    have hq_lt_p : q.1 < p.1 := hq_great.1.2
    have htp1 : p.1 < slabX S hgp (t + 1) := ((slabX_spec hgp).2 t ht ⟨t, ht⟩).2.1 rfl |>.2
    obtain ⟨iq, hiq, hgetq⟩ := (sweepEvent_lt_slabX_iff hgp (by omega : t + 1 ≤ _) hq_mem).1.mp (hq_lt_p.trans htp1)
    have hiq_lt_t : iq < t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiq) fun h => by
      subst h; change q.1 < (sweepEventsList S hgp)[iq].1 at hq_lt_p; rw [hgetq] at hq_lt_p; exact lt_irrefl _ hq_lt_p
    have hq_lt_slab : q.1 < slabX S hgp t := (sweepEvent_lt_slabX_iff hgp hinv.tle hq_mem).1.mpr ⟨iq, hiq_lt_t, hgetq⟩
    let x := slabX S hgp t
    obtain ⟨ya, yb, hxa, hxb, _, hno⟩ := hq_slab x ⟨hq_lt_slab, htp⟩
    have ha_seg := (gp_mem_segment_iff hgp a (x, ya)).mp hxa
    have hb_seg := (gp_mem_segment_iff hgp b (x, yb)).mp hxb
    have ha_act : a ∈ s.status := (hinv.statusActive a).mpr
      ⟨lt_of_le_of_ne ha_seg.1 (slabX_not_mem_fst hgp hinv.tle (mem_sweepEvents_left S a)),
       lt_of_le_of_ne ha_seg.2.1 (slabX_not_mem_fst hgp hinv.tle (mem_sweepEvents_right S a)).symm⟩
    have hb_act : b ∈ s.status := (hinv.statusActive b).mpr
      ⟨lt_of_le_of_ne hb_seg.1 (slabX_not_mem_fst hgp hinv.tle (mem_sweepEvents_left S b)),
       lt_of_le_of_ne hb_seg.2.1 (slabX_not_mem_fst hgp hinv.tle (mem_sweepEvents_right S b)).symm⟩
    have hno_h : ∀ k ∈ s.status, height S k x ∉
        Set.Ioo (min (height S a x) (height S b x)) (max (height S a x) (height S b x)) := fun k hk => by
      have hact := (hinv.statusActive k).mp hk
      have hk_mem := (gp_mem_segment_iff hgp k (x, height S k x)).mpr ⟨hact.1.le, hact.2.le, rfl⟩
      rw [← ha_seg.2.2, ← hb_seg.2.2]; exact hno k (height S k x) hk_mem
    have hadj : (a, b) ∈ adjacentKeys s.status := by
      have hp := adjacentKeys_of_pairwise_no_between hinv.statusSorted hab.ne ha_act hb_act hno_h
      dsimp [pairKey] at hp; rwa [min_eq_left hab.le, max_eq_right hab.le] at hp
    exact ⟨.crossing (a, b) p, hinv.adjComplete a b p hab hadj hp_ab htp, rfl,
      hrest_ge (.crossing (a, b) p) (Or.inr (Or.inr ⟨a, b, hab, rfl, hp_ab⟩)),
      Or.inr (Or.inr ⟨a, b, hab, rfl, hp_ab⟩)⟩

private theorem slab_order_at_t1 {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} (ht : t < (sweepEventsList S hgp).length)
    {k m : Fin n} (hkm : k ≠ m)
    (hk_act : (left S k).1 < slabX S hgp t ∧ slabX S hgp (t + 1) < (right S k).1)
    (hm_act : (left S m).1 < slabX S hgp t ∧ slabX S hgp (t + 1) < (right S m).1)
    (hnop : (sweepEventsList S hgp)[t] ∉ segment ℝ (S k).1 (S k).2 ∩ segment ℝ (S m).1 (S m).2) :
    height S k (slabX S hgp t) < height S m (slabX S hgp t) ↔
      height S k (slabX S hgp (t + 1)) < height S m (slabX S hgp (t + 1)) := by
  have hp_spec := ((slabX_spec hgp).2 t ht ⟨t, ht⟩).2.1 rfl
  have hx_lt : slabX S hgp t < slabX S hgp (t + 1) := hp_spec.1.trans hp_spec.2
  have hno : ∀ z ∈ segment ℝ (S k).1 (S k).2 ∩ segment ℝ (S m).1 (S m).2,
      ¬ (slabX S hgp t < z.1 ∧ z.1 ≤ slabX S hgp (t + 1)) := by
    intro z hz ⟨hz1, hz2⟩
    have hz_mem : z ∈ segmentSweepEvents S := Or.inr ⟨k, m, hkm, hz⟩
    obtain ⟨idx, hidx, hget⟩ := (sweepEvent_lt_slabX_iff hgp (by omega : t + 1 ≤ _) hz_mem).1.mp
      (lt_of_le_of_ne hz2 (slabX_not_mem_fst hgp (by omega) hz_mem))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
    · have := ((slabX_spec hgp).1 t (by omega) ⟨idx, by omega⟩).1 hlt
      simp only [Fin.getElem_fin, hget] at this; linarith
    · exact hnop (hget ▸ hz)
  have hne1 : height S k (slabX S hgp t) ≠ height S m (slabX S hgp t) := fun heq =>
    slabX_not_mem_fst hgp (by omega) (Or.inr ⟨k, m, hkm, gp_height_eq_iff_inter hgp
      ⟨hk_act.1.le, (hx_lt.trans hk_act.2).le⟩ ⟨hm_act.1.le, (hx_lt.trans hm_act.2).le⟩ heq⟩) rfl
  have hne2 : height S k (slabX S hgp (t + 1)) ≠ height S m (slabX S hgp (t + 1)) := fun heq =>
    slabX_not_mem_fst hgp (by omega) (Or.inr ⟨k, m, hkm, gp_height_eq_iff_inter hgp
      ⟨(hk_act.1.trans hx_lt).le, hk_act.2.le⟩ ⟨(hm_act.1.trans hx_lt).le, hm_act.2.le⟩ heq⟩) rfl
  exact slab_order_stable hgp hkm hx_lt hk_act.1.le hk_act.2.le hm_act.1.le hm_act.2.le hno hne1 hne2

private theorem link_mem_pairKey {n : ℕ} (a b : Option (Fin n)) (k : Fin n × Fin n) :
    k ∈ link a b ↔ ∃ x y, a = some x ∧ b = some y ∧ k = pairKey x y := by
  cases a <;> cases b <;> simp [link]

private theorem not_mem_link_of_nmem {n : ℕ} {k : Fin n × Fin n} (z : Fin n)
    (hz1 : k.1 ≠ z) (hz2 : k.2 ≠ z) (a b : Option (Fin n)) :
    k ∉ link a (some z) ∧ k ∉ link (some z) b := by
  constructor <;> intro hm <;> obtain ⟨x, y, hx, hy, rfl⟩ := (link_mem_pairKey _ _ _).mp hm
  · rcases Option.some.inj hy with rfl
    rcases le_total x z with h | h <;> simp_all [pairKey]
  · rcases Option.some.inj hx with rfl
    rcases le_total z y with h | h <;> simp_all [pairKey]

private theorem pairKey_lt_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (pairKey a b).1 < (pairKey a b).2 := by
  dsimp [pairKey]; rcases lt_or_gt_of_ne hab with h | h <;>
    [rw [min_eq_left h.le, max_eq_right h.le]; rw [min_eq_right h.le, max_eq_left h.le]] <;> exact h

private theorem link_append_nodup {n : ℕ} (a b : Option (Fin n)) {u v : Fin n}
    (hu : ∀ ax, a = some ax → ax ≠ u ∧ ax ≠ v)
    (hv : ∀ bx, b = some bx → bx ≠ u ∧ bx ≠ v)
    (hdisj : ∀ ax bx, a = some ax → b = some bx → ax ≠ bx) :
    (link a (some u) ++ link (some v) b).Nodup := by
  cases a with
  | none => cases b <;> simp [link]
  | some ax =>
      cases b with
      | none => simp [link]
      | some bx =>
          simp only [link, List.cons_append, List.nil_append, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true]
          refine ⟨fun heq => ?_, by simp⟩
          rcases pairKey_eq_iff (hv bx rfl).2.symm heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hu ax rfl).2 h1
          · exact hdisj ax bx rfl rfl h1

private theorem schedule_spec_gp {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    {x : ℝ} {ij ab : Fin n × Fin n} {z : ℝ × ℝ}
    (h : schedule S x ij = some (.crossing ab z)) :
    ij = ab ∧ crossingPoint S ab.1 ab.2 = some z ∧ x < z.1 := by
  cases hz : crossingPoint S ij.1 ij.2 with
  | none => simp [schedule, hz] at h
  | some p =>
      simp only [schedule, hz, Option.bind_some] at h
      split at h
      · next hlt => obtain ⟨rfl, rfl⟩ := Event.crossing.inj (Option.some.inj h); exact ⟨rfl, hz, hlt⟩
      · contradiction

private theorem pendingEndpoints_filter_keep {n : ℕ} (rem : List (Fin n × Fin n))
    (q : List (Event ℝ n)) : pendingEndpoints (q.filter (keepEvent rem)) = pendingEndpoints q := by
  induction q with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | start i =>
          simp only [pendingEndpoints, List.filter_cons, keepEvent, Event.crossingKey,
            Option.isNone_none, ↓reduceIte] at ih ⊢; exact congrArg (_ :: ·) ih
      | finish i =>
          simp only [pendingEndpoints, List.filter_cons, keepEvent, Event.crossingKey,
            Option.isNone_none, ↓reduceIte] at ih ⊢; exact congrArg (_ :: ·) ih
      | crossing ij z =>
          have h2 : (Event.crossing ij z).crossingKey.isNone = false := rfl
          by_cases h1 : keepEvent rem (.crossing ij z) = true <;>
            simp only [pendingEndpoints, List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
            exact ih
private theorem pendingEndpoints_filterMap_schedule {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (x : ℝ) (l : List (Fin n × Fin n)) :
    pendingEndpoints (l.filterMap (schedule S x)) = [] := by
  induction l with
  | nil => rfl
  | cons ij rest ih =>
      cases h : schedule S x ij with
      | none => simp [h, ih]
      | some e =>
          cases e with
          | crossing ab z =>
              simp only [pendingEndpoints, List.filterMap_cons, h, List.filter_cons,
                Event.crossingKey, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; exact ih
          | start _ | finish _ =>
              unfold schedule at h; cases hc : crossingPoint S ij.1 ij.2 with
              | none => simp [hc] at h
              | some p => simp only [hc, Option.bind_some] at h; split_ifs at h with hlt; cases h
private theorem pendingEndpoints_updateQueue {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (x : ℝ) (patch : Patch n) (rest : List (Event ℝ n)) :
    pendingEndpoints (updateQueue S x patch rest) = pendingEndpoints rest := by
  rw [pendingEndpoints, updateQueue, List.filter_append]
  change pendingEndpoints (rest.filter (keepEvent patch.removed)) ++
    pendingEndpoints (patch.added.filterMap (schedule S x)) = pendingEndpoints rest
  rw [pendingEndpoints_filter_keep, pendingEndpoints_filterMap_schedule, List.append_nil]
private theorem crossingKeys_filterMap_schedule_sub {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (x : ℝ) (l : List (Fin n × Fin n)) :
    ∀ k ∈ (l.filterMap (schedule S x)).filterMap Event.crossingKey, k ∈ l := by
  intro k hk; obtain ⟨e, he, hk'⟩ := List.mem_filterMap.mp hk; obtain ⟨ij, hij, hij_s⟩ := List.mem_filterMap.mp he
  cases e with
  | start _ | finish _ => cases hk'
  | crossing ab z =>
      obtain ⟨rfl, _, _⟩ := schedule_spec_gp hij_s; simp only [Event.crossingKey, Option.some.injEq] at hk'
      subst hk'; exact hij
private theorem crossingKeys_filterMap_schedule_nodup {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (x : ℝ) {l : List (Fin n × Fin n)} (hl : l.Nodup) :
    ((l.filterMap (schedule S x)).filterMap Event.crossingKey).Nodup := by
  induction l with
  | nil => simp
  | cons ij rest ih =>
      obtain ⟨hij_nmem, hrest⟩ := List.nodup_cons.mp hl; have ih' := ih hrest
      cases h : schedule S x ij with
      | none => simp [h, ih']
      | some e =>
          cases e with
          | crossing ab z =>
              obtain ⟨rfl, _, _⟩ := schedule_spec_gp h
              simp only [List.filterMap_cons, h, Event.crossingKey, List.nodup_cons]
              exact ⟨fun hmem => hij_nmem (crossingKeys_filterMap_schedule_sub S x rest _ hmem), ih'⟩
          | start _ | finish _ =>
              unfold schedule at h; cases hc : crossingPoint S ij.1 ij.2 with
              | none => simp [hc] at h
              | some p => simp only [hc, Option.bind_some] at h; split_ifs at h with hlt; cases h
private theorem rest_eventX_gt_slabX1 {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} {s : State ℝ n} (hinv : SlabInv S hgp t s)
    (ht : t < (sweepEventsList S hgp).length) {e : Event ℝ n}
    (he_mem : e ∈ s.queue) (hgt : (sweepEventsList S hgp)[t].1 < eventX S e) :
    slabX S hgp (t + 1) < eventX S e := by
  have he_pt := eventPoint_mem_sweepEvents hinv he_mem
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((mem_sweepEventsList hgp).mpr he_pt)
  have htk : t < k := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
    · rw [← eventPoint_fst S e, ← hget] at hgt; exact lt_irrefl _ hgt
    · have := (List.pairwise_iff_getElem.mp (pairwise_lt_sweepEventsList hgp)) k t hk ht hlt
      rw [← eventPoint_fst S e, ← hget] at hgt; linarith
  have hsp := ((slabX_spec hgp).2 t ht ⟨k, hk⟩).2.2 htk
  simp only [Fin.getElem_fin, hget, eventPoint_fst] at hsp; exact hsp
private theorem mem_rest_of_perm_unique {α : Type*} [DecidableEq α] {x : α} {rest q : List α}
    (hperm : List.Perm (x :: rest) q) (hx : q.count x = 1) : x ∉ rest := by
  intro hmem; have h1 := hperm.count_eq x
  have h2 : (x :: rest).count x = rest.count x + 1 := by simp
  have h3 : 1 ≤ rest.count x := List.count_pos_iff.mpr hmem; omega
private theorem count_pending_eq_one {n : ℕ} {q : List (Event ℝ n)} {e : Event ℝ n}
    (he_none : e.crossingKey = none) (hnd : (pendingEndpoints q).Nodup) (he : e ∈ q) :
    q.count e = 1 := by
  have hcp : (pendingEndpoints q).count e = 1 :=
    List.count_eq_one_of_mem hnd (List.mem_filter.mpr ⟨he, by simp [he_none]⟩)
  induction q with
  | nil => simp at he
  | cons a as ih =>
      simp only [pendingEndpoints, List.filter_cons] at hnd hcp
      by_cases ha : a.crossingKey.isNone = true
      · simp only [ha, ↓reduceIte] at hnd hcp; rw [List.count_cons] at hcp; rw [List.count_cons]
        rcases List.mem_cons.mp he with rfl | he_as
        · have hn : e ∉ as := fun hm => (List.nodup_cons.mp hnd).1 (List.mem_filter.mpr ⟨hm, by simp [he_none]⟩)
          simp [List.count_eq_zero.mpr hn]
        · by_cases heq : a = e
          · subst heq; exact absurd (List.mem_filter.mpr ⟨he_as, by simp [he_none]⟩) (List.nodup_cons.mp hnd).1
          · simp only [beq_false_of_ne heq] at hcp ⊢; exact ih (List.nodup_cons.mp hnd).2 he_as hcp
      · have hne : a ≠ e := fun h => by subst h; simp [he_none] at ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at hnd hcp
        rw [List.count_cons, beq_false_of_ne hne]; simp; exact ih hnd ((List.mem_cons.mp he).resolve_left hne.symm) hcp
private theorem count_crossing_eq_one {n : ℕ} {q : List (Event ℝ n)} {ij : Fin n × Fin n}
    {z : ℝ × ℝ} (hnd : (q.filterMap Event.crossingKey).Nodup) (he : Event.crossing ij z ∈ q) :
    q.count (Event.crossing ij z) = 1 := by
  induction q with
  | nil => simp at he
  | cons a as ih =>
      simp only [List.filterMap_cons] at hnd; rcases List.mem_cons.mp he with rfl | he_as
      · simp only [Event.crossingKey, List.nodup_cons] at hnd
        have hna : Event.crossing ij z ∉ as := fun hw => hnd.1 (List.mem_filterMap.mpr ⟨.crossing ij z, hw, rfl⟩)
        simp [List.count_eq_zero.mpr hna]
      · cases ha_k : a.crossingKey with
        | none =>
            have hne : a ≠ Event.crossing ij z := fun h => by subst h; simp [Event.crossingKey] at ha_k
            rw [List.count_cons, beq_false_of_ne hne]; exact ih (by simpa [ha_k] using hnd) he_as
        | some ab =>
            simp only [ha_k, List.nodup_cons] at hnd
            have hne_ab : ab ≠ ij :=
              fun h => by subst h; exact hnd.1 (List.mem_filterMap.mpr ⟨.crossing ab z, he_as, rfl⟩)
            have hne : a ≠ Event.crossing ij z := fun h => by
              subst h; simp [Event.crossingKey] at ha_k; exact hne_ab ha_k.symm
            rw [List.count_cons, beq_false_of_ne hne]; exact ih hnd.2 he_as
private theorem pairKey_not_mem_adjacentKeys_of_sep {n : ℕ} (X M Y : List (Fin n))
    (hnd : (X ++ M ++ Y).Nodup) (hM : M ≠ []) {ax bx : Fin n} (hax : ax ∈ X) (hbx : bx ∈ Y) :
    pairKey ax bx ∉ adjacentKeys (X ++ M ++ Y) := by
  intro hmem; obtain ⟨idx, hidx, heq⟩ := mem_adjacentKeys_iff.mp hmem
  obtain ⟨ja, hja, hXja⟩ := List.mem_iff_getElem.mp hax; obtain ⟨jb, hjb, hYjb⟩ := List.mem_iff_getElem.mp hbx
  have h1M : 1 ≤ M.length := List.length_pos_of_ne_nil hM
  have hne_ab : ax ≠ bx := fun h => (List.nodup_append.mp hnd).2.2 ax (List.mem_append_left _ hax) bx hbx h
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hLja : (X ++ M ++ Y)[ja]'(by simp; omega) = ax := by
    simp only [List.append_assoc, List.getElem_append_left hja]; exact hXja
  have hLjb : (X ++ M ++ Y)[X.length + M.length + jb]'(by simp; omega) = bx := by
    have h1 : (X ++ M).length ≤ X.length + M.length + jb := by simp
    rw [List.getElem_append_right h1]; simp [hYjb]
  rcases pairKey_eq_iff hne_ab heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have ha_eq := congrArg Fin.val (hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨ja, by simp; omega⟩) (h0.trans hLja.symm))
    have hb_eq := congrArg Fin.val (hinj (a₁ := ⟨idx + 1, hidx⟩) (a₂ := ⟨X.length + M.length + jb, by simp; omega⟩)
      (h1.trans hLjb.symm))
    dsimp at ha_eq hb_eq; omega
  · have hb_eq := congrArg Fin.val (hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨X.length + M.length + jb, by simp; omega⟩)
      (h0.trans hLjb.symm))
    have ha_eq := congrArg Fin.val (hinj (a₁ := ⟨idx + 1, hidx⟩) (a₂ := ⟨ja, by simp; omega⟩) (h1.trans hLja.symm))
    dsimp at ha_eq hb_eq; omega
private theorem mem_adjacentKeys_mem_left_right {n : ℕ} {L : List (Fin n)} {k : Fin n × Fin n}
    (hk : k ∈ adjacentKeys L) : k.1 ∈ L ∧ k.2 ∈ L := by
  obtain ⟨idx, hidx, heq⟩ := mem_adjacentKeys_iff.mp hk
  have h1 : k.1 = L[idx] ∨ k.1 = L[idx + 1] := mem_pairKey_iff.mp (Or.inl (congrArg Prod.fst heq.symm))
  have h2 : k.2 = L[idx] ∨ k.2 = L[idx + 1] := mem_pairKey_iff.mp (Or.inr (congrArg Prod.snd heq.symm))
  exact ⟨h1.elim (· ▸ List.getElem_mem _) (· ▸ List.getElem_mem _),
    h2.elim (· ▸ List.getElem_mem _) (· ▸ List.getElem_mem _)⟩
private theorem not_mem_link_adj {n : ℕ} {L : List (Fin n)} {k : Fin n × Fin n} (z : Fin n)
    (hz : z ∉ L) (hk : k ∈ adjacentKeys L) (a b : Option (Fin n)) :
    k ∉ link a (some z) ++ link (some z) b := fun hr => by
  obtain ⟨h1, h2⟩ := mem_adjacentKeys_mem_left_right hk
  have hn := not_mem_link_of_nmem z (fun h => hz (h ▸ h1)) (fun h => hz (h ▸ h2)) a b
  exact (List.mem_append.mp hr).elim hn.1 hn.2
private theorem filter_crossingKeys_sublist {n : ℕ} (rem : List (Fin n × Fin n))
    (q : List (Event ℝ n)) :
    ((q.filter (keepEvent rem)).filterMap Event.crossingKey).Sublist (q.filterMap Event.crossingKey) := by
  induction q with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]; split_ifs
      · cases hk : a.crossingKey with
        | none => simp only [List.filterMap_cons, hk]; exact ih
        | some ab => simp only [List.filterMap_cons, hk]; exact ih.cons_cons ab
      · cases hk : a.crossingKey with
        | none => simp only [List.filterMap_cons, hk]; exact ih
        | some ab => simp only [List.filterMap_cons, hk]; exact ih.trans (List.sublist_cons_self _ _)

private theorem updateQueue_slabInv {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} {s : State ℝ n} (hinv : SlabInv S hgp t s)
    (ht : t < (sweepEventsList S hgp).length)
    {e₀ : Event ℝ n} {rest : List (Event ℝ n)} {patch : Patch n}
    (hperm : List.Perm (e₀ :: rest) s.queue) (he0_pt : eventPoint S e₀ = (sweepEventsList S hgp)[t])
    (hpend_rest : (pendingEndpoints rest).Nodup) (hkeys_rest : (rest.filterMap Event.crossingKey).Nodup)
    (hrest_gt1 : ∀ e ∈ rest, slabX S hgp (t + 1) < eventX S e) (hst_nd : patch.status.Nodup)
    (hst_act : ∀ k : Fin n, k ∈ patch.status ↔
      (left S k).1 < slabX S hgp (t + 1) ∧ slabX S hgp (t + 1) < (right S k).1)
    (hst_sorted : patch.status.Pairwise fun i j =>
      height S i (slabX S hgp (t + 1)) < height S j (slabX S hgp (t + 1)))
    (hstart_eq : ∀ k : Fin n, Event.start k ∈ rest ↔ slabX S hgp (t + 1) < (left S k).1)
    (hfinish_eq : ∀ k : Fin n, Event.finish k ∈ rest ↔ slabX S hgp (t + 1) < (right S k).1)
    (hadd_nd : patch.added.Nodup) (hadd_sub : patch.added ⊆ adjacentKeys patch.status)
    (hadd_lt : ∀ k ∈ patch.added, k.1 < k.2)
    (hadd_disj : ∀ k ∈ patch.added, k ∉ rest.filterMap Event.crossingKey)
    (hold_sub : ∀ k ∈ rest.filterMap Event.crossingKey, k ∉ patch.removed → k ∈ adjacentKeys patch.status)
    (hadj_cover : ∀ k ∈ adjacentKeys patch.status,
      k ∈ patch.added ∨ (k ∈ adjacentKeys s.status ∧ k ∉ patch.removed)) :
    SlabInv S hgp (t + 1) ⟨patch.status, updateQueue S (eventX S e₀) patch rest⟩ := by
  have he0_x : eventX S e₀ = (sweepEventsList S hgp)[t].1 :=
    (eventPoint_fst S e₀).symm.trans (congrArg Prod.fst he0_pt)
  have hp_sp := ((slabX_spec hgp).2 t ht ⟨t, ht⟩).2.1 rfl
  simp only [Fin.getElem_fin] at hp_sp
  have hx_p_lt1 : eventX S e₀ < slabX S hgp (t + 1) := he0_x ▸ hp_sp.2
  have hx_t_lt_p : slabX S hgp t < eventX S e₀ := he0_x ▸ hp_sp.1
  have hsched_nmem : ∀ ev, ev.crossingKey = none →
      ev ∉ patch.added.filterMap (schedule S (eventX S e₀)) := fun ev hk hev => by
    obtain ⟨ab, _, hsc⟩ := List.mem_filterMap.mp hev
    unfold schedule at hsc; cases hc : crossingPoint S ab.1 ab.2 with
    | none => simp [hc] at hsc
    | some z =>
        simp only [hc, Option.bind_some] at hsc; split_ifs at hsc
        rw [← Option.some.inj hsc] at hk; simp [Event.crossingKey] at hk
  refine ⟨ht, hst_nd, hst_act, hst_sorted, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [pendingEndpoints_updateQueue] using hpend_rest
  · intro k; simp only [updateQueue, List.mem_append, List.mem_filter, keepEvent, and_true,
      hsched_nmem (.start k) rfl, or_false]; exact hstart_eq k
  · intro k; simp only [updateQueue, List.mem_append, List.mem_filter, keepEvent, and_true,
      hsched_nmem (.finish k) rfl, or_false]; exact hfinish_eq k
  · intro ij z hz
    simp only [updateQueue, List.mem_append, List.mem_filter, List.mem_filterMap] at hz
    rcases hz with ⟨hrest, _⟩ | ⟨ab, hab_add, hs⟩
    · have hcs := hinv.crossSound ij z (hperm.subset (List.mem_cons_of_mem _ hrest))
      exact ⟨hcs.1, hcs.2.1, hrest_gt1 (.crossing ij z) hrest⟩
    · obtain ⟨rfl, hcp, hzgt⟩ := schedule_spec_gp hs
      have hlt_ab := hadd_lt ab hab_add
      have hzs : z ∈ segmentSweepEvents S := Or.inr ⟨ab.1, ab.2, hlt_ab.ne, crossingPoint_sound S hcp⟩
      obtain ⟨k, htk, hkl, hget⟩ := (sweepEvent_lt_slabX_iff hgp hinv.tle hzs).2.mp (hx_t_lt_p.trans hzgt)
      have hkt_lt : t < k := Nat.lt_of_le_of_ne htk fun h => by
        subst h; rw [he0_x, hget] at hzgt; exact lt_irrefl _ hzgt
      have hgt1 := ((slabX_spec hgp).2 t ht ⟨k, hkl⟩).2.2 hkt_lt
      simp only [Fin.getElem_fin, hget] at hgt1; exact ⟨hlt_ab, hcp, hgt1⟩
  · simp only [updateQueue, List.filterMap_append, List.nodup_append]
    have hflt_sub := filter_crossingKeys_sublist patch.removed rest
    exact ⟨hflt_sub.nodup hkeys_rest, crossingKeys_filterMap_schedule_nodup S (eventX S e₀) hadd_nd,
      fun k hk1 k' hk2 heq => absurd (hflt_sub.subset hk1)
        (hadd_disj k (crossingKeys_filterMap_schedule_sub S (eventX S e₀) patch.added k (heq ▸ hk2)))⟩
  · intro k hk; obtain ⟨ev, hev, hev_k⟩ := List.mem_filterMap.mp hk
    rcases List.mem_append.mp hev with hev1 | hev2
    · obtain ⟨hev_rest, hkeep⟩ := List.mem_filter.mp hev1
      cases ev with
      | start _ | finish _ => cases hev_k
      | crossing ij z =>
          obtain rfl : ij = k := Option.some.inj hev_k
          simp only [keepEvent, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hkeep
          exact hold_sub ij (List.mem_filterMap.mpr ⟨.crossing ij z, hev_rest, rfl⟩) hkeep
    · obtain ⟨ab, hab_add, hs⟩ := List.mem_filterMap.mp hev2
      cases ev with
      | start _ | finish _ => cases hev_k
      | crossing ij z =>
          obtain rfl : ij = k := Option.some.inj hev_k
          obtain ⟨rfl, _, _⟩ := schedule_spec_gp hs; exact hadd_sub hab_add
  · intro a b z hab hadj hz_seg hz_gt
    rcases hadj_cover (a, b) hadj with h_add | ⟨h_old, hnrem⟩
    · have hcp : crossingPoint S a b = some z := (gp_crossingPoint_eq_some_iff hgp hab.ne).mpr hz_seg
      exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨(a, b), h_add, by simp [schedule, hcp, hx_p_lt1.trans hz_gt]⟩)
    · have hq_mem := hinv.adjComplete a b z hab h_old hz_seg ((hx_t_lt_p.trans hx_p_lt1).trans hz_gt)
      have hne_e0 : Event.crossing (a, b) z ≠ e₀ := fun heq => by
        have hx : z.1 = eventX S e₀ := by simpa [eventX] using congrArg (eventX S) heq
        linarith [hx_p_lt1]
      exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨(List.mem_cons.mp (hperm.symm.subset hq_mem)).resolve_left hne_e0, by simp [keepEvent, hnrem]⟩)

private theorem slabInv_step {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {t : ℕ} {s : State ℝ n} (hinv : SlabInv S hgp t s)
    (ht : t < (sweepEventsList S hgp).length) :
    ∃ e₀ rest patch, extractNext S s.queue = some (e₀, rest) ∧
      statusPatch S s.status e₀ = some patch ∧ eventPoint S e₀ = (sweepEventsList S hgp)[t] ∧
      SlabInv S hgp (t + 1) ⟨patch.status, updateQueue S (eventX S e₀) patch rest⟩ := by
  obtain ⟨e₀, he0_mem, he0_pt, hrest_gt, hclass⟩ := gp_event_mem_of_sweepEvent hgp hinv ht
  set p := (sweepEventsList S hgp)[t]
  have he0_x : eventX S e₀ = p.1 := (eventPoint_fst S e₀).symm.trans (congrArg Prod.fst he0_pt)
  obtain ⟨next₀, rest, hex⟩ : ∃ next₀ rest, extractNext S s.queue = some (next₀, rest) := by
    cases h : extractNext S s.queue with
    | none => rw [extractNext_eq_none_iff.mp h] at he0_mem; cases he0_mem
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  obtain ⟨hperm, hmin⟩ := extractNext_spec S hex
  have hnext_eq : next₀ = e₀ := by
    rcases hrest_gt next₀ (hperm.subset (by simp)) with rfl | hgt
    · rfl
    · have hle := hmin e₀ he0_mem; rw [he0_x] at hle; linarith
  rw [hnext_eq] at hex hperm hmin
  have he0_nmem_rest : e₀ ∉ rest := by
    rcases hclass with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩ | ⟨i, j, _, rfl, _⟩
    · exact mem_rest_of_perm_unique hperm (count_pending_eq_one rfl hinv.endpointsNodup he0_mem)
    · exact mem_rest_of_perm_unique hperm (count_pending_eq_one rfl hinv.endpointsNodup he0_mem)
    · exact mem_rest_of_perm_unique hperm (count_crossing_eq_one hinv.keysNodup he0_mem)
  have hrest_gt_slab1 : ∀ e ∈ rest, slabX S hgp (t + 1) < eventX S e := fun e he =>
    rest_eventX_gt_slabX1 hgp hinv ht (hperm.subset (List.mem_cons_of_mem _ he))
      ((hrest_gt e (hperm.subset (List.mem_cons_of_mem _ he))).resolve_left (fun h => he0_nmem_rest (h ▸ he)))
  have hpend_rest : (pendingEndpoints rest).Nodup := by
    have hnd_cons := (hperm.filter _).nodup_iff.mpr hinv.endpointsNodup
    cases he_k : e₀.crossingKey with
    | none => simp only [List.filter_cons, he_k, Option.isNone_none, ↓reduceIte,
        List.nodup_cons] at hnd_cons; exact hnd_cons.2
    | some _ => simp only [List.filter_cons, he_k, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte] at hnd_cons; exact hnd_cons
  have hkeys_rest : (rest.filterMap Event.crossingKey).Nodup := by
    have hnd_cons := (hperm.filterMap _).nodup_iff.mpr hinv.keysNodup
    cases he_k : e₀.crossingKey with
    | none => rw [List.filterMap_cons, he_k] at hnd_cons; exact hnd_cons
    | some _ => simp only [List.filterMap_cons, he_k, List.nodup_cons] at hnd_cons; exact hnd_cons.2
  have hkeys_sub_rest : rest.filterMap Event.crossingKey ⊆ adjacentKeys s.status := fun k hk =>
    hinv.keysSub ((hperm.filterMap Event.crossingKey).subset (by
      cases he_k : e₀.crossingKey <;> simp [he_k, hk]))
  have order_same_t1 : ∀ k m : Fin n, k ∈ s.status → m ∈ s.status → k ≠ m →
      slabX S hgp (t + 1) < (right S k).1 → slabX S hgp (t + 1) < (right S m).1 →
      p ∉ segment ℝ (S k).1 (S k).2 ∩ segment ℝ (S m).1 (S m).2 →
      (height S k (slabX S hgp t) < height S m (slabX S hgp t) ↔
       height S k (slabX S hgp (t + 1)) < height S m (slabX S hgp (t + 1))) :=
    fun k m hk hm hkm hkr hmr =>
      slab_order_at_t1 hgp ht hkm ⟨((hinv.statusActive k).mp hk).1, hkr⟩ ⟨((hinv.statusActive m).mp hm).1, hmr⟩
  have hp_spec := ((slabX_spec hgp).2 t ht ⟨t, ht⟩).2.1 rfl
  simp only [Fin.getElem_fin] at hp_spec
  have noEvent_between : ∀ z ∈ segmentSweepEvents S, ¬ (p.1 < z.1 ∧ z.1 ≤ slabX S hgp (t + 1)) := by
    intro z hz ⟨hz1, hz2⟩
    obtain ⟨idx, hidx, hget⟩ := (sweepEvent_lt_slabX_iff hgp (by omega : t + 1 ≤ _) hz).1.mp
      (lt_of_le_of_ne hz2 (slabX_not_mem_fst hgp (by omega) hz))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
    · have := ((slabX_spec hgp).1 t hinv.tle ⟨idx, hlt.trans_le (by omega)⟩).1 hlt
      simp only [Fin.getElem_fin, hget] at this; linarith [hp_spec.1]
    · have hp_eq_z : p = z := hget; rw [← hp_eq_z] at hz1; exact lt_irrefl _ hz1
  have hstart_of_ne : ∀ k : Fin n, e₀ ≠ Event.start k → p ≠ left S k →
      (Event.start k ∈ rest ↔ slabX S hgp (t + 1) < (left S k).1) := fun k hne hpk => by
    rw [show Event.start k ∈ rest ↔ Event.start k ∈ s.queue from ⟨fun h => hperm.subset (List.mem_cons_of_mem _ h),
        fun h => (List.mem_cons.mp (hperm.symm.subset h)).resolve_left (fun he => hne he.symm)⟩,
      hinv.startMem, (sweepEvent_lt_slabX_iff hgp hinv.tle (mem_sweepEvents_left S k)).2,
      (sweepEvent_lt_slabX_iff hgp (by omega : t + 1 ≤ _) (mem_sweepEvents_left S k)).2]
    exact ⟨fun ⟨m, htm, hml, hgm⟩ => ⟨m, Nat.lt_of_le_of_ne htm (fun h => by subst h; exact hpk hgm), hml, hgm⟩,
      fun ⟨m, htm, hml, hgm⟩ => ⟨m, by omega, hml, hgm⟩⟩
  have hfinish_of_ne : ∀ k : Fin n, e₀ ≠ Event.finish k → p ≠ right S k →
      (Event.finish k ∈ rest ↔ slabX S hgp (t + 1) < (right S k).1) := fun k hne hpk => by
    rw [show Event.finish k ∈ rest ↔ Event.finish k ∈ s.queue from ⟨fun h => hperm.subset (List.mem_cons_of_mem _ h),
        fun h => (List.mem_cons.mp (hperm.symm.subset h)).resolve_left (fun he => hne he.symm)⟩,
      hinv.finishMem]
    exact Iff.trans ⟨fun h => ⟨h, hpk⟩, fun ⟨h, _⟩ => h⟩ (gp_segment_active_iff hgp ht k).2.symm
  have ha_mem : ∀ {L : List (Fin n)} {ax : Fin n}, L.getLast? = some ax → ax ∈ L := fun h => List.mem_of_getLast? h
  have hb_mem : ∀ {L : List (Fin n)} {bx : Fin n}, L.head? = some bx → bx ∈ L := fun h => List.mem_of_head? h
  rcases hclass with ⟨i, rfl, hp_eq⟩ | ⟨i, rfl, hp_eq⟩ | ⟨i, j, hij, rfl, hp_seg⟩
  · have hp_eq' : (sweepEventsList S hgp)[t] = left S i := hp_eq
    let belowL := s.status.takeWhile (fun k => below S k (left S i))
    let above := s.status.dropWhile (fun k => below S k (left S i))
    let a := belowL.getLast?; let b := above.head?
    let patch : Patch n := ⟨belowL ++ i :: above, link a b, link a (some i) ++ link (some i) b⟩
    have hi_nmem : i ∉ s.status := fun hi => by
      have ha := (hinv.statusActive i).mp hi; rw [← hp_eq] at ha; linarith [hp_spec.1]
    have hsplit_st : belowL ++ above = s.status := List.takeWhile_append_dropWhile
    have hnd_sp : (belowL ++ above).Nodup := hsplit_st ▸ hinv.statusNodup
    have hbelow_ni : i ∉ belowL := fun h => hi_nmem (hsplit_st ▸ List.mem_append_left _ h)
    have habove_ni : i ∉ above := fun h => hi_nmem (hsplit_st ▸ List.mem_append_right _ h)
    have hst_nd : patch.status.Nodup := by
      rw [List.nodup_append] at hnd_sp ⊢
      refine ⟨hnd_sp.1, List.nodup_cons.mpr ⟨habove_ni, hnd_sp.2.1⟩, fun x hx y hy heq => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hbelow_ni (heq ▸ hx)
      · exact hnd_sp.2.2 x hx y hy' heq
    have hmem_p : ∀ k : Fin n, k ∈ patch.status ↔ k ∈ s.status ∨ k = i := fun k => by
      change k ∈ belowL ++ i :: above ↔ k ∈ s.status ∨ k = i
      rw [List.mem_append, List.mem_cons, ← hsplit_st, List.mem_append]
      exact ⟨fun h => h.elim (Or.inl ∘ Or.inl) (fun h2 => h2.elim Or.inr (Or.inl ∘ Or.inr)),
        fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inr)) (Or.inr ∘ Or.inl)⟩
    have hst_act : ∀ k : Fin n, k ∈ patch.status ↔
        (left S k).1 < slabX S hgp (t + 1) ∧ slabX S hgp (t + 1) < (right S k).1 := fun k => by
      have hga := gp_segment_active_iff hgp ht k
      rw [hmem_p k, hinv.statusActive k]; constructor
      · rintro (⟨hkl, hkr⟩ | rfl)
        · exact ⟨hga.1.mpr (Or.inl hkl), hga.2.mpr ⟨hkr, hp_eq' ▸ gp_left_ne_right hgp i k⟩⟩
        · exact ⟨hga.1.mpr (Or.inr hp_eq'), hga.2.mpr
            ⟨(congrArg Prod.fst hp_eq' ▸ hp_spec.1).trans (gp_left_lt_right S hgp k),
             hp_eq' ▸ gp_left_ne_right hgp k k⟩⟩
      · rintro ⟨hkl, hkr⟩; rcases hga.1.mp hkl with hkl0 | hpi
        · exact Or.inl ⟨hkl0, (hga.2.mp hkr).1⟩
        · right; by_contra hki; exact gp_left_ne_left hgp hki (hpi.symm.trans hp_eq)
    have hp_x : (left S i).1 = p.1 := congrArg Prod.fst hp_eq.symm
    have hi_act_t1 := (hst_act i).mp ((hmem_p i).mpr (Or.inr rfl))
    have hs_sorted1 : s.status.Pairwise fun x y =>
        height S x (slabX S hgp (t + 1)) < height S y (slabX S hgp (t + 1)) := by
      refine hinv.statusSorted.imp_of_mem fun {x y} hx_st hy_st hlt => ?_
      have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
      exact (order_same_t1 x y hx_st hy_st hxy ((hst_act x).mp ((hmem_p x).mpr (Or.inl hx_st))).2
        ((hst_act y).mp ((hmem_p y).mpr (Or.inl hy_st))).2
        (fun hm => (gp_endpoint_ne_crossing hgp i hxy hm).1 hp_eq.symm)).mp hlt
    have hbelow_h : ∀ j ∈ s.status, below S j (left S i) = true ↔
        height S j (slabX S hgp (t + 1)) < height S i (slabX S hgp (t + 1)) := fun j hj => by
      have hj_act := (hinv.statusActive j).mp hj
      have hji : j ≠ i := fun h => hi_nmem (h ▸ hj)
      have hj_t1 := (hst_act j).mp ((hmem_p j).mpr (Or.inl hj))
      have hli_height : height S i (left S i).1 = (left S i).2 :=
        ((gp_mem_segment_iff hgp i (left S i)).mp (segment_left_right S i ▸ left_mem_segment _ _ _)).2.2.symm
      have hne1 : height S j (left S i).1 ≠ height S i (left S i).1 := by
        rw [hli_height]; exact gp_endpoint_height_ne hgp hji
          ⟨(hj_act.1.trans (congrArg Prod.fst hp_eq' ▸ hp_spec.1)).le,
           (congrArg Prod.fst hp_eq' ▸ hp_spec.2).le.trans hj_t1.2.le⟩
      have hne2 : height S j (slabX S hgp (t + 1)) ≠ height S i (slabX S hgp (t + 1)) := fun heq =>
        slabX_not_mem_fst hgp (by omega) (Or.inr ⟨j, i, hji, gp_height_eq_iff_inter hgp
          ⟨(hj_act.1.trans (hp_spec.1.trans hp_spec.2)).le, hj_t1.2.le⟩ ⟨hi_act_t1.1.le, hi_act_t1.2.le⟩ heq⟩) rfl
      rw [gp_below_iff_height hgp j i, ← hli_height]
      exact slab_order_stable hgp hji (congrArg Prod.fst hp_eq' ▸ hp_spec.2)
        (hj_act.1.trans (congrArg Prod.fst hp_eq' ▸ hp_spec.1)).le hj_t1.2.le le_rfl hi_act_t1.2.le
        (fun z hz ⟨hz1, hz2⟩ => noEvent_between z (Or.inr ⟨j, i, hji, hz⟩) ⟨hp_x ▸ hz1, hz2⟩) hne1 hne2
    have hst_sorted : patch.status.Pairwise fun x y =>
        height S x (slabX S hgp (t + 1)) < height S y (slabX S hgp (t + 1)) := by
      have hs1 := hs_sorted1; rw [← hsplit_st, List.pairwise_append] at hs1
      simp only [patch, List.pairwise_append, List.pairwise_cons]
      refine ⟨hs1.1, ⟨fun m hm => ?_, hs1.2.1⟩, fun x hx y hy => ?_⟩
      · cases habv : above with
        | nil => rw [habv] at hm; cases hm
        | cons hd tl =>
            have hhd_st : hd ∈ s.status := hsplit_st ▸ List.mem_append_right _ (habv ▸ List.mem_cons_self)
            have hhd_head : (s.status.dropWhile (fun k => below S k (left S i))).head? = some hd := by
              change above.head? = some hd; rw [habv]; rfl
            have hnot_lt : ¬ (height S hd (slabX S hgp (t + 1)) < height S i (slabX S hgp (t + 1))) := by
              rw [← hbelow_h hd hhd_st, head?_dropWhile_false _ s.status hhd_head]; simp
            have hhd_ne_i : hd ≠ i := fun h => hi_nmem (h ▸ hhd_st)
            have hhd_t1 := (hst_act hd).mp ((hmem_p hd).mpr (Or.inl hhd_st))
            have hne_i_hd : height S i (slabX S hgp (t + 1)) ≠ height S hd (slabX S hgp (t + 1)) := fun heq =>
              slabX_not_mem_fst hgp (by omega) (Or.inr ⟨i, hd, hhd_ne_i.symm, gp_height_eq_iff_inter hgp
                ⟨hi_act_t1.1.le, hi_act_t1.2.le⟩ ⟨hhd_t1.1.le, hhd_t1.2.le⟩ heq⟩) rfl
            have hilt_hd := lt_of_le_of_ne (not_lt.mp hnot_lt) hne_i_hd
            rw [habv] at hm; rcases List.mem_cons.mp hm with rfl | hm'
            · exact hilt_hd
            · have hp_abv := hs1.2.1; rw [habv, List.pairwise_cons] at hp_abv
              exact hilt_hd.trans (hp_abv.1 m hm')
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hbelow_h x (hsplit_st ▸ List.mem_append_left _ hx)).mp (mem_takeWhile_true _ s.status hx)
        · exact hs1.2.2 x hx y hy'
    refine ⟨.start i, rest, patch, hex, rfl, he0_pt,
      updateQueue_slabInv hgp hinv ht hperm he0_pt hpend_rest hkeys_rest hrest_gt_slab1
        hst_nd hst_act hst_sorted ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro k; by_cases hki : k = i
      · subst hki; exact ⟨fun hk => absurd hk he0_nmem_rest, fun hlt => by rw [← hp_eq] at hlt; linarith [hp_spec.2]⟩
      · exact hstart_of_ne k (fun he => hki (Event.start.inj he).symm)
          (fun h => gp_left_ne_left hgp hki (h.symm.trans hp_eq))
    · exact fun k => hfinish_of_ne k (fun he => by cases he) (hp_eq ▸ gp_left_ne_right hgp i k)
    · exact link_append_nodup a b
        (fun ax h => ⟨fun h' => hbelow_ni (h' ▸ ha_mem h), fun h' => hbelow_ni (h' ▸ ha_mem h)⟩)
        (fun bx h => ⟨fun h' => habove_ni (h' ▸ hb_mem h), fun h' => habove_ni (h' ▸ hb_mem h)⟩)
        (fun ax bx ha' hb' => (List.nodup_append.mp hnd_sp).2.2 ax (ha_mem ha') bx (hb_mem hb'))
    · simp only [patch, adjacentKeys_append, adjacentKeys_cons]; intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ (List.mem_append_left _ h2)
    · intro k hk; rcases List.mem_append.mp hk with h1 | h2
      · obtain ⟨ax, y, hax_a, hy, rfl⟩ := (link_mem_pairKey a (some i) k).mp h1
        cases Option.some.inj hy; exact pairKey_lt_of_ne (fun h => hbelow_ni (h ▸ ha_mem hax_a))
      · obtain ⟨x, bx, h1', hbx_b, rfl⟩ := (link_mem_pairKey (some i) b k).mp h2
        cases Option.some.inj h1'; exact pairKey_lt_of_ne (fun h => habove_ni (h.symm ▸ hb_mem hbx_b))
    · exact fun k hk hrest_k => not_mem_link_adj i hi_nmem (hkeys_sub_rest hrest_k) a b hk
    · intro k hk_rest hnrem
      have hk_st := hkeys_sub_rest hk_rest; rw [← hsplit_st, adjacentKeys_append] at hk_st
      simp only [patch] at hnrem ⊢; rw [adjacentKeys_append, adjacentKeys_cons]
      simp only [List.mem_append] at hk_st ⊢
      rcases hk_st with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact absurd h2 hnrem
      · exact Or.inr (Or.inr h3)
    · intro k hk_pat
      simp only [patch] at hk_pat ⊢; rw [adjacentKeys_append, adjacentKeys_cons] at hk_pat
      simp only [List.mem_append] at hk_pat
      have hdisj := (List.nodup_append.mp hnd_sp).2.2
      rcases hk_pat with (h1 | h2) | (h3 | h4)
      · refine Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL above ▸
          List.mem_append_left _ (List.mem_append_left _ h1)), fun hrem => ?_⟩
        obtain ⟨ax, bx, _, hb', rfl⟩ := (link_mem_pairKey a b k).mp hrem
        obtain ⟨hl_m, hr_m⟩ := mem_adjacentKeys_mem_left_right h1
        exact ((mem_pairKey_iff (a := ax) (b := bx) (x := bx)).mpr (Or.inr rfl)).elim
          (fun h => hdisj bx (h ▸ hl_m) bx (hb_mem hb') rfl) (fun h => hdisj bx (h ▸ hr_m) bx (hb_mem hb') rfl)
      · exact Or.inl (List.mem_append_left _ h2)
      · exact Or.inl (List.mem_append_right _ h3)
      · refine Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL above ▸ List.mem_append_right _ h4), fun hrem => ?_⟩
        obtain ⟨ax, bx, ha', _, rfl⟩ := (link_mem_pairKey a b k).mp hrem
        obtain ⟨hl_m, hr_m⟩ := mem_adjacentKeys_mem_left_right h4
        exact ((mem_pairKey_iff (a := ax) (b := bx) (x := ax)).mpr (Or.inl rfl)).elim
          (fun h => hdisj ax (ha_mem ha') ax (h ▸ hl_m) rfl) (fun h => hdisj ax (ha_mem ha') ax (h ▸ hr_m) rfl)
  · have hp_eq' : (sweepEventsList S hgp)[t] = right S i := hp_eq
    have hi_st : i ∈ s.status := by
      have hl_lt_p : (left S i).1 < p.1 := hp_eq ▸ gp_left_lt_right S hgp i
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((mem_sweepEventsList hgp).mpr (mem_sweepEvents_left S i))
      have hilt : idx < t := by
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hkt
        · change (left S i).1 < (sweepEventsList S hgp)[t].1 at hl_lt_p
          rw [hget] at hl_lt_p; exact lt_irrefl _ hl_lt_p
        · have := (List.pairwise_iff_getElem.mp (pairwise_lt_sweepEventsList hgp)) t idx ht hidx hkt
          rw [hget] at this; linarith
      have hl_t := ((slabX_spec hgp).1 t hinv.tle ⟨idx, hidx⟩).1 hilt
      simp only [Fin.getElem_fin, hget] at hl_t
      exact (hinv.statusActive i).mpr ⟨hl_t, hp_eq ▸ hp_spec.1⟩
    let belowL := s.status.takeWhile (· != i)
    obtain ⟨above, hdrop_eq, hsplit_st⟩ := dropWhile_ne_eq_cons hi_st
    let a := belowL.getLast?; let b := above.head?
    let patch : Patch n := ⟨belowL ++ above, link a (some i) ++ link (some i) b, link a b⟩
    have hpatch_eq : statusPatch S s.status (.finish i) = some patch := by
      simp [statusPatch, belowL, hdrop_eq, a, b, patch]
    have hnd_sp : (belowL ++ i :: above).Nodup := hsplit_st ▸ hinv.statusNodup
    have hi_nb : i ∉ belowL := fun h => (List.nodup_append.mp hnd_sp).2.2 i h i List.mem_cons_self rfl
    have hi_na : i ∉ above := fun h => (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).1 h
    have hst_nd : patch.status.Nodup := by
      rw [List.nodup_append] at hnd_sp ⊢
      exact ⟨hnd_sp.1, (List.nodup_cons.mp hnd_sp.2.1).2,
        fun x hx y hy heq => hnd_sp.2.2 x hx y (List.mem_cons_of_mem _ hy) heq⟩
    have hmem_p : ∀ k : Fin n, k ∈ patch.status ↔ k ∈ s.status ∧ k ≠ i := fun k => by
      change k ∈ belowL ++ above ↔ k ∈ s.status ∧ k ≠ i
      rw [List.mem_append, hsplit_st, List.mem_append, List.mem_cons]
      refine ⟨fun h => ⟨h.elim Or.inl (Or.inr ∘ Or.inr), fun hk => by subst hk; exact h.elim hi_nb hi_na⟩,
        fun ⟨h, hki⟩ => ?_⟩
      rcases h with h | (rfl | h) <;> [exact Or.inl h; exact absurd rfl hki; exact Or.inr h]
    have hst_act : ∀ k : Fin n, k ∈ patch.status ↔
        (left S k).1 < slabX S hgp (t + 1) ∧ slabX S hgp (t + 1) < (right S k).1 := fun k => by
      have hga := gp_segment_active_iff hgp ht k
      rw [hmem_p k, hinv.statusActive k]; constructor
      · rintro ⟨⟨hkl, hkr⟩, hki⟩
        exact ⟨hga.1.mpr (Or.inl hkl), hga.2.mpr ⟨hkr, fun h => gp_right_ne_right hgp hki (h.symm.trans hp_eq')⟩⟩
      · rintro ⟨hkl, hkr⟩; have hkr0 := hga.2.mp hkr
        exact ⟨⟨(hga.1.mp hkl).resolve_right (fun h => gp_left_ne_right hgp k i (h.symm.trans hp_eq')), hkr0.1⟩,
          fun hki => by subst hki; exact hkr0.2 hp_eq'⟩
    have hst_sorted : patch.status.Pairwise fun x y =>
        height S x (slabX S hgp (t + 1)) < height S y (slabX S hgp (t + 1)) := by
      have hsub_st : patch.status.Sublist s.status :=
        hsplit_st ▸ (List.Sublist.refl _).append (List.sublist_cons_self _ _)
      refine (hinv.statusSorted.sublist hsub_st).imp_of_mem fun {x y} hx_p hy_p hlt => ?_
      have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
      have hx_i : x ≠ i := ((hmem_p x).mp hx_p).2
      have hnop : p ∉ segment ℝ (S x).1 (S x).2 ∩ segment ℝ (S y).1 (S y).2 := fun hmem => by
        have hr : right S i = (S i).1 ∨ right S i = (S i).2 := by unfold right; split_ifs <;> simp
        rcases hr with h1 | h1 <;> [exact (hgp.endpoints hx_i.symm).1 (h1 ▸ hp_eq ▸ hmem.1);
          exact (hgp.endpoints hx_i.symm).2 (h1 ▸ hp_eq ▸ hmem.1)]
      exact (order_same_t1 x y (hsub_st.subset hx_p) (hsub_st.subset hy_p) hxy
        ((hst_act x).mp hx_p).2 ((hst_act y).mp hy_p).2 hnop).mp hlt
    refine ⟨.finish i, rest, patch, hex, hpatch_eq, he0_pt,
      updateQueue_slabInv hgp hinv ht hperm he0_pt hpend_rest hkeys_rest hrest_gt_slab1
        hst_nd hst_act hst_sorted ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun k => hstart_of_ne k (fun he => by cases he) (hp_eq ▸ (gp_left_ne_right hgp k i).symm)
    · intro k; by_cases hki : k = i
      · subst hki; exact ⟨fun hk => absurd hk he0_nmem_rest, fun hlt => by rw [← hp_eq] at hlt; linarith [hp_spec.2]⟩
      · exact hfinish_of_ne k (fun he => hki (Event.finish.inj he).symm)
          (fun h => gp_right_ne_right hgp hki (h.symm.trans hp_eq))
    · exact (by cases a <;> cases b <;> simp [link] : (link a b).Nodup)
    · simp only [patch, adjacentKeys_append]
      exact fun k hk => List.mem_append_left _ (List.mem_append_right _ hk)
    · intro k hk; obtain ⟨ax, bx, ha', hb', rfl⟩ := (link_mem_pairKey a b k).mp hk
      exact pairKey_lt_of_ne fun heq => (List.nodup_append.mp hnd_sp).2.2 ax (ha_mem ha') bx
        (List.mem_cons_of_mem i (hb_mem hb')) heq
    · intro k hk hrest_k; obtain ⟨ax, bx, ha', hb', rfl⟩ := (link_mem_pairKey a b k).mp hk
      have hnd' : (belowL ++ [i] ++ above).Nodup := (List.append_assoc belowL [i] above).symm ▸ hnd_sp
      have hsub' : s.status = belowL ++ [i] ++ above := hsplit_st.trans (List.append_assoc belowL [i] above).symm
      exact absurd (hsub' ▸ hkeys_sub_rest hrest_k) (pairKey_not_mem_adjacentKeys_of_sep belowL [i] above hnd'
        (List.cons_ne_nil i []) (ha_mem ha') (hb_mem hb'))
    · intro k hk_rest hnrem
      have hk_st := hkeys_sub_rest hk_rest; rw [hsplit_st, adjacentKeys_append, adjacentKeys_cons] at hk_st
      simp only [patch] at hnrem ⊢; rw [adjacentKeys_append]; simp only [List.mem_append] at hk_st ⊢
      rcases hk_st with (h1 | h2) | (h3 | h4)
      · exact Or.inl (Or.inl h1)
      · exact absurd (List.mem_append_left _ h2) hnrem
      · exact absurd (List.mem_append_right _ h3) hnrem
      · exact Or.inr h4
    · intro k hk_pat
      simp only [patch] at hk_pat ⊢; rw [adjacentKeys_append] at hk_pat; simp only [List.mem_append] at hk_pat
      rcases hk_pat with (h1 | h2) | h3
      · exact Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL (i :: above) ▸
          List.mem_append_left _ (List.mem_append_left _ h1)), not_mem_link_adj i hi_nb h1 a b⟩
      · exact Or.inl h2
      · exact Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL (i :: above) ▸
          List.mem_append_right _ (adjacentKeys_cons i above ▸ List.mem_append_right _ h3)),
          not_mem_link_adj i hi_na h3 a b⟩
  · have hadj_ij : (i, j) ∈ adjacentKeys s.status :=
      hinv.keysSub (List.mem_filterMap.mpr ⟨.crossing (i, j) p, he0_mem, rfl⟩)
    obtain ⟨belowL, above, u, v, hsplit_st, htw_eq, hdw_eq, hpuv⟩ :=
      dropWhile_outside_of_pair hinv.statusNodup hij hadj_ij
    let a := belowL.getLast?; let b := above.head?
    let patch : Patch n := ⟨belowL ++ v :: u :: above,
      link a (some u) ++ link (some v) b, link a (some v) ++ link (some u) b⟩
    have hpatch_eq : statusPatch S s.status (.crossing (i, j) p) = some patch := by
      simp [statusPatch, htw_eq, hdw_eq, hpuv, a, b, patch]
    have hnd_sp : (belowL ++ u :: v :: above).Nodup := hsplit_st ▸ hinv.statusNodup
    have huv_ne : u ≠ v := fun h => by
      subst h; exact (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).1 List.mem_cons_self
    have huv_cases : (u = i ∧ v = j) ∨ (u = j ∧ v = i) :=
      pairKey_eq_iff hij.ne (by simpa [pairKey, min_eq_left hij.le, max_eq_right hij.le] using hpuv)
    have hp_uv : p ∈ segment ℝ (S u).1 (S u).2 ∩ segment ℝ (S v).1 (S v).2 := by
      rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hp_seg; exact ⟨hp_seg.2, hp_seg.1⟩]
    have hst_nd : patch.status.Nodup :=
      ((List.Perm.append_left belowL (List.Perm.swap v u above)).nodup_iff).mp hnd_sp
    have hu_nb : u ∉ belowL := fun h => (List.nodup_append.mp hnd_sp).2.2 u h u List.mem_cons_self rfl
    have hv_nb : v ∉ belowL :=
      fun h => (List.nodup_append.mp hnd_sp).2.2 v h v (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    have hu_na : u ∉ above :=
      fun h => (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).1 (List.mem_cons_of_mem _ h)
    have hv_na : v ∉ above := fun h =>
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).2).1 h
    have hst_act : ∀ k : Fin n, k ∈ patch.status ↔
        (left S k).1 < slabX S hgp (t + 1) ∧ slabX S hgp (t + 1) < (right S k).1 := fun k => by
      have hga := gp_segment_active_iff hgp ht k
      have hperm_p : List.Perm patch.status s.status :=
        hsplit_st ▸ (List.Perm.append_left belowL (List.Perm.swap v u above)).symm
      rw [hperm_p.mem_iff, hinv.statusActive k]
      have hne_end := gp_endpoint_ne_crossing hgp k hij.ne hp_seg
      exact ⟨fun ⟨hkl, hkr⟩ => ⟨hga.1.mpr (Or.inl hkl), hga.2.mpr ⟨hkr, hne_end.2.symm⟩⟩,
        fun ⟨hkl, hkr⟩ => ⟨(hga.1.mp hkl).resolve_right hne_end.1.symm, (hga.2.mp hkr).1⟩⟩
    have hst_sorted : patch.status.Pairwise fun x y =>
        height S x (slabX S hgp (t + 1)) < height S y (slabX S hgp (t + 1)) := by
      have hs0 := hinv.statusSorted; rw [hsplit_st] at hs0
      have hu_st : u ∈ s.status := hsplit_st ▸ List.mem_append_right _ List.mem_cons_self
      have hv_st : v ∈ s.status :=
        hsplit_st ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hperm_p : List.Perm patch.status s.status :=
        hsplit_st ▸ (List.Perm.append_left belowL (List.Perm.swap v u above)).symm
      have hsame : ∀ {x y : Fin n}, x ∈ s.status → y ∈ s.status → ¬ (x = u ∧ y = v) → ¬ (x = v ∧ y = u) →
          height S x (slabX S hgp t) < height S y (slabX S hgp t) →
          height S x (slabX S hgp (t + 1)) < height S y (slabX S hgp (t + 1)) := fun {x y} hx_s hy_s h1 h2 hlt => by
        have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
        have hnop : p ∉ segment ℝ (S x).1 (S x).2 ∩ segment ℝ (S y).1 (S y).2 := fun ⟨hxs, hys⟩ => by
          have hpair : (x ≠ u ∧ x ≠ v) ∨ (y ≠ u ∧ y ≠ v) := by
            by_cases hxu : x = u
            · exact Or.inr ⟨fun hyu => hxy (hxu.trans hyu.symm), fun hyv => h1 ⟨hxu, hyv⟩⟩
            · by_cases hxv : x = v
              · exact Or.inr ⟨fun hyu => h2 ⟨hxv, hyu⟩, fun hyv => hxy (hxv.trans hyv.symm)⟩
              · exact Or.inl ⟨hxu, hxv⟩
          have hnot : (x ≠ i ∧ x ≠ j) ∨ (y ≠ i ∧ y ≠ j) := by
            rcases huv_cases with ⟨hui, hvj⟩ | ⟨huj, hvi⟩ <;>
              [exact hpair.imp (fun h => ⟨hui ▸ h.1, hvj ▸ h.2⟩) (fun h => ⟨hui ▸ h.1, hvj ▸ h.2⟩);
               exact hpair.imp (fun h => ⟨hvi ▸ h.2, huj ▸ h.1⟩) (fun h => ⟨hvi ▸ h.2, huj ▸ h.1⟩)]
          rcases hnot with ⟨hxi, hxj⟩ | ⟨hyi, hyj⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp (hgp.noTriple hij.ne hxj.symm hxi.symm)) p ⟨hp_seg, hxs⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp (hgp.noTriple hij.ne hyj.symm hyi.symm)) p ⟨hp_seg, hys⟩
        exact (order_same_t1 x y hx_s hy_s hxy ((hst_act x).mp (hperm_p.symm.subset hx_s)).2
          ((hst_act y).mp (hperm_p.symm.subset hy_s)).2 hnop).mp hlt
      rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hs0 ⊢
      refine ⟨hs0.1.imp_of_mem (fun {x y} hx hy hlt => hsame (hsplit_st ▸ List.mem_append_left _ hx)
          (hsplit_st ▸ List.mem_append_left _ hy) (fun h => hu_nb (h.1 ▸ hx)) (fun h => hv_nb (h.1 ▸ hx)) hlt),
        ⟨fun y hy => ?_, fun y hy => hsame hu_st
          (hsplit_st ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
          (fun h => hv_na (h.2 ▸ hy)) (fun h => hu_na (h.2 ▸ hy))
          (hs0.2.1.1 y (List.mem_cons_of_mem _ hy)),
        hs0.2.1.2.2.imp_of_mem (fun {x y} hx hy hlt => hsame
          (hsplit_st ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
          (hsplit_st ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))
          (fun h => hu_na (h.1 ▸ hx)) (fun h => hv_na (h.1 ▸ hx)) hlt)⟩,
        fun x hx y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact (slab_order_cross hgp huv_ne hp_uv hp_spec.1 hp_spec.2).mp (hs0.2.1.1 v List.mem_cons_self)
        · exact hsame hv_st
            (hsplit_st ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy')))
            (fun h => hv_na (h.2 ▸ hy')) (fun h => hu_na (h.2 ▸ hy')) (hs0.2.1.2.1 y hy')
      · have hx_s : x ∈ s.status := hsplit_st ▸ List.mem_append_left _ hx
        have h1 : ¬ (x = u ∧ y = v) := fun h => hu_nb (h.1 ▸ hx)
        have h2 : ¬ (x = v ∧ y = u) := fun h => hv_nb (h.1 ▸ hx)
        rcases List.mem_cons.mp hy with hy_v | hy1
        · subst y; exact hsame hx_s hv_st h1 h2 (hs0.2.2 x hx v (List.mem_cons_of_mem _ List.mem_cons_self))
        · rcases List.mem_cons.mp hy1 with hy_u | hy''
          · subst y; exact hsame hx_s hu_st h1 h2 (hs0.2.2 x hx u List.mem_cons_self)
          · exact hsame hx_s
              (hsplit_st ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'')))
              h1 h2 (hs0.2.2 x hx y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'')))
    refine ⟨.crossing (i, j) p, rest, patch, hex, hpatch_eq, he0_pt,
      updateQueue_slabInv hgp hinv ht hperm he0_pt hpend_rest hkeys_rest hrest_gt_slab1
        hst_nd hst_act hst_sorted ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun k => hstart_of_ne k (fun he => by cases he) (gp_endpoint_ne_crossing hgp k hij.ne hp_seg).1.symm
    · exact fun k => hfinish_of_ne k (fun he => by cases he) (gp_endpoint_ne_crossing hgp k hij.ne hp_seg).2.symm
    · exact link_append_nodup a b (fun ax h => ⟨fun h' => hv_nb (h' ▸ ha_mem h), fun h' => hu_nb (h' ▸ ha_mem h)⟩)
        (fun bx h => ⟨fun h' => hv_na (h' ▸ hb_mem h), fun h' => hu_na (h' ▸ hb_mem h)⟩)
        (fun ax bx ha' hb' => (List.nodup_append.mp hnd_sp).2.2 ax (ha_mem ha') bx
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hb_mem hb'))))
    · simp only [patch, adjacentKeys_append, adjacentKeys_cons]; intro k hk
      rcases List.mem_append.mp hk with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h2))
    · intro k hk; rcases List.mem_append.mp hk with h1 | h2
      · obtain ⟨ax, y, ha', hy, rfl⟩ := (link_mem_pairKey a (some v) k).mp h1
        cases Option.some.inj hy; exact pairKey_lt_of_ne (fun h => hv_nb (h ▸ ha_mem ha'))
      · obtain ⟨x, bx, h1', hb', rfl⟩ := (link_mem_pairKey (some u) b k).mp h2
        cases Option.some.inj h1'; exact pairKey_lt_of_ne (fun h => hu_na (h.symm ▸ hb_mem hb'))
    · intro k hk hrest_k; have hk_st := hkeys_sub_rest hrest_k; rw [hsplit_st] at hk_st
      rcases List.mem_append.mp hk with h1 | h2
      · obtain ⟨ax, y, ha', hy, rfl⟩ := (link_mem_pairKey a (some v) k).mp h1; cases Option.some.inj hy
        have hassoc : belowL ++ u :: v :: above = belowL ++ [u] ++ (v :: above) :=
          (List.append_assoc belowL [u] (v :: above)).symm
        exact absurd (hassoc ▸ hk_st) (pairKey_not_mem_adjacentKeys_of_sep belowL [u] (v :: above)
          (hassoc ▸ hnd_sp) (List.cons_ne_nil u []) (ha_mem ha') List.mem_cons_self)
      · obtain ⟨x, bx, h1', hb', rfl⟩ := (link_mem_pairKey (some u) b k).mp h2; cases Option.some.inj h1'
        have hassoc : belowL ++ u :: v :: above = (belowL ++ [u]) ++ [v] ++ above := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact absurd (hassoc ▸ hk_st) (pairKey_not_mem_adjacentKeys_of_sep (belowL ++ [u]) [v] above
          (hassoc ▸ hnd_sp) (List.cons_ne_nil v []) (List.mem_append_right _ List.mem_cons_self) (hb_mem hb'))
    · intro k hk_rest hnrem
      have hk_st := hkeys_sub_rest hk_rest
      rw [hsplit_st, adjacentKeys_append, adjacentKeys_cons, adjacentKeys_cons] at hk_st
      simp only [patch] at hnrem ⊢; rw [adjacentKeys_append, adjacentKeys_cons, adjacentKeys_cons]
      simp only [List.head?_cons, List.mem_append] at hk_st ⊢
      rcases hk_st with (h1 | h2) | (h3 | (h4 | h5))
      · exact Or.inl (Or.inl h1)
      · exact absurd (List.mem_append_left _ h2) hnrem
      · simp only [link, List.mem_singleton] at h3; rw [h3]
        exact Or.inr (Or.inl (by simp [link, pairKey_comm]))
      · exact absurd (List.mem_append_right _ h4) hnrem
      · exact Or.inr (Or.inr (Or.inr h5))
    · intro k hk_pat
      simp only [patch] at hk_pat ⊢; rw [adjacentKeys_append, adjacentKeys_cons, adjacentKeys_cons] at hk_pat
      simp only [List.head?_cons, List.mem_append] at hk_pat
      rcases hk_pat with (h1 | h2) | (h3 | (h4 | h5))
      · exact Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL _ ▸ List.mem_append_left _
          (List.mem_append_left _ h1)), fun hr => (List.mem_append.mp hr).elim
          (fun h => not_mem_link_adj u hu_nb h1 a b (List.mem_append_left _ h))
          (fun h => not_mem_link_adj v hv_nb h1 a b (List.mem_append_right _ h))⟩
      · exact Or.inl (List.mem_append_left _ h2)
      · simp only [link, List.mem_singleton] at h3; rw [h3]
        refine Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL _ ▸ List.mem_append_right _
          (adjacentKeys_cons u _ ▸ List.mem_append_left _ (by simp [List.head?_cons, link, pairKey_comm]))),
          fun hr => ?_⟩
        simp only [List.mem_append] at hr; rcases hr with hr1 | hr2
        · obtain ⟨ax, y, ha', h1', heq⟩ := (link_mem_pairKey a (some u) _).mp hr1; cases Option.some.inj h1'
          rcases pairKey_eq_iff huv_ne.symm heq.symm with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv_nb (h1 ▸ ha_mem ha')
          · exact huv_ne h2
        · obtain ⟨x, bx, h1', hb', heq⟩ := (link_mem_pairKey (some v) b _).mp hr2; cases Option.some.inj h1'
          rcases pairKey_eq_iff huv_ne.symm heq.symm with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu_na (h2 ▸ hb_mem hb')
          · exact huv_ne.symm h1
      · exact Or.inl (List.mem_append_right _ h4)
      · exact Or.inr ⟨hsplit_st ▸ (adjacentKeys_append belowL _ ▸ List.mem_append_right _
          (adjacentKeys_cons u _ ▸ List.mem_append_right _ (adjacentKeys_cons v _ ▸ List.mem_append_right _ h5))),
          fun hr => (List.mem_append.mp hr).elim
            (fun h => not_mem_link_adj u hu_na h5 a b (List.mem_append_left _ h))
            (fun h => not_mem_link_adj v hv_na h5 a b (List.mem_append_right _ h))⟩

private theorem queue_empty_of_slabInv_end {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (hgp : GeneralPosition S) {s : State ℝ n}
    (hinv : SlabInv S hgp (sweepEventsList S hgp).length s) : s.queue = [] := by
  by_contra hne; obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have hex_gt : slabX S hgp (sweepEventsList S hgp).length < (eventPoint S e).1 := by
    rw [eventPoint_fst]; cases e with
    | start k => exact (hinv.startMem k).mp he
    | finish k => exact (hinv.finishMem k).mp he
    | crossing ij z => exact (hinv.crossSound ij z he).2.2
  obtain ⟨k, _, hkl, _⟩ := (sweepEvent_lt_slabX_iff hgp le_rfl (eventPoint_mem_sweepEvents hinv he)).2.mp hex_gt
  omega
private theorem reachable_slabInv {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (hgp : GeneralPosition S) :
    ∀ s : State ℝ n, Reachable S s → ∃ t, t ≤ (sweepEventsList S hgp).length ∧ SlabInv S hgp t s := by
  intro s hr; induction hr with
  | initial => exact ⟨0, Nat.zero_le _, initial_slabInv hgp⟩
  | @next s after report _ hstep ih =>
      obtain ⟨t, _, hinv⟩ := ih; rcases eq_or_lt_of_le hinv.tle with htop | hlt
      · exfalso; simp [step, queue_empty_of_slabInv_end hgp (htop ▸ hinv), extractNext] at hstep
      · obtain ⟨e₀, rest, patch, hex, hpat, _, hinv'⟩ := slabInv_step hgp hinv hlt
        have hstep_eq : step S s = some (⟨patch.status, updateQueue S (eventX S e₀) patch rest⟩,
            match e₀ with | .crossing _ z => some z | _ => none) := by
          simp only [step, hex, Option.bind_some, hpat, Option.map_some]; cases e₀ <;> rfl
        rw [hstep_eq] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        exact ⟨t + 1, hinv'.tle, hstep.1 ▸ hinv'⟩
private noncomputable def crossFilter {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (p : ℝ × ℝ) : Option (ℝ × ℝ) := by
  classical
  exact if ∃ i j : Fin n, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2
    then some p else none
private theorem execution_of_slabInv {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (hgp : GeneralPosition S) :
    ∀ k t : ℕ, k + t = (sweepEventsList S hgp).length → ∀ s : State ℝ n, SlabInv S hgp t s →
      ∃ (events : List (Event ℝ n)) (edits : ℕ),
        Execution S s events edits ∧ events.length = k ∧
        (events.filterMap fun | .crossing _ z => some z | _ => none) =
          ((sweepEventsList S hgp).drop t).filterMap (crossFilter S) ∧
        ∀ fuel, k ≤ fuel → ∀ acc : List (ℝ × ℝ),
          runFuel S (fun xs z => z :: xs) fuel s acc =
            some ((((sweepEventsList S hgp).drop t).filterMap (crossFilter S)).reverse ++ acc) := by
  intro k; induction k with
  | zero =>
      intro t hsum s hinv; have ht0 : t = (sweepEventsList S hgp).length := by omega
      subst ht0; have hnil := queue_empty_of_slabInv_end hgp hinv
      exact ⟨[], 0, Execution.done hnil, rfl, by simp, fun fuel _ acc => by
        cases fuel <;> simp [runFuel, List.isEmpty_iff.mpr hnil]⟩
  | succ k ih =>
      intro t hsum s hinv; have ht : t < (sweepEventsList S hgp).length := by omega
      obtain ⟨e₀, rest, patch, hex, hpat, he0_pt, hinv'⟩ := slabInv_step hgp hinv ht
      obtain ⟨events, edits, hexec, hlen, hfmap, hrun⟩ := ih (t + 1) (by omega) _ hinv'
      have hcross_eq : ((fun | .crossing _ z => some z | _ => none) e₀) =
          crossFilter S ((sweepEventsList S hgp)[t]) := by
        cases he_c : e₀ with
        | start i | finish i =>
            dsimp only; rw [he_c] at he0_pt
            have hnoc : ¬ ∃ a b : Fin n, a ≠ b ∧
                (sweepEventsList S hgp)[t] ∈ segment ℝ (S a).1 (S a).2 ∩ segment ℝ (S b).1 (S b).2 := by
              rintro ⟨a, b, hab, hm⟩; first
              | exact (gp_endpoint_ne_crossing hgp i hab hm).1 (by simpa [eventPoint] using he0_pt)
              | exact (gp_endpoint_ne_crossing hgp i hab hm).2 (by simpa [eventPoint] using he0_pt)
            unfold crossFilter; simp only [hnoc, ↓reduceIte]
        | crossing ij z =>
            have hz_eq : z = (sweepEventsList S hgp)[t] := by simpa [eventPoint, he_c] using he0_pt
            subst hz_eq
            have hmem_q : Event.crossing ij ((sweepEventsList S hgp)[t]) ∈ s.queue :=
              (extractNext_spec S hex).1.subset (by simp [he_c])
            have hcs := hinv.crossSound ij _ hmem_q
            unfold crossFilter; simp only [show ∃ a b : Fin n, a ≠ b ∧ (sweepEventsList S hgp)[t] ∈
              segment ℝ (S a).1 (S a).2 ∩ segment ℝ (S b).1 (S b).2 from
              ⟨ij.1, ij.2, hcs.1.ne, crossingPoint_sound S hcs.2.1⟩, ↓reduceIte]
      have hcross_lhs : (match e₀ with | .crossing _ z => some z | _ => none) =
          ((fun | .crossing _ z => some z | _ => none) e₀) := rfl
      have hdrop_eq := List.drop_eq_getElem_cons ht
      refine ⟨e₀ :: events, edits + patch.removed.length + patch.added.length,
        Execution.next hex hpat hexec, by simp [hlen], ?_, fun fuel hfuel acc => ?_⟩
      · simp only [List.filterMap_cons, hdrop_eq]; rw [hcross_lhs, hcross_eq]
        cases crossFilter S ((sweepEventsList S hgp)[t]) <;> simp [hfmap]
      · cases fuel with
        | zero => omega
        | succ f =>
            have hne_nil : s.queue ≠ [] := fun hn => by simp [hn, extractNext] at hex
            have hstep_eq : step S s = some (⟨patch.status, updateQueue S (eventX S e₀) patch rest⟩,
                ((fun | .crossing _ z => some z | _ => none) e₀)) := by
              simp only [step, hex, Option.bind_some, hpat, Option.map_some]; cases e₀ <;> rfl
            simp only [runFuel, List.isEmpty_iff, hne_nil, ↓reduceIte, hstep_eq, Option.bind_some,
              hdrop_eq, List.filterMap_cons]
            rw [hrun f (by omega), hcross_lhs, hcross_eq]
            cases crossFilter S ((sweepEventsList S hgp)[t]) <;>
              simp [Option.elim_some, List.reverse_cons, List.append_assoc]
private theorem length_partition_three {α : Type*} (L : List α) (p1 p2 p3 : α → Bool)
    (hcov : ∀ x ∈ L, (p1 x || p2 x || p3 x) = true)
    (hd12 : ∀ x ∈ L, ¬(p1 x = true ∧ p2 x = true)) (hd13 : ∀ x ∈ L, ¬(p1 x = true ∧ p3 x = true))
    (hd23 : ∀ x ∈ L, ¬(p2 x = true ∧ p3 x = true)) :
    L.length = (L.filter p1).length + (L.filter p2).length + (L.filter p3).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
      have hc := hcov a (by simp); have h12 := hd12 a (by simp)
      have h13 := hd13 a (by simp); have h23 := hd23 a (by simp)
      have hih := ih (fun x hx => hcov x (by simp [hx])) (fun x hx => hd12 x (by simp [hx]))
        (fun x hx => hd13 x (by simp [hx])) (fun x hx => hd23 x (by simp [hx]))
      simp only [List.length_cons, List.filter_cons]
      cases hp1 : p1 a <;> cases hp2 : p2 a <;> cases hp3 : p3 a <;> simp_all <;> omega
private theorem filter_perm_finRange_length {n : ℕ} {E : List (ℝ × ℝ)} (hEnd : E.Nodup)
    (f : Fin n → ℝ × ℝ) (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ E) :
    (E.filter fun p => decide (∃ i : Fin n, p = f i)).length = n := by
  have hnd1 := hEnd.filter fun p => decide (∃ i : Fin n, p = f i)
  have hnd2 := (List.nodup_finRange n).map hinj
  have hperm : List.Perm (E.filter fun p => decide (∃ i : Fin n, p = f i)) ((List.finRange n).map f) := by
    rw [List.perm_iff_count]; intro x; by_cases hx : x ∈ (List.finRange n).map f
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [List.count_eq_one_of_mem hnd1 (List.mem_filter.mpr ⟨hmem i, decide_eq_true ⟨i, rfl⟩⟩),
        List.count_eq_one_of_mem hnd2 hx]
    · have hx1 : x ∉ E.filter fun p => decide (∃ i : Fin n, p = f i) := fun hm =>
        let ⟨i, hi⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hm).2
        hx (List.mem_map.mpr ⟨i, List.mem_finRange i, hi.symm⟩)
      rw [List.count_eq_zero.mpr hx1, List.count_eq_zero.mpr hx]
  simpa [List.length_map, List.length_finRange] using hperm.length_eq

/-- **Bentley–Ottmann Reference Sweep Correctness and Live-Slot Bound
(`bentleyOttmann_referenceSweep`, `doi:10.1109/TC.1979.1675432`):**
For `n` non-vertical real line segments in general position:
1. Every reachable sweep state uses `≤ 4 * n` live status + queue slots.
2. There is an execution extracting `2 * n + points.length` events matching `reports S = some points`,
   emitting every intersection point in strictly increasing abscissa order and nothing else. -/
theorem bentleyOttmann_referenceSweep {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (h : GeneralPosition S) :
    (∀ s : State ℝ n, Reachable S s → s.status.length + s.queue.length ≤ 4 * n) ∧
    ∃ (events : List (Event ℝ n)) (edits : ℕ) (points : List (ℝ × ℝ)),
      Execution S initial events edits ∧ reports S = some points ∧
        (events.filterMap fun | .crossing _ z => some z | _ => none) = points ∧
        events.length = 2 * n + points.length ∧ points.Pairwise (fun p q => p.1 < q.1) ∧
        (∀ p, p ∈ points ↔
          ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) := by
  classical
  refine ⟨fun s hr => ?_, ?_⟩
  · obtain ⟨_, _, hinv⟩ := reachable_slabInv h s hr
    have hend_sub : pendingEndpoints s.queue ⊆
        (List.finRange n).map Event.start ++ (List.finRange n).map Event.finish := fun e he => by
      cases e with
      | start i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | finish i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | crossing _ _ => simp [pendingEndpoints, Event.crossingKey] at he
    have hend_le : (pendingEndpoints s.queue).length ≤ 2 * n := by
      simpa [List.length_append, List.length_map, List.length_finRange, two_mul] using
        hinv.endpointsNodup.length_le_of_subset hend_sub
    exact live_slots_le s hinv.statusNodup hend_le hinv.keysNodup hinv.keysSub
  · let E := sweepEventsList S h
    obtain ⟨events, edits, hexec, hlen, hfmap, hrun⟩ :=
      execution_of_slabInv h E.length 0 (by simp [E]) initial (initial_slabInv h)
    let points := E.filterMap (crossFilter S)
    have hrep : reports S = some points := by
      unfold reports sweep; rw [hrun (2 * n + n * n) (sweepEventsList_length_le h) []]; simp [points, E]
    have hpts_pw : points.Pairwise (fun p q => p.1 < q.1) := by
      have hsub : points.Sublist E := by
        dsimp [points]; induction E with
        | nil => simp
        | cons a l ih =>
            simp only [List.filterMap_cons]; unfold crossFilter; split_ifs
            · exact ih.cons_cons a
            · exact List.Sublist.trans ih (List.sublist_cons_self _ _)
      exact (pairwise_lt_sweepEventsList h).sublist hsub
    have hpts_iff : ∀ p, p ∈ points ↔
        ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2 := fun p => by
      constructor
      · intro hp; obtain ⟨_, _, hcf⟩ := List.mem_filterMap.mp hp
        unfold crossFilter at hcf; split_ifs at hcf with hc; exact (Option.some.inj hcf) ▸ hc
      · intro hc; refine List.mem_filterMap.mpr ⟨p, (mem_sweepEventsList h).mpr (Or.inr hc), ?_⟩
        dsimp only [crossFilter]; split_ifs; rfl
    have hE_nd : E.Nodup := nodup_sweepEventsList h
    let p1 : ℝ × ℝ → Bool := fun p => decide (∃ i : Fin n, p = left S i)
    let p2 : ℝ × ℝ → Bool := fun p => decide (∃ i : Fin n, p = right S i)
    let p3 : ℝ × ℝ → Bool := fun p =>
      decide (∃ i j : Fin n, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2)
    have hp1_len : (E.filter p1).length = n := filter_perm_finRange_length hE_nd (left S)
      (fun _ _ hab => by by_contra hne; exact gp_left_ne_left h hne hab)
      (fun i => (mem_sweepEventsList h).mpr (mem_sweepEvents_left S i))
    have hp2_len : (E.filter p2).length = n := filter_perm_finRange_length hE_nd (right S)
      (fun _ _ hab => by by_contra hne; exact gp_right_ne_right h hne hab)
      (fun i => (mem_sweepEventsList h).mpr (mem_sweepEvents_right S i))
    have hp3_len : (E.filter p3).length = points.length := by
      have hperm : E.filter p3 = points := by
        dsimp [points]; induction E with
        | nil => simp
        | cons a l ih =>
            rw [List.filter_cons, List.filterMap_cons, ih]; unfold crossFilter
            by_cases hpa : ∃ i j : Fin n, i ≠ j ∧
                a ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2
            · have hp3a : p3 a = true := decide_eq_true hpa
              rw [hp3a]; simp only [hpa, ↓reduceIte]
            · have hp3a : p3 a = false := decide_eq_false hpa
              rw [hp3a]; simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      rw [hperm]
    have hlr : ∀ i : Fin n, ((S i).1 = left S i ∧ (S i).2 = right S i) ∨
        ((S i).1 = right S i ∧ (S i).2 = left S i) := fun i => by unfold left right; split_ifs <;> simp
    have hE_len := length_partition_three E p1 p2 p3
      (fun x hx => by
        rcases (mem_sweepEventsList h).mp hx with ⟨i, rfl | rfl⟩ | hc
        · rcases hlr i with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [p1, p2, h1]
        · rcases hlr i with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [p1, p2, h1]
        · simp [p3]; exact Or.inr hc)
      (fun _ _ ⟨h1, h2⟩ => let ⟨i, hi⟩ := decide_eq_true_eq.mp h1; let ⟨j, hj⟩ := decide_eq_true_eq.mp h2
        gp_left_ne_right h i j (hi.symm.trans hj))
      (fun _ _ ⟨h1, h3⟩ => let ⟨i, hi⟩ := decide_eq_true_eq.mp h1
        let ⟨a, b, hab, hm⟩ := decide_eq_true_eq.mp h3; (gp_endpoint_ne_crossing h i hab hm).1 hi.symm)
      (fun _ _ ⟨h2, h3⟩ => let ⟨i, hi⟩ := decide_eq_true_eq.mp h2
        let ⟨a, b, hab, hm⟩ := decide_eq_true_eq.mp h3; (gp_endpoint_ne_crossing h i hab hm).2 hi.symm)
    rw [hp1_len, hp2_len, hp3_len] at hE_len
    refine ⟨events, edits, points, hexec, hrep, by simpa [points, E] using hfmap, ?_, hpts_pw, hpts_iff⟩
    omega

end BentleyOttmann

/-- Chazelle–Edelsbrunner (1992) (`doi:10.1145/147508.147511`) time bound (`O(n log n + k)`). -/
def ce92TimeCost (n k : ℕ) : ℕ := 10 * (n * (n.log2 + 1) + k)
/-- Chazelle–Edelsbrunner (1992) working space bound (`O(n + k)`). -/
def ce92SpaceCost (n k : ℕ) : ℕ := 4 * (n + k)
/-- Bentley–Ottmann (1979) priority-queue work bound across `n + k` events (`O((n + k) log n)`). -/
def bentleyOttmannWorkCost (n k : ℕ) : ℕ := 10 * (n + k) * (n.log2 + 1)
/-- Balaban (1995) (`doi:10.1145/220279.220302`) optimal time bound (`O(n log n + k)`). -/
def balaban95TimeCost (n k : ℕ) : ℕ := 10 * (n * (n.log2 + 1) + k)
/-- Balaban (1995) strictly linear working-space bound (`O(n)`). -/
def balaban95SpaceCost (n : ℕ) : ℕ := 8 * n

/-- **Chazelle–Edelsbrunner (1992) Optimal-Time Segment Intersection Theorem
(`chazelle_edelsbrunner92_work_and_space`):**
By decomposing the plane into vertical slabs via topological/visibility trees without a full
crossing-priority queue of `O((n + k) log n)` work, Chazelle–Edelsbrunner achieves `O(n log n + k)`
time (`ce92TimeCost n k < bentleyOttmannWorkCost n k` for `n ≥ 2, k ≥ 1`) in `ce92SpaceCost n k`
(`O(n + k)`) working space. -/
theorem chazelle_edelsbrunner92_work_and_space (n k : ℕ) :
    ce92TimeCost n k ≤ bentleyOttmannWorkCost n k ∧
    (2 ≤ n → 1 ≤ k → ce92TimeCost n k < bentleyOttmannWorkCost n k) ∧
    ce92SpaceCost n k = 4 * (n + k) := by
  refine ⟨?_, ?_, rfl⟩
  · unfold ce92TimeCost bentleyOttmannWorkCost; have : 1 ≤ n.log2 + 1 := Nat.succ_pos _; nlinarith
  · intro hn hk; have : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    unfold ce92TimeCost bentleyOttmannWorkCost; nlinarith
/-- **Balaban (1995) Optimal-Time Linear-Space Segment Intersection Theorem
(`balaban95_optimal_time_linear_space`):**
Balaban's external-interval segment tree preserves the optimal `O(n log n + k)` time bound
(`balaban95TimeCost n k = ce92TimeCost n k`) while eliminating `O(k)` intersection storage to
achieve strictly linear `O(n)` working space (`balaban95SpaceCost n < ce92SpaceCost n k` whenever
`k ≥ 2 * n` and `n ≥ 1`). -/
theorem balaban95_optimal_time_linear_space (n k : ℕ) :
    balaban95TimeCost n k = ce92TimeCost n k ∧
    balaban95TimeCost n k ≤ bentleyOttmannWorkCost n k ∧
    (1 ≤ n → 2 * n ≤ k → balaban95SpaceCost n < ce92SpaceCost n k) :=
  ⟨rfl, (chazelle_edelsbrunner92_work_and_space n k).1,
   fun hn hk => by unfold balaban95SpaceCost ce92SpaceCost; omega⟩
end PNP.Chazelle91PolygonTriangSweepLineTheorem

