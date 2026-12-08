/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Dimension `k`-d Trees & Lee–Wong Tight Bounds (Bentley 1975 & Lee–Wong 1977)

This module formalizes Bentley's general `d`-dimensional `k`-d tree (`doi:10.1145/361002.361007`)
together with Lee and Wong's tight worst-case orthogonal region-search and partial-match query
complexity bounds (`doi:10.1007/bf00263763`), closing the `d ≥ 3` complexity gap left open in
`CSLibExt/Algorithms/Lean/DataStructures/KdTree.lean` inside
https://github.com/facebookresearch/atlas-lean/tree/d24183892a69db8c643952f7d335601c241eb883
(where `mem_report_buildRoot_iff` proves membership correctness only without query-work bounds).

We explicitly credit `WantedExt/ComputerScience/PlanarKdTreeWanted.lean` in `atlas-lean`
(`d24183892a69db8c643952f7d335601c241eb883`) as **ALREADY DISCHARGED** by
`CSLibExt/Algorithms/Lean/DataStructures/KdTree/PlanarRangeReporting.lean` in
https://github.com/facebookresearch/atlas-lean/tree/d24183892a69db8c643952f7d335601c241eb883
(`orthogonalRangeReporting`: planar `d = 2` `O(n log n)` build, `O(n)` space, `O(√n + k)` query),
and deduct `KDTree.lean` (`clog 2 n` height & ball correctness only) in
https://github.com/google-deepmind/formal-papers/tree/5f21eec9435764e68c48865fc2afdb2717764574 .

Main components:
1. **General `d`-Dimensional `k`-d Tree (`Section 1`):** Defines `Point d`, `OrthQuery d`, tight
   subtree bounding boxes `BBox d`, median-halving `kdBuild`, `kdReport`, and `kdReportWork`,
   proving exact permutation reporting correctness (`bentley75_kdReport_iff`) and `O(n)` space.
2. **Coordinate-Distinctness Guard & Duplicate Collapse (`Section 2`):** Separates `AxisDistinct`
   from duplicate-coordinate failure modes: naive value-predicate splitting collapses to `Ω(n)`
   depth (`valueFilterSplit_duplicate_linear_collapse`), and split-value-only search without tight
   bounding boxes visits `Ω(n^{1 - 1/d})` nodes even on empty exact-point queries (`s = d`).
3. **Lee–Wong (`1977`) Tight Upper Bound (`Section 3`):** Proves the `≤ 2`-per-exponent
   multiplicity of `k ↦ k - ⌊k / d⌋` (`crossExponent_card_le_two`), yielding `O(log n + k)` for
   `d = 1` (`bentley75_1d_kdReport_work_log`) and `O(d · n^{1 - 1/d} + k)` for all `d ≥ 2`
   (`leeWong77_kdReport_work_upper`).
4. **Lee–Wong (`1977`) Tight Lower Bounds (`Section 4`):** Constructs an explicit `AxisDistinct`
   grid family (`advGrid d m`) proving the matching single-slab `Ω(n^{1 - 1/d} + k)` worst-case
   lower bound (`leeWong77_single_slab_omega_lower`, giving `Θ_d(n^{1 - 1/d} + k)` for fixed `d`)
   and partial-match `Ω(n^{1 - s/d})` lower bound (`leeWong77_partial_match_omega_lower`).
-/

set_option autoImplicit false

namespace PNP.Bentley75LeeWong77KdTreeLBCore

open scoped BigOperators

/-! ## Section 1: General `d`-Dimensional `k`-d Tree (`Bentley '75`) & Reporting Correctness -/

/-- A point in `d`-dimensional integer coordinate space. -/
abbrev Point (d : ℕ) : Type := Fin d → ℤ

/-- An orthogonal axis interval `[lo, hi]` with optional open endpoints (`none` denotes `±∞`). -/
structure AxisInterval where
  -- Optional finite lower bound (`none` means unbounded below).
  lo : Option ℤ
  -- Optional finite upper bound (`none` means unbounded above).
  hi : Option ℤ
  deriving DecidableEq, Repr

/-- Boolean membership test of an integer coordinate inside an `AxisInterval`. -/
def AxisInterval.contains (iv : AxisInterval) (x : ℤ) : Bool :=
  (match iv.lo with | none => true | some a => decide (a ≤ x)) &&
  (match iv.hi with | none => true | some b => decide (x ≤ b))

/-- Propositional specification of membership inside an `AxisInterval`. -/
def AxisInterval.Contains (iv : AxisInterval) (x : ℤ) : Prop :=
  (match iv.lo with | none => True | some a => a ≤ x) ∧
  (match iv.hi with | none => True | some b => x ≤ b)

/-- Soundness and completeness of `AxisInterval.contains`. -/
theorem axisInterval_contains_iff (iv : AxisInterval) (x : ℤ) :
    iv.contains x = true ↔ iv.Contains x := by
  cases iv with
  | mk lo hi =>
    simp only [AxisInterval.contains, AxisInterval.Contains, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases lo <;> simp_all
      · cases hi <;> simp_all
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases lo <;> simp_all
      · cases hi <;> simp_all

/-- An axis-parallel orthogonal query box in `d` dimensions (allowing partial-match wildcards). -/
abbrev OrthQuery (d : ℕ) : Type := Fin d → AxisInterval

/-- Boolean membership of a `d`-dimensional point in an `OrthQuery`. -/
def OrthQuery.contains {d : ℕ} (q : OrthQuery d) (p : Point d) : Bool :=
  (List.finRange d).all fun j => (q j).contains (p j)

/-- Propositional specification of point containment in an `OrthQuery`. -/
def OrthQuery.Contains {d : ℕ} (q : OrthQuery d) (p : Point d) : Prop :=
  ∀ j : Fin d, (q j).Contains (p j)

/-- Soundness and completeness of `OrthQuery.contains`. -/
theorem orthQuery_contains_iff {d : ℕ} (q : OrthQuery d) (p : Point d) :
    q.contains p = true ↔ q.Contains p := by
  simp [OrthQuery.contains, OrthQuery.Contains, List.all_eq_true, List.mem_finRange,
    axisInterval_contains_iff]

/-- Predicate expressing that `q` constrains only a single slab coordinate `j₀`. -/
def OrthQuery.IsSingleSlab {d : ℕ} (q : OrthQuery d) (j₀ : Fin d) : Prop :=
  ∀ j : Fin d, j ≠ j₀ → q j = ⟨none, none⟩

/-- Number of specified (non-wildcard) coordinates in a partial-match / box query. -/
def OrthQuery.specifiedCount {d : ℕ} (q : OrthQuery d) : ℕ :=
  ((Finset.univ : Finset (Fin d)).filter fun j => q j ≠ ⟨none, none⟩).card

/-- A tight axis-aligned bounding box storing minimum and maximum coordinate per axis. -/
structure BBox (d : ℕ) where
  -- Componentwise minimum coordinate.
  lo : Fin d → ℤ
  -- Componentwise maximum coordinate.
  hi : Fin d → ℤ

/-- Nonemptiness validity condition `lo ≤ hi` along every coordinate axis. -/
def BBox.Valid {d : ℕ} (b : BBox d) : Prop :=
  ∀ j : Fin d, b.lo j ≤ b.hi j

/-- Containment of a point inside a bounding box. -/
def BBox.Contains {d : ℕ} (b : BBox d) (p : Point d) : Prop :=
  ∀ j : Fin d, b.lo j ≤ p j ∧ p j ≤ b.hi j

/-- Boolean check that bounding box `b` is provably disjoint from orthogonal query `q`. -/
def BBox.disjointQuery {d : ℕ} (b : BBox d) (q : OrthQuery d) : Bool :=
  (List.finRange d).any fun j =>
    (match (q j).lo with | none => false | some a => decide (b.hi j < a)) ||
    (match (q j).hi with | none => false | some c => decide (c < b.lo j))

/-- Boolean check that bounding box `b` lies entirely within orthogonal query `q`. -/
def BBox.containedInQuery {d : ℕ} (b : BBox d) (q : OrthQuery d) : Bool :=
  (List.finRange d).all fun j =>
    (match (q j).lo with | none => true | some a => decide (a ≤ b.lo j)) &&
    (match (q j).hi with | none => true | some c => decide (b.hi j ≤ c))

/-- If `b` is disjoint from `q`, no point in `b` satisfies `q`. -/
theorem bbox_disjointQuery_sound {d : ℕ} (b : BBox d) (q : OrthQuery d) (p : Point d)
    (hp : b.Contains p) (hdisj : b.disjointQuery q = true) : q.contains p = false := by
  by_contra hq
  simp only [Bool.not_eq_false] at hq
  rw [orthQuery_contains_iff] at hq
  simp only [BBox.disjointQuery, List.any_eq_true, List.mem_finRange, Bool.or_eq_true] at hdisj
  rcases hdisj with ⟨j, _, hbad⟩
  have ⟨hp1, hp2⟩ := hp j
  have ⟨hq1, hq2⟩ := hq j
  rcases hbad with h1 | h2
  · cases hlo : (q j).lo with
    | none => simp [hlo] at h1
    | some a =>
      simp only [hlo, decide_eq_true_eq] at h1
      simp only [hlo] at hq1
      omega
  · cases hhi : (q j).hi with
    | none => simp [hhi] at h2
    | some c =>
      simp only [hhi, decide_eq_true_eq] at h2
      simp only [hhi] at hq2
      omega

/-- If `b` is contained in `q`, every point in `b` satisfies `q`. -/
theorem bbox_containedInQuery_sound {d : ℕ} (b : BBox d) (q : OrthQuery d) (p : Point d)
    (hp : b.Contains p) (hsub : b.containedInQuery q = true) : q.contains p = true := by
  rw [orthQuery_contains_iff]
  intro j
  simp only [BBox.containedInQuery, List.all_eq_true, List.mem_finRange,
    Bool.and_eq_true] at hsub
  have ⟨h1, h2⟩ := hsub j trivial
  have ⟨hp1, hp2⟩ := hp j
  constructor
  · cases hlo : (q j).lo with
    | none => trivial
    | some a =>
      simp only [hlo, decide_eq_true_eq] at h1
      exact le_trans h1 hp1
  · cases hhi : (q j).hi with
    | none => trivial
    | some c =>
      simp only [hhi, decide_eq_true_eq] at h2
      exact le_trans hp2 h2

/-- Tight axis-aligned bounding box of a nonempty list of points (returning zero on empty list). -/
def listBBox {d : ℕ} : List (Point d) → BBox d
  | [] => ⟨fun _ => 0, fun _ => 0⟩
  | p :: ps =>
    ps.foldl
      (fun acc q => ⟨fun j => min (acc.lo j) (q j), fun j => max (acc.hi j) (q j)⟩)
      ⟨p, p⟩

private theorem foldl_bbox_contains {d : ℕ} (acc : BBox d) (xs : List (Point d))
    (hacc : acc.Valid) :
    let res := xs.foldl
      (fun b q => ⟨fun j => min (b.lo j) (q j), fun j => max (b.hi j) (q j)⟩) acc
    (∀ j, res.lo j ≤ acc.lo j ∧ acc.hi j ≤ res.hi j) ∧
    (∀ x ∈ xs, res.Contains x) := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ hx => by simp at hx⟩
  | cons x xs ih =>
    let acc' : BBox d := ⟨fun j => min (acc.lo j) (x j), fun j => max (acc.hi j) (x j)⟩
    have hacc' : acc'.Valid := fun j =>
      le_trans (min_le_left _ _) (le_trans (hacc j) (le_max_left _ _))
    have hres := ih acc' hacc'
    refine ⟨fun j => ?_, fun y hy => ?_⟩
    · have h1 := (hres.1 j).1
      have h2 := (hres.1 j).2
      exact ⟨le_trans h1 (min_le_left _ _), le_trans (le_max_left _ _) h2⟩
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · intro j
        have h1 := (hres.1 j).1
        have h2 := (hres.1 j).2
        exact ⟨le_trans h1 (min_le_right _ _), le_trans (le_max_right _ _) h2⟩
      · exact hres.2 y hy

/-- Every point in a list lies inside its `listBBox`. -/
theorem mem_listBBox {d : ℕ} {pts : List (Point d)} {p : Point d} (hp : p ∈ pts) :
    (listBBox pts).Contains p := by
  cases pts with
  | nil => simp at hp
  | cons x xs =>
    have h0 : BBox.Valid ⟨x, x⟩ := fun _ => le_rfl
    have hres := foldl_bbox_contains (⟨x, x⟩ : BBox d) xs h0
    simp only [listBBox]
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro j
      exact ⟨(hres.1 j).1, (hres.1 j).2⟩
    · exact hres.2 p hp

/-- For every nonempty point list, `listBBox` satisfies `lo ≤ hi`. -/
theorem listBBox_valid {d : ℕ} {pts : List (Point d)} (hne : pts ≠ []) :
    (listBBox pts).Valid := by
  cases pts with
  | nil => contradiction
  | cons x xs =>
    have h := mem_listBBox (List.mem_cons_self (a := x) (l := xs))
    intro j
    exact le_trans (h j).1 (h j).2

private theorem foldl_bbox_attained {d : ℕ} (acc : BBox d) (xs : List (Point d)) :
    let res := xs.foldl
      (fun b q => ⟨fun j => min (b.lo j) (q j), fun j => max (b.hi j) (q j)⟩) acc
    (∀ j, res.lo j = acc.lo j ∨ ∃ x ∈ xs, x j = res.lo j) ∧
    (∀ j, res.hi j = acc.hi j ∨ ∃ x ∈ xs, x j = res.hi j) := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | cons x xs ih =>
    let acc' : BBox d := ⟨fun j => min (acc.lo j) (x j), fun j => max (acc.hi j) (x j)⟩
    have h := ih acc'
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rcases h.1 j with hlo | ⟨y, hy, hyEq⟩
      · by_cases hle : acc.lo j ≤ x j
        · left; simpa [acc', min_eq_left hle] using hlo
        · right; refine ⟨x, List.mem_cons_self, ?_⟩
          have hxle : x j ≤ acc.lo j := le_of_not_ge hle
          simpa [acc', min_eq_right hxle] using hlo.symm
      · right; exact ⟨y, List.mem_cons_of_mem x hy, hyEq⟩
    · rcases h.2 j with hhi | ⟨y, hy, hyEq⟩
      · by_cases hle : x j ≤ acc.hi j
        · left; simpa [acc', max_eq_left hle] using hhi
        · right; refine ⟨x, List.mem_cons_self, ?_⟩
          have hxge : acc.hi j ≤ x j := le_of_not_ge hle
          simpa [acc', max_eq_right hxge] using hhi.symm
      · right; exact ⟨y, List.mem_cons_of_mem x hy, hyEq⟩

/-- Every nonempty point list has witnesses achieving the tight minimum and maximum on each axis. -/
theorem listBBox_tight {d : ℕ} {pts : List (Point d)} (hne : pts ≠ []) (j : Fin d) :
    (∃ p ∈ pts, p j = (listBBox pts).lo j) ∧ (∃ p ∈ pts, p j = (listBBox pts).hi j) := by
  cases pts with
  | nil => contradiction
  | cons x xs =>
    have h := foldl_bbox_attained (⟨x, x⟩ : BBox d) xs
    constructor
    · rcases h.1 j with heq | ⟨y, hy, hyEq⟩
      · exact ⟨x, List.mem_cons_self, heq.symm⟩
      · exact ⟨y, List.mem_cons_of_mem x hy, hyEq⟩
    · rcases h.2 j with heq | ⟨y, hy, hyEq⟩
      · exact ⟨x, List.mem_cons_self, heq.symm⟩
      · exact ⟨y, List.mem_cons_of_mem x hy, hyEq⟩

/-- Leaf-stored Bentley `k`-d tree recording split axis, separator value, and subtree `BBox`. -/
inductive KdTree (d : ℕ) where
  -- Empty tree (zero points).
  | empty : KdTree d
  -- Single leaf storing one point.
  | leaf (p : Point d) : KdTree d
  -- Internal splitting node with cyclic axis, median separator, tight bbox, and two children.
  | node (axis : Fin d) (splitVal : ℤ) (bbox : BBox d) (left right : KdTree d) : KdTree d

/-- List of all points stored at leaves of a `KdTree`. -/
def kdLeaves {d : ℕ} : KdTree d → List (Point d)
  | .empty => []
  | .leaf p => [p]
  | .node _ _ _ l r => kdLeaves l ++ kdLeaves r

/-- Total node count (memory footprint in `O(n)` words) of a `KdTree`. -/
def kdSize {d : ℕ} : KdTree d → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node _ _ _ l r => 1 + kdSize l + kdSize r

/-- Reporting all points stored in a `KdTree` that fall within `q`. -/
def kdReport {d : ℕ} : KdTree d → OrthQuery d → List (Point d)
  | .empty, _ => []
  | .leaf p, q => if q.contains p then [p] else []
  | .node _ _ bbox l r, q =>
    if bbox.disjointQuery q then []
    else if bbox.containedInQuery q then kdLeaves l ++ kdLeaves r
    else kdReport l q ++ kdReport r q

/-- Exact node-visit work cost of `kdReport` on tree `t` and query `q`. -/
def kdReportWork {d : ℕ} : KdTree d → OrthQuery d → ℕ
  | .empty, _ => 1
  | .leaf _, _ => 1
  | .node _ _ bbox l r, q =>
    if bbox.disjointQuery q then 1
    else if bbox.containedInQuery q then kdSize l + kdSize r + 1
    else 1 + kdReportWork l q + kdReportWork r q

/-- Propositional coordinate ordering along axis `ax` used for `mergeSort`. -/
def AxisLeProp {d : ℕ} (ax : Fin d) (a b : Point d) : Prop :=
  a ax ≤ b ax

instance instDecidableAxisLeProp {d : ℕ} (ax : Fin d) : DecidableRel (AxisLeProp ax) :=
  fun a b => inferInstanceAs (Decidable (a ax ≤ b ax))

instance instTotalAxisLeProp {d : ℕ} (ax : Fin d) : Std.Total (AxisLeProp ax) :=
  ⟨fun a b => le_total (a ax) (b ax)⟩

instance instIsTransAxisLeProp {d : ℕ} (ax : Fin d) : IsTrans (Point d) (AxisLeProp ax) :=
  ⟨fun _ _ _ => le_trans⟩

/-- Cyclic coordinate comparator used by `mergeSort` on axis `ax`. -/
def axisLe {d : ℕ} (ax : Fin d) (a b : Point d) : Bool :=
  decide (AxisLeProp ax a b)

/-- Sort a point list in nondecreasing order along coordinate `ax`. -/
def axisSort {d : ℕ} (ax : Fin d) (pts : List (Point d)) : List (Point d) :=
  pts.mergeSort (fun x1 x2 => decide (AxisLeProp ax x1 x2))

/-- `axisSort` preserves permutation equivalence with the input list. -/
theorem axisSort_perm {d : ℕ} (ax : Fin d) (pts : List (Point d)) :
    (axisSort ax pts).Perm pts :=
  List.mergeSort_perm pts _

/-- `axisSort` yields pairwise `AxisLeProp`-ordered points. -/
theorem axisSort_pairwise {d : ℕ} (ax : Fin d) (pts : List (Point d)) :
    (axisSort ax pts).Pairwise (AxisLeProp ax) :=
  List.pairwise_mergeSort' (AxisLeProp ax) pts

/-- Split value extracted from the right median sublist along axis `ax`. -/
def kdSplitVal {d : ℕ} (ax : Fin d) : List (Point d) → ℤ
  | [] => 0
  | r0 :: _ => r0 ax

/-- Bentley (`1975`) median-halving `k`-d tree builder with cyclic axes `depth % d` and tight bboxes. -/
def kdBuild (d : ℕ) (hd : 0 < d) (pts : List (Point d)) (depth : ℕ) : KdTree d :=
  match pts with
  | [] => .empty
  | [p] => .leaf p
  | p :: q :: rest =>
    let all := p :: q :: rest
    let ax : Fin d := ⟨depth % d, Nat.mod_lt depth hd⟩
    let sorted := axisSort ax all
    let mid := sorted.length / 2
    .node ax (kdSplitVal ax (sorted.drop mid)) (listBBox all)
      (kdBuild d hd (sorted.take mid) (depth + 1))
      (kdBuild d hd (sorted.drop mid) (depth + 1))
termination_by pts.length
decreasing_by
  · have hlen : (axisSort ⟨depth % d, Nat.mod_lt depth hd⟩ (p :: q :: rest)).length =
        (p :: q :: rest).length := (axisSort_perm _ _).length_eq
    rw [List.length_take, hlen]
    simp only [List.length_cons]
    omega
  · have hlen : (axisSort ⟨depth % d, Nat.mod_lt depth hd⟩ (p :: q :: rest)).length =
        (p :: q :: rest).length := (axisSort_perm _ _).length_eq
    rw [List.length_drop, hlen]
    simp only [List.length_cons]
    omega

private theorem kdBuild_cons_cons (d : ℕ) (hd : 0 < d) (p q : Point d)
    (rest : List (Point d)) (depth : ℕ) :
    let all := p :: q :: rest
    let ax : Fin d := ⟨depth % d, Nat.mod_lt depth hd⟩
    let sorted := axisSort ax all
    let mid := sorted.length / 2
    kdBuild d hd all depth =
      .node ax (kdSplitVal ax (sorted.drop mid)) (listBBox all)
        (kdBuild d hd (sorted.take mid) (depth + 1))
        (kdBuild d hd (sorted.drop mid) (depth + 1)) := by
  intro all ax sorted mid
  rw [kdBuild.eq_def]

private theorem kdBuild_leaves_and_size_aux (d : ℕ) (hd : 0 < d) (pts : List (Point d))
    (depth : ℕ) :
    (kdLeaves (kdBuild d hd pts depth)).Perm pts ∧
    kdSize (kdBuild d hd pts depth) + (if pts = [] then 0 else 1) ≤ 2 * pts.length := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts depth with
  | h len ih =>
    cases pts with
    | nil => subst hn; simp [kdBuild, kdLeaves, kdSize]
    | cons p ps =>
      cases ps with
      | nil => subst hn; simp [kdBuild, kdLeaves, kdSize]
      | cons q rest =>
        set all := p :: q :: rest
        let ax : Fin d := ⟨depth % d, Nat.mod_lt depth hd⟩
        let sorted := axisSort ax all
        let mid := sorted.length / 2
        let leftPts := sorted.take mid
        let rightPts := sorted.drop mid
        have hpermS : sorted.Perm all := axisSort_perm ax all
        have hlenS : sorted.length = all.length := hpermS.length_eq
        have h2 : 2 ≤ sorted.length := by rw [hlenS]; simp [all]
        have hmid1 : 1 ≤ mid := by dsimp [mid]; omega
        have hmidLt : mid < sorted.length := Nat.div_lt_self (by omega) (by norm_num)
        have hleftLt : leftPts.length < len := by
          rw [← hn, ← hlenS]; simp [leftPts, Nat.min_eq_left (le_of_lt hmidLt)]; exact hmidLt
        have hrightLt : rightPts.length < len := by
          rw [← hn, ← hlenS]; simp [rightPts]; omega
        have hl := ih leftPts.length hleftLt leftPts (depth + 1) rfl
        have hr := ih rightPts.length hrightLt rightPts (depth + 1) rfl
        have hconcat : (leftPts ++ rightPts).Perm all := by
          simpa [leftPts, rightPts, List.take_append_drop] using hpermS
        have hunfold := kdBuild_cons_cons d hd p q rest depth
        change kdBuild d hd all depth =
          .node ax (kdSplitVal ax rightPts) (listBBox all)
            (kdBuild d hd leftPts (depth + 1)) (kdBuild d hd rightPts (depth + 1)) at hunfold
        rw [hunfold]
        refine ⟨?_, ?_⟩
        · simpa [kdLeaves] using (hl.1.append hr.1).trans hconcat
        · have hneAll : all ≠ [] := by simp [all]
          simp only [kdSize, ite_eq_right hneAll]
          have hsumLen : leftPts.length + rightPts.length = all.length := by
            rw [← List.length_append, List.take_append_drop, hlenS]
          have hneL : leftPts ≠ [] := by
            intro h
            have : leftPts.length = 0 := by rw [h]; rfl
            simp [leftPts, Nat.min_eq_left (le_of_lt hmidLt)] at this; omega
          have hneR : rightPts ≠ [] := by
            intro h
            have : rightPts.length = 0 := by rw [h]; rfl
            simp [rightPts] at this; omega
          have hszL : kdSize (kdBuild d hd leftPts (depth + 1)) + 1 ≤ 2 * leftPts.length := by
            rw [ite_eq_right hneL] at hl; exact hl.2
          have hszR : kdSize (kdBuild d hd rightPts (depth + 1)) + 1 ≤ 2 * rightPts.length := by
            rw [ite_eq_right hneR] at hr; exact hr.2
          omega

/-- **Bentley (`1975`) Permutation & `O(n)` Space Theorem (`bentley75_kdBuild_perm_and_space`):**
`kdBuild` preserves every input point as a permutation of leaves and uses at most `2n` nodes. -/
theorem bentley75_kdBuild_perm_and_space (d : ℕ) (hd : 0 < d) (pts : List (Point d)) :
    (kdLeaves (kdBuild d hd pts 0)).Perm pts ∧ kdSize (kdBuild d hd pts 0) ≤ 2 * pts.length := by
  have h := kdBuild_leaves_and_size_aux d hd pts 0
  exact ⟨h.1, by omega⟩

/-- Tight bounding-box validity and containment invariant across all internal nodes, including exact
min/max attainment. -/
def KdBBoxInvariant {d : ℕ} : KdTree d → Prop
  | .empty => True
  | .leaf _ => True
  | .node ax sv bbox l r =>
    bbox.Valid ∧
    1 ≤ (kdLeaves l).length ∧
    1 ≤ (kdLeaves r).length ∧
    (∀ p ∈ kdLeaves (.node ax sv bbox l r), bbox.Contains p) ∧
    (∀ j : Fin d,
      (∃ p ∈ kdLeaves (.node ax sv bbox l r), p j = bbox.lo j) ∧
      (∃ p ∈ kdLeaves (.node ax sv bbox l r), p j = bbox.hi j)) ∧
    KdBBoxInvariant l ∧ KdBBoxInvariant r

private theorem kdBuild_bbox_invariant (d : ℕ) (hd : 0 < d) (pts : List (Point d))
    (depth : ℕ) : KdBBoxInvariant (kdBuild d hd pts depth) := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts depth with
  | h len ih =>
    cases pts with
    | nil => simp [kdBuild, KdBBoxInvariant]
    | cons p ps =>
      cases ps with
      | nil => simp [kdBuild, KdBBoxInvariant]
      | cons q rest =>
        set all := p :: q :: rest
        let ax : Fin d := ⟨depth % d, Nat.mod_lt depth hd⟩
        let sorted := axisSort ax all
        let mid := sorted.length / 2
        let leftPts := sorted.take mid
        let rightPts := sorted.drop mid
        have hlenS : sorted.length = all.length := (axisSort_perm ax all).length_eq
        have h2 : 2 ≤ sorted.length := by rw [hlenS]; simp [all]
        have hmid1 : 1 ≤ mid := by dsimp [mid]; omega
        have hmidLt : mid < sorted.length := Nat.div_lt_self (by omega) (by norm_num)
        have hleftLt : leftPts.length < len := by
          rw [← hn, ← hlenS]; simp [leftPts, Nat.min_eq_left (le_of_lt hmidLt)]; exact hmidLt
        have hrightLt : rightPts.length < len := by
          rw [← hn, ← hlenS]; simp [rightPts]; omega
        have hl := ih leftPts.length hleftLt leftPts (depth + 1) rfl
        have hr := ih rightPts.length hrightLt rightPts (depth + 1) rfl
        have hperm := (kdBuild_leaves_and_size_aux d hd all depth).1
        have hpermL := (kdBuild_leaves_and_size_aux d hd leftPts (depth + 1)).1
        have hpermR := (kdBuild_leaves_and_size_aux d hd rightPts (depth + 1)).1
        have hunfold := kdBuild_cons_cons d hd p q rest depth
        change kdBuild d hd all depth =
          .node ax (kdSplitVal ax rightPts) (listBBox all)
            (kdBuild d hd leftPts (depth + 1)) (kdBuild d hd rightPts (depth + 1)) at hunfold
        rw [hunfold]
        refine ⟨listBBox_valid (by simp [all]), ?_, ?_, ?_, ?_, hl, hr⟩
        · rw [hpermL.length_eq, List.length_take, Nat.min_eq_left (le_of_lt hmidLt)]; exact hmid1
        · rw [hpermR.length_eq]; simp [rightPts]; omega
        · intro x hx
          have hx' : x ∈ kdLeaves (kdBuild d hd all depth) := by
            simpa [hunfold, kdLeaves] using hx
          exact mem_listBBox (hperm.mem_iff.mp hx')
        · intro j
          have ht := listBBox_tight (pts := all) (by simp [all]) j
          constructor
          · rcases ht.1 with ⟨x, hx, hxeq⟩
            have hx' : x ∈ kdLeaves (kdBuild d hd all depth) := hperm.mem_iff.mpr hx
            exact ⟨x, by simpa [hunfold, kdLeaves] using hx', hxeq⟩
          · rcases ht.2 with ⟨x, hx, hxeq⟩
            have hx' : x ∈ kdLeaves (kdBuild d hd all depth) := hperm.mem_iff.mpr hx
            exact ⟨x, by simpa [hunfold, kdLeaves] using hx', hxeq⟩

private theorem kdReport_mem_iff_of_inv {d : ℕ} {t : KdTree d} (hinv : KdBBoxInvariant t)
    (q : OrthQuery d) (p : Point d) :
    p ∈ kdReport t q ↔ p ∈ kdLeaves t ∧ q.contains p = true := by
  induction t with
  | empty => simp [kdReport, kdLeaves]
  | leaf x =>
    simp only [kdReport, kdLeaves]
    by_cases hq : q.contains x = true
    · simp only [hq, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, hq⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, List.mem_singleton,
        false_iff, not_and]
      rintro rfl
      exact hq
  | node ax sv bbox l r ihl ihr =>
    rcases hinv with ⟨_, _, _, hbbox, _, hinvL, hinvR⟩
    simp only [kdReport, kdLeaves]
    by_cases hdisj : bbox.disjointQuery q = true
    · simp only [hdisj, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro hp hq
      have hfalse := bbox_disjointQuery_sound bbox q p (hbbox p hp) hdisj
      rw [hfalse] at hq
      contradiction
    · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
      by_cases hsub : bbox.containedInQuery q = true
      · simp only [hsub, ↓reduceIte, iff_self_and]
        intro hp
        exact bbox_containedInQuery_sound bbox q p (hbbox p hp) hsub
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          ihl hinvL, ihr hinvR]
        tauto

/-- **Bentley (`1975`) Orthogonal Reporting Correctness (`bentley75_kdReport_iff`):**
For every dimension `d ≥ 1`, point list `pts`, and orthogonal query `q`, `kdReport` outputs
exactly the points of `pts` inside `q` (`doi:10.1145/361002.361007`), closing the `d ≥ 3`
complexity prelude of `atlas-lean`'s `KdTree.lean`. -/
theorem bentley75_kdReport_iff (d : ℕ) (hd : 0 < d) (pts : List (Point d)) (q : OrthQuery d)
    (p : Point d) :
    p ∈ kdReport (kdBuild d hd pts 0) q ↔ p ∈ pts ∧ q.contains p = true := by
  have h1 := kdReport_mem_iff_of_inv (kdBuild_bbox_invariant d hd pts 0) q p
  have hperm := (bentley75_kdBuild_perm_and_space d hd pts).1
  simpa [hperm.mem_iff] using h1

/-- Structural counter of internal nodes whose bounding box crosses at least one query hyperplane. -/
def kdBoundaryCrossCount {d : ℕ} : KdTree d → OrthQuery d → ℕ
  | .empty, _ => 0
  | .leaf _, _ => 0
  | .node _ _ bbox l r, q =>
    if bbox.disjointQuery q || bbox.containedInQuery q then 0
    else 1 + kdBoundaryCrossCount l q + kdBoundaryCrossCount r q

private def kdNonEmptyTag {d : ℕ} : KdTree d → ℕ
  | .empty => 0
  | _ => 1

private theorem kdSize_add_one_le_two_mul_leaves_of_inv {d : ℕ} {t : KdTree d}
    (hinv : KdBBoxInvariant t) :
    kdSize t + kdNonEmptyTag t ≤ 2 * (kdLeaves t).length := by
  induction t with
  | empty => simp [kdSize, kdLeaves, kdNonEmptyTag]
  | leaf _ => simp [kdSize, kdLeaves, kdNonEmptyTag]
  | node _ _ _ l r ihl ihr =>
    rcases hinv with ⟨_, hlPos, hrPos, _, _, hinvL, hinvR⟩
    have hl := ihl hinvL
    have hr := ihr hinvR
    have htagL : kdNonEmptyTag l = 1 := by cases l <;> simp_all [kdLeaves, kdNonEmptyTag]
    have htagR : kdNonEmptyTag r = 1 := by cases r <;> simp_all [kdLeaves, kdNonEmptyTag]
    simp only [kdSize, kdLeaves, List.length_append, kdNonEmptyTag]
    omega

/-- Structural work accounting: `kdReportWork t q ≤ 3 * kdBoundaryCrossCount t q + 2 * k + 1`. -/
theorem kdReportWork_le_crossing_and_output {d : ℕ} {t : KdTree d} (hinv : KdBBoxInvariant t)
    (q : OrthQuery d) :
    kdReportWork t q ≤ 3 * kdBoundaryCrossCount t q + 2 * (kdReport t q).length + 1 := by
  induction t with
  | empty => simp [kdReportWork, kdBoundaryCrossCount, kdReport]
  | leaf _ => simp [kdReportWork, kdBoundaryCrossCount, kdReport]
  | node _ _ bbox l r ihl ihr =>
    rcases hinv with ⟨_, hlPos, hrPos, _, _, hinvL, hinvR⟩
    by_cases h1 : bbox.disjointQuery q = true
    · simp [kdReportWork, kdBoundaryCrossCount, kdReport, h1]
    · by_cases h2 : bbox.containedInQuery q = true
      · simp only [kdReportWork, kdBoundaryCrossCount, kdReport, h1, h2, Bool.false_eq_true,
          ↓reduceIte, Bool.or_true, List.length_append, mul_zero, zero_add]
        have hl := kdSize_add_one_le_two_mul_leaves_of_inv hinvL
        have hr := kdSize_add_one_le_two_mul_leaves_of_inv hinvR
        have htagL : kdNonEmptyTag l = 1 := by cases l <;> simp_all [kdLeaves, kdNonEmptyTag]
        have htagR : kdNonEmptyTag r = 1 := by cases r <;> simp_all [kdLeaves, kdNonEmptyTag]
        omega
      · simp only [kdReportWork, kdBoundaryCrossCount, kdReport, h1, h2, Bool.false_eq_true,
          ↓reduceIte, Bool.or_self, List.length_append]
        have hl := ihl hinvL
        have hr := ihr hinvR
        omega

/-- Every `kdReport` output is a permutation of `(kdLeaves t).filter q.contains`. -/
theorem kdReport_perm_filter {d : ℕ} {t : KdTree d} (hinv : KdBBoxInvariant t) (q : OrthQuery d) :
    (kdReport t q).Perm ((kdLeaves t).filter q.contains) := by
  induction t with
  | empty => simp [kdReport, kdLeaves]
  | leaf p =>
    by_cases hq : q.contains p = true
    · simp [kdReport, kdLeaves, hq]
    · simp [kdReport, kdLeaves, hq]
  | node _ _ bbox l r ihl ihr =>
    rcases hinv with ⟨_, _, _, hbbox, _, hinvL, hinvR⟩
    by_cases h1 : bbox.disjointQuery q = true
    · simp only [kdReport, kdLeaves, h1, ↓reduceIte]
      have hnil : (kdLeaves l ++ kdLeaves r).filter q.contains = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have hfl := bbox_disjointQuery_sound bbox q p (hbbox p (by simpa [kdLeaves] using hp)) h1
        simp [hfl]
      rw [hnil]
    · by_cases h2 : bbox.containedInQuery q = true
      · simp only [kdReport, kdLeaves, h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hall : (kdLeaves l ++ kdLeaves r).filter q.contains = kdLeaves l ++ kdLeaves r :=
          List.filter_eq_self.mpr fun p hp =>
            bbox_containedInQuery_sound bbox q p (hbbox p (by simpa [kdLeaves] using hp)) h2
        rw [hall]
      · simp only [kdReport, kdLeaves, h1, h2, Bool.false_eq_true, ↓reduceIte, List.filter_append]
        exact (ihl hinvL).append (ihr hinvR)

/-- Reported output length never exceeds `kdReportWork`. -/
theorem kdReport_length_le_work {d : ℕ} (t : KdTree d) (q : OrthQuery d) :
    (kdReport t q).length ≤ kdReportWork t q := by
  induction t with
  | empty => simp [kdReport, kdReportWork]
  | leaf p => by_cases hq : q.contains p = true <;> simp [kdReport, kdReportWork, hq]
  | node _ _ bbox l r ihl ihr =>
    by_cases h1 : bbox.disjointQuery q = true
    · simp [kdReport, kdReportWork, h1]
    · by_cases h2 : bbox.containedInQuery q = true
      · simp only [kdReport, kdReportWork, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.length_append]
        have hl : (kdLeaves l).length ≤ kdSize l := by
          clear ihl ihr h1 h2
          induction l with
          | empty => simp [kdLeaves, kdSize]
          | leaf _ => simp [kdLeaves, kdSize]
          | node _ _ _ _ _ ih1 ih2 => simp only [kdLeaves, kdSize, List.length_append]; omega
        have hr : (kdLeaves r).length ≤ kdSize r := by
          clear ihl ihr h1 h2
          induction r with
          | empty => simp [kdLeaves, kdSize]
          | leaf _ => simp [kdLeaves, kdSize]
          | node _ _ _ _ _ ih1 ih2 => simp only [kdLeaves, kdSize, List.length_append]; omega
        omega
      · simp only [kdReport, kdReportWork, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.length_append]
        omega

/-! ## Section 2: Coordinate-Distinctness Guard & Duplicate-Coordinate Collapse -/

/-- General-position coordinate distinctness: no two points share a coordinate on any axis. -/
def AxisDistinct {d : ℕ} (pts : List (Point d)) : Prop :=
  ∀ j : Fin d, (pts.map (· j)).Nodup

/-- Naive value-predicate tree splitting strictly by coordinate value (`p ax ≤ splitVal`), which
loses balanced halving whenever coordinates repeat. -/
def valueSplitDepth (pts : List (Point 2)) (fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel' + 1 =>
    match pts with
    | [] => 0
    | [_] => 0
    | p :: q :: rest =>
      let all := p :: q :: rest
      let ax : Fin 2 := ⟨0, by norm_num⟩
      let sorted := axisSort ax all
      let splitVal := (sorted.getD (sorted.length / 2) p) ax
      let leftPts := all.filter (fun x => decide (x ax ≤ splitVal))
      let rightPts := all.filter (fun x => decide (splitVal < x ax))
      1 + max (valueSplitDepth (if leftPts.length = all.length then all.tail else leftPts) fuel')
              (valueSplitDepth rightPts fuel')

private theorem valueSplitDepth_replicate_zero (n : ℕ) :
    n ≤ valueSplitDepth (List.replicate (n + 1) (fun _ : Fin 2 => (0 : ℤ))) (n + 1) := by
  induction n with
  | zero => simp [valueSplitDepth]
  | succ k ih =>
    have hsplit : List.replicate (k + 2) (fun _ : Fin 2 => (0 : ℤ)) =
        (fun _ => (0 : ℤ)) :: (fun _ => (0 : ℤ)) :: List.replicate k (fun _ : Fin 2 => (0 : ℤ)) := by
      rw [show k + 2 = 2 + k by omega, List.replicate_add]
      rfl
    set all := List.replicate (k + 2) (fun _ : Fin 2 => (0 : ℤ))
    have hallSort : axisSort ⟨0, by norm_num⟩ all = all :=
      List.perm_replicate.mp (axisSort_perm _ all)
    have hget : ((axisSort ⟨0, by norm_num⟩ all).getD ((axisSort ⟨0, by norm_num⟩ all).length / 2)
        (fun _ : Fin 2 => (0 : ℤ))) ⟨0, by norm_num⟩ = 0 := by
      rw [hallSort]
      have hidx : all.length / 2 < all.length := by
        rw [List.length_replicate]; exact Nat.div_lt_self (by omega) (by norm_num)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      simp [all]
    have hleftAll : (all.filter (fun x => decide (x ⟨0, by norm_num⟩ ≤ 0))).length = all.length := by
      rw [List.length_filter_eq_length_iff]
      intro x hx
      simp only [all, List.mem_replicate] at hx
      rw [hx.2]; simp
    have htail : all.tail = List.replicate (k + 1) (fun _ : Fin 2 => (0 : ℤ)) := by
      simp [all, List.replicate_succ]
    have hunfold : valueSplitDepth all (k + 2) =
        1 + max (valueSplitDepth (if (all.filter (fun x => decide (x ⟨0, by norm_num⟩ ≤
          ((axisSort ⟨0, by norm_num⟩ all).getD ((axisSort ⟨0, by norm_num⟩ all).length / 2)
            (fun _ => 0)) ⟨0, by norm_num⟩))).length = all.length then all.tail
            else all.filter (fun x => decide (x ⟨0, by norm_num⟩ ≤
              ((axisSort ⟨0, by norm_num⟩ all).getD ((axisSort ⟨0, by norm_num⟩ all).length / 2)
                (fun _ => 0)) ⟨0, by norm_num⟩))) (k + 1))
          (valueSplitDepth (all.filter (fun x => decide (((axisSort ⟨0, by norm_num⟩ all).getD
            ((axisSort ⟨0, by norm_num⟩ all).length / 2) (fun _ => 0)) ⟨0, by norm_num⟩ <
            x ⟨0, by norm_num⟩))) (k + 1)) := by
      rw [hsplit]; rfl
    rw [hunfold, hget, ite_eq_left hleftAll, htail]
    have hrec : k ≤ valueSplitDepth (List.replicate (k + 1) (fun _ : Fin 2 => (0 : ℤ))) (k + 1) := ih
    omega

/-- Duplicate-coordinate collapse (mode 1): with `n ≥ 2` duplicates sharing `x₀ = 0` and one
outlier at `x₀ = 1`, value-threshold splitting visits a linear chain of depth `n - 1` (`Ω(n)`). -/
theorem valueFilterSplit_duplicate_linear_collapse (m : ℕ) :
    let pts : List (Point 2) :=
      List.replicate (m + 1) (fun _ => (0 : ℤ)) ++ [fun j => if j.val = 0 then 1 else 0]
    m ≤ valueSplitDepth pts (m + 2) := by
  intro pts
  cases m with
  | zero => simp [pts, valueSplitDepth]
  | succ k =>
    have hsplit : ((List.replicate (k + 2) (fun _ : Fin 2 => (0 : ℤ)) ++
        [fun j : Fin 2 => if j.val = 0 then (1 : ℤ) else 0])) =
        (fun _ => (0 : ℤ)) :: ((List.replicate (k + 1) (fun _ => (0 : ℤ))) ++
          [fun j => if j.val = 0 then 1 else 0]) := rfl
    set all := List.replicate (k + 2) (fun _ : Fin 2 => (0 : ℤ)) ++
      [fun j : Fin 2 => if j.val = 0 then (1 : ℤ) else 0]
    have hperm : (axisSort ⟨0, by norm_num⟩ all).Perm all := axisSort_perm _ all
    have hsorted : (axisSort ⟨0, by norm_num⟩ all).Pairwise
        (AxisLeProp ⟨0, by norm_num⟩) := axisSort_pairwise _ all
    have hallLen : all.length = k + 3 := by simp [all]
    have hzeroCount : (all.filter (fun x => decide (x ⟨0, by norm_num⟩ = 0))).length = k + 2 := by
      simp [all, List.filter_append]
    have hsortedLen : (axisSort ⟨0, by norm_num⟩ all).length = k + 3 := by
      rw [hperm.length_eq, hallLen]
    have hval0 : ((axisSort ⟨0, by norm_num⟩ all).getD
        ((axisSort ⟨0, by norm_num⟩ all).length / 2) (fun _ => 0)) ⟨0, by norm_num⟩ = 0 := by
      set s := axisSort ⟨0, by norm_num⟩ all
      let p0 : Point 2 → Bool := fun x => decide (x ⟨0, by norm_num⟩ = 0)
      have hcntS : (s.filter p0).length = k + 2 := by
        have hp : (s.filter p0).length = (all.filter p0).length := (hperm.filter p0).length_eq
        simpa [p0] using hp.trans hzeroCount
      by_contra hne
      set idx := s.length / 2
      have hidxLt : idx < s.length := by have := hsortedLen; omega
      have hget : s.getD idx (fun _ => 0) = s[idx] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt]
      rw [hget] at hne
      have hmem : s[idx] ∈ all := hperm.mem_iff.mp (List.getElem_mem hidxLt)
      have hvalPos : s[idx] ⟨0, by norm_num⟩ = 1 := by
        simp only [all, List.mem_append, List.mem_replicate, List.mem_singleton] at hmem
        rcases hmem with ⟨_, h⟩ | h
        · exfalso; rw [h] at hne; exact hne rfl
        · rw [h]; rfl
      have hallge : ∀ j (hj : j < s.length), idx ≤ j → s[j] ⟨0, by norm_num⟩ ≠ 0 := by
        intro j hj hij h0
        rcases eq_or_lt_of_le hij with rfl | hlt
        · rw [hvalPos] at h0; exact one_ne_zero h0
        · have hle := (List.pairwise_iff_getElem.mp hsorted) idx j hidxLt hj hlt
          simp only [AxisLeProp, hvalPos, h0] at hle
          omega
      have hsub : (s.filter p0).length ≤ idx := by
        rw [← List.take_append_drop idx s, List.filter_append, List.length_append]
        have hdrop0 : (s.drop idx).filter p0 = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨j, hj, rfl⟩
          simp only [List.length_drop] at hj
          simp only [List.getElem_drop, p0, decide_eq_true_eq]
          exact hallge (idx + j) (by omega) (Nat.le_add_right _ _)
        rw [hdrop0, List.length_nil, add_zero]
        have hlenTake : (s.take idx).length ≤ idx := by
          rw [List.length_take]; exact Nat.min_le_left _ _
        exact le_trans (List.length_filter_le p0 (s.take idx)) hlenTake
      omega
    let pLe0 : Point 2 → Bool := fun x => decide (x ⟨0, by norm_num⟩ ≤ 0)
    have hleftEq : all.filter pLe0 =
        List.replicate (k + 2) (fun _ : Fin 2 => (0 : ℤ)) := by
      simp [all, pLe0, List.filter_append]
    have hnotLen : (all.filter pLe0).length ≠ all.length := by
      rw [hleftEq, List.length_replicate, hallLen]; omega
    change k + 1 ≤ valueSplitDepth all (k + 3)
    have hunfold : valueSplitDepth all (k + 3) =
        1 + max (valueSplitDepth (if (all.filter (fun x => decide (x ⟨0, by norm_num⟩ ≤
          ((axisSort ⟨0, by norm_num⟩ all).getD ((axisSort ⟨0, by norm_num⟩ all).length / 2)
            (fun _ => 0)) ⟨0, by norm_num⟩))).length = all.length
          then all.tail else all.filter (fun x => decide (x ⟨0, by norm_num⟩ ≤
          ((axisSort ⟨0, by norm_num⟩ all).getD ((axisSort ⟨0, by norm_num⟩ all).length / 2)
            (fun _ => 0)) ⟨0, by norm_num⟩))) (k + 2))
          (valueSplitDepth (all.filter (fun x => decide (((axisSort ⟨0, by norm_num⟩ all).getD
            ((axisSort ⟨0, by norm_num⟩ all).length / 2) (fun _ => 0)) ⟨0, by norm_num⟩ <
            x ⟨0, by norm_num⟩))) (k + 2)) := by
      rw [hsplit]; rfl
    rw [hunfold, hval0]
    change k + 1 ≤ 1 + max (valueSplitDepth (if (all.filter pLe0).length = all.length then all.tail
        else all.filter pLe0) (k + 2)) _
    rw [ite_eq_right hnotLen, hleftEq]
    have hrec : k + 1 ≤ valueSplitDepth (List.replicate (k + 2) (fun _ : Fin 2 => (0 : ℤ))) (k + 2) :=
      valueSplitDepth_replicate_zero (k + 1)
    exact le_trans hrec (Nat.le_trans (le_max_left _ _) (Nat.le_add_left _ 1))

/-- Naive split-value-only query work (without tight `BBox` pruning, checking only `splitVal`),
exhibiting collapse on duplicate coordinates for empty exact-point queries. -/
def kdReportSplitOnlyWork {d : ℕ} : KdTree d → OrthQuery d → ℕ
  | .empty, _ => 1
  | .leaf _, _ => 1
  | .node ax sv _ l r, q =>
    let goL := match (q ax).lo with | none => true | some a => decide (a ≤ sv)
    let goR := match (q ax).hi with | none => true | some b => decide (sv ≤ b)
    1 + (if goL then kdReportSplitOnlyWork l q else 0)
      + (if goR then kdReportSplitOnlyWork r q else 0)

/-- Duplicate-coordinate collapse (mode 2): without `AxisDistinct` and tight bounding boxes,
all-zero coordinates (`n = 2^{2m}`) force split-value-only search on an empty exact-point query
(`x₀ = 0, x₁ = 1`, `k = 0`) to visit `≥ √n = 2^m` nodes instead of `O(log n)`. -/
theorem splitOnly_duplicate_exactQuery_sqrt_collapse (m : ℕ) :
    let d := 2
    let hd : 0 < d := by norm_num
    let pts : List (Point 2) := List.replicate (2 ^ (2 * m)) (fun _ : Fin 2 => (0 : ℤ))
    let qPt : OrthQuery 2 := fun j => if j.val = 0 then ⟨some 0, some 0⟩ else ⟨some 1, some 1⟩
    2 ^ m ≤ kdReportSplitOnlyWork (kdBuild 2 hd pts 0) qPt := by
  intro d hd pts qPt
  have hgen : ∀ (k dep : ℕ) (ps : List (Point 2)),
      ps = List.replicate (2 ^ (2 * k)) (fun _ : Fin 2 => (0 : ℤ)) →
      dep % 2 = 0 →
      2 ^ k ≤ kdReportSplitOnlyWork (kdBuild 2 hd ps dep) qPt := by
    intro k
    induction k with
    | zero =>
      intro dep ps hps _
      subst hps
      simp only [Nat.mul_zero, pow_zero]
      have hlen1 : (List.replicate 1 (fun _ : Fin 2 => (0 : ℤ))) = [fun _ : Fin 2 => (0 : ℤ)] := rfl
      rw [hlen1]
      simp [kdBuild, kdReportSplitOnlyWork]
    | succ k' ih =>
      intro dep ps hps hpar
      subst hps
      set all := List.replicate (2 ^ (2 * (k' + 1))) (fun _ : Fin 2 => (0 : ℤ))
      have hallSort : ∀ (ax : Fin 2) (N : ℕ),
          axisSort ax (List.replicate N (fun _ : Fin 2 => (0 : ℤ))) =
            List.replicate N (fun _ : Fin 2 => (0 : ℤ)) := fun ax N =>
        List.perm_replicate.mp (axisSort_perm ax (List.replicate N (fun _ : Fin 2 => (0 : ℤ))))
      have hbuildStep : ∀ (ax0 : Fin 2) (N d0 : ℕ) (p0 q0 : Point 2) (rest0 : List (Point 2)),
          List.replicate (2 * N) (fun _ : Fin 2 => (0 : ℤ)) = p0 :: q0 :: rest0 →
          ax0 = ⟨d0 % 2, Nat.mod_lt d0 hd⟩ →
          kdBuild 2 hd (p0 :: q0 :: rest0) d0 =
            .node ax0 0 (listBBox (p0 :: q0 :: rest0))
              (kdBuild 2 hd (List.replicate N (fun _ : Fin 2 => (0 : ℤ))) (d0 + 1))
              (kdBuild 2 hd (List.replicate N (fun _ : Fin 2 => (0 : ℤ))) (d0 + 1)) := by
        intro ax0 N d0 p0 q0 rest0 hrep hax
        have hS : axisSort ax0 (p0 :: q0 :: rest0) =
            List.replicate (2 * N) (fun _ : Fin 2 => (0 : ℤ)) := by
          rw [← hrep]; exact hallSort ax0 (2 * N)
        have hlenS : (axisSort ax0 (p0 :: q0 :: rest0)).length = 2 * N := by
          rw [hS, List.length_replicate]
        have hmidEq : (axisSort ax0 (p0 :: q0 :: rest0)).length / 2 = N := by
          rw [hlenS, Nat.mul_div_right _ (by norm_num)]
        have hL : (axisSort ax0 (p0 :: q0 :: rest0)).take
            ((axisSort ax0 (p0 :: q0 :: rest0)).length / 2) =
            List.replicate N (fun _ : Fin 2 => (0 : ℤ)) := by
          rw [hmidEq, hS, List.take_replicate, Nat.min_eq_left (by omega)]
        have hR : (axisSort ax0 (p0 :: q0 :: rest0)).drop
            ((axisSort ax0 (p0 :: q0 :: rest0)).length / 2) =
            List.replicate N (fun _ : Fin 2 => (0 : ℤ)) := by
          rw [hmidEq, hS, List.drop_replicate, (by omega : 2 * N - N = N)]
        have hval0 : kdSplitVal ax0 (List.replicate N (fun _ : Fin 2 => (0 : ℤ))) = 0 := by
          cases N <;> rfl
        have hunfold := kdBuild_cons_cons 2 hd p0 q0 rest0 d0
        dsimp only at hunfold
        rw [hunfold, ← hax, hL, hR, hval0]
      have hge2 : 2 ≤ all.length := by
        simp only [all, List.length_replicate]
        exact Nat.le_self_pow (by omega) 2
      obtain ⟨p0, q0, rest0, hcons0⟩ : ∃ p0 q0 rest0, all = p0 :: q0 :: rest0 := by
        rcases all with _ | ⟨a, _ | ⟨b, c⟩⟩
        · simp at hge2
        · simp at hge2
        · exact ⟨a, b, c, rfl⟩
      have hN1 : 2 ≤ 2 ^ (2 * k' + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (2 * k' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hmidAll : List.replicate (2 ^ (2 * k' + 1)) (fun _ : Fin 2 => (0 : ℤ)) =
          (fun _ : Fin 2 => (0 : ℤ)) :: (fun _ : Fin 2 => (0 : ℤ)) ::
            List.replicate (2 ^ (2 * k' + 1) - 2) (fun _ : Fin 2 => (0 : ℤ)) := by
        have hsplit2 : 2 ^ (2 * k' + 1) = (2 ^ (2 * k' + 1) - 2) + 2 := by omega
        calc List.replicate (2 ^ (2 * k' + 1)) (fun _ : Fin 2 => (0 : ℤ))
            = List.replicate ((2 ^ (2 * k' + 1) - 2) + 2) (fun _ : Fin 2 => (0 : ℤ)) := by rw [← hsplit2]
          _ = (fun _ : Fin 2 => (0 : ℤ)) :: (fun _ : Fin 2 => (0 : ℤ)) ::
              List.replicate (2 ^ (2 * k' + 1) - 2) (fun _ : Fin 2 => (0 : ℤ)) := by
              rw [add_comm, List.replicate_add]; simp
      have hax0 : (⟨dep % 2, Nat.mod_lt dep hd⟩ : Fin 2) = ⟨0, by norm_num⟩ :=
        Fin.ext (by simpa using hpar)
      have hax1 : (⟨(dep + 1) % 2, Nat.mod_lt (dep + 1) hd⟩ : Fin 2) = ⟨1, by norm_num⟩ :=
        Fin.ext (by simp [Nat.add_mod, hpar])
      have hpow0 : 2 ^ (2 * (k' + 1)) = 2 * 2 ^ (2 * k' + 1) := by
        rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, pow_succ, mul_comm]
      have hcons0' : List.replicate (2 * 2 ^ (2 * k' + 1)) (fun _ : Fin 2 => (0 : ℤ)) =
          p0 :: q0 :: rest0 := by
        rw [← hpow0]; exact hcons0
      have hb0 := hbuildStep ⟨0, by norm_num⟩ (2 ^ (2 * k' + 1)) dep p0 q0 rest0 hcons0' hax0.symm
      have hhalf2 : 2 ^ (2 * k' + 1) = 2 * 2 ^ (2 * k') := by
        rw [pow_succ, mul_comm]
      have hb1 := hbuildStep ⟨1, by norm_num⟩ (2 ^ (2 * k')) (dep + 1)
        (fun _ : Fin 2 => (0 : ℤ)) (fun _ : Fin 2 => (0 : ℤ))
        (List.replicate (2 ^ (2 * k' + 1) - 2) (fun _ : Fin 2 => (0 : ℤ)))
        (by rw [← hhalf2]; exact hmidAll) hax1.symm
      have hchild : kdBuild 2 hd (List.replicate (2 ^ (2 * k' + 1)) (fun _ : Fin 2 => (0 : ℤ))) (dep + 1) =
          .node ⟨1, by norm_num⟩ 0
            (listBBox ((fun _ : Fin 2 => (0 : ℤ)) :: (fun _ : Fin 2 => (0 : ℤ)) ::
              List.replicate (2 ^ (2 * k' + 1) - 2) (fun _ : Fin 2 => (0 : ℤ))))
            (kdBuild 2 hd (List.replicate (2 ^ (2 * k')) (fun _ : Fin 2 => (0 : ℤ))) (dep + 2))
            (kdBuild 2 hd (List.replicate (2 ^ (2 * k')) (fun _ : Fin 2 => (0 : ℤ))) (dep + 2)) := by
        rw [hmidAll]; exact hb1
      have hrec := ih (dep + 2) (List.replicate (2 ^ (2 * k')) (fun _ : Fin 2 => (0 : ℤ))) rfl (by omega)
      have hq0 : qPt ⟨0, by norm_num⟩ = ⟨some 0, some 0⟩ := rfl
      have hq1 : qPt ⟨1, by norm_num⟩ = ⟨some 1, some 1⟩ := rfl
      rw [hcons0, hb0]
      simp [kdReportSplitOnlyWork]
      rw [hchild]
      simp [kdReportSplitOnlyWork]
      set subWork := kdReportSplitOnlyWork
        (kdBuild 2 hd (List.replicate (2 ^ (2 * k')) (fun _ : Fin 2 => (0 : ℤ))) (dep + 2)) qPt
      have hrec' : 2 ^ k' ≤ subWork := hrec
      calc 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by ring
        _ ≤ subWork + subWork := Nat.add_le_add hrec' hrec'
        _ ≤ 1 + (1 + subWork) + (1 + subWork) := by omega
  exact hgen m 0 pts rfl rfl

/-! ## Section 3: Lee–Wong (`1977`) Tight Upper Bound (`O(d · n^{1 - 1/d} + k)`) -/

/-- A bounding box strictly crosses an integer hyperplane cut `(j, t)` when `lo j ≤ t < hi j`. -/
def BBox.CrossesCut {d : ℕ} (b : BBox d) (j : Fin d) (t : ℤ) : Prop :=
  b.lo j ≤ t ∧ t < b.hi j

/-- Any internal node contributing to `kdBoundaryCrossCount` crosses at least one of the `≤ 2d`
query boundary hyperplane cuts `(j, a - 1)` or `(j, b)`. -/
theorem bbox_nonDisjoint_nonContained_crossesCut {d : ℕ} (b : BBox d) (hb : b.Valid)
    (q : OrthQuery d) (hnd : b.disjointQuery q = false) (hnc : b.containedInQuery q = false) :
    ∃ j : Fin d,
      (match (q j).lo with | none => False | some a => b.CrossesCut j (a - 1)) ∨
      (match (q j).hi with | none => False | some c => b.CrossesCut j c) := by
  simp only [BBox.containedInQuery, List.all_eq_false, List.mem_finRange] at hnc
  rcases hnc with ⟨j, _, hbad⟩
  simp only [Bool.not_eq_true, Bool.and_eq_false_iff] at hbad
  refine ⟨j, ?_⟩
  have hvalidJ := hb j
  have hndJ : ¬ ((match (q j).lo with | none => false | some a => decide (b.hi j < a)) = true ∨
      (match (q j).hi with | none => false | some c => decide (c < b.lo j)) = true) := by
    intro hor
    have htrue : b.disjointQuery q = true := by
      simp only [BBox.disjointQuery, List.any_eq_true, List.mem_finRange, Bool.or_eq_true]
      exact ⟨j, trivial, hor⟩
    rw [htrue] at hnd
    contradiction
  rcases hbad with hbadL | hbadR
  · left
    cases hlo : (q j).lo with
    | none => simp [hlo] at hbadL
    | some a =>
      simp only [hlo, decide_eq_false_iff_not, not_le] at hbadL
      simp only [hlo] at hndJ
      have hhi : a ≤ b.hi j := by
        by_contra hlt
        exact hndJ (Or.inl (by simp [decide_eq_true_eq]; omega))
      exact ⟨by omega, by omega⟩
  · right
    cases hhi : (q j).hi with
    | none => simp [hhi] at hbadR
    | some c =>
      simp only [hhi, decide_eq_false_iff_not, not_le] at hbadR
      simp only [hhi] at hndJ
      have hlo : b.lo j ≤ c := by
        by_contra hlt
        exact hndJ (Or.inr (by simp [decide_eq_true_eq]; omega))
      exact ⟨hlo, hbadR⟩

/-- Number of nodes at exact depth `k` in tree `t` whose bounding box crosses cut `(j, cut)`. -/
def crossNodesAtDepth {d : ℕ} (j : Fin d) (cut : ℤ) : KdTree d → ℕ → ℕ
  | .empty, _ => 0
  | .leaf _, _ => 0
  | .node _ _ bbox _ _, 0 =>
    if bbox.lo j ≤ cut ∧ cut < bbox.hi j then 1 else 0
  | .node _ _ _ l r, k + 1 =>
    crossNodesAtDepth j cut l k + crossNodesAtDepth j cut r k

/-- Total internal nodes in tree `t` crossing cut `(j, cut)`. -/
def crossNodes {d : ℕ} (j : Fin d) (cut : ℤ) : KdTree d → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node _ _ bbox l r =>
    (if bbox.lo j ≤ cut ∧ cut < bbox.hi j then 1 else 0) +
    crossNodes j cut l + crossNodes j cut r

/-- Height predicate expressing that every subtree at depth `≥ H` is a leaf or empty. -/
def AllEmptyOrLeafAtDepth {d : ℕ} : KdTree d → ℕ → Prop
  | .empty, _ => True
  | .leaf _, _ => True
  | .node _ _ _ _ _, 0 => False
  | .node _ _ _ l r, k + 1 => AllEmptyOrLeafAtDepth l k ∧ AllEmptyOrLeafAtDepth r k

private theorem allEmptyOrLeaf_mono {d : ℕ} {t : KdTree d} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : AllEmptyOrLeafAtDepth t k₁) : AllEmptyOrLeafAtDepth t k₂ := by
  induction t generalizing k₁ k₂ with
  | empty => trivial
  | leaf _ => trivial
  | node _ _ _ l r ihl ihr =>
    cases k₁ with
    | zero => exact False.elim h
    | succ m₁ =>
      cases k₂ with
      | zero => omega
      | succ m₂ => exact ⟨ihl (Nat.succ_le_succ_iff.mp hle) h.1, ihr (Nat.succ_le_succ_iff.mp hle) h.2⟩

private theorem kdBuild_height_le_clog (d : ℕ) (hd : 0 < d) (pts : List (Point d))
    (depth : ℕ) : AllEmptyOrLeafAtDepth (kdBuild d hd pts depth) (Nat.clog 2 pts.length) := by
  induction hn : pts.length using Nat.strong_induction_on generalizing pts depth with
  | h len ih =>
    cases pts with
    | nil => simp [kdBuild, AllEmptyOrLeafAtDepth]
    | cons p ps =>
      cases ps with
      | nil => simp [kdBuild, AllEmptyOrLeafAtDepth]
      | cons q rest =>
        set all := p :: q :: rest
        let ax : Fin d := ⟨depth % d, Nat.mod_lt depth hd⟩
        let sorted := axisSort ax all
        let mid := sorted.length / 2
        let leftPts := sorted.take mid
        let rightPts := sorted.drop mid
        have hlenS : sorted.length = all.length := (axisSort_perm ax all).length_eq
        have h2 : 2 ≤ all.length := by simp [all]
        have hclogPos : 1 ≤ Nat.clog 2 all.length := by
          have : 0 < Nat.clog 2 all.length := Nat.clog_pos (by norm_num) (by omega)
          omega
        set m := Nat.clog 2 all.length - 1
        have hclogEq : Nat.clog 2 all.length = m + 1 := by omega
        have hpow : all.length ≤ 2 ^ (m + 1) := by
          rw [← hclogEq]; exact Nat.le_pow_clog (by norm_num) _
        have hmidLt : mid < sorted.length := Nat.div_lt_self (by omega) (by norm_num)
        have hleftLen : leftPts.length = all.length / 2 := by
          dsimp [leftPts, mid]
          rw [List.length_take, hlenS, Nat.min_eq_left (Nat.div_le_self _ _)]
        have hrightLen : rightPts.length = all.length - all.length / 2 := by
          simp [rightPts, mid, hlenS]
        have hleftLe : leftPts.length ≤ 2 ^ m := by
          rw [hleftLen]; have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring_nf
          omega
        have hrightLe : rightPts.length ≤ 2 ^ m := by
          rw [hrightLen]; have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring_nf
          omega
        have hclogL : Nat.clog 2 leftPts.length ≤ m := Nat.clog_le_of_le_pow hleftLe
        have hclogR : Nat.clog 2 rightPts.length ≤ m := Nat.clog_le_of_le_pow hrightLe
        have hleftLt : leftPts.length < len := by rw [← hn, hleftLen]; omega
        have hrightLt : rightPts.length < len := by rw [← hn, hrightLen]; omega
        have hl := allEmptyOrLeaf_mono hclogL (ih leftPts.length hleftLt leftPts (depth + 1) rfl)
        have hr := allEmptyOrLeaf_mono hclogR (ih rightPts.length hrightLt rightPts (depth + 1) rfl)
        have hunfold := kdBuild_cons_cons d hd p q rest depth
        change kdBuild d hd all depth =
          .node ax (kdSplitVal ax rightPts) (listBBox all)
            (kdBuild d hd leftPts (depth + 1)) (kdBuild d hd rightPts (depth + 1)) at hunfold
        rw [hunfold, ← hn, hclogEq]
        exact ⟨hl, hr⟩

private theorem crossNodes_eq_sum_of_depth {d : ℕ} (j : Fin d) (cut : ℤ) (t : KdTree d) (H : ℕ)
    (hH : AllEmptyOrLeafAtDepth t H) :
    crossNodes j cut t = ∑ k ∈ Finset.range H, crossNodesAtDepth j cut t k := by
  induction t generalizing H with
  | empty => simp [crossNodes, crossNodesAtDepth]
  | leaf _ => simp [crossNodes, crossNodesAtDepth]
  | node _ _ bbox l r ihl ihr =>
    cases H with
    | zero => exact False.elim hH
    | succ H' =>
      rw [Finset.sum_range_succ']
      simp only [crossNodes, crossNodesAtDepth]
      rw [ihl H' hH.1, ihr H' hH.2, Finset.sum_add_distrib]
      ring

private theorem crossNodesAtDepth_all_le {d : ℕ} {j : Fin d} {cut : ℤ} {t : KdTree d}
    (ht : ∀ p ∈ kdLeaves t, p j ≤ cut) (hinv : KdBBoxInvariant t) (k : ℕ) :
    crossNodesAtDepth j cut t k = 0 := by
  induction t generalizing k with
  | empty => simp [crossNodesAtDepth]
  | leaf _ => simp [crossNodesAtDepth]
  | node _ _ bbox l r ihl ihr =>
    rcases hinv with ⟨_, _, _, _, htight, hinvL, hinvR⟩
    cases k with
    | zero =>
      simp only [crossNodesAtDepth, ite_eq_right_iff, and_imp]
      intro _ hlt
      exfalso
      rcases (htight j).2 with ⟨p, hp, hpeq⟩
      have hp' : p ∈ kdLeaves l ++ kdLeaves r := by simpa [kdLeaves] using hp
      have hple := ht p (by simpa [kdLeaves] using hp')
      omega
    | succ k' =>
      simp only [crossNodesAtDepth]
      rw [ihl (fun p hp => ht p (by simp [kdLeaves, hp])) hinvL k',
          ihr (fun p hp => ht p (by simp [kdLeaves, hp])) hinvR k']

private theorem crossNodesAtDepth_all_gt {d : ℕ} {j : Fin d} {cut : ℤ} {t : KdTree d}
    (ht : ∀ p ∈ kdLeaves t, cut < p j) (hinv : KdBBoxInvariant t) (k : ℕ) :
    crossNodesAtDepth j cut t k = 0 := by
  induction t generalizing k with
  | empty => simp [crossNodesAtDepth]
  | leaf _ => simp [crossNodesAtDepth]
  | node _ _ bbox l r ihl ihr =>
    rcases hinv with ⟨_, _, _, _, htight, hinvL, hinvR⟩
    cases k with
    | zero =>
      simp only [crossNodesAtDepth, ite_eq_right_iff, and_imp]
      intro hle _
      exfalso
      rcases (htight j).1 with ⟨p, hp, hpeq⟩
      have hp' : p ∈ kdLeaves l ++ kdLeaves r := by simpa [kdLeaves] using hp
      have hpgt := ht p (by simpa [kdLeaves] using hp')
      omega
    | succ k' =>
      simp only [crossNodesAtDepth]
      rw [ihl (fun p hp => ht p (by simp [kdLeaves, hp])) hinvL k',
          ihr (fun p hp => ht p (by simp [kdLeaves, hp])) hinvR k']

/-- Number of splits along coordinate `j` strictly above relative depth `k` starting from `depth`. -/
def splitsCount (d : ℕ) (j : Fin d) (depth k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => (depth + i) % d = j.val).card

private theorem splitsCount_le (d : ℕ) (j : Fin d) (depth k : ℕ) :
    splitsCount d j depth k ≤ k :=
  le_trans (Finset.card_filter_le _ _) (by simp)

private theorem splitsCount_succ (d : ℕ) (j : Fin d) (depth k : ℕ) :
    splitsCount d j depth (k + 1) =
      (if depth % d = j.val then 1 else 0) + splitsCount d j (depth + 1) k := by
  unfold splitsCount
  have hpart : (Finset.range (k + 1)).filter (fun i => (depth + i) % d = j.val) =
      (if depth % d = j.val then {0} else ∅) ∪
      ((Finset.range k).filter (fun i => (depth + 1 + i) % d = j.val)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    cases x with
    | zero =>
      split_ifs with h <;> simp [h]
    | succ y =>
      split_ifs with h <;> simp [Nat.add_assoc, Nat.add_comm 1 y]
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
  · split_ifs with h <;> simp
  · split_ifs with h <;> simp

/-- Key Lee–Wong depth bound: at relative depth `k`, at most `2^{k - splitsCount d j depth k}`
nodes in `kdBuild` cross any integer hyperplane cut `(j, cut)`. -/
theorem crossNodesAtDepth_le_pow (d : ℕ) (hd : 0 < d) (j : Fin d) (cut : ℤ)
    (pts : List (Point d)) (depth k : ℕ) :
    crossNodesAtDepth j cut (kdBuild d hd pts depth) k ≤ 2 ^ (k - splitsCount d j depth k) := by
  induction k generalizing pts depth with
  | zero =>
    simp only [splitsCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.sub_zero, pow_zero]
    cases kdBuild d hd pts depth <;> (simp [crossNodesAtDepth]; try split_ifs <;> decide)
  | succ k' ih =>
    cases pts with
    | nil => simp [kdBuild, crossNodesAtDepth]
    | cons p ps =>
      cases ps with
      | nil => simp [kdBuild, crossNodesAtDepth]
      | cons q rest =>
        set all := p :: q :: rest
        let ax : Fin d := ⟨depth % d, Nat.mod_lt depth hd⟩
        let sorted := axisSort ax all
        let mid := sorted.length / 2
        let leftPts := sorted.take mid
        let rightPts := sorted.drop mid
        have hpermS : sorted.Perm all := axisSort_perm ax all
        have hlenS : sorted.length = all.length := hpermS.length_eq
        have h2 : 2 ≤ sorted.length := by rw [hlenS]; simp [all]
        have hmid1 : 1 ≤ mid := by dsimp [mid]; omega
        have hmidLt : mid < sorted.length := Nat.div_lt_self (by omega) (by norm_num)
        have hneR : rightPts ≠ [] := by
          intro hr
          have : rightPts.length = 0 := by rw [hr]; rfl
          simp [rightPts] at this; omega
        obtain ⟨r0, rs, hrs⟩ := List.exists_cons_of_ne_nil hneR
        let sv := kdSplitVal ax rightPts
        have hsvEq : sv = r0 ax := by dsimp [sv]; rw [hrs]; rfl
        have hunfold := kdBuild_cons_cons d hd p q rest depth
        change kdBuild d hd all depth =
          .node ax sv (listBBox all)
            (kdBuild d hd leftPts (depth + 1)) (kdBuild d hd rightPts (depth + 1)) at hunfold
        rw [hunfold]
        simp only [crossNodesAtDepth]
        have ihl := ih leftPts (depth + 1)
        have ihr := ih rightPts (depth + 1)
        have hsp := splitsCount_succ d j depth k'
        have hsle := splitsCount_le d j (depth + 1) k'
        by_cases hax : depth % d = j.val
        · have haxEq : ax = j := by ext; exact hax
          rw [hsp, ite_eq_left hax]
          have hsubEq : k' + 1 - (1 + splitsCount d j (depth + 1) k') =
              k' - splitsCount d j (depth + 1) k' := by omega
          rw [hsubEq]
          have hpair := axisSort_pairwise ax all
          have hrmid : sorted[mid] = r0 := by
            have h0 : 0 < (sorted.drop mid).length := by
              rw [List.length_drop]; omega
            have hget0 : (sorted.drop mid)[0]'h0 = sorted[mid] := List.getElem_drop
            have hgetR : (sorted.drop mid)[0]'h0 = r0 := by simp [rightPts] at hrs; simp [hrs]
            exact hget0.symm.trans hgetR
          have hL_le : ∀ x ∈ kdLeaves (kdBuild d hd leftPts (depth + 1)), x j ≤ sv := by
            intro x hx
            have hx' : x ∈ leftPts := (kdBuild_leaves_and_size_aux d hd leftPts (depth + 1)).1.mem_iff.mp hx
            have hxIdx : ∃ idx : ℕ, ∃ hidx : idx < mid, sorted[idx]'(lt_trans hidx hmidLt) = x := by
              rw [List.mem_iff_getElem] at hx'
              rcases hx' with ⟨i, hi, rfl⟩
              have hiM : i < mid := by
                have hmin : leftPts.length = mid := by
                  dsimp [leftPts]; rw [List.length_take, Nat.min_eq_left (le_of_lt hmidLt)]
                omega
              exact ⟨i, hiM, by simp [leftPts]⟩
            rcases hxIdx with ⟨i, hi, rfl⟩
            have hle := (List.pairwise_iff_getElem.mp hpair) i mid (lt_trans hi hmidLt) hmidLt hi
            simp only [AxisLeProp] at hle
            rw [hrmid] at hle
            rw [← haxEq, hsvEq]; exact hle
          have hR_ge : ∀ x ∈ kdLeaves (kdBuild d hd rightPts (depth + 1)), sv ≤ x j := by
            intro x hx
            have hx' : x ∈ rightPts := (kdBuild_leaves_and_size_aux d hd rightPts (depth + 1)).1.mem_iff.mp hx
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx'
            have hidxS : mid + idx < sorted.length := by
              dsimp [rightPts] at hidx; rw [List.length_drop] at hidx; omega
            rcases Nat.eq_zero_or_pos idx with h0 | hpos
            · subst h0
              simp only [rightPts, List.getElem_drop]
              have h0' : sorted[mid + 0] = sorted[mid] := rfl
              rw [h0', hrmid, ← haxEq, hsvEq]
            · have hle := (List.pairwise_iff_getElem.mp hpair) mid (mid + idx) hmidLt hidxS
                (by omega)
              simp only [AxisLeProp] at hle
              rw [hrmid] at hle
              simp only [rightPts, List.getElem_drop]
              rw [← haxEq, hsvEq]; exact hle
          by_cases hcut : sv ≤ cut
          · have hzeroL : crossNodesAtDepth j cut (kdBuild d hd leftPts (depth + 1)) k' = 0 :=
              crossNodesAtDepth_all_le (fun x hx => le_trans (hL_le x hx) hcut)
                (kdBuild_bbox_invariant d hd leftPts (depth + 1)) k'
            rw [hzeroL, zero_add]
            exact ihr
          · have hlt : cut < sv := lt_of_not_ge hcut
            have hzeroR : crossNodesAtDepth j cut (kdBuild d hd rightPts (depth + 1)) k' = 0 :=
              crossNodesAtDepth_all_gt (fun x hx => lt_of_lt_of_le hlt (hR_ge x hx))
                (kdBuild_bbox_invariant d hd rightPts (depth + 1)) k'
            rw [hzeroR, add_zero]
            exact ihl
        · rw [hsp, ite_eq_right hax, zero_add]
          have hsubEq : k' + 1 - splitsCount d j (depth + 1) k' =
              (k' - splitsCount d j (depth + 1) k') + 1 := by omega
          rw [hsubEq, pow_succ, Nat.mul_two]
          exact Nat.add_le_add ihl ihr

private theorem div_le_splitsCount_zero (d : ℕ) (j : Fin d) (k : ℕ) :
    k / d ≤ splitsCount d j 0 k := by
  unfold splitsCount
  let f : Fin (k / d) ↪ ℕ :=
    ⟨fun m => m.val * d + j.val, fun a b hab => by
      ext
      have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hdivA : (a.val * d + j.val) / d = a.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.isLt, zero_add]
      have hdivB : (b.val * d + j.val) / d = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.isLt, zero_add]
      have := congrArg (· / d) hab
      rwa [hdivA, hdivB] at this⟩
  have hsub : Finset.univ.map f ⊆ (Finset.range k).filter (fun i => (0 + i) % d = j.val) := by
    intro x hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨m, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hm : m.val + 1 ≤ k / d := m.isLt
      have hmul : (m.val + 1) * d ≤ (k / d) * d := Nat.mul_le_mul_right d hm
      have hkd : (k / d) * d ≤ k := Nat.div_mul_le_self k d
      have h1 : m.val * d + j.val < (m.val + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
      exact lt_of_lt_of_le h1 (le_trans hmul hkd)
    · rw [show f m = m.val * d + j.val from rfl, Nat.zero_add,
        Nat.mul_comm m.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  calc k / d = (Finset.univ : Finset (Fin (k / d))).card := by simp
    _ = (Finset.univ.map f).card := (Finset.card_map f).symm
    _ ≤ ((Finset.range k).filter (fun i => (0 + i) % d = j.val)).card :=
        Finset.card_le_card hsub

/-- **Multiplicity-Two Lemma (`crossExponent_card_le_two`):** For any `d ≥ 2`, at most two depths
`k` map to the same crossing exponent `k - ⌊k / d⌋ = E`. -/
theorem crossExponent_card_le_two (d H E : ℕ) (hd : 2 ≤ d) :
    ((Finset.range H).filter (fun k => k - k / d = E)).card ≤ 2 := by
  set S := (Finset.range H).filter (fun k => k - k / d = E)
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 2 ≤ (S.erase x).card := by
    rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
  have h1 : 1 ≤ ((S.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h1
  have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
  have hneXY : x ≠ y := (Finset.mem_erase.mp hy).1.symm
  have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hneXZ : x ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1.symm
  have hneYZ : y ≠ z := (Finset.mem_erase.mp hz).1.symm
  have hpairs : ∃ a ∈ S, ∃ c ∈ S, a + 2 ≤ c := by
    rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
    · rcases Nat.lt_trichotomy y z with hyz | rfl | hzy
      · exact ⟨x, hx, z, hzS, by omega⟩
      · exact False.elim (hneYZ rfl)
      · rcases Nat.lt_trichotomy x z with hxz | rfl | hzx
        · exact ⟨x, hx, y, hyS, by omega⟩
        · exact False.elim (hneXZ rfl)
        · exact ⟨z, hzS, y, hyS, by omega⟩
    · exact False.elim (hneXY rfl)
    · rcases Nat.lt_trichotomy x z with hxz | rfl | hzx
      · exact ⟨y, hyS, z, hzS, by omega⟩
      · exact False.elim (hneXZ rfl)
      · rcases Nat.lt_trichotomy y z with hyz | rfl | hzy
        · exact ⟨y, hyS, x, hx, by omega⟩
        · exact False.elim (hneYZ rfl)
        · exact ⟨z, hzS, x, hx, by omega⟩
  rcases hpairs with ⟨a, ha, c, hc, hac⟩
  have haE : a - a / d = E := (Finset.mem_filter.mp ha).2
  have hcE : c - c / d = E := (Finset.mem_filter.mp hc).2
  set q₁ := a / d; set r₁ := a % d
  set q₂ := c / d; set r₂ := c % d
  have haDiv : a = d * q₁ + r₁ := (Nat.div_add_mod a d).symm
  have hcDiv : c = d * q₂ + r₂ := (Nat.div_add_mod c d).symm
  have hr₁ : r₁ < d := Nat.mod_lt a (by omega)
  have hr₂ : r₂ < d := Nat.mod_lt c (by omega)
  have hE1 : (d - 1) * q₁ + r₁ = E := by
    have hq₁ : q₁ ≤ d * q₁ := Nat.le_mul_of_pos_left q₁ (by omega)
    have hsub₁ : (d - 1) * q₁ + q₁ = d * q₁ := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel hq₁]
    omega
  have hE2 : (d - 1) * q₂ + r₂ = E := by
    have hq₂ : q₂ ≤ d * q₂ := Nat.le_mul_of_pos_left q₂ (by omega)
    have hsub₂ : (d - 1) * q₂ + q₂ = d * q₂ := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel hq₂]
    omega
  have hqLe : q₁ ≤ q₂ := Nat.div_le_div_right (by omega)
  by_cases hqeq : q₁ = q₂
  · rw [hqeq] at hE1 haDiv
    have hr_eq : r₁ = r₂ := by omega
    omega
  · by_cases hq1 : q₂ = q₁ + 1
    · rw [hq1] at hE2 hcDiv
      have hmul1 : (d - 1) * (q₁ + 1) = (d - 1) * q₁ + (d - 1) := by ring
      rw [hmul1] at hE2
      have : d * (q₁ + 1) = d * q₁ + d := by ring
      omega
    · have hq2 : q₁ + 2 ≤ q₂ := by omega
      have hmul : (d - 1) * (q₁ + 2) ≤ (d - 1) * q₂ := Nat.mul_le_mul_left (d - 1) hq2
      have hmul2 : (d - 1) * (q₁ + 2) = (d - 1) * q₁ + 2 * (d - 1) := by ring
      omega

private theorem crossExponent_sum_le (d H : ℕ) (hd : 2 ≤ d) :
    0 < H →
    ∑ k ∈ Finset.range H, 2 ^ (k - k / d) ≤ 4 * 2 ^ ((H - 1) - (H - 1) / d) := by
  intro hpos
  set E_max := (H - 1) - (H - 1) / d
  have hmonoE : ∀ k ∈ Finset.range H, k - k / d ≤ E_max := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkLe : k ≤ H - 1 := by omega
    have hstep : ∀ x : ℕ, x - x / d ≤ (x + 1) - (x + 1) / d := by
      intro x
      have : (x + 1) / d ≤ x / d + 1 := by
        have h1 := Nat.div_le_div_right (c := d) (by omega : x + 1 ≤ x + d)
        rwa [Nat.add_div_right _ (by omega : 0 < d)] at h1
      omega
    have hgen : ∀ δ : ℕ, ∀ x, x - x / d ≤ (x + δ) - (x + δ) / d := by
      intro δ; induction δ with
      | zero => intro x; simp
      | succ δ ih => intro x; exact le_trans (ih x) (hstep (x + δ))
    have := hgen ((H - 1) - k) k
    rwa [Nat.add_sub_cancel' hkLe] at this
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range H) (t := Finset.range (E_max + 1))
    (g := fun k => k - k / d) (f := fun k => 2 ^ (k - k / d)) (fun k hk => by
      rw [Finset.mem_range]; exact Nat.lt_succ_of_le (hmonoE k hk))
  rw [← hfib]
  have hbucket : ∀ E ∈ Finset.range (E_max + 1),
      ∑ k ∈ (Finset.range H).filter (fun k => k - k / d = E), 2 ^ (k - k / d) ≤ 2 * 2 ^ E := by
    intro E _
    calc ∑ k ∈ (Finset.range H).filter (fun k => k - k / d = E), 2 ^ (k - k / d)
        = ∑ _k ∈ (Finset.range H).filter (fun k => k - k / d = E), 2 ^ E := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [(Finset.mem_filter.mp hk).2]
      _ = ((Finset.range H).filter (fun k => k - k / d = E)).card * 2 ^ E := by simp
      _ ≤ 2 * 2 ^ E := Nat.mul_le_mul_right _ (crossExponent_card_le_two d H E hd)
  calc ∑ E ∈ Finset.range (E_max + 1),
        ∑ k ∈ (Finset.range H).filter (fun k => k - k / d = E), 2 ^ (k - k / d)
      ≤ ∑ E ∈ Finset.range (E_max + 1), 2 * 2 ^ E := Finset.sum_le_sum hbucket
    _ = 2 * ∑ E ∈ Finset.range (E_max + 1), 2 ^ E := by rw [← Finset.mul_sum]
    _ = 2 * (2 ^ (E_max + 1) - 1) := by
        congr 1
        clear hfib hbucket hmonoE
        induction E_max with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring_nf; omega
    _ ≤ 4 * 2 ^ E_max := by rw [pow_succ]; omega

/-- **Bentley (`1975`) 1D `O(log n + k)` Range-Reporting Bound (`bentley75_1d_kdReport_work_log`):**
In `d = 1`, `kdReportWork` uses at most `6 * ⌈log₂ n⌉ + 2 * k + 1` steps. -/
theorem bentley75_1d_kdReport_work_log (pts : List (Point 1)) (q : OrthQuery 1) :
    let t := kdBuild 1 (by norm_num) pts 0
    kdReportWork t q ≤ 6 * Nat.clog 2 pts.length + 2 * (kdReport t q).length + 1 := by
  intro t
  have h1 : ∀ cut : ℤ, crossNodes ⟨0, by norm_num⟩ cut t ≤ Nat.clog 2 pts.length := by
    intro cut
    rw [crossNodes_eq_sum_of_depth _ _ _ (Nat.clog 2 pts.length) (kdBuild_height_le_clog 1 (by norm_num) pts 0)]
    calc ∑ k ∈ Finset.range (Nat.clog 2 pts.length), crossNodesAtDepth ⟨0, by norm_num⟩ cut t k
        ≤ ∑ k ∈ Finset.range (Nat.clog 2 pts.length), 2 ^ (k - splitsCount 1 ⟨0, by norm_num⟩ 0 k) :=
          Finset.sum_le_sum fun k _ => crossNodesAtDepth_le_pow 1 (by norm_num) _ cut pts 0 k
      _ ≤ ∑ _k ∈ Finset.range (Nat.clog 2 pts.length), 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdiv := div_le_splitsCount_zero 1 ⟨0, by norm_num⟩ k
          have hzero : k - splitsCount 1 ⟨0, by norm_num⟩ 0 k = 0 := by omega
          rw [hzero, pow_zero]
      _ = Nat.clog 2 pts.length := by simp
  have hcross : kdBoundaryCrossCount t q ≤ 2 * Nat.clog 2 pts.length := by
    have hgen : ∀ (u : KdTree 1), KdBBoxInvariant u →
        kdBoundaryCrossCount u q ≤
          (match (q ⟨0, by norm_num⟩).lo with | none => 0 | some a => crossNodes ⟨0, by norm_num⟩ (a - 1) u) +
          (match (q ⟨0, by norm_num⟩).hi with | none => 0 | some c => crossNodes ⟨0, by norm_num⟩ c u) := by
      intro u hu
      induction u with
      | empty => simp [kdBoundaryCrossCount]
      | leaf _ => simp [kdBoundaryCrossCount]
      | node ax sv bbox l r ihl ihr =>
        rcases hu with ⟨hval, _, _, _, _, hl, hr⟩
        by_cases hpr : (bbox.disjointQuery q || bbox.containedInQuery q) = true
        · simp [kdBoundaryCrossCount, hpr]
        · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hpr
          have hcut := bbox_nonDisjoint_nonContained_crossesCut bbox hval q hpr.1 hpr.2
          simp only [kdBoundaryCrossCount, hpr.1, hpr.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          have hihl := ihl hl
          have hihr := ihr hr
          rcases hcut with ⟨j, hcL | hcR⟩
          · have hj0 : j = ⟨0, by norm_num⟩ := Fin.eq_zero j
            subst hj0
            cases hlo : (q ⟨0, by norm_num⟩).lo with
            | none => simp only [hlo] at hcL
            | some a =>
              simp only [hlo, crossNodes, BBox.CrossesCut] at hcL hihl hihr ⊢
              rw [ite_eq_left hcL]
              cases hhi : (q ⟨0, by norm_num⟩).hi with
              | none => simp only [hhi] at hihl hihr ⊢; omega
              | some c => simp only [hhi] at hihl hihr ⊢; omega
          · have hj0 : j = ⟨0, by norm_num⟩ := Fin.eq_zero j
            subst hj0
            cases hhi : (q ⟨0, by norm_num⟩).hi with
            | none => simp only [hhi] at hcR
            | some c =>
              simp only [hhi, crossNodes, BBox.CrossesCut] at hcR hihl hihr ⊢
              rw [ite_eq_left hcR]
              cases hlo : (q ⟨0, by norm_num⟩).lo with
              | none => simp only [hlo] at hihl hihr ⊢; omega
              | some a => simp only [hlo] at hihl hihr ⊢; omega
    have h0 := hgen t (kdBuild_bbox_invariant 1 (by norm_num) pts 0)
    have hL : (match (q ⟨0, by norm_num⟩).lo with | none => 0 | some a => crossNodes ⟨0, by norm_num⟩ (a - 1) t) ≤
        Nat.clog 2 pts.length := by
      cases (q ⟨0, by norm_num⟩).lo with
      | none => simp
      | some a => exact h1 (a - 1)
    have hR : (match (q ⟨0, by norm_num⟩).hi with | none => 0 | some c => crossNodes ⟨0, by norm_num⟩ c t) ≤
        Nat.clog 2 pts.length := by
      cases (q ⟨0, by norm_num⟩).hi with
      | none => simp
      | some c => exact h1 c
    omega
  have hw := kdReportWork_le_crossing_and_output (kdBuild_bbox_invariant 1 (by norm_num) pts 0) q
  change kdReportWork t q ≤ 3 * kdBoundaryCrossCount t q + 2 * (kdReport t q).length + 1 at hw
  omega

/-- Single-cut Lee–Wong upper bound for `d ≥ 2`: at most `8 · n^{1 - 1/d}` nodes cross any cut. -/
theorem leeWong77_single_cut_upper (d : ℕ) (hd : 2 ≤ d) (j : Fin d) (cut : ℤ)
    (pts : List (Point d)) (hn : 1 ≤ pts.length) :
    (crossNodes j cut (kdBuild d (by omega) pts 0) : ℝ) ≤
      8 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hd0 : 0 < d := by omega
  by_cases hn1 : pts.length = 1
  · have hclog : Nat.clog 2 pts.length = 0 := by rw [hn1]; simp
    have hsum := crossNodes_eq_sum_of_depth j cut (kdBuild d hd0 pts 0) 0
      (by simpa [hclog] using kdBuild_height_le_clog d hd0 pts 0)
    simp only [Finset.range_zero, Finset.sum_empty] at hsum
    rw [hsum, Nat.cast_zero]
    positivity
  · have hn2 : 2 ≤ pts.length := by omega
    set H := Nat.clog 2 pts.length
    have hH : 0 < H := Nat.clog_pos (by norm_num) (by omega)
    have hsum := crossNodes_eq_sum_of_depth j cut (kdBuild d hd0 pts 0) H
      (kdBuild_height_le_clog d hd0 pts 0)
    have hnat1 : crossNodes j cut (kdBuild d hd0 pts 0) ≤
        ∑ k ∈ Finset.range H, 2 ^ (k - k / d) := by
      rw [hsum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := crossNodesAtDepth_le_pow d hd0 j cut pts 0 k
      have hdiv := div_le_splitsCount_zero d j k
      exact le_trans hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hnat2 := le_trans hnat1 (crossExponent_sum_le d H hd hH)
    set E := (H - 1) - (H - 1) / d
    have hpow_lt : 2 ^ (H - 1) < pts.length := by
      simpa [H, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (by norm_num) hn2
    have h2H_lt : 2 ^ H < 2 * pts.length := by
      have hH_eq : H = (H - 1) + 1 := by omega
      calc 2 ^ H = 2 ^ ((H - 1) + 1) := congrArg (2 ^ ·) hH_eq
        _ = 2 * 2 ^ (H - 1) := by ring
        _ < 2 * pts.length := by omega
    have hdE : d * E ≤ (d - 1) * H := by
      have hdiv := Nat.div_add_mod (H - 1) d
      set q := (H - 1) / d
      set r := (H - 1) % d
      have hr : r ≤ d - 1 := by
        have := Nat.mod_lt (H - 1) hd0
        omega
      have hqle : q ≤ d * q := Nat.le_mul_of_pos_left q hd0
      have hdq : (d - 1) * q + q = d * q := by rw [Nat.sub_one_mul, Nat.sub_add_cancel hqle]
      have hEeq : E = (d - 1) * q + r := by
        dsimp [E]; omega
      set d1 := d - 1
      have hd_succ : d = d1 + 1 := by omega
      have hH_eq : H = (d1 + 1) * q + r + 1 := by rw [← hd_succ]; omega
      calc d * E = (d1 + 1) * (d1 * q + r) := by rw [hd_succ, hEeq]
        _ = d1 * ((d1 + 1) * q + r) + r := by ring
        _ ≤ d1 * ((d1 + 1) * q + r) + d1 := Nat.add_le_add_left hr _
        _ = d1 * ((d1 + 1) * q + r + 1) := by ring
        _ = (d - 1) * H := by rw [← hH_eq]
    have hpow_nat : (2 ^ E) ^ d ≤ (2 * pts.length) ^ (d - 1) := by
      calc (2 ^ E) ^ d = 2 ^ (d * E) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ ((d - 1) * H) := Nat.pow_le_pow_right (by norm_num) hdE
        _ = (2 ^ H) ^ (d - 1) := by rw [← pow_mul, mul_comm]
        _ ≤ (2 * pts.length) ^ (d - 1) := Nat.pow_le_pow_left (le_of_lt h2H_lt) (d - 1)
    have hreal_pow : ((2 ^ E : ℕ) : ℝ) ^ (d : ℝ) ≤ (2 * (pts.length : ℝ)) ^ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hreal_root : ((2 ^ E : ℕ) : ℝ) ≤ 2 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have hr1 := Real.rpow_le_rpow (by positivity) hreal_pow (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hdpos), Real.rpow_one] at hr1
      have hfrac : ((d - 1 : ℕ) : ℝ) * (1 / (d : ℝ)) = 1 - 1 / (d : ℝ) := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        field_simp
      rw [← Real.rpow_mul (by positivity), hfrac] at hr1
      have h2exp : (2 : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : 0 ≤ 1 / (d : ℝ) := by positivity
                linarith)
          _ = 2 := by simp
      calc ((2 ^ E : ℕ) : ℝ) ≤ (2 * (pts.length : ℝ)) ^ (1 - 1 / (d : ℝ)) := hr1
        _ = (2 : ℝ) ^ (1 - 1 / (d : ℝ)) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
            gcongr
    calc (crossNodes j cut (kdBuild d hd0 pts 0) : ℝ)
        ≤ ((4 * 2 ^ E : ℕ) : ℝ) := by exact_mod_cast hnat2
      _ = 4 * ((2 ^ E : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 4 * (2 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ))) := by gcongr
      _ = 8 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring

/-- **Lee–Wong (`1977`) Exact Orthogonal Range-Query Upper Bound (`leeWong77_kdReport_work_upper`):**
For every `d ≥ 2`, `n ≥ 1` points, and arbitrary orthogonal box/partial-match query `q`,
`kdReportWork ≤ 48 · d · n^{1 - 1/d} + 2 · k + 1` (`doi:10.1007/bf00263763`). -/
theorem leeWong77_kdReport_work_upper (d : ℕ) (hd : 2 ≤ d) (pts : List (Point d)) (hn : 1 ≤ pts.length)
    (q : OrthQuery d) :
    let t := kdBuild d (by omega) pts 0
    (kdReportWork t q : ℝ) ≤ 48 * (d : ℝ) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) +
      2 * ((kdReport t q).length : ℝ) + 1 := by
  intro t
  have hd0 : 0 < d := by omega
  have hgen : ∀ (u : KdTree d), KdBBoxInvariant u →
      kdBoundaryCrossCount u q ≤ ∑ j : Fin d,
        ((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) u) +
         (match (q j).hi with | none => 0 | some c => crossNodes j c u)) := by
    intro u hu
    induction u with
    | empty => simp [kdBoundaryCrossCount]
    | leaf _ => simp [kdBoundaryCrossCount]
    | node ax sv bbox l r ihl ihr =>
      rcases hu with ⟨hval, _, _, _, _, hl, hr⟩
      by_cases hpr : (bbox.disjointQuery q || bbox.containedInQuery q) = true
      · simp [kdBoundaryCrossCount, hpr]
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hpr
        have hcut := bbox_nonDisjoint_nonContained_crossesCut bbox hval q hpr.1 hpr.2
        simp only [kdBoundaryCrossCount, hpr.1, hpr.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have hihl := ihl hl
        have hihr := ihr hr
        have hsum_node :
            ∑ j : Fin d,
              ((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) (.node ax sv bbox l r)) +
               (match (q j).hi with | none => 0 | some c => crossNodes j c (.node ax sv bbox l r))) =
            (∑ j : Fin d,
              ((match (q j).lo with | none => 0 | some a => if bbox.lo j ≤ a - 1 ∧ a - 1 < bbox.hi j then 1 else 0) +
               (match (q j).hi with | none => 0 | some c => if bbox.lo j ≤ c ∧ c < bbox.hi j then 1 else 0))) +
            (∑ j : Fin d,
              ((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) l) +
               (match (q j).hi with | none => 0 | some c => crossNodes j c l))) +
            (∑ j : Fin d,
              ((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) r) +
               (match (q j).hi with | none => 0 | some c => crossNodes j c r))) := by
          simp only [crossNodes]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (q j).lo <;> cases (q j).hi <;> (simp; try omega)
        have hone : 1 ≤ ∑ j : Fin d,
            ((match (q j).lo with | none => 0 | some a => if bbox.lo j ≤ a - 1 ∧ a - 1 < bbox.hi j then 1 else 0) +
             (match (q j).hi with | none => 0 | some c => if bbox.lo j ≤ c ∧ c < bbox.hi j then 1 else 0)) := by
          rcases hcut with ⟨j₀, hcL | hcR⟩
          · refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
              (match (q j).lo with | none => 0 | some a => if bbox.lo j ≤ a - 1 ∧ a - 1 < bbox.hi j then 1 else 0) +
              (match (q j).hi with | none => 0 | some c => if bbox.lo j ≤ c ∧ c < bbox.hi j then 1 else 0))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
            cases hlo : (q j₀).lo with
            | none => simp [hlo] at hcL
            | some a => simp [hlo, BBox.CrossesCut] at hcL ⊢; rw [ite_eq_left hcL]; omega
          · refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
              (match (q j).lo with | none => 0 | some a => if bbox.lo j ≤ a - 1 ∧ a - 1 < bbox.hi j then 1 else 0) +
              (match (q j).hi with | none => 0 | some c => if bbox.lo j ≤ c ∧ c < bbox.hi j then 1 else 0))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
            cases hhi : (q j₀).hi with
            | none => simp [hhi] at hcR
            | some c => simp [hhi, BBox.CrossesCut] at hcR ⊢; rw [ite_eq_left hcR]; omega
        omega
  have hcb := hgen t (kdBuild_bbox_invariant d hd0 pts 0)
  have hreal_cb : (kdBoundaryCrossCount t q : ℝ) ≤
      16 * (d : ℝ) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hterm : ∀ j : Fin d,
        (((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) t) +
          (match (q j).hi with | none => 0 | some c => crossNodes j c t) : ℕ) : ℝ) ≤
          16 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      intro j
      push_cast
      have hL : ((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) t : ℕ) : ℝ) ≤
          8 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        cases (q j).lo with
        | none => simp; positivity
        | some a => exact leeWong77_single_cut_upper d hd j (a - 1) pts hn
      have hR : ((match (q j).hi with | none => 0 | some c => crossNodes j c t : ℕ) : ℝ) ≤
          8 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        cases (q j).hi with
        | none => simp; positivity
        | some c => exact leeWong77_single_cut_upper d hd j c pts hn
      linarith
    have hsumR : ((∑ j : Fin d, ((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) t) +
        (match (q j).hi with | none => 0 | some c => crossNodes j c t)) : ℕ) : ℝ) ≤
        16 * (d : ℝ) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      rw [Nat.cast_sum]
      calc ∑ j : Fin d, (((match (q j).lo with | none => 0 | some a => crossNodes j (a - 1) t) +
            (match (q j).hi with | none => 0 | some c => crossNodes j c t) : ℕ) : ℝ)
          ≤ ∑ _j : Fin d, 16 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (d : ℝ) * (16 * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ))) := by simp
        _ = 16 * (d : ℝ) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by ring
    exact le_trans (by exact_mod_cast hcb) hsumR
  have hw := kdReportWork_le_crossing_and_output (kdBuild_bbox_invariant d hd0 pts 0) q
  have hwR : (kdReportWork t q : ℝ) ≤ 3 * (kdBoundaryCrossCount t q : ℝ) +
      2 * ((kdReport t q).length : ℝ) + 1 := by exact_mod_cast hw
  linarith

/-! ## Section 4: Lee–Wong (`1977`) Tight Lower Bounds (`Ω(n^{1 - 1/d} + k)` & `Ω(n^{1 - s/d})`) -/

/-- Base-`2^m` integer bijection encoding a `d`-tuple of grid coordinates in `{0, ..., 2^m - 1}^d`. -/
def tupleId (d m : ℕ) (g : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, g j * (2 ^ m) ^ j.val

private theorem tupleId_lt {d m : ℕ} {g : Fin d → ℕ} (hg : ∀ j, g j < 2 ^ m) :
    tupleId d m g < (2 ^ m) ^ d := by
  induction d with
  | zero => simp [tupleId]
  | succ d' ih =>
    unfold tupleId
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun j => hg j.castSucc)
    have hlast : g (Fin.last d') < 2 ^ m := hg (Fin.last d')
    have heq : ∑ i : Fin d', g i.castSucc * (2 ^ m) ^ i.castSucc.val =
        tupleId d' m (fun i => g i.castSucc) := rfl
    rw [heq]
    have hpow : (2 ^ m) ^ (d' + 1) = (2 ^ m) ^ d' * 2 ^ m := pow_succ (2 ^ m) d'
    have hlastLe : g (Fin.last d') + 1 ≤ 2 ^ m := hlast
    calc tupleId d' m (fun i => g i.castSucc) + g (Fin.last d') * (2 ^ m) ^ d'
        < (2 ^ m) ^ d' + g (Fin.last d') * (2 ^ m) ^ d' := by omega
      _ = (g (Fin.last d') + 1) * (2 ^ m) ^ d' := by ring
      _ ≤ 2 ^ m * (2 ^ m) ^ d' := Nat.mul_le_mul_right _ hlastLe
      _ = (2 ^ m) ^ (d' + 1) := by rw [hpow, mul_comm]

private theorem tupleId_injective {d m : ℕ} {g₁ g₂ : Fin d → ℕ}
    (h₁ : ∀ j, g₁ j < 2 ^ m) (h₂ : ∀ j, g₂ j < 2 ^ m)
    (heq : tupleId d m g₁ = tupleId d m g₂) : g₁ = g₂ := by
  induction d with
  | zero => funext j; exact Fin.elim0 j
  | succ d' ih =>
    unfold tupleId at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have hs₁ : tupleId d' m (fun i => g₁ i.castSucc) < (2 ^ m) ^ d' :=
      tupleId_lt (fun i => h₁ i.castSucc)
    have hs₂ : tupleId d' m (fun i => g₂ i.castSucc) < (2 ^ m) ^ d' :=
      tupleId_lt (fun i => h₂ i.castSucc)
    have hdiv1 : (tupleId d' m (fun i => g₁ i.castSucc) +
        g₁ (Fin.last d') * (2 ^ m) ^ d') / (2 ^ m) ^ d' = g₁ (Fin.last d') := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs₁, zero_add]
    have hdiv2 : (tupleId d' m (fun i => g₂ i.castSucc) +
        g₂ (Fin.last d') * (2 ^ m) ^ d') / (2 ^ m) ^ d' = g₂ (Fin.last d') := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs₂, zero_add]
    have hlast : g₁ (Fin.last d') = g₂ (Fin.last d') := by
      have heq' : (tupleId d' m fun i => g₁ i.castSucc) + g₁ (Fin.last d') * (2 ^ m) ^ d' =
          (tupleId d' m fun i => g₂ i.castSucc) + g₂ (Fin.last d') * (2 ^ m) ^ d' := by
        simpa [tupleId] using heq
      have := congrArg (· / (2 ^ m) ^ d') heq'
      rwa [hdiv1, hdiv2] at this
    have hpre : tupleId d' m (fun i => g₁ i.castSucc) =
        tupleId d' m (fun i => g₂ i.castSucc) := by
      have : (Fin.last d').val = d' := rfl
      rw [this, hlast] at heq
      exact Nat.add_right_cancel heq
    have hprefix := ih (fun i => h₁ i.castSucc) (fun i => h₂ i.castSucc) hpre
    funext j
    refine Fin.lastCases hlast (fun i => ?_) j
    exact congrFun hprefix i

/-- Explicit perturbed grid point in `ℝ^d` encoding `g ∈ {0, ..., 2^m - 1}^d` with strictly
distinct integer coordinates along every axis, mapping `g_j = 0` strictly below `0` and `g_j ≥ 1`
strictly above `0`. -/
def advGridPoint (d m : ℕ) (g : Fin d → ℕ) : Point d :=
  fun ax =>
    let B : ℤ := (2 ^ (d * m) : ℕ)
    let id : ℤ := (tupleId d m g : ℤ)
    if g ax = 0 then id - B else (g ax : ℤ) * B + id

/-- Cartesian product list of integer tuples in `∏_{j=0}^{d-1} [lo j, lo j + 2^(exp j))`. -/
def boxTuples : (d : ℕ) → (Fin d → ℕ) → (Fin d → ℕ) → List (Fin d → ℕ)
  | 0, _, _ => [Fin.elim0]
  | d' + 1, lo, len =>
    (boxTuples d' (fun i => lo i.castSucc) (fun i => len i.castSucc)).flatMap fun tail =>
      (List.range (len (Fin.last d'))).map fun v =>
        Fin.snoc tail (lo (Fin.last d') + v)

private theorem mem_boxTuples_iff {d : ℕ} {lo len : Fin d → ℕ} {g : Fin d → ℕ} :
    g ∈ boxTuples d lo len ↔ ∀ j : Fin d, lo j ≤ g j ∧ g j < lo j + len j := by
  induction d with
  | zero =>
    simp only [boxTuples, List.mem_singleton]
    constructor
    · rintro rfl j; exact Fin.elim0 j
    · intro _; funext j; exact Fin.elim0 j
  | succ d' ih =>
    simp only [boxTuples, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨tail, htail, v, hv, rfl⟩ j
      have ht := ih.mp htail
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp; omega
      · simpa using ht i
    · intro hg
      refine ⟨fun i => g i.castSucc, ih.mpr (fun i => hg i.castSucc),
        g (Fin.last d') - lo (Fin.last d'), ?_, ?_⟩
      · have hlast := hg (Fin.last d')
        omega
      · funext j
        refine Fin.lastCases ?_ (fun i => by simp) j
        have hlast := hg (Fin.last d')
        simp; omega

private theorem boxTuples_nodup {d : ℕ} (lo len : Fin d → ℕ) : (boxTuples d lo len).Nodup := by
  induction d with
  | zero => simp [boxTuples]
  | succ d' ih =>
    unfold boxTuples
    rw [List.nodup_flatMap]
    refine ⟨fun tail _ => ?_, ?_⟩
    · exact List.Nodup.map (fun v₁ v₂ hv => by
        have := congrArg (fun f => f (Fin.last d')) hv
        simp only [Fin.snoc_last] at this
        omega) List.nodup_range
    · exact (ih (fun i => lo i.castSucc) (fun i => len i.castSucc)).imp fun {t₁ t₂} hne => by
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        rintro x hx₁ _ hx₂ rfl
        simp only [List.mem_map, List.mem_range] at hx₁ hx₂
        rcases hx₁ with ⟨v₁, _, h₁⟩
        rcases hx₂ with ⟨v₂, _, h₂⟩
        have ht : t₁ = t₂ := by
          funext j
          have := congrArg (fun f => f j.castSucc) (h₁.trans h₂.symm)
          simpa [Fin.snoc_castSucc] using this
        exact hne ht

private lemma perm_filter_append_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p x = true
    · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x
    · have hf : p x = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm

private theorem boxTuples_length {d : ℕ} (lo len : Fin d → ℕ) :
    (boxTuples d lo len).length = ∏ j : Fin d, len j := by
  induction d with
  | zero => simp [boxTuples]
  | succ d' ih =>
    simp [boxTuples, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul, ih, Fin.prod_univ_castSucc]

private theorem advGridPoint_strict_mono_and_nodup {d m : ℕ} {g₁ g₂ : Fin d → ℕ}
    (h₁ : ∀ j, g₁ j < 2 ^ m) (h₂ : ∀ j, g₂ j < 2 ^ m) (ax : Fin d) :
    (g₁ ax < g₂ ax → advGridPoint d m g₁ ax < advGridPoint d m g₂ ax) ∧
    (advGridPoint d m g₁ ax = advGridPoint d m g₂ ax → g₁ = g₂) := by
  have hid₁ : tupleId d m g₁ < 2 ^ (d * m) := by
    simpa [pow_mul'] using tupleId_lt h₁
  have hid₂ : tupleId d m g₂ < 2 ^ (d * m) := by
    simpa [pow_mul'] using tupleId_lt h₂
  have hBpos : (0 : ℤ) ≤ (2 ^ (d * m) : ℕ) := by positivity
  constructor
  · intro hlt
    simp only [advGridPoint]
    split_ifs with hz₁ hz₂ hz₂
    · omega
    · have hge1 : (1 : ℤ) ≤ (g₂ ax : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz₂
      have hmul : (2 ^ (d * m) : ℕ) ≤ (g₂ ax : ℤ) * (2 ^ (d * m) : ℕ) := by nlinarith
      have h1' : (tupleId d m g₁ : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hid₁
      have h2' : (0 : ℤ) ≤ (tupleId d m g₂ : ℤ) := by positivity
      linarith
    · omega
    · have hidLt : (tupleId d m g₁ : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hid₁
      have hnonneg : (0 : ℤ) ≤ (tupleId d m g₂ : ℤ) := by positivity
      have hgmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (g₁ ax : ℤ) + 1 ≤ g₂ ax) hBpos
      linarith
  · intro heq
    have hge : ¬ (g₁ ax < g₂ ax) ∧ ¬ (g₂ ax < g₁ ax) := by
      constructor
      · intro hlt
        simp only [advGridPoint] at heq
        split_ifs at heq with hz₁ hz₂ hz₂
        · omega
        · have hge1 : (1 : ℤ) ≤ (g₂ ax : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz₂
          have hmul : (2 ^ (d * m) : ℕ) ≤ (g₂ ax : ℤ) * (2 ^ (d * m) : ℕ) := by nlinarith
          have h1' : (tupleId d m g₁ : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hid₁
          have h2' : (0 : ℤ) ≤ (tupleId d m g₂ : ℤ) := by positivity
          linarith
        · omega
        · have hid₁' : (tupleId d m g₁ : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hid₁
          have hnonneg₂ : (0 : ℤ) ≤ (tupleId d m g₂ : ℤ) := by positivity
          have hgmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (g₁ ax : ℤ) + 1 ≤ g₂ ax) hBpos
          linarith
      · intro hlt
        simp only [advGridPoint] at heq
        split_ifs at heq with hz₁ hz₂ hz₂
        · omega
        · omega
        · have hge1 : (1 : ℤ) ≤ (g₁ ax : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz₁
          have hmul : (2 ^ (d * m) : ℕ) ≤ (g₁ ax : ℤ) * (2 ^ (d * m) : ℕ) := by nlinarith
          have h2' : (tupleId d m g₂ : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hid₂
          have h1' : (0 : ℤ) ≤ (tupleId d m g₁ : ℤ) := by positivity
          linarith
        · have hid₂' : (tupleId d m g₂ : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hid₂
          have hnonneg₁ : (0 : ℤ) ≤ (tupleId d m g₁ : ℤ) := by positivity
          have hgmul := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (g₂ ax : ℤ) + 1 ≤ g₁ ax) hBpos
          linarith
    have haxEq : g₁ ax = g₂ ax := by omega
    have hidEq : tupleId d m g₁ = tupleId d m g₂ := by
      simp only [advGridPoint, haxEq] at heq
      split_ifs at heq <;> omega
    exact tupleId_injective h₁ h₂ hidEq

/-- The full `2^{dm}` adversarial grid satisfies `AxisDistinct` on every axis. -/
theorem advGrid_axisDistinct (d m : ℕ) :
    AxisDistinct ((boxTuples d (fun _ => 0) (fun _ => 2 ^ m)).map (advGridPoint d m)) := by
  intro ax
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (boxTuples_nodup _ _)
  intro g₁ hg₁ g₂ hg₂ heq
  have hb₁ : ∀ j, g₁ j < 2 ^ m := fun j => by
    have := (mem_boxTuples_iff.mp hg₁ j).2
    simpa using this
  have hb₂ : ∀ j, g₂ j < 2 ^ m := fun j => by
    have := (mem_boxTuples_iff.mp hg₂ j).2
    simpa using this
  exact (advGridPoint_strict_mono_and_nodup hb₁ hb₂ ax).2 heq

/-- General sorted-partition list lemma: if `pts` is a permutation of `L ++ R` of equal sizes with
every `L`-element strictly below every `R`-element along axis `ax`, then `take mid` and `drop mid`
of `axisSort ax pts` are permutations of `L` and `R`. -/
theorem sorted_half_perm_of_separated {d : ℕ} (ax : Fin d) (pts L R : List (Point d))
    (hperm : pts.Perm (L ++ R)) (heqLen : L.length = R.length) (_hneR : R ≠ [])
    (hsep : ∀ x ∈ L, ∀ y ∈ R, x ax < y ax) :
    let sorted := axisSort ax pts
    let mid := sorted.length / 2
    (sorted.take mid).Perm L ∧ (sorted.drop mid).Perm R := by
  intro sorted mid
  have hSperm : sorted.Perm (L ++ R) := (axisSort_perm ax pts).trans hperm
  have hmid : mid = L.length := by
    have := hSperm.length_eq
    simp only [List.length_append] at this
    omega
  let isLeft : Point d → Bool := fun x => R.all fun y => decide (x ax < y ax)
  have hfilterL : L.filter isLeft = L := by
    rw [List.filter_eq_self]
    intro x hx
    simp only [isLeft, List.all_eq_true, decide_eq_true_eq]
    exact fun y hy => hsep x hx y hy
  have hfilterR : R.filter isLeft = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    simp only [isLeft, Bool.not_eq_true, List.all_eq_false, decide_eq_true_eq, not_lt]
    exact ⟨y, hy, le_rfl⟩
  have hcount : (sorted.filter isLeft).length = L.length := by
    rw [(hSperm.filter isLeft).length_eq, List.filter_append, hfilterL, hfilterR,
      List.append_nil]
  have hpair := axisSort_pairwise ax pts
  have hallTake : ∀ x ∈ sorted.take mid, isLeft x = true := by
    by_contra hbad
    push Not at hbad
    rcases hbad with ⟨b, hbMem, hbFalse⟩
    have hbFalse' : isLeft b = false := Bool.eq_false_iff.mpr hbFalse
    obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hbMem
    have hmidLe : mid ≤ sorted.length := Nat.div_le_self _ _
    have hlenT : (sorted.take mid).length = L.length := by
      rw [List.length_take, Nat.min_eq_left hmidLe, hmid]
    have hiM : i < L.length := by rw [← hlenT]; exact hi
    have htakeLt : ((sorted.take mid).filter isLeft).length < L.length := by
      have hfx : isLeft ((sorted.take mid)[i]'hi) = false := by rw [hbi]; exact hbFalse'
      have hdrop : (sorted.take mid).drop i = (sorted.take mid)[i] ::
          (sorted.take mid).drop (i + 1) := List.drop_eq_getElem_cons hi
      have her : (sorted.take mid).eraseIdx i = (sorted.take mid).take i ++
          (sorted.take mid).drop (i + 1) := List.eraseIdx_eq_take_drop_succ _ i
      have hlenE : ((sorted.take mid).eraseIdx i).length = (sorted.take mid).length - 1 :=
        List.length_eraseIdx_of_lt hi
      have hsub : ((sorted.take mid).filter isLeft).length ≤
          ((sorted.take mid).eraseIdx i).length := by
        calc ((sorted.take mid).filter isLeft).length
            = (((sorted.take mid).take i ++ (sorted.take mid).drop i).filter isLeft).length := by
              rw [List.take_append_drop]
          _ = (((sorted.take mid).eraseIdx i).filter isLeft).length := by
              rw [her, List.filter_append, List.filter_append, hdrop, List.filter_cons,
                ite_eq_right (by rw [hfx]; simp)]
          _ ≤ ((sorted.take mid).eraseIdx i).length := List.length_filter_le isLeft _
      omega
    have hexDrop : ∃ a ∈ sorted.drop mid, isLeft a = true := by
      by_contra hnone
      push Not at hnone
      have hdropNil : (sorted.drop mid).filter isLeft = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => hnone x hx)
      have hsplit : sorted = sorted.take mid ++ sorted.drop mid :=
        (List.take_append_drop mid sorted).symm
      have hsum : (sorted.filter isLeft).length = ((sorted.take mid).filter isLeft).length := by
        conv_lhs => rw [hsplit, List.filter_append, hdropNil, List.append_nil]
      omega
    rcases hexDrop with ⟨a, haMem, haTrue⟩
    obtain ⟨j, hj, haj⟩ := List.mem_iff_getElem.mp haMem
    rw [List.length_drop, hmid] at hj
    have hsortedLen : sorted.length = 2 * L.length := by
      have := hSperm.length_eq; simp [List.length_append, heqLen] at this; omega
    have hiS : i < sorted.length := by omega
    have hjS : mid + j < sorted.length := by omega
    have hij : i < mid + j := by omega
    have hle := (List.pairwise_iff_getElem.mp hpair) i (mid + j) hiS hjS hij
    simp only [AxisLeProp] at hle
    have haEq : sorted[mid + j] = a := by
      have htmp : (sorted.drop mid)[j]'(by rw [List.length_drop, hmid]; exact hj) = sorted[mid + j] :=
        List.getElem_drop
      exact htmp.symm.trans haj
    have hbEq : sorted[i] = b := by
      have htmp : (sorted.take mid)[i]'hi = sorted[i] := List.getElem_take
      exact htmp.symm.trans hbi
    have haLR : sorted[mid + j] ∈ L ++ R := hSperm.mem_iff.mp (List.getElem_mem hjS)
    have hbLR : sorted[i] ∈ L ++ R := hSperm.mem_iff.mp (List.getElem_mem hiS)
    have haL : sorted[mid + j] ∈ L := by
      simp only [List.mem_append] at haLR
      rcases haLR with haL | haR
      · exact haL
      · exfalso
        have hfalse : isLeft (sorted[mid + j]) = false := by
          simp only [isLeft, List.all_eq_false, decide_eq_true_eq, not_lt]
          exact ⟨sorted[mid + j], haR, le_rfl⟩
        rw [haEq, haTrue] at hfalse
        contradiction
    have hbR : sorted[i] ∈ R := by
      simp only [List.mem_append] at hbLR
      rcases hbLR with hbL | hbR
      · exfalso
        have htrue : isLeft (sorted[i]) = true := by
          simp only [isLeft, List.all_eq_true, decide_eq_true_eq]
          exact fun y hy => hsep _ hbL y hy
        rw [hbEq, hbFalse'] at htrue
        contradiction
      · exact hbR
    have hlt := hsep _ haL _ hbR
    dsimp only [sorted] at hlt
    omega
  have hallDrop : ∀ x ∈ sorted.drop mid, isLeft x = false := by
    by_contra hbad
    push Not at hbad
    rcases hbad with ⟨a, haMem, haNotFalse⟩
    have haTrue : isLeft a = true := by
      cases hval : isLeft a
      · exact False.elim (haNotFalse hval)
      · rfl
    have hmidLe : mid ≤ sorted.length := Nat.div_le_self _ _
    have hlenT : (sorted.take mid).length = L.length := by
      rw [List.length_take, Nat.min_eq_left hmidLe, hmid]
    have hfilterTake : (sorted.take mid).filter isLeft = sorted.take mid :=
      List.filter_eq_self.mpr hallTake
    have hfilterDropGe : 1 ≤ ((sorted.drop mid).filter isLeft).length := by
      have : a ∈ (sorted.drop mid).filter isLeft := List.mem_filter.mpr ⟨haMem, haTrue⟩
      exact List.length_pos_of_mem this
    have hsplit : sorted = sorted.take mid ++ sorted.drop mid :=
      (List.take_append_drop mid sorted).symm
    have htot : (sorted.filter isLeft).length =
        ((sorted.take mid).filter isLeft).length + ((sorted.drop mid).filter isLeft).length := by
      conv_lhs => rw [hsplit, List.filter_append, List.length_append]
    rw [hfilterTake, hlenT, hcount] at htot
    omega
  have hTake : sorted.take mid = sorted.filter isLeft := by
    have hsplit : sorted = sorted.take mid ++ sorted.drop mid :=
      (List.take_append_drop mid sorted).symm
    conv_rhs => rw [hsplit, List.filter_append,
      List.filter_eq_self.mpr hallTake,
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [hallDrop x hx]),
      List.append_nil]
  have hDrop : sorted.drop mid = sorted.filter (fun x => !isLeft x) := by
    have hsplit : sorted = sorted.take mid ++ sorted.drop mid :=
      (List.take_append_drop mid sorted).symm
    conv_rhs => rw [hsplit, List.filter_append,
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [hallTake x hx]),
      List.nil_append,
      List.filter_eq_self.mpr (fun x hx => by simp [hallDrop x hx])]
  constructor
  · rw [hTake]
    simpa [List.filter_append, hfilterL, hfilterR] using hSperm.filter isLeft
  · rw [hDrop]
    have hLnot : L.filter (fun x => !isLeft x) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by
        have := List.mem_filter.mp (by rw [hfilterL]; exact hx)
        simp [this.2]
    have hRnot : R.filter (fun x => !isLeft x) = R :=
      List.filter_eq_self.mpr fun x hx => by
        have hnil : x ∈ R.filter isLeft → False := by rw [hfilterR]; simp
        have hxF : isLeft x = false := by
          by_contra ht
          simp only [Bool.not_eq_false] at ht
          exact hnil (List.mem_filter.mpr ⟨hx, ht⟩)
        simp [hxF]
    simpa [List.filter_append, hLnot, hRnot] using hSperm.filter (fun x => !isLeft x)

/-- Potential charging internal splitting on `s` specified axes `[d - s, d)` against the `d - s`
wildcard axes `[0, d - s)`. -/
private def partialMatchPotential (d s : ℕ) (exp : Fin d → ℕ) : ℕ :=
  if ∀ j : Fin d, d - s ≤ j.val → 1 ≤ exp j then
    2 ^ (∑ j : Fin d with j.val < d - s, exp j)
  else 0

private lemma finset_sum_update_sub_one {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (f : Fin d → ℕ) (ax : Fin d) (hP : P ax) (hpos : 1 ≤ f ax) :
    (∑ j : Fin d with P j, (if j = ax then f ax - 1 else f j)) + 1 =
      ∑ j : Fin d with P j, f j := by
  have h1 : (∑ j : Fin d with P j, if j = ax then f ax - 1 else f j) =
      (f ax - 1) + ∑ j ∈ (Finset.univ.filter P).erase ax, f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ax, hP⟩)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
  have h2 : ∑ j : Fin d with P j, f j =
      f ax + ∑ j ∈ (Finset.univ.filter P).erase ax, f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ax, hP⟩)]
  rw [h1, h2]
  omega

private lemma boxTuples_split_axis (d m : ℕ) (lo exp : Fin d → ℕ)
    (hle : ∀ j, lo j + 2 ^ exp j ≤ 2 ^ m) (ax : Fin d) (he : 1 ≤ exp ax) :
    let pts := (boxTuples d lo (fun j => 2 ^ exp j)).map (advGridPoint d m)
    let lenL := fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j
    let loR := fun j => if j = ax then lo ax + 2 ^ (exp ax - 1) else lo j
    let ptsL := (boxTuples d lo lenL).map (advGridPoint d m)
    let ptsR := (boxTuples d loR lenL).map (advGridPoint d m)
    pts.Perm (ptsL ++ ptsR) ∧ ptsL.length = ptsR.length ∧ ptsR ≠ [] ∧
    ∀ x ∈ ptsL, ∀ y ∈ ptsR, x ax < y ax := by
  intro pts lenL loR ptsL ptsR
  let midG := lo ax + 2 ^ (exp ax - 1)
  let inL : (Fin d → ℕ) → Bool := fun g => decide (g ax < midG)
  have hpow : 2 ^ exp ax = 2 ^ (exp ax - 1) + 2 ^ (exp ax - 1) := by
    have : exp ax = (exp ax - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ]; ring
  have hL : ((boxTuples d lo (fun j => 2 ^ exp j)).filter inL).Perm (boxTuples d lo lenL) := by
    rw [List.perm_ext_iff_of_nodup ((boxTuples_nodup _ _).filter _) (boxTuples_nodup _ _)]
    intro g
    simp only [List.mem_filter, mem_boxTuples_iff, inL, decide_eq_true_eq, lenL]
    constructor
    · rintro ⟨hg, hlt⟩ j
      by_cases hj : j = ax
      · subst hj; simp only [↓reduceIte]; exact ⟨(hg j).1, hlt⟩
      · simp [hj]; exact hg j
    · intro hg
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = ax
        · subst hj; have := hg j; simp at this; exact ⟨this.1, by omega⟩
        · have := hg j; simp [hj] at this; exact this
      · have := hg ax; simp at this; exact this.2
  have hR : ((boxTuples d lo (fun j => 2 ^ exp j)).filter (fun g => !inL g)).Perm
      (boxTuples d loR lenL) := by
    rw [List.perm_ext_iff_of_nodup ((boxTuples_nodup _ _).filter _) (boxTuples_nodup _ _)]
    intro g
    simp only [List.mem_filter, mem_boxTuples_iff, loR, lenL]
    constructor
    · rintro ⟨hg, hge⟩ j
      have hge' : midG ≤ g ax := by
        dsimp [inL] at hge
        by_contra hlt
        simp [hlt] at hge
      by_cases hj : j = ax
      · subst hj; simp only [↓reduceIte]; exact ⟨hge', by have := hg j; omega⟩
      · simp [hj]; exact hg j
    · intro hg
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = ax
        · subst hj; have := hg j; simp at this; exact ⟨by omega, by omega⟩
        · have := hg j; simp [hj] at this; exact this
      · have hax := (hg ax).1
        simp only [↓reduceIte] at hax
        dsimp [inL, midG]
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        omega
  have hpart : (boxTuples d lo (fun j => 2 ^ exp j)).Perm
      (boxTuples d lo lenL ++ boxTuples d loR lenL) := by
    have hsplit : (boxTuples d lo (fun j => 2 ^ exp j)).Perm
        ((boxTuples d lo (fun j => 2 ^ exp j)).filter inL ++
         (boxTuples d lo (fun j => 2 ^ exp j)).filter (fun g => !inL g)) :=
      perm_filter_append_filter_not inL _
    exact hsplit.trans (hL.append hR)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pts, ptsL, ptsR, List.map_append] using hpart.map (advGridPoint d m)
  · simp [ptsL, ptsR, List.length_map, boxTuples_length]
  · intro he0
    have hlen : ptsR.length = ∏ j : Fin d, lenL j := by
      simp [ptsR, List.length_map, boxTuples_length]
    rw [he0, List.length_nil] at hlen
    have hpos : 0 < ∏ j : Fin d, lenL j := Finset.prod_pos fun j _ => by
      dsimp [lenL]; split_ifs <;> positivity
    omega
  · intro x hx y hy
    simp only [ptsL, ptsR, List.mem_map, mem_boxTuples_iff, loR, lenL] at hx hy
    rcases hx with ⟨gx, hgx, rfl⟩
    rcases hy with ⟨gy, hgy, rfl⟩
    have hpowLe : 2 ^ (exp ax - 1) ≤ 2 ^ exp ax := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbx : ∀ j, gx j < 2 ^ m := fun j => by
      have := (hgx j).2; split_ifs at this with hj <;> have := hle j <;> (try subst hj) <;> omega
    have hby : ∀ j, gy j < 2 ^ m := fun j => by
      have := (hgy j).2; split_ifs at this with hj <;> have := hle j <;> (try subst hj) <;> omega
    have haxLt : gx ax < gy ax := by
      have h1 := (hgx ax).2; have h2 := (hgy ax).1
      simp at h1 h2; omega
    exact (advGridPoint_strict_mono_and_nodup hbx hby ax).1 haxLt

/-- Partial-match query `q_pm s` fixing axes `j ≥ d - s` to `[0, 0]` (`none` elsewhere). -/
def partialMatchQuery (d s : ℕ) : OrthQuery d :=
  fun j => if d - s ≤ j.val then ⟨some 0, some 0⟩ else ⟨none, none⟩

/-- **`Lee–Wong (1977)` Partial-Match Lower Bound (`leeWong77_partial_match_omega_lower`):**
For every `d ≥ 2`, `1 ≤ s < d`, and `m ≥ 1`, on the `AxisDistinct` grid of size `n = 2^{d m}`,
`kdReport` on the `s`-axis partial-match query `partialMatchQuery d s` returns `k = 0` points while
`kdReportWork` visits at least `n^{1 - s/d} = 2^{(d - s) m}` nodes (`doi:10.1007/bf00263763`). -/
theorem leeWong77_partial_match_omega_lower (d s m : ℕ) (hd : 2 ≤ d) (hs1 : 1 ≤ s) (hsd : s < d)
    (hm : 1 ≤ m) :
    let hd0 : 0 < d := by omega
    let pts := (boxTuples d (fun _ => 0) (fun _ => 2 ^ m)).map (advGridPoint d m)
    let t := kdBuild d hd0 pts 0
    let q := partialMatchQuery d s
    AxisDistinct pts ∧
    q.specifiedCount = s ∧
    (kdReport t q).length = 0 ∧
    2 ^ ((d - s) * m) ≤ kdReportWork t q := by
  intro hd0 pts t q
  refine ⟨advGrid_axisDistinct d m, ?_, ?_, ?_⟩
  · have hsub : (Finset.univ.filter fun j : Fin d =>
        (if d - s ≤ j.val then (⟨some 0, some 0⟩ : AxisInterval) else ⟨none, none⟩) ≠ ⟨none, none⟩) =
        Finset.univ.filter fun j : Fin d => d - s ≤ j.val := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (⟨some 0, some 0⟩ : AxisInterval) ≠ ⟨none, none⟩ := by decide
      by_cases h : d - s ≤ j.val
      · rw [ite_eq_left h]; exact iff_of_true h1 h
      · rw [ite_eq_right h]; exact iff_of_false (not_not_intro rfl) h
    change (Finset.univ.filter fun j : Fin d =>
        (if d - s ≤ j.val then (⟨some 0, some 0⟩ : AxisInterval) else ⟨none, none⟩) ≠ ⟨none, none⟩).card = s
    rw [hsub]
    let fFun : Fin s → Fin d := fun i => ⟨(d - s) + i.val, by omega⟩
    let f : Fin s ↪ Fin d := ⟨fFun, fun a b hab => by
      ext; have := congrArg Fin.val hab; dsimp [fFun] at this; omega⟩
    have hEq : (Finset.univ.filter fun j : Fin d => d - s ≤ j.val) = Finset.univ.map f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hj
        refine ⟨⟨j.val - (d - s), by omega⟩, Fin.ext ?_⟩
        change (fFun ⟨j.val - (d - s), by omega⟩).val = j.val
        dsimp only [fFun]; omega
      · rintro ⟨i, rfl⟩
        change d - s ≤ (fFun i).val
        dsimp only [fFun]; omega
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have hzero : ∀ p ∈ pts, q.contains p = false := by
      intro p hp
      simp only [pts, List.mem_map, mem_boxTuples_iff] at hp
      rcases hp with ⟨g, hg, rfl⟩
      have hbd : ∀ j, g j < 2 ^ m := fun j => by simpa using (hg j).2
      rw [Bool.eq_false_iff]
      intro hq
      rw [orthQuery_contains_iff] at hq
      have hlast := hq ⟨d - 1, by omega⟩
      simp only [q, partialMatchQuery, AxisInterval.Contains, ite_eq_left (by omega : d - s ≤ d - 1)] at hlast
      simp only [advGridPoint] at hlast
      have hidLt : tupleId d m g < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt hbd
      split_ifs at hlast with hz
      · omega
      · have hBpos : (1 : ℤ) ≤ (2 ^ (d * m) : ℕ) := by
          exact_mod_cast Nat.one_le_pow (d * m) 2 (by norm_num)
        have hgpos : 1 ≤ (g ⟨d - 1, by omega⟩ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        have : (0 : ℤ) ≤ (tupleId d m g : ℤ) := by positivity
        nlinarith
    by_contra hne
    have hpos : 0 < (kdReport t q).length := Nat.pos_of_ne_zero hne
    obtain ⟨p, hp⟩ := List.length_pos_iff_exists_mem.mp hpos
    have hm' := (bentley75_kdReport_iff d hd0 pts q p).mp hp
    have := hzero p hm'.1
    rw [this] at hm'
    exact Bool.false_ne_true hm'.2
  · have hpot : ∀ (rem : ℕ) (dep : ℕ) (lo exp : Fin d → ℕ) (ps : List (Point d)),
        rem = ∑ j : Fin d, exp j →
        (∀ j, lo j + 2 ^ exp j ≤ 2 ^ m) →
        (∀ j : Fin d, d - s ≤ j.val → lo j = 0) →
        (∀ j : Fin d, exp j = if j.val < dep % d then m - (dep / d + 1) else m - dep / d) →
        dep ≤ d * m →
        ps.Perm ((boxTuples d lo (fun j => 2 ^ exp j)).map (advGridPoint d m)) →
        partialMatchPotential d s exp ≤ kdReportWork (kdBuild d hd0 ps dep) q := by
      intro rem
      induction rem using Nat.strong_induction_on with
      | h rem ih =>
        intro dep lo exp ps hrem hle hlo0 hexp hdep hperm
        by_cases hspec : ∀ j : Fin d, d - s ≤ j.val → 1 ≤ exp j
        · let ax : Fin d := ⟨dep % d, Nat.mod_lt dep hd0⟩
          have hexpAxPos : 1 ≤ exp ax := by
            have hlt : dep / d < m := by
              have hmod := Nat.mod_lt dep hd0
              have hdDiv := Nat.div_add_mod dep d
              by_contra hge
              have hmul : d * m ≤ d * (dep / d) := Nat.mul_le_mul_left d (by omega)
              have hdm : d * m ≤ dep := by omega
              rcases Nat.le_antisymm hdep hdm with rfl
              have heLast := hexp ⟨d - 1, by omega⟩
              have hm0 : (d * m) % d = 0 := Nat.mul_mod_right d m
              have hm1 : (d * m) / d = m := Nat.mul_div_right m hd0
              simp only [hm0, Nat.not_lt_zero, ↓reduceIte, hm1, Nat.sub_self] at heLast
              have := hspec ⟨d - 1, by omega⟩ (by dsimp; omega)
              omega
            rw [hexp ax]
            have hnot : ¬ (ax.val < dep % d) := by dsimp [ax]; exact lt_irrefl _
            rw [ite_eq_right hnot]
            omega
          have hpsLen : 2 ≤ ps.length := by
            rw [hperm.length_eq, List.length_map, boxTuples_length]
            have hax2 : 2 ≤ 2 ^ exp ax := Nat.le_self_pow (by omega) 2
            have hprod : 2 ^ exp ax ≤ ∏ j : Fin d, 2 ^ exp j :=
              Finset.single_le_prod (fun j _ => Nat.one_le_pow _ _ (by norm_num)) (Finset.mem_univ ax)
            omega
          obtain ⟨p0, q0, rest0, hcons⟩ : ∃ p0 q0 rest0, ps = p0 :: q0 :: rest0 := by
            rcases ps with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp at hpsLen
            exact ⟨a, b, c, rfl⟩
          have hbboxValid : (listBBox ps).Valid := listBBox_valid (by rw [hcons]; simp)
          have hhas0 : advGridPoint d m (fun j => if d - s ≤ j.val then 0 else lo j) ∈ ps := by
            rw [hperm.mem_iff, List.mem_map]
            refine ⟨fun j => if d - s ≤ j.val then 0 else lo j, mem_boxTuples_iff.mpr fun j => ?_, rfl⟩
            by_cases hj : d - s ≤ j.val
            · rw [ite_eq_left hj, hlo0 j hj]
              exact ⟨le_rfl, by positivity⟩
            · rw [ite_eq_right hj]
              exact ⟨le_rfl, by simp⟩
          have hhas1 : advGridPoint d m (fun j => if d - s ≤ j.val then 1 else lo j) ∈ ps := by
            rw [hperm.mem_iff, List.mem_map]
            refine ⟨fun j => if d - s ≤ j.val then 1 else lo j, mem_boxTuples_iff.mpr fun j => ?_, rfl⟩
            by_cases hj : d - s ≤ j.val
            · rw [ite_eq_left hj, hlo0 j hj]
              have hexp1 : 1 ≤ exp j := hspec j hj
              have h21 : 1 < 2 ^ exp j := Nat.one_lt_pow (by omega) (by norm_num)
              exact ⟨Nat.zero_le 1, by simpa using h21⟩
            · rw [ite_eq_right hj]
              exact ⟨le_rfl, by simp⟩
          have hjlast : d - s ≤ (d - 1) := by omega
          have hbd0 : ∀ j, (if d - s ≤ j.val then 0 else lo j) < 2 ^ m := fun j => by
            split_ifs
            · positivity
            · have := hle j; have : 1 ≤ 2 ^ exp j := Nat.one_le_pow _ _ (by norm_num); omega
          have hbd1 : ∀ j, (if d - s ≤ j.val then 1 else lo j) < 2 ^ m := fun j => by
            split_ifs with hj
            · exact Nat.one_lt_pow (by omega) (by norm_num)
            · have := hle j; have : 1 ≤ 2 ^ exp j := Nat.one_le_pow _ _ (by norm_num); omega
          have hhid0 : tupleId d m (fun j => if d - s ≤ j.val then 0 else lo j) < 2 ^ (d * m) := by
            simpa [pow_mul'] using tupleId_lt hbd0
          have hhid1 : tupleId d m (fun j => if d - s ≤ j.val then 1 else lo j) < 2 ^ (d * m) := by
            simpa [pow_mul'] using tupleId_lt hbd1
          have hnotDisj : (listBBox ps).disjointQuery q = false := by
            rw [Bool.eq_false_iff]
            intro hdisj
            simp only [BBox.disjointQuery, List.any_eq_true, List.mem_finRange, Bool.or_eq_true] at hdisj
            rcases hdisj with ⟨j, _, hbad⟩
            by_cases hj : d - s ≤ j.val
            · have hb0 := mem_listBBox hhas0 j
              have hb1 := mem_listBBox hhas1 j
              have hj0 : advGridPoint d m (fun k => if d - s ≤ k.val then 0 else lo k) j < 0 := by
                dsimp only [advGridPoint]
                split_ifs with hcond
                · exact sub_lt_zero.mpr (by exact_mod_cast hhid0)
                · exfalso; apply hcond; simp
              have hj1 : 0 < advGridPoint d m (fun k => if d - s ≤ k.val then 1 else lo k) j := by
                have hB : (1 : ℤ) ≤ (2 ^ (d * m) : ℕ) := by
                  exact_mod_cast Nat.one_le_pow (d * m) 2 (by norm_num)
                dsimp only [advGridPoint]
                split_ifs with hcond
                · exfalso; simp at hcond
                · have hg1 : (1 : ℤ) ≤ ((if d - s ≤ j.val then 1 else lo j : ℕ) : ℤ) := by
                    simp [hj]
                  have hidZ : (0 : ℤ) ≤ (tupleId d m (fun k => if d - s ≤ k.val then 1 else lo k) : ℤ) := by
                    positivity
                  push_cast at hcond ⊢
                  nlinarith
              rcases hbad with h1 | h2
              · simp [q, partialMatchQuery, hj] at h1; linarith [hb1.2]
              · simp [q, partialMatchQuery, hj] at h2; linarith [hb0.1]
            · simp [q, partialMatchQuery, hj] at hbad
          have hnotSub : (listBBox ps).containedInQuery q = false := by
            rw [Bool.eq_false_iff]
            intro hsub
            simp only [BBox.containedInQuery, List.all_eq_true, List.mem_finRange, true_imp_iff,
              Bool.and_eq_true] at hsub
            let jlast : Fin d := ⟨d - 1, Nat.sub_lt hd0 Nat.one_pos⟩
            have h1 := (hsub jlast).1
            dsimp only [q, partialMatchQuery] at h1
            rw [ite_eq_left (hjlast : d - s ≤ jlast.val)] at h1
            simp only [decide_eq_true_eq] at h1
            have hb0 := (mem_listBBox hhas0 jlast).1
            have hneg0 : advGridPoint d m (fun j => if d - s ≤ j.val then 0 else lo j) jlast < 0 := by
              dsimp only [advGridPoint]
              have h0 : (if d - s ≤ jlast.val then 0 else lo jlast) = 0 := ite_eq_left hjlast
              rw [ite_eq_left h0]
              exact sub_lt_zero.mpr (by exact_mod_cast hhid0)
            linarith
          have hunfold : kdBuild d hd0 ps dep =
              .node ax (kdSplitVal ax ((axisSort ax ps).drop ((axisSort ax ps).length / 2)))
                (listBBox ps)
                (kdBuild d hd0 ((axisSort ax ps).take ((axisSort ax ps).length / 2)) (dep + 1))
                (kdBuild d hd0 ((axisSort ax ps).drop ((axisSort ax ps).length / 2)) (dep + 1)) := by
            rw [hcons, kdBuild_cons_cons]
          have hworkEq : kdReportWork (kdBuild d hd0 ps dep) q =
              1 + kdReportWork (kdBuild d hd0 ((axisSort ax ps).take ((axisSort ax ps).length / 2)) (dep + 1)) q
                + kdReportWork (kdBuild d hd0 ((axisSort ax ps).drop ((axisSort ax ps).length / 2)) (dep + 1)) q := by
            rw [hunfold]
            simp [kdReportWork, hnotDisj, hnotSub]
          have hsp := boxTuples_split_axis d m lo exp hle ax hexpAxPos
          have hhs := sorted_half_perm_of_separated ax ps
            ((boxTuples d lo (fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)).map (advGridPoint d m))
            ((boxTuples d (fun j => if j = ax then lo ax + 2 ^ (exp ax - 1) else lo j)
              (fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)).map (advGridPoint d m))
            (hperm.trans hsp.1) hsp.2.1 hsp.2.2.1 hsp.2.2.2
          have hremPos : 0 < rem := by
            rw [hrem]
            exact Nat.lt_of_lt_of_le hexpAxPos
              (Finset.single_le_sum (fun j _ => Nat.zero_le (exp j)) (Finset.mem_univ ax))
          let exp' := fun j => if j = ax then exp ax - 1 else exp j
          have hexp'Sum : (∑ j : Fin d, exp' j) + 1 = ∑ j : Fin d, exp j := by
            simpa only [Finset.filter_true] using
              finset_sum_update_sub_one (fun _ => True) exp ax trivial hexpAxPos
          have hrem' : ∑ j : Fin d, exp' j < rem := by rw [hrem]; omega
          have hle' : ∀ j, lo j + 2 ^ exp' j ≤ 2 ^ m := fun j => by
            dsimp [exp']
            split_ifs with hj
            · subst hj
              have := hle ax
              have hpow : 2 ^ (exp ax - 1) ≤ 2 ^ exp ax := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            · exact hle j
          have hexp'_step : ∀ j : Fin d, exp' j =
              if j.val < (dep + 1) % d then m - ((dep + 1) / d + 1) else m - (dep + 1) / d := by
            intro j
            have hmod := Nat.mod_lt dep hd0
            have hq : dep = d * (dep / d) + dep % d := (Nat.div_add_mod dep d).symm
            by_cases hwrap : dep % d + 1 = d
            · have hdep1_mod : (dep + 1) % d = 0 := by
                have hmod1 : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
                rw [Nat.add_mod, hmod1, hwrap, Nat.mod_self]
              have hdep1_div : (dep + 1) / d = dep / d + 1 := by
                have hmulD : dep + 1 = d * (dep / d + 1) := by
                  calc dep + 1 = d * (dep / d) + dep % d + 1 := by rw [← hq]
                    _ = d * (dep / d) + d := by rw [add_assoc, hwrap]
                    _ = d * (dep / d + 1) := by rw [Nat.mul_add, Nat.mul_one]
                rw [hmulD, Nat.mul_div_cancel_left _ hd0]
              rw [hdep1_mod, hdep1_div]
              dsimp [exp']
              by_cases hj : j = ax
              · subst hj; simp only [↓reduceIte]
                have he0 := hexp ax
                have hnot : ¬ (ax.val < dep % d) := by dsimp [ax]; exact lt_irrefl _
                rw [ite_eq_right hnot] at he0; omega
              · rw [ite_eq_right hj]
                have hjlt : j.val < dep % d := by
                  have := j.isLt
                  have hne : j.val ≠ dep % d := fun h => hj (Fin.ext h)
                  omega
                rw [hexp j, ite_eq_left hjlt]
            · have hlt1 : dep % d + 1 < d := by omega
              have hdep1_mod : (dep + 1) % d = dep % d + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), Nat.mod_eq_of_lt hlt1]
              have hdep1_div : (dep + 1) / d = dep / d := by
                have h1 : dep + 1 = d * (dep / d) + (dep % d + 1) := by conv_lhs => rw [hq, add_assoc]
                rw [h1, Nat.mul_add_div hd0, Nat.div_eq_of_lt hlt1, add_zero]
              rw [hdep1_mod, hdep1_div]
              dsimp [exp']
              by_cases hj : j = ax
              · subst hj
                have hltAx : ax.val < dep % d + 1 := by dsimp [ax]; omega
                simp only [↓reduceIte, hltAx, hexp ax]
                rw [ite_eq_right (by dsimp [ax]; exact lt_irrefl _)]
                omega
              · rw [ite_eq_right hj, hexp j]
                have hne : j.val ≠ dep % d := fun h => hj (Fin.ext h)
                by_cases hjlt : j.val < dep % d
                · rw [ite_eq_left hjlt, ite_eq_left (by omega)]
                · rw [ite_eq_right hjlt, ite_eq_right (by omega)]
          have hdep1 : dep + 1 ≤ d * m := by
            have hlt : dep / d < m := by
              by_contra hge
              have hdiv := Nat.div_add_mod dep d
              have hmul : d * m ≤ d * (dep / d) := Nat.mul_le_mul_left d (by omega)
              have hdm : d * m ≤ dep := by omega
              rcases Nat.le_antisymm hdep hdm with rfl
              have heLast := hexp ⟨d - 1, by omega⟩
              have hm0 : (d * m) % d = 0 := Nat.mul_mod_right d m
              have hm1 : (d * m) / d = m := Nat.mul_div_right m hd0
              simp only [hm0, Nat.not_lt_zero, ↓reduceIte, hm1, Nat.sub_self] at heLast
              have := hspec ⟨d - 1, by omega⟩ hjlast
              omega
            have hdiv := Nat.div_add_mod dep d
            have := Nat.mod_lt dep hd0
            have hmul : d * (dep / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
            have hmul2 : d * (dep / d + 1) = d * (dep / d) + d := by ring
            omega
          have hL_call := ih (∑ j : Fin d, exp' j) hrem' (dep + 1) lo exp'
            ((axisSort ax ps).take ((axisSort ax ps).length / 2)) rfl hle' hlo0 hexp'_step hdep1
            (by simpa [exp', (by funext j; dsimp [exp']; split_ifs <;> rfl :
              (fun j => 2 ^ exp' j) = fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)] using hhs.1)
          by_cases haxWild : ax.val < d - s
          · let loR := fun j => if j = ax then lo ax + 2 ^ (exp ax - 1) else lo j
            have hleR' : ∀ j, loR j + 2 ^ exp' j ≤ 2 ^ m := fun j => by
              dsimp [loR, exp']
              split_ifs with hj
              · have := hle ax
                have hpow : 2 ^ exp ax = 2 ^ (exp ax - 1) + 2 ^ (exp ax - 1) := by
                  have : exp ax = (exp ax - 1) + 1 := by omega
                  conv_lhs => rw [this]
                  rw [pow_succ]; ring
                omega
              · exact hle j
            have hloR0 : ∀ j : Fin d, d - s ≤ j.val → loR j = 0 := fun j hj => by
              dsimp [loR]
              have hne : j ≠ ax := fun heq => by subst heq; omega
              rw [ite_eq_right hne]
              exact hlo0 j hj
            have hR_call := ih (∑ j : Fin d, exp' j) hrem' (dep + 1) loR exp'
              ((axisSort ax ps).drop ((axisSort ax ps).length / 2)) rfl hleR' hloR0 hexp'_step hdep1
              (by simpa [loR, exp', (by funext j; dsimp [exp']; split_ifs <;> rfl :
                (fun j => 2 ^ exp' j) = fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)] using hhs.2)
            by_cases hspec' : ∀ j : Fin d, d - s ≤ j.val → 1 ≤ exp' j
            · have hsum_upd : (∑ j : Fin d with j.val < d - s, exp' j) + 1 =
                  ∑ j : Fin d with j.val < d - s, exp j :=
                finset_sum_update_sub_one (fun j => j.val < d - s) exp ax haxWild hexpAxPos
              rw [partialMatchPotential, ite_eq_left hspec]
              rw [partialMatchPotential, ite_eq_left hspec'] at hL_call hR_call
              rw [← hsum_upd, pow_succ, Nat.mul_two]
              omega
            · exfalso
              apply hspec'
              intro j hj
              dsimp [exp']
              have hne : j ≠ ax := fun heq => by subst heq; omega
              rw [ite_eq_right hne]
              exact hspec j hj
          · have haxSpec : d - s ≤ ax.val := by omega
            by_cases hspec' : ∀ j : Fin d, d - s ≤ j.val → 1 ≤ exp' j
            · have hsum_eq : (∑ j : Fin d with j.val < d - s, exp' j) =
                  ∑ j : Fin d with j.val < d - s, exp j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjlt : j.val < d - s := (Finset.mem_filter.mp hj).2
                have hne : j ≠ ax := fun heq => by subst heq; omega
                dsimp [exp']; rw [ite_eq_right hne]
              rw [partialMatchPotential, ite_eq_left hspec]
              rw [partialMatchPotential, ite_eq_left hspec'] at hL_call
              rw [hsum_eq] at hL_call
              omega
            · have hwildZero : ∀ j : Fin d, j.val < d - s → exp j = 0 := by
                intro j hjlt
                have hnot : ¬ (1 ≤ exp' ax) := by
                  by_contra h1
                  apply hspec'
                  intro k hk
                  dsimp [exp']
                  split_ifs with hka
                  · simp only [exp', ↓reduceIte] at h1; exact h1
                  · exact hspec k hk
                have hax1 : exp ax = 1 := by
                  simp only [exp', ↓reduceIte] at hnot
                  omega
                have haxE := hexp ax
                have hnotAx : ¬ (ax.val < dep % d) := by dsimp [ax]; exact lt_irrefl _
                rw [ite_eq_right hnotAx] at haxE
                have hjE := hexp j
                have hjltMod : j.val < dep % d := by dsimp [ax] at haxSpec; omega
                rw [ite_eq_left hjltMod] at hjE
                omega
              have hpot1 : partialMatchPotential d s exp = 1 := by
                rw [partialMatchPotential, ite_eq_left hspec]
                have h0 : ∑ j : Fin d with j.val < d - s, exp j = 0 :=
                  Finset.sum_eq_zero fun j hj => hwildZero j (Finset.mem_filter.mp hj).2
                rw [h0, pow_zero]
              rw [hpot1]
              have hw1 : 1 ≤ kdReportWork (kdBuild d hd0 ps dep) q := by rw [hworkEq]; omega
              exact hw1
        · rw [partialMatchPotential, ite_eq_right hspec]; exact Nat.zero_le _
    have h0 := hpot (d * m) 0 (fun _ => 0) (fun _ => m) pts (by simp)
      (fun _ => by simp) (fun _ _ => rfl) (fun j => by simp) (Nat.zero_le _) List.Perm.rfl
    have hspec0 : ∀ j : Fin d, d - s ≤ j.val → 1 ≤ m := fun _ _ => hm
    rw [partialMatchPotential, ite_eq_left hspec0] at h0
    have hsum0 : (∑ j : Fin d with j.val < d - s, m) = (d - s) * m := by
      have hcard : (Finset.univ.filter fun j : Fin d => j.val < d - s).card = d - s := by
        let f : Fin (d - s) ↪ Fin d := ⟨fun i => ⟨i.val, by omega⟩, fun a b hab => by
          ext; have := congrArg Fin.val hab; simpa using this⟩
        have hEq : (Finset.univ.filter fun j : Fin d => j.val < d - s) = Finset.univ.map f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; dsimp [f]; exact i.isLt
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, hcard, smul_eq_mul]
    rwa [hsum0] at h0

/-- Adversarial left half-grid for `leeWong77_single_slab_omega_lower` (`x₀ < 0`, even coordinates
on axes `1..d-1`, zero points in `[1, 2B]` on axis `d - 1`). -/
def advLeftPoint (d m : ℕ) (g : Fin d → ℕ) : Point d :=
  fun ax =>
    let B : ℤ := (2 ^ (d * m) : ℕ)
    let base := advGridPoint d m g ax
    if ax.val = 0 then base - B * (B + 2)
    else if ax.val = d - 1 then
      if g ax = 0 then 2 * base else 2 * base + 2 * B
    else 2 * base

/-- Adversarial right half-grid for `leeWong77_single_slab_omega_lower` (`x₀ ≥ 1`, odd coordinates
on axes `1..d-1`, placing exactly `k` points in `[1, 2B]` on axis `d - 1`). -/
def advRightPoint (d m k id : ℕ) : Point d :=
  fun ax =>
    let B : ℤ := (2 ^ (d * m) : ℕ)
    if ax.val = 0 then (id : ℤ) + 1
    else if ax.val = d - 1 then
      if id < k then 2 * (id : ℤ) + 1 else -2 * (id : ℤ) - 2 * B * (B + 4) - 1
    else 2 * (id : ℤ) + 1

/-- Single-slab query `x_{d-1} ∈ [1, 2 · 2^{dm}]` used for the matching Lee–Wong lower bound. -/
def singleSlabQuery (d m : ℕ) : OrthQuery d :=
  fun j => if j.val = d - 1 then ⟨some 1, some (2 * (2 ^ (d * m) : ℕ))⟩ else ⟨none, none⟩

private lemma advLeftPoint_strict_mono_and_nodup (d m : ℕ) (_hd : 2 ≤ d)
    {g₁ g₂ : Fin d → ℕ} (h₁ : ∀ j, g₁ j < 2 ^ m) (h₂ : ∀ j, g₂ j < 2 ^ m) (ax : Fin d) :
    (g₁ ax < g₂ ax → advLeftPoint d m g₁ ax < advLeftPoint d m g₂ ax) ∧
    (advLeftPoint d m g₁ ax = advLeftPoint d m g₂ ax → g₁ = g₂) := by
  have hm := advGridPoint_strict_mono_and_nodup h₁ h₂ ax
  have hid₁ : tupleId d m g₁ < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt h₁
  have hid₂ : tupleId d m g₂ < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt h₂
  constructor
  · intro hlt
    have hbase := hm.1 hlt
    simp only [advLeftPoint]
    split_ifs with h0 hd1 hz1 hz2
    · omega
    · omega
    · have h1 : advGridPoint d m g₁ ax < 0 := by simp [advGridPoint, hz1]; exact_mod_cast hid₁
      have h2 : 0 ≤ advGridPoint d m g₂ ax := by
        simp only [advGridPoint, ite_eq_right hz2]; positivity
      have : (0 : ℤ) ≤ (2 ^ (d * m) : ℕ) := by positivity
      omega
    · exfalso; omega
    · omega
    · omega
  · intro heq
    apply hm.2
    simp only [advLeftPoint] at heq
    by_cases h0 : ax.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0] at heq; omega
    · rw [ite_eq_right h0, ite_eq_right h0] at heq
      by_cases hd1 : ax.val = d - 1
      · rw [ite_eq_left hd1, ite_eq_left hd1] at heq
        by_cases hz1 : g₁ ax = 0 <;> by_cases hz2 : g₂ ax = 0
        · rw [ite_eq_left hz1, ite_eq_left hz2] at heq; omega
        · exfalso
          rw [ite_eq_left hz1, ite_eq_right hz2] at heq
          have h1 : advGridPoint d m g₁ ax < 0 := by
            simp only [advGridPoint, hz1, ↓reduceIte]
            exact sub_lt_zero.mpr (by exact_mod_cast hid₁)
          have h2 : ((2 ^ (d * m) : ℕ) : ℤ) ≤ advGridPoint d m g₂ ax := by
            simp only [advGridPoint, ite_eq_right hz2]
            have hg2 : (1 : ℤ) ≤ (g₂ ax : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz2
            have hB : (1 : ℤ) ≤ ((2 ^ (d * m) : ℕ) : ℤ) := by
              exact_mod_cast Nat.one_le_pow (d * m) 2 (by norm_num)
            have hidZ : (0 : ℤ) ≤ (tupleId d m g₂ : ℤ) := by positivity
            nlinarith
          omega
        · exfalso
          rw [ite_eq_right hz1, ite_eq_left hz2] at heq
          have h2 : advGridPoint d m g₂ ax < 0 := by
            simp only [advGridPoint, hz2, ↓reduceIte]
            exact sub_lt_zero.mpr (by exact_mod_cast hid₂)
          have h1 : ((2 ^ (d * m) : ℕ) : ℤ) ≤ advGridPoint d m g₁ ax := by
            simp only [advGridPoint, ite_eq_right hz1]
            have hg1 : (1 : ℤ) ≤ (g₁ ax : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz1
            have hB : (1 : ℤ) ≤ ((2 ^ (d * m) : ℕ) : ℤ) := by
              exact_mod_cast Nat.one_le_pow (d * m) 2 (by norm_num)
            have hidZ : (0 : ℤ) ≤ (tupleId d m g₁ : ℤ) := by positivity
            nlinarith
          omega
        · rw [ite_eq_right hz1, ite_eq_right hz2] at heq; omega
      · rw [ite_eq_right hd1, ite_eq_right hd1] at heq; omega

private lemma advLeft_split_axis (d m : ℕ) (hd : 2 ≤ d) (lo exp : Fin d → ℕ)
    (hle : ∀ j, lo j + 2 ^ exp j ≤ 2 ^ m) (ax : Fin d) (he : 1 ≤ exp ax) :
    let pts := (boxTuples d lo (fun j => 2 ^ exp j)).map (advLeftPoint d m)
    let lenL := fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j
    let loR := fun j => if j = ax then lo ax + 2 ^ (exp ax - 1) else lo j
    let ptsL := (boxTuples d lo lenL).map (advLeftPoint d m)
    let ptsR := (boxTuples d loR lenL).map (advLeftPoint d m)
    pts.Perm (ptsL ++ ptsR) ∧ ptsL.length = ptsR.length ∧ ptsR ≠ [] ∧
    ∀ x ∈ ptsL, ∀ y ∈ ptsR, x ax < y ax := by
  intro pts lenL loR ptsL ptsR
  let midG := lo ax + 2 ^ (exp ax - 1)
  let inL : (Fin d → ℕ) → Bool := fun g => decide (g ax < midG)
  have hpow : 2 ^ exp ax = 2 ^ (exp ax - 1) + 2 ^ (exp ax - 1) := by
    have : exp ax = (exp ax - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ]; ring
  have hL : ((boxTuples d lo (fun j => 2 ^ exp j)).filter inL).Perm (boxTuples d lo lenL) := by
    rw [List.perm_ext_iff_of_nodup ((boxTuples_nodup _ _).filter _) (boxTuples_nodup _ _)]
    intro g
    simp only [List.mem_filter, mem_boxTuples_iff, inL, decide_eq_true_eq, lenL]
    constructor
    · rintro ⟨hg, hlt⟩ j
      by_cases hj : j = ax
      · subst hj; simp only [↓reduceIte]; exact ⟨(hg j).1, hlt⟩
      · simp [hj]; exact hg j
    · intro hg
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = ax
        · subst hj; have := hg j; simp at this; exact ⟨this.1, by omega⟩
        · have := hg j; simp [hj] at this; exact this
      · have := hg ax; simp at this; exact this.2
  have hR : ((boxTuples d lo (fun j => 2 ^ exp j)).filter (fun g => !inL g)).Perm
      (boxTuples d loR lenL) := by
    rw [List.perm_ext_iff_of_nodup ((boxTuples_nodup _ _).filter _) (boxTuples_nodup _ _)]
    intro g
    simp only [List.mem_filter, mem_boxTuples_iff, loR, lenL]
    constructor
    · rintro ⟨hg, hge⟩ j
      have hge' : midG ≤ g ax := by
        dsimp [inL] at hge
        by_contra hlt
        simp [hlt] at hge
      by_cases hj : j = ax
      · subst hj; simp only [↓reduceIte]; exact ⟨hge', by have := hg j; omega⟩
      · simp [hj]; exact hg j
    · intro hg
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = ax
        · subst hj; have := hg j; simp at this; exact ⟨by omega, by omega⟩
        · have := hg j; simp [hj] at this; exact this
      · have hax := (hg ax).1
        simp only [↓reduceIte] at hax
        dsimp [inL, midG]
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        omega
  have hpart : (boxTuples d lo (fun j => 2 ^ exp j)).Perm
      (boxTuples d lo lenL ++ boxTuples d loR lenL) := by
    have hsplit : (boxTuples d lo (fun j => 2 ^ exp j)).Perm
        ((boxTuples d lo (fun j => 2 ^ exp j)).filter inL ++
         (boxTuples d lo (fun j => 2 ^ exp j)).filter (fun g => !inL g)) :=
      perm_filter_append_filter_not inL _
    exact hsplit.trans (hL.append hR)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [pts, ptsL, ptsR, List.map_append] using hpart.map (advLeftPoint d m)
  · simp [ptsL, ptsR, List.length_map, boxTuples_length]
  · intro he0
    have hlen : ptsR.length = ∏ j : Fin d, lenL j := by
      simp [ptsR, List.length_map, boxTuples_length]
    rw [he0, List.length_nil] at hlen
    have hpos : 0 < ∏ j : Fin d, lenL j := Finset.prod_pos fun j _ => by
      dsimp [lenL]; split_ifs <;> positivity
    omega
  · intro x hx y hy
    simp only [ptsL, ptsR, List.mem_map, mem_boxTuples_iff, loR, lenL] at hx hy
    rcases hx with ⟨gx, hgx, rfl⟩
    rcases hy with ⟨gy, hgy, rfl⟩
    have hpowLe : 2 ^ (exp ax - 1) ≤ 2 ^ exp ax := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbx : ∀ j, gx j < 2 ^ m := fun j => by
      have := (hgx j).2; split_ifs at this with hj <;> have := hle j <;> (try subst hj) <;> omega
    have hby : ∀ j, gy j < 2 ^ m := fun j => by
      have := (hgy j).2; split_ifs at this with hj <;> have := hle j <;> (try subst hj) <;> omega
    have haxLt : gx ax < gy ax := by
      have h1 := (hgx ax).2; have h2 := (hgy ax).1
      simp at h1 h2; omega
    exact (advLeftPoint_strict_mono_and_nodup d m hd hbx hby ax).1 haxLt

private lemma advLeftPoint_last_one (d m : ℕ) (hd : 2 ≤ d) (g : Fin d → ℕ)
    (hg : g ⟨d - 1, by omega⟩ = 1) :
    (2 * (2 ^ (d * m) : ℕ) : ℤ) < advLeftPoint d m g ⟨d - 1, by omega⟩ := by
  have hne0 : (⟨d - 1, by omega⟩ : Fin d).val ≠ 0 := by simp; omega
  have hlast : (⟨d - 1, by omega⟩ : Fin d).val = d - 1 := rfl
  have hgz : g ⟨d - 1, by omega⟩ ≠ 0 := by omega
  dsimp only [advLeftPoint, advGridPoint]
  rw [ite_eq_right hne0, ite_eq_left hlast, ite_eq_right hgz, ite_eq_right hgz, hg, Nat.cast_one, one_mul]
  have hB : (1 : ℤ) ≤ ((2 ^ (d * m) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow (d * m) 2 (by norm_num)
  have h0 : (0 : ℤ) ≤ (tupleId d m g : ℤ) := by positivity
  nlinarith

/-- **`Lee–Wong (1977)` Single-Slab Lower Bound (`leeWong77_single_slab_omega_lower`):**
For every `d ≥ 2`, `m ≥ 1`, and `k ≤ 2^{d m}`, there exists an `AxisDistinct` point set of size
`n = 2^{d m + 1}` and a single-slab query `q` returning `k` points on which `kdReportWork` visits
at least `2^{(d - 1) m - 1} + k ≥ n^{1 - 1/d} / 4 + k` nodes (`Θ_d(n^{1 - 1/d} + k)` for fixed `d`). -/
theorem leeWong77_single_slab_omega_lower (d m k : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hk : k ≤ 2 ^ (d * m)) :
    let hd0 : 0 < d := by omega
    let ptsL := (boxTuples d (fun _ => 0) (fun _ => 2 ^ m)).map (advLeftPoint d m)
    let ptsR := (List.range (2 ^ (d * m))).map (advRightPoint d m k)
    let pts := ptsL ++ ptsR
    let t := kdBuild d hd0 pts 0
    let q := singleSlabQuery d m
    pts.length = 2 ^ (d * m + 1) ∧
    AxisDistinct pts ∧
    q.IsSingleSlab ⟨d - 1, by omega⟩ ∧
    (kdReport t q).length = k ∧
    (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) / 4 + (k : ℝ) ≤ (kdReportWork t q : ℝ) := by
  intro hd0 ptsL ptsR pts t q
  have hlenL : ptsL.length = 2 ^ (d * m) := by
    simp [ptsL, List.length_map, boxTuples_length, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_mul']
  have hlenR : ptsR.length = 2 ^ (d * m) := by
    simp [ptsR, List.length_map, List.length_range]
  have hBpos : (1 : ℤ) ≤ (2 ^ (d * m) : ℕ) := by
    exact_mod_cast Nat.one_le_pow (d * m) 2 (by norm_num)
  have hsepRoot : ∀ x ∈ ptsL, ∀ y ∈ ptsR, x ⟨0, hd0⟩ < y ⟨0, hd0⟩ := by
    intro x hx y hy
    simp only [ptsL, List.mem_map, mem_boxTuples_iff] at hx
    simp only [ptsR, List.mem_map, List.mem_range] at hy
    rcases hx with ⟨g, hg, rfl⟩
    rcases hy with ⟨id, _, rfl⟩
    have hb : ∀ j, g j < 2 ^ m := fun j => by simpa using (hg j).2
    have hidg : tupleId d m g < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt hb
    simp only [advLeftPoint, advRightPoint, ↓reduceIte]
    have hbaseLe : advGridPoint d m g ⟨0, hd0⟩ ≤
        (2 ^ m : ℤ) * (2 ^ (d * m) : ℕ) + (2 ^ (d * m) : ℕ) := by
      simp only [advGridPoint]
      split_ifs
      · have : (tupleId d m g : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast hidg
        have : (1 : ℤ) ≤ (2 ^ m : ℤ) := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
        nlinarith
      · have hgm : (g ⟨0, hd0⟩ : ℤ) ≤ (2 ^ m : ℤ) := by exact_mod_cast le_of_lt (hb ⟨0, hd0⟩)
        have hidZ : (tupleId d m g : ℤ) ≤ (2 ^ (d * m) : ℕ) := by exact_mod_cast le_of_lt hidg
        nlinarith
    have hmle : (2 ^ m : ℤ) ≤ (2 ^ (d * m) : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by nlinarith : m ≤ d * m)
    have hid0 : (0 : ℤ) ≤ (id : ℤ) := by positivity
    nlinarith
  have hrepL : ∀ p ∈ ptsL, q.contains p = false := by
    intro p hp
    simp only [ptsL, List.mem_map, mem_boxTuples_iff] at hp
    rcases hp with ⟨g, hg, rfl⟩
    have hb : ∀ j, g j < 2 ^ m := fun j => by simpa using (hg j).2
    have hidg : tupleId d m g < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt hb
    rw [Bool.eq_false_iff]
    intro hq
    rw [orthQuery_contains_iff] at hq
    have hlast := hq ⟨d - 1, by omega⟩
    have hne0 : (⟨d - 1, by omega⟩ : Fin d).val ≠ 0 := by simp; omega
    have hlastEq : (⟨d - 1, by omega⟩ : Fin d).val = d - 1 := rfl
    dsimp only [q, singleSlabQuery, AxisInterval.Contains, advLeftPoint] at hlast
    rw [ite_eq_left hlastEq, ite_eq_right hne0, ite_eq_left hlastEq] at hlast
    by_cases hz : g ⟨d - 1, by omega⟩ = 0
    · rw [ite_eq_left hz] at hlast
      have hlt0 : advGridPoint d m g ⟨d - 1, by omega⟩ < 0 := by
        simp only [advGridPoint, hz, ↓reduceIte]
        exact sub_lt_zero.mpr (by exact_mod_cast hidg)
      omega
    · rw [ite_eq_right hz] at hlast
      have h1 : (2 ^ (d * m) : ℕ) ≤ advGridPoint d m g ⟨d - 1, by omega⟩ := by
        simp only [advGridPoint, ite_eq_right hz]
        have hg1 : (1 : ℤ) ≤ (g ⟨d - 1, by omega⟩ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hz
        have hidZ : (0 : ℤ) ≤ (tupleId d m g : ℤ) := by positivity
        nlinarith
      omega
  have hrepR : ∀ id ∈ List.range (2 ^ (d * m)),
      q.contains (advRightPoint d m k id) = true ↔ id < k := by
    intro id hid
    rw [List.mem_range] at hid
    rw [orthQuery_contains_iff]
    constructor
    · intro hq
      have hlast := hq ⟨d - 1, by omega⟩
      have hne0 : (⟨d - 1, by omega⟩ : Fin d).val ≠ 0 := by simp; omega
      have hlastEq : (⟨d - 1, by omega⟩ : Fin d).val = d - 1 := rfl
      dsimp only [q, singleSlabQuery, AxisInterval.Contains, advRightPoint] at hlast
      rw [ite_eq_left hlastEq, ite_eq_right hne0, ite_eq_left hlastEq] at hlast
      by_contra hnk
      rw [ite_eq_right hnk] at hlast
      have hid0 : (0 : ℤ) ≤ (id : ℤ) := by positivity
      have hBB2 : (0 : ℤ) ≤ 2 * ((2 ^ (d * m) : ℕ) : ℤ) * (((2 ^ (d * m) : ℕ) : ℤ) + 4) := by positivity
      omega
    · intro hik j
      by_cases hj : j.val = d - 1
      · have hne0 : j.val ≠ 0 := by omega
        dsimp only [q, singleSlabQuery, AxisInterval.Contains, advRightPoint]
        rw [ite_eq_left hj, ite_eq_right hne0, ite_eq_left hj, ite_eq_left hik]
        have hidLt : (id : ℤ) < (2 ^ (d * m) : ℕ) := by exact_mod_cast lt_of_lt_of_le hik hk
        omega
      · simp [q, singleSlabQuery, hj, AxisInterval.Contains]
  have hrangeFilt : ∀ N, k ≤ N →
      (List.range N).filter (fun id => decide (id < k)) = List.range k := by
    intro N
    induction N with
    | zero => intro hk0; rw [show k = 0 from by omega]; simp
    | succ n ih =>
      intro hkn
      rw [List.range_succ, List.filter_append]
      by_cases heq : k = n + 1
      · rw [heq]
        have h1 : (List.range n).filter (fun id => decide (id < n + 1)) = List.range n :=
          List.filter_eq_self.mpr fun x hx => by rw [List.mem_range] at hx; simp; omega
        rw [h1]
        simp [List.range_succ]
      · have hkLe : k ≤ n := by omega
        have h2 : ¬ (n < k) := by omega
        simp [ih hkLe, h2]
  have hpermFilter : (kdReport t q).Perm (pts.filter q.contains) := by
    have hpermLeaf := (bentley75_kdBuild_perm_and_space d hd0 pts).1
    exact (kdReport_perm_filter (kdBuild_bbox_invariant d hd0 pts 0) q).trans (hpermLeaf.filter _)
  have hkLen : (kdReport t q).length = k := by
    rw [hpermFilter.length_eq]
    simp only [pts, List.filter_append, List.length_append]
    have hLnil : ptsL.filter q.contains = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [hrepL p hp]
    have hRlen : (ptsR.filter q.contains).length = k := by
      dsimp only [ptsR]
      rw [List.filter_map, List.length_map]
      simp only [Function.comp_def]
      have hfilt : (List.range (2 ^ (d * m))).filter (fun id => q.contains (advRightPoint d m k id)) =
          List.range k := by
        have heq : (List.range (2 ^ (d * m))).filter (fun id => q.contains (advRightPoint d m k id)) =
            (List.range (2 ^ (d * m))).filter (fun id => decide (id < k)) := by
          refine List.filter_congr fun id hid => ?_
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          exact hrepR id hid
        rw [heq]
        exact hrangeFilt (2 ^ (d * m)) hk
      rw [hfilt, List.length_range]
    rw [hLnil, List.length_nil, zero_add, hRlen]
  refine ⟨?_, ?_, ?_, hkLen, ?_⟩
  · simp [pts, List.length_append, hlenL, hlenR, pow_succ]; ring
  · intro ax
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      refine List.Nodup.map_on (fun g₁ hg₁ g₂ hg₂ heq => ?_) (boxTuples_nodup _ _)
      have hb₁ : ∀ j, g₁ j < 2 ^ m := fun j => by simpa using (mem_boxTuples_iff.mp hg₁ j).2
      have hb₂ : ∀ j, g₂ j < 2 ^ m := fun j => by simpa using (mem_boxTuples_iff.mp hg₂ j).2
      exact (advLeftPoint_strict_mono_and_nodup d m hd hb₁ hb₂ ax).2 heq
    · rw [List.map_map]
      refine List.Nodup.map_on (fun id₁ hid₁ id₂ hid₂ heq => ?_) List.nodup_range
      simp only [List.mem_range] at hid₁ hid₂
      simp only [Function.comp_apply, advRightPoint] at heq
      have hBB2 : (1 : ℤ) ≤ ((2 ^ (d * m) : ℕ) : ℤ) * (((2 ^ (d * m) : ℕ) : ℤ) + 4) := by nlinarith [hBpos]
      have hmul2 : ∀ B : ℤ, 2 * B * (B + 4) = 2 * (B * (B + 4)) := fun B => by ring
      split_ifs at heq <;> (try rw [hmul2] at heq) <;> omega
    · intro x hx y hy heq
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨p, hp, rfl⟩
      rcases hy with ⟨qpt, hqpt, rfl⟩
      by_cases h0 : ax.val = 0
      · have hax0 : ax = ⟨0, hd0⟩ := Fin.ext h0
        have hlt := hsepRoot p hp qpt hqpt
        rw [hax0] at heq
        omega
      · simp only [ptsL, List.mem_map] at hp
        simp only [ptsR, List.mem_map] at hqpt
        rcases hp with ⟨g, _, rfl⟩
        rcases hqpt with ⟨id, _, rfl⟩
        simp only [advLeftPoint, advRightPoint, ite_eq_right h0] at heq
        have hmul2 : ∀ B : ℤ, 2 * B * (B + 4) = 2 * (B * (B + 4)) := fun B => by ring
        split_ifs at heq <;> (try rw [hmul2] at heq) <;> omega
  · intro j hj
    have hne : j.val ≠ d - 1 := fun h => hj (Fin.ext h)
    simp [q, singleSlabQuery, hne]
  · -- Root split on `pts = ptsL ++ ptsR` at axis `0`, then charge `left` and `right`
    have hlenPts : 2 ≤ pts.length := by
      have : 2 ≤ 2 ^ (d * m + 1) := Nat.le_self_pow (by omega) 2
      have hp : pts.length = 2 ^ (d * m + 1) := by
        simp [pts, List.length_append, hlenL, hlenR, pow_succ]; ring
      omega
    obtain ⟨p0, q0, rest0, hcons⟩ : ∃ p0 q0 rest0, pts = p0 :: q0 :: rest0 := by
      rcases hpts : pts with _ | ⟨a, _ | ⟨b, c⟩⟩
      · rw [hpts] at hlenPts; simp at hlenPts
      · rw [hpts] at hlenPts; simp at hlenPts
      · exact ⟨a, b, c, rfl⟩
    have hneR : ptsR ≠ [] := by
      intro hnil
      have := hlenR
      rw [hnil, List.length_nil] at this
      have : 0 < 2 ^ (d * m) := by positivity
      omega
    have hhs := sorted_half_perm_of_separated ⟨0, hd0⟩ pts ptsL ptsR List.Perm.rfl
      (by omega) hneR hsepRoot
    have hnotDisjRoot : (listBBox pts).disjointQuery q = false := by
      rw [Bool.eq_false_iff]
      intro hdisj
      have h0in : advLeftPoint d m (fun _ => 0) ∈ pts := by
        simp only [pts, List.mem_append]; left
        simp only [ptsL, List.mem_map, mem_boxTuples_iff]
        exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by positivity⟩, rfl⟩
      have h1in : advLeftPoint d m (fun _ => 1) ∈ pts := by
        simp only [pts, List.mem_append]; left
        simp only [ptsL, List.mem_map, mem_boxTuples_iff]
        exact ⟨fun _ => 1, fun _ => ⟨Nat.zero_le 1, by rw [zero_add]; exact Nat.one_lt_pow (by omega) (by norm_num)⟩,
          rfl⟩
      have hb0 := mem_listBBox h0in ⟨d - 1, by omega⟩
      have hb1 := mem_listBBox h1in ⟨d - 1, by omega⟩
      have hc0 : advLeftPoint d m (fun _ => 0) ⟨d - 1, by omega⟩ < 0 := by
        have hbd0 : ∀ j, (fun _ : Fin d => 0) j < 2 ^ m := fun _ => by positivity
        have hid0 : tupleId d m (fun _ => 0) < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt hbd0
        have hne0 : (⟨d - 1, by omega⟩ : Fin d).val ≠ 0 := by simp; omega
        simp only [advLeftPoint, ite_eq_right hne0, ↓reduceIte, advGridPoint]
        exact mul_neg_of_pos_of_neg (by norm_num) (sub_lt_zero.mpr (by exact_mod_cast hid0))
      have hc1 : (2 * (2 ^ (d * m) : ℕ) : ℤ) < advLeftPoint d m (fun _ => 1) ⟨d - 1, by omega⟩ :=
        advLeftPoint_last_one d m hd (fun _ => 1) rfl
      simp only [BBox.disjointQuery, List.any_eq_true, List.mem_finRange, Bool.or_eq_true] at hdisj
      rcases hdisj with ⟨j, _, hbad⟩
      by_cases hj : j.val = d - 1
      · have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext hj
        rw [hjEq] at hbad
        rcases hbad with h1 | h2
        · simp [q, singleSlabQuery, decide_eq_true_eq] at h1; linarith [hb1.2]
        · simp [q, singleSlabQuery, decide_eq_true_eq] at h2; linarith [hb0.1]
      · simp [q, singleSlabQuery, hj] at hbad
    have hnotSubRoot : (listBBox pts).containedInQuery q = false := by
      rw [Bool.eq_false_iff]
      intro hsub
      have h0in : advLeftPoint d m (fun _ => 0) ∈ pts := by
        simp only [pts, List.mem_append]; left
        simp only [ptsL, List.mem_map, mem_boxTuples_iff]
        exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by positivity⟩, rfl⟩
      have hb0 := (mem_listBBox h0in ⟨d - 1, by omega⟩).1
      have hc0 : advLeftPoint d m (fun _ => 0) ⟨d - 1, by omega⟩ < 0 := by
        have hbd0 : ∀ j, (fun _ : Fin d => 0) j < 2 ^ m := fun _ => by positivity
        have hid0 : tupleId d m (fun _ => 0) < 2 ^ (d * m) := by simpa [pow_mul'] using tupleId_lt hbd0
        have hne0 : (⟨d - 1, by omega⟩ : Fin d).val ≠ 0 := by simp; omega
        simp only [advLeftPoint, ite_eq_right hne0, ↓reduceIte, advGridPoint]
        exact mul_neg_of_pos_of_neg (by norm_num) (sub_lt_zero.mpr (by exact_mod_cast hid0))
      simp only [BBox.containedInQuery, List.all_eq_true, List.mem_finRange, true_imp_iff,
        Bool.and_eq_true] at hsub
      have ⟨h1, _⟩ := hsub ⟨d - 1, by omega⟩
      simp [q, singleSlabQuery, decide_eq_true_eq] at h1
      linarith
    have hunfoldRoot : t = .node ⟨0, hd0⟩
        (kdSplitVal ⟨0, hd0⟩ ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)))
        (listBBox pts)
        (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).take ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1)
        (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1) := by
      have hax0 : (⟨0 % d, Nat.mod_lt 0 hd0⟩ : Fin d) = ⟨0, hd0⟩ := Fin.ext (Nat.zero_mod d)
      dsimp [t]
      conv_lhs => rw [hcons, kdBuild_cons_cons, ← hcons, hax0]
    have hworkRoot : kdReportWork t q =
        1 + kdReportWork (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).take ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1) q
          + kdReportWork (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1) q := by
      rw [hunfoldRoot]; simp [kdReportWork, hnotDisjRoot, hnotSubRoot]
    have hrightLen : k ≤ kdReportWork
        (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1) q := by
      set rTree := kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1
      have hinvR := kdBuild_bbox_invariant d hd0
        ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1
      have hleafR := (kdBuild_leaves_and_size_aux d hd0
        ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1).1
      have hrepTree : (kdReport rTree q).Perm (ptsR.filter q.contains) :=
        (kdReport_perm_filter hinvR q).trans ((hleafR.trans hhs.2).filter _)
      have hlenEq : (kdReport rTree q).length = k := by
        rw [hrepTree.length_eq]
        dsimp only [ptsR]
        rw [List.filter_map, List.length_map]
        simp only [Function.comp_def]
        have hfilt : (List.range (2 ^ (d * m))).filter (fun id => q.contains (advRightPoint d m k id)) =
            List.range k := by
          have heq : (List.range (2 ^ (d * m))).filter (fun id => q.contains (advRightPoint d m k id)) =
              (List.range (2 ^ (d * m))).filter (fun id => decide (id < k)) := by
            refine List.filter_congr fun id hid => ?_
            rw [Bool.eq_iff_iff, decide_eq_true_eq]
            exact hrepR id hid
          rw [heq]
          exact hrangeFilt (2 ^ (d * m)) hk
        rw [hfilt, List.length_range]
      rw [← hlenEq]
      exact kdReport_length_le_work rTree q
    -- Now charge left subtree starting at `dep = 1`
    have hpotL : ∀ (rem dep : ℕ) (lo exp : Fin d → ℕ) (ps : List (Point d)),
        rem = ∑ j : Fin d, exp j →
        (∀ j, lo j + 2 ^ exp j ≤ 2 ^ m) →
        lo ⟨d - 1, by omega⟩ = 0 →
        1 ≤ dep →
        dep ≤ d * m + 1 →
        (∀ j : Fin d, exp j =
          if ((j.val + d - 1) % d) < (dep - 1) % d then m - ((dep - 1) / d + 1) else m - (dep - 1) / d) →
        ps.Perm ((boxTuples d lo (fun j => 2 ^ exp j)).map (advLeftPoint d m)) →
        partialMatchPotential d 1 exp ≤
          2 * kdReportWork (kdBuild d hd0 ps dep) q := by
      intro rem
      induction rem using Nat.strong_induction_on with
      | h rem ih =>
        intro dep lo exp ps hrem hle hloLast hdepPos hdepLe hexp hperm
        by_cases hspec : 1 ≤ exp ⟨d - 1, by omega⟩
        · have hspecAll : ∀ j : Fin d, d - 1 ≤ j.val → 1 ≤ exp j := fun j hj => by
            have : j.val < d := j.isLt
            have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp at hj ⊢; omega)
            rw [hjEq]; exact hspec
          let ax : Fin d := ⟨dep % d, Nat.mod_lt dep hd0⟩
          have hmodEq : (ax.val + d - 1) % d = (dep - 1) % d := by
            dsimp [ax]
            set r := (dep - 1) % d
            have hr : r < d := Nat.mod_lt (dep - 1) hd0
            have hdepEq : dep = d * ((dep - 1) / d) + (r + 1) := by
              have hdiv := Nat.div_add_mod (dep - 1) d
              omega
            by_cases hwrap : r + 1 = d
            · have hdepMod0 : dep % d = 0 := by
                have : dep = d * ((dep - 1) / d + 1) := by
                  calc dep = d * ((dep - 1) / d) + (r + 1) := hdepEq
                    _ = d * ((dep - 1) / d) + d := by rw [hwrap]
                    _ = d * ((dep - 1) / d + 1) := by rw [Nat.mul_add, Nat.mul_one]
                rw [this, Nat.mul_mod_right]
              rw [hdepMod0, zero_add]
              have hrEq : r = d - 1 := by omega
              rw [hrEq, Nat.mod_eq_of_lt (by omega)]
            · have hr1 : r + 1 < d := by omega
              have hdepMod : dep % d = r + 1 := by
                rw [hdepEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
              rw [hdepMod]
              have : r + 1 + d - 1 = r + d := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          have hexpAxPos : 1 ≤ exp ax := by
            have hlt : (dep - 1) / d < m := by
              by_contra hge
              have hdiv := Nat.div_add_mod (dep - 1) d
              have hmul : d * m ≤ d * ((dep - 1) / d) := Nat.mul_le_mul_left d (by omega)
              have heq : dep = d * m + 1 := by omega
              subst heq
              have hlastE := hexp ⟨d - 1, by omega⟩
              have hm0 : (d * m) % d = 0 := Nat.mul_mod_right d m
              have hm1 : (d * m) / d = m := Nat.mul_div_right m hd0
              simp only [Nat.add_sub_cancel, hm0, Nat.not_lt_zero, ↓reduceIte, hm1, Nat.sub_self] at hlastE
              omega
            rw [hexp ax, hmodEq, ite_eq_right (lt_irrefl _)]
            omega
          have hpsLen : 2 ≤ ps.length := by
            rw [hperm.length_eq, List.length_map, boxTuples_length]
            have hax2 : 2 ≤ 2 ^ exp ax := Nat.le_self_pow (by omega) 2
            have hprod : 2 ^ exp ax ≤ ∏ j : Fin d, 2 ^ exp j :=
              Finset.single_le_prod (fun j _ => Nat.one_le_pow _ _ (by norm_num)) (Finset.mem_univ ax)
            omega
          obtain ⟨p0, q0, rest0, hcons⟩ : ∃ p0 q0 rest0, ps = p0 :: q0 :: rest0 := by
            rcases ps with _ | ⟨a, _ | ⟨b, c⟩⟩ <;> simp at hpsLen
            exact ⟨a, b, c, rfl⟩
          have hhas0 : advLeftPoint d m (fun j => if j.val = d - 1 then 0 else lo j) ∈ ps := by
            rw [hperm.mem_iff, List.mem_map]
            refine ⟨fun j => if j.val = d - 1 then 0 else lo j, mem_boxTuples_iff.mpr fun j => ?_, rfl⟩
            by_cases hj : j.val = d - 1
            · have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext hj
              rw [ite_eq_left hj, hjEq, hloLast]
              exact ⟨le_rfl, by positivity⟩
            · rw [ite_eq_right hj]; exact ⟨le_rfl, by simp⟩
          have hhas1 : advLeftPoint d m (fun j => if j.val = d - 1 then 1 else lo j) ∈ ps := by
            rw [hperm.mem_iff, List.mem_map]
            refine ⟨fun j => if j.val = d - 1 then 1 else lo j, mem_boxTuples_iff.mpr fun j => ?_, rfl⟩
            by_cases hj : j.val = d - 1
            · have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext hj
              rw [ite_eq_left hj, hjEq, hloLast]
              have hexp1 : 1 ≤ exp j := hspecAll j (by omega)
              exact ⟨Nat.zero_le 1, by rw [zero_add]; exact Nat.one_lt_pow (by omega) (by norm_num)⟩
            · rw [ite_eq_right hj]; exact ⟨le_rfl, by simp⟩
          have hbd0 : ∀ j, (if j.val = d - 1 then 0 else lo j) < 2 ^ m := fun j => by
            split_ifs
            · positivity
            · have := hle j; have : 1 ≤ 2 ^ exp j := Nat.one_le_pow _ _ (by norm_num); omega
          have hbd1 : ∀ j, (if j.val = d - 1 then 1 else lo j) < 2 ^ m := fun j => by
            split_ifs
            · exact Nat.one_lt_pow (by omega) (by norm_num)
            · have := hle j; have : 1 ≤ 2 ^ exp j := Nat.one_le_pow _ _ (by norm_num); omega
          have hhid0 : tupleId d m (fun j => if j.val = d - 1 then 0 else lo j) < 2 ^ (d * m) := by
            simpa [pow_mul'] using tupleId_lt hbd0
          have hc0 : advLeftPoint d m (fun j => if j.val = d - 1 then 0 else lo j) ⟨d - 1, by omega⟩ < 0 := by
            have hne0 : (⟨d - 1, by omega⟩ : Fin d).val ≠ 0 := by simp; omega
            simp only [advLeftPoint, ite_eq_right hne0, ↓reduceIte, advGridPoint]
            exact mul_neg_of_pos_of_neg (by norm_num) (sub_lt_zero.mpr (by exact_mod_cast hhid0))
          have hc1 : (2 * (2 ^ (d * m) : ℕ) : ℤ) <
              advLeftPoint d m (fun j => if j.val = d - 1 then 1 else lo j) ⟨d - 1, by omega⟩ :=
            advLeftPoint_last_one d m hd (fun j => if j.val = d - 1 then 1 else lo j) (by simp)
          have hnotDisj : (listBBox ps).disjointQuery q = false := by
            rw [Bool.eq_false_iff]
            intro hdisj
            have hb0 := mem_listBBox hhas0 ⟨d - 1, by omega⟩
            have hb1 := mem_listBBox hhas1 ⟨d - 1, by omega⟩
            simp only [BBox.disjointQuery, List.any_eq_true, List.mem_finRange, Bool.or_eq_true] at hdisj
            rcases hdisj with ⟨j, _, hbad⟩
            by_cases hj : j.val = d - 1
            · have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext hj
              rw [hjEq] at hbad
              rcases hbad with h1 | h2
              · simp [q, singleSlabQuery, decide_eq_true_eq] at h1; linarith [hb1.2]
              · simp [q, singleSlabQuery, decide_eq_true_eq] at h2; linarith [hb0.1]
            · simp [q, singleSlabQuery, hj] at hbad
          have hnotSub : (listBBox ps).containedInQuery q = false := by
            rw [Bool.eq_false_iff]
            intro hsub
            have hb0 := (mem_listBBox hhas0 ⟨d - 1, by omega⟩).1
            simp only [BBox.containedInQuery, List.all_eq_true, List.mem_finRange, true_imp_iff,
              Bool.and_eq_true] at hsub
            have ⟨h1, _⟩ := hsub ⟨d - 1, by omega⟩
            simp [q, singleSlabQuery, decide_eq_true_eq] at h1
            linarith
          have hunfold : kdBuild d hd0 ps dep =
              .node ax (kdSplitVal ax ((axisSort ax ps).drop ((axisSort ax ps).length / 2)))
                (listBBox ps)
                (kdBuild d hd0 ((axisSort ax ps).take ((axisSort ax ps).length / 2)) (dep + 1))
                (kdBuild d hd0 ((axisSort ax ps).drop ((axisSort ax ps).length / 2)) (dep + 1)) := by
            rw [hcons, kdBuild_cons_cons]
          have hworkEq : kdReportWork (kdBuild d hd0 ps dep) q =
              1 + kdReportWork (kdBuild d hd0 ((axisSort ax ps).take ((axisSort ax ps).length / 2)) (dep + 1)) q
                + kdReportWork (kdBuild d hd0 ((axisSort ax ps).drop ((axisSort ax ps).length / 2)) (dep + 1)) q := by
            rw [hunfold]; simp [kdReportWork, hnotDisj, hnotSub]
          have hsp := advLeft_split_axis d m hd lo exp hle ax hexpAxPos
          have hhs := sorted_half_perm_of_separated ax ps
            ((boxTuples d lo (fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)).map (advLeftPoint d m))
            ((boxTuples d (fun j => if j = ax then lo ax + 2 ^ (exp ax - 1) else lo j)
              (fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)).map (advLeftPoint d m))
            (hperm.trans hsp.1) hsp.2.1 hsp.2.2.1 hsp.2.2.2
          have hremPos : 0 < rem := by
            rw [hrem]
            exact Nat.lt_of_lt_of_le hexpAxPos
              (Finset.single_le_sum (fun j _ => Nat.zero_le (exp j)) (Finset.mem_univ ax))
          let exp' := fun j => if j = ax then exp ax - 1 else exp j
          have hexp'Sum : (∑ j : Fin d, exp' j) + 1 = ∑ j : Fin d, exp j := by
            simpa only [Finset.filter_true] using
              finset_sum_update_sub_one (fun _ => True) exp ax trivial hexpAxPos
          have hrem' : ∑ j : Fin d, exp' j < rem := by rw [hrem]; omega
          have hle' : ∀ j, lo j + 2 ^ exp' j ≤ 2 ^ m := fun j => by
            dsimp [exp']
            split_ifs with hj
            · subst hj
              have := hle ax
              have : 2 ^ (exp ax - 1) ≤ 2 ^ exp ax := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            · exact hle j
          have hexp'_step : ∀ j : Fin d, exp' j =
              if ((j.val + d - 1) % d) < ((dep + 1) - 1) % d then
                m - (((dep + 1) - 1) / d + 1)
              else m - ((dep + 1) - 1) / d := by
            intro j
            have hdepSub : dep + 1 - 1 = dep := by omega
            rw [hdepSub]
            set r := (dep - 1) % d
            have hr : r < d := Nat.mod_lt (dep - 1) hd0
            have hdepEq : dep = d * ((dep - 1) / d) + (r + 1) := by
              have := Nat.div_add_mod (dep - 1) d; omega
            have hrotInj : (j.val + d - 1) % d = (ax.val + d - 1) % d → j = ax := by
              intro heqRot
              have hmodD1 : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
              ext
              by_cases hj0 : j.val = 0 <;> by_cases ha0 : ax.val = 0
              · omega
              · rw [hj0, zero_add, hmodD1] at heqRot
                have h1 : (ax.val + d - 1) % d = ax.val - 1 := by
                  have : ax.val + d - 1 = d + (ax.val - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [h1] at heqRot; omega
              · rw [ha0, zero_add, hmodD1] at heqRot
                have h1 : (j.val + d - 1) % d = j.val - 1 := by
                  have : j.val + d - 1 = d + (j.val - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [h1] at heqRot; omega
              · have h1 : (j.val + d - 1) % d = j.val - 1 := by
                  have : j.val + d - 1 = d + (j.val - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                have h2 : (ax.val + d - 1) % d = ax.val - 1 := by
                  have : ax.val + d - 1 = d + (ax.val - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                rw [h1, h2] at heqRot; omega
            by_cases hwrap : r + 1 = d
            · have hmulD : dep = d * ((dep - 1) / d + 1) := by
                calc dep = d * ((dep - 1) / d) + (r + 1) := hdepEq
                  _ = d * ((dep - 1) / d) + d := by rw [hwrap]
                  _ = d * ((dep - 1) / d + 1) := by rw [Nat.mul_add, Nat.mul_one]
              have hdepMod0 : dep % d = 0 := by rw [hmulD, Nat.mul_mod_right]
              have hdepDiv : dep / d = (dep - 1) / d + 1 := by
                conv_lhs => rw [hmulD, Nat.mul_div_cancel_left _ hd0]
              rw [hdepMod0, hdepDiv]
              dsimp [exp']
              by_cases hj : j = ax
              · subst hj; simp only [↓reduceIte]
                rw [hexp ax, hmodEq, ite_eq_right (lt_irrefl _)]; omega
              · rw [ite_eq_right hj]
                have hltR : (j.val + d - 1) % d < r := by
                  have hneRot : (j.val + d - 1) % d ≠ r := fun h => hj (hrotInj (by rw [hmodEq]; exact h))
                  have := Nat.mod_lt (j.val + d - 1) hd0
                  omega
                rw [hexp j, ite_eq_left hltR]
            · have hr1 : r + 1 < d := by omega
              have hdepMod : dep % d = r + 1 := by
                rw [hdepEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
              have hdepDiv : dep / d = (dep - 1) / d := by
                conv_lhs => rw [hdepEq, Nat.mul_add_div hd0, Nat.div_eq_of_lt hr1, add_zero]
              rw [hdepMod, hdepDiv]
              dsimp [exp']
              by_cases hj : j = ax
              · subst hj
                have hlt1 : (ax.val + d - 1) % d < r + 1 := by rw [hmodEq]; omega
                simp only [↓reduceIte, hlt1, hexp ax]
                rw [ite_eq_right (by rw [hmodEq]; exact lt_irrefl _)]
                omega
              · rw [ite_eq_right hj, hexp j]
                have hneRot : (j.val + d - 1) % d ≠ r := fun h => hj (hrotInj (by rw [hmodEq]; exact h))
                by_cases hjlt : (j.val + d - 1) % d < r
                · rw [ite_eq_left hjlt, ite_eq_left (by omega)]
                · rw [ite_eq_right hjlt, ite_eq_right (by omega)]
          have hdep1Le : dep + 1 ≤ d * m + 1 := by
            have hlt : (dep - 1) / d < m := by
              by_contra hge
              have hdiv := Nat.div_add_mod (dep - 1) d
              have hmul : d * m ≤ d * ((dep - 1) / d) := Nat.mul_le_mul_left d (by omega)
              have heq : dep = d * m + 1 := by omega
              subst heq
              have hlastE := hexp ⟨d - 1, by omega⟩
              have hm0 : (d * m) % d = 0 := Nat.mul_mod_right d m
              have hm1 : (d * m) / d = m := Nat.mul_div_right m hd0
              simp only [Nat.add_sub_cancel, hm0, Nat.not_lt_zero, ↓reduceIte, hm1, Nat.sub_self] at hlastE
              omega
            have hdiv := Nat.div_add_mod (dep - 1) d
            have := Nat.mod_lt (dep - 1) hd0
            have hmul : d * ((dep - 1) / d + 1) ≤ d * m := Nat.mul_le_mul_left d (by omega)
            have hmul2 : d * ((dep - 1) / d + 1) = d * ((dep - 1) / d) + d := by ring
            omega
          have hL_call := ih (∑ j : Fin d, exp' j) hrem' (dep + 1) lo exp'
            ((axisSort ax ps).take ((axisSort ax ps).length / 2)) rfl hle' hloLast (by omega) hdep1Le
            hexp'_step
            (by simpa [exp', (by funext j; dsimp [exp']; split_ifs <;> rfl :
              (fun j => 2 ^ exp' j) = fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)] using hhs.1)
          by_cases haxWild : ax.val < d - 1
          · let loR := fun j => if j = ax then lo ax + 2 ^ (exp ax - 1) else lo j
            have hleR' : ∀ j, loR j + 2 ^ exp' j ≤ 2 ^ m := fun j => by
              dsimp [loR, exp']
              split_ifs with hj
              · have := hle ax
                have hpow : 2 ^ exp ax = 2 ^ (exp ax - 1) + 2 ^ (exp ax - 1) := by
                  have : exp ax = (exp ax - 1) + 1 := by omega
                  conv_lhs => rw [this]
                  rw [pow_succ]; ring
                omega
              · exact hle j
            have hloRLast : loR ⟨d - 1, by omega⟩ = 0 := by
              dsimp [loR]
              have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ ax := fun heq => by
                have := congrArg Fin.val heq; simp at this; omega
              rw [ite_eq_right hne, hloLast]
            have hR_call := ih (∑ j : Fin d, exp' j) hrem' (dep + 1) loR exp'
              ((axisSort ax ps).drop ((axisSort ax ps).length / 2)) rfl hleR' hloRLast (by omega) hdep1Le
              hexp'_step
              (by simpa [loR, exp', (by funext j; dsimp [exp']; split_ifs <;> rfl :
                (fun j => 2 ^ exp' j) = fun j => if j = ax then 2 ^ (exp ax - 1) else 2 ^ exp j)] using hhs.2)
            have hspec' : ∀ j : Fin d, d - 1 ≤ j.val → 1 ≤ exp' j := fun j hj => by
              have : j.val < d := j.isLt
              have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp at hj ⊢; omega)
              have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ ax := fun heq => by
                have := congrArg Fin.val heq; dsimp [ax] at this; omega
              rw [hjEq]
              dsimp [exp']; rw [ite_eq_right hne]; exact hspec
            have hsum_upd : (∑ j : Fin d with j.val < d - 1, exp' j) + 1 =
                ∑ j : Fin d with j.val < d - 1, exp j :=
              finset_sum_update_sub_one (fun j => j.val < d - 1) exp ax haxWild hexpAxPos
            rw [partialMatchPotential, ite_eq_left hspecAll]
            rw [partialMatchPotential, ite_eq_left hspec'] at hL_call hR_call
            rw [← hsum_upd, pow_succ, Nat.mul_two]
            omega
          · have haxEqLast : ax = ⟨d - 1, by omega⟩ := by
              have := ax.isLt
              exact Fin.ext (by dsimp [ax] at this haxWild ⊢; omega)
            by_cases hspec' : ∀ j : Fin d, d - 1 ≤ j.val → 1 ≤ exp' j
            · have hsum_eq : (∑ j : Fin d with j.val < d - 1, exp' j) =
                  ∑ j : Fin d with j.val < d - 1, exp j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjlt : j.val < d - 1 := (Finset.mem_filter.mp hj).2
                have hne : j ≠ ax := fun heq => by subst heq; simp [haxEqLast] at hjlt
                dsimp [exp']; rw [ite_eq_right hne]
              rw [partialMatchPotential, ite_eq_left hspecAll]
              rw [partialMatchPotential, ite_eq_left hspec'] at hL_call
              rw [hsum_eq] at hL_call
              omega
            · have hax1 : exp ⟨d - 1, by omega⟩ = 1 := by
                have hnot : ¬ (1 ≤ exp' ⟨d - 1, by omega⟩) := fun h1 => hspec' fun j hj => by
                  have hjEq : j = ⟨d - 1, by omega⟩ := Fin.ext (by omega)
                  rw [hjEq]; exact h1
                dsimp [exp'] at hnot; rw [ite_eq_left haxEqLast.symm, haxEqLast] at hnot; omega
              have hmidZero : ∀ j : Fin d, 0 < j.val → j.val < d - 1 → exp j = 0 := by
                intro j hj0 hjlt
                have haxMod : (dep - 1) % d = d - 2 := by
                  rw [← hmodEq, haxEqLast]
                  have : (d - 1) + d - 1 = d + (d - 2) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                have hjRot : (j.val + d - 1) % d < (dep - 1) % d := by
                  rw [haxMod]
                  have : j.val + d - 1 = d + (j.val - 1) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                have haxE := hexp ⟨d - 1, by omega⟩
                have hnotAx : ¬ ((⟨d - 1, by omega⟩ : Fin d).val + d - 1) % d < (dep - 1) % d := by
                  rw [← haxEqLast, hmodEq]; exact lt_irrefl _
                rw [ite_eq_right hnotAx] at haxE
                have hjE := hexp j
                rw [ite_eq_left hjRot] at hjE
                omega
              have hzero1 : exp ⟨0, hd0⟩ ≤ 1 := by
                have haxMod : (dep - 1) % d = d - 2 := by
                  rw [← hmodEq, haxEqLast]
                  have : (d - 1) + d - 1 = d + (d - 2) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                have h0not : ¬ ((⟨0, hd0⟩ : Fin d).val + d - 1) % d < (dep - 1) % d := by
                  rw [haxMod]; simp [Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
                have haxE := hexp ⟨d - 1, by omega⟩
                have hnotAx : ¬ ((⟨d - 1, by omega⟩ : Fin d).val + d - 1) % d < (dep - 1) % d := by
                  rw [← haxEqLast, hmodEq]; exact lt_irrefl _
                rw [ite_eq_right hnotAx] at haxE
                have h0E := hexp ⟨0, hd0⟩
                rw [ite_eq_right h0not] at h0E
                omega
              have hsumLe1 : ∑ j : Fin d with j.val < d - 1, exp j ≤ 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨0, hd0⟩, by simp; omega⟩)]
                have hrest0 : ∑ j ∈ (Finset.univ.filter fun j : Fin d => j.val < d - 1).erase ⟨0, hd0⟩,
                    exp j = 0 := by
                  refine Finset.sum_eq_zero fun j hj => ?_
                  rcases Finset.mem_erase.mp hj with ⟨hne, hmem⟩
                  have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
                  exact hmidZero j hj0 (Finset.mem_filter.mp hmem).2
                rw [hrest0, add_zero]
                exact hzero1
              have hpot2 : partialMatchPotential d 1 exp ≤ 2 := by
                rw [partialMatchPotential, ite_eq_left hspecAll]
                calc 2 ^ (∑ j : Fin d with j.val < d - 1, exp j) ≤ 2 ^ 1 :=
                      Nat.pow_le_pow_right (by norm_num) hsumLe1
                  _ = 2 := by norm_num
              have hw1 : 1 ≤ kdReportWork (kdBuild d hd0 ps dep) q := by rw [hworkEq]; omega
              omega
        · have hnot : ¬ (∀ j : Fin d, d - 1 ≤ j.val → 1 ≤ exp j) :=
            fun h => hspec (h ⟨d - 1, by omega⟩ le_rfl)
          rw [partialMatchPotential, ite_eq_right hnot]; exact Nat.zero_le _
    have hpot0 := hpotL (d * m) 1 (fun _ => 0) (fun _ => m)
      ((axisSort ⟨0, hd0⟩ pts).take ((axisSort ⟨0, hd0⟩ pts).length / 2))
      (by simp) (fun _ => by simp) rfl (le_refl 1) (by omega)
      (fun j => by simp) hhs.1
    have hspecInit : ∀ j : Fin d, d - 1 ≤ j.val → 1 ≤ m := fun _ _ => hm
    rw [partialMatchPotential, ite_eq_left hspecInit] at hpot0
    have hsumInit : (∑ j : Fin d with j.val < d - 1, m) = (d - 1) * m := by
      have hcard : (Finset.univ.filter fun j : Fin d => j.val < d - 1).card = d - 1 := by
        let f : Fin (d - 1) ↪ Fin d := ⟨fun i => ⟨i.val, by omega⟩, fun a b hab => by
          ext; have := congrArg Fin.val hab; simpa using this⟩
        have hEq : (Finset.univ.filter fun j : Fin d => j.val < d - 1) = Finset.univ.map f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; dsimp [f]; exact i.isLt
        rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, hcard, smul_eq_mul]
    rw [hsumInit] at hpot0
    -- Convert `2 ^ ((d - 1) * m) ≤ 2 * kdReportWork left q` to `(pts.length : ℝ) ^ (1 - 1 / d) / 4 ≤ leftWork`
    have hlenEq : pts.length = 2 ^ (d * m + 1) := by
      simp [pts, List.length_append, hlenL, hlenR, pow_succ]; ring
    have hpow4 : ((pts.length : ℝ) ^ (1 - 1 / (d : ℝ))) ≤ 2 * ((2 ^ ((d - 1) * m) : ℕ) : ℝ) := by
      rw [hlenEq]
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hbase : ((2 ^ (d * m + 1) : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ (d * m) : ℕ) : ℝ) := by
        push_cast; rw [pow_succ]; ring
      rw [hbase, Real.mul_rpow (by norm_num) (by positivity)]
      have h2exp : (2 : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : 0 ≤ 1 / (d : ℝ) := by positivity
                linarith)
          _ = 2 := by simp
      have hgridPow : ((2 ^ (d * m) : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) =
          ((2 ^ ((d - 1) * m) : ℕ) : ℝ) := by
        have hdm : ((2 ^ (d * m) : ℕ) : ℝ) = (2 : ℝ) ^ ((d * m : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        have hdm1 : ((2 ^ ((d - 1) * m) : ℕ) : ℝ) = (2 : ℝ) ^ (((d - 1) * m : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        rw [hdm, hdm1, ← Real.rpow_mul (by norm_num)]
        congr 1
        have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
        calc ((d * m : ℕ) : ℝ) * (1 - 1 / (d : ℝ))
            = (d : ℝ) * (m : ℝ) * (1 - 1 / (d : ℝ)) := by simp [Nat.cast_mul]
          _ = ((d : ℝ) - 1) * (m : ℝ) := by field_simp
          _ = (((d - 1) * m : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hgridPow]
      exact mul_le_mul_of_nonneg_right h2exp (by positivity)
    set wL := kdReportWork
      (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).take ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1) q
    set wR := kdReportWork
      (kdBuild d hd0 ((axisSort ⟨0, hd0⟩ pts).drop ((axisSort ⟨0, hd0⟩ pts).length / 2)) 1) q
    set wRoot := kdReportWork t q
    have hpotR : (2 ^ ((d - 1) * m) : ℝ) ≤ 2 * (wL : ℝ) := by exact_mod_cast hpot0
    have hrightR : (k : ℝ) ≤ (wR : ℝ) := by exact_mod_cast hrightLen
    have hworkR : (wRoot : ℝ) = 1 + (wL : ℝ) + (wR : ℝ) := by exact_mod_cast hworkRoot
    push_cast at hpow4
    change (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) / 4 + (k : ℝ) ≤ (wRoot : ℝ)
    linarith

end PNP.Bentley75LeeWong77KdTreeLBCore
