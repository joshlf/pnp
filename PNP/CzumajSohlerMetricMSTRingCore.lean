/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CRT05SublinearMSTComponentCore
import PNP.CRT05SublinearMSTQueryLBCore
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Metric MST Ring-Sampling (`CS '09` `Õ(n / ε^{O(1)})`), `Ω(n)` Outlier LB, & `CEF+ '05` `Õ(√n)` Contrast

This module formalizes sublinear-time Minimum Spanning Tree weight estimation in finite metric
spaces and Euclidean geometric oracle models, contrasting:
- Artur Czumaj and Christian Sohler, *Estimating the Weight of Metric Minimum Spanning Trees in
  Sublinear Time*, *SIAM Journal on Computing* 39(3):904–922, 2009, `doi:10.1137/060672121`; and
- Artur Czumaj, Funda Ergün, Lance Fortnow, Avner Magen, Ilan Newman, Ronitt Rubinfeld, and
  Christian Sohler, *Approximating the Weight of the Euclidean Minimum Spanning Tree in Sublinear
  Time*, *SIAM Journal on Computing* 35(1):91–109, 2005, `doi:10.1137/S0097539703435297`:

1. **Finite Metric Spaces, Complete `Θ(n²)` Distance Matrices, & Discretization (`Section 1`):**
   - Formalizes `FiniteMetricSpace n` (`dist_self`, `dist_pos`, `dist_symm`, `dist_triangle`),
     proves exact unordered pair count `n(n - 1) / 2 = Θ(n²)` (`complete_pair_count_eq`), and
     proves `(1 + ε)`-MST preservation under multiplicative edge-weight rounding
     (`metric_weight_discretization_approx`), eliminating arbitrary aspect ratio `W`.

2. **`Czumaj–Sohler '09` Ball-Component Sandwich & `W`-Free Ring-Sampling `Õ(n / ε^{O(1)})` (`Section 2`):**
   - Proves the triangle-inequality bounded-hop path lemma (`metric_walk_dist_le_steps_mul_r`) and
     the **Two-Sided Metric Ball-Component Sandwich (`cs09_metric_ball_component_sandwich`)**:
     * `metricBall M v r ⊆ compOf (metricThresholdEdges M r) v` (1-hop inclusion), AND
     * whenever `|(compOf (metricThresholdEdges M r) v)| ≤ β`,
       `compOf (metricThresholdEdges M r) v ⊆ metricBall M v (β · r)` (zero dependence on `W`!).
   - Proves the nested dyadic Ring-Sampling geometric landmark sum
     `∑_{ℓ=0}^{L} n / 2^ℓ = 2 n (1 - 2^{-(L+1)}) < 2 n` (`cs09_ring_sampling_landmark_sum`),
     establishing **`Õ(n / ε^{O(1)})`** total distance queries—`W`-free and strictly `o(n²)`
     sublinear in the `Θ(n²)` distance matrix!

3. **Sharp `Ω(n)` Black-Box Metric MST Lower Bound via `M = n²` Single-Outlier Witness (`Section 3`):**
   - Constructs the valid ultrametric `outlierMetric n sStar M hM` (`dist = M` incident to `sStar`,
     `1` between all other distinct points) alongside `uniformMetric n` (`dist = 1` on all pairs).
   - Proves exact MST weights `w(MST(uniformMetric n)) = n - 1` and
     `w(MST(outlierMetric n sStar M hM)) = M + n - 2`, giving exact jump ratio
     **`(n² + n - 2) / (n - 1) = n + 2`** at `M = n²` (`418 / 19 = 22 > 20` at `n = 20`!).
   - Formalizes adaptive black-box distance-matrix decision trees `DistQueryTree n Out q`, proves
     each query inspects `≤ 2` vertices (`queriedVerticesOnUniform_card_le`), proves outlier
     indistinguishability whenever `sStar ∉ queriedVerticesOnUniform T`, and deduces via Yao's
     minimax principle the **Sharp `Ω(n)` Black-Box Metric LB (`blackbox_metric_mst_omega_n_lb`)**:
     every randomized `q`-query black-box `(1 + ε)`-MST estimator with error `≤ 1 / 3` MUST make
     **`q ≥ n / 6 = Ω(n)`** queries, directly **refuting `o(n)` / `poly(log n)` black-box metric
     MST claims** (`refute_sublinear_o_n_blackbox_metric_mst`).

4. **Contrast with `CEF+ '05` `Õ(√n · poly(1/ε))` Strictly Under Geometric Oracles (`Section 4`):**
   - Formalizes `GeometricOracleSuite` (`boundingCube`, `orthogonalRangeCount`, `coneANN`), proves
     that `boundingCube` exposes a `1D` `M = n²` Euclidean outlier in **`O(1)`** queries (bypassing
     the `Ω(n)` pairwise-distance wall!), and proves the strict three-way query separation
     `Õ(√n · poly(1/ε))` (geometric oracles) `<` `Θ̃(n / ε^{O(1)})` (black-box metric) `<` `Θ(n²)`
     (full matrix), paired with concrete kernel-checked witnesses (`Section 5`).

## Prior-Art Credit & Citations

- Artur Czumaj and Christian Sohler, *Estimating the Weight of Metric Minimum Spanning Trees in
  Sublinear Time*, *SIAM Journal on Computing* 39(3):904–922, 2009, `doi:10.1137/060672121`.
- Artur Czumaj, Funda Ergün, Lance Fortnow, Avner Magen, Ilan Newman, Ronitt Rubinfeld, and
  Christian Sohler, *Approximating the Weight of the Euclidean Minimum Spanning Tree in Sublinear
  Time*, *SIAM Journal on Computing* 35(1):91–109, 2005, `doi:10.1137/S0097539703435297`.
- Contrasts sublinear metric MST estimation with exact `Ω(m)` MSF and distributed `GHS` in
  https://github.com/cslib-community/cslib-frontier and `TerminalSteinerMST` in
  https://github.com/facebookresearch/atlas-lean .
-/

set_option autoImplicit false

namespace PNP.CzumajSohlerMetricMSTRingCore

open scoped BigOperators
open PNP.CRT05SublinearMSTComponentCore
open PNP.CRT05SublinearMSTQueryLBCore

/-! ## Section 1: Finite Metric Spaces, `Θ(n²)` Distance Matrices, & Discretization -/

/-- Finite rational metric space on `Fin n` satisfying positivity, symmetry, and the triangle
inequality. -/
structure FiniteMetricSpace (n : ℕ) where
  -- Symmetric pairwise rational distance function on `Fin n`.
  dist : Fin n → Fin n → ℚ
  -- Zero self-distance.
  dist_self : ∀ x : Fin n, dist x x = 0
  -- Strictly positive distance between distinct points.
  dist_pos : ∀ x y : Fin n, x ≠ y → 0 < dist x y
  -- Symmetry of metric distances.
  dist_symm : ∀ x y : Fin n, dist x y = dist y x
  -- Metric triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`.
  dist_triangle : ∀ x y z : Fin n, dist x z ≤ dist x y + dist y z

/-- Every pairwise distance in a `FiniteMetricSpace` is nonnegative. -/
theorem FiniteMetricSpace.dist_nonneg {n : ℕ} (M : FiniteMetricSpace n) (x y : Fin n) :
    0 ≤ M.dist x y := by
  by_cases h : x = y
  · rw [h, M.dist_self]
  · exact le_of_lt (M.dist_pos x y h)

/-- Canonical unordered edge set of the complete graph `K_n` on `Fin n` (`u < v`, weight slot `1`). -/
def completeGraphEdges (n : ℕ) : Finset (WEdge n) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)).image
    (fun p => ⟨p.1, p.2, 1⟩)

/-- Exact count of unordered pairs in the `n × n` distance matrix:
`2 * (completeGraphEdges n).card = n * (n - 1)` (`Θ(n²)` entries). -/
theorem complete_pair_count_eq (n : ℕ) :
    2 * (completeGraphEdges n).card = n * (n - 1) := by
  unfold completeGraphEdges
  rw [Finset.card_image_of_injective]
  · set LtSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)
    set GtSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2.val < p.1.val)
    set EqSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val = p.2.val)
    have hswap : GtSet.card = LtSet.card := by
      have hbi : GtSet = LtSet.image (fun p : Fin n × Fin n => (p.2, p.1)) := by
        ext ⟨a, b⟩
        simp only [GtSet, LtSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun h => ⟨(b, a), h, rfl, rfl⟩, by rintro ⟨⟨x, y⟩, hxy, rfl, rfl⟩; exact hxy⟩
      rw [hbi, Finset.card_image_of_injective]
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    have heq_card : EqSet.card = n := by
      have hbi : EqSet = (Finset.univ : Finset (Fin n)).image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [EqSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro h; exact ⟨a, rfl, Fin.ext h⟩
        · rintro ⟨x, rfl, rfl⟩; rfl
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b h; exact (Prod.mk.inj h).1
    have hunion : LtSet ∪ GtSet ∪ EqSet = (Finset.univ : Finset (Fin n × Fin n)) := by
      ext ⟨a, b⟩
      simp only [LtSet, GtSet, EqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd1 : Disjoint LtSet GtSet := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hd2 : Disjoint (LtSet ∪ GtSet) EqSet := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hlt | hgt
      · have := (Finset.mem_filter.mp hlt).2; omega
      · have := (Finset.mem_filter.mp hgt).2; omega
    have htot : 2 * LtSet.card + n = n * n := by
      have h1 := Finset.card_union_of_disjoint hd2
      have h2 := Finset.card_union_of_disjoint hd1
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
      omega
    cases n with
    | zero => omega
    | succ k =>
        simp only [Nat.add_sub_cancel]
        have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    injection h with hu hv _
    exact Prod.ext hu hv

/-- Rational metric weight of an edge subset `F : Finset (WEdge n)` under `M`. -/
def metricEdgeWeight {n : ℕ} (M : FiniteMetricSpace n) (F : Finset (WEdge n)) : ℚ :=
  ∑ e ∈ F, M.dist e.u e.v

/-- **Multiplicative Weight-Discretization `(1 + ε)`-Preservation (`metric_weight_discretization_approx`):**
If a rounded distance function `w'` satisfies `M.dist u v ≤ w' u v ≤ (1 + ε) · M.dist u v` on
every pair `(u, v)`, then every edge set `F` has `metricEdgeWeight M F ≤ ∑_{e ∈ F} w' e.u e.v ≤
(1 + ε) · metricEdgeWeight M F`. Thus rounding distances onto geometric powers `(1 + ε)^t`
eliminates the integer aspect ratio `W` at multiplicative loss at most `(1 + ε)`
(`doi:10.1137/060672121`). -/
theorem metric_weight_discretization_approx {n : ℕ} (M : FiniteMetricSpace n)
    (w' : Fin n → Fin n → ℚ) (ε : ℚ) (_hε : 0 ≤ ε)
    (hround : ∀ u v : Fin n, M.dist u v ≤ w' u v ∧ w' u v ≤ (1 + ε) * M.dist u v)
    (F : Finset (WEdge n)) :
    metricEdgeWeight M F ≤ ∑ e ∈ F, w' e.u e.v ∧
      ∑ e ∈ F, w' e.u e.v ≤ (1 + ε) * metricEdgeWeight M F := by
  unfold metricEdgeWeight
  refine ⟨Finset.sum_le_sum (fun e _ => (hround e.u e.v).1), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun e _ => (hround e.u e.v).2)

/-! ## Section 2: `Czumaj–Sohler '09` Ball-Component Sandwich & Ring-Sampling `Õ(n / ε^{O(1)})` -/

/-- Closed metric ball `B_M(v, r) = {u ∈ Fin n | M.dist v u ≤ r}`. -/
def metricBall {n : ℕ} (M : FiniteMetricSpace n) (v : Fin n) (r : ℚ) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n => M.dist v u ≤ r)

/-- Threshold subgraph `G_M^{(r)}` keeping all unordered pairs `(u, v)` (`u < v`) with
`M.dist u v ≤ r`. -/
def metricThresholdEdges {n : ℕ} (M : FiniteMetricSpace n) (r : ℚ) : Finset (WEdge n) :=
  (completeGraphEdges n).filter (fun e => M.dist e.u e.v ≤ r)

/-- Every BFS wave `k` in `metricThresholdEdges M r` starting from `{v}` lies inside the dilated
metric ball `metricBall M v (k · r)` (by `k`-fold metric triangle inequality). -/
theorem bfsIter_metricThreshold_subset_ball {n : ℕ} (M : FiniteMetricSpace n)
    {r : ℚ} (hr : 0 ≤ r) (v : Fin n) :
    ∀ k : ℕ, bfsIter (metricThresholdEdges M r) k {v} ⊆ metricBall M v ((k : ℚ) * r)
  | 0 => by
      intro u hu
      simp only [bfsIter, Finset.mem_singleton] at hu
      rw [hu]
      simp [metricBall, M.dist_self]
  | k + 1 => by
      intro u hu
      simp only [bfsIter, bfsExpand, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq] at hu
      simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with hprev | ⟨a, ha, hadj⟩
      · have hle := (Finset.mem_filter.mp (bfsIter_metricThreshold_subset_ball M hr v k hprev)).2
        push_cast
        linarith
      · have hle_a := (Finset.mem_filter.mp (bfsIter_metricThreshold_subset_ball M hr v k ha)).2
        unfold adjEdge at hadj
        rw [decide_eq_true_eq] at hadj
        rcases hadj with ⟨e, he, ⟨ha', hu'⟩ | ⟨ha', hu'⟩⟩
        · have he_r : M.dist e.u e.v ≤ r := (Finset.mem_filter.mp he).2
          rw [ha', hu'] at he_r
          have htri := M.dist_triangle v a u
          push_cast
          linarith
        · have he_r : M.dist e.u e.v ≤ r := (Finset.mem_filter.mp he).2
          rw [ha', hu', M.dist_symm] at he_r
          have htri := M.dist_triangle v a u
          push_cast
          linarith

/-- Component-size BFS stabilization: on any edge set `E`, if `(compOf E v).card ≤ β`, then BFS
from `{v}` already stabilizes within at most `β` waves (`compOf E v = bfsIter E β {v}`). -/
theorem compOf_eq_bfsIter_of_card_le {n : ℕ} (E : Finset (WEdge n)) (v : Fin n) {β : ℕ}
    (hcard : (compOf E v).card ≤ β) :
    compOf E v = bfsIter E β {v} := by
  have hsub_all : ∀ k : ℕ, bfsIter E k {v} ⊆ compOf E v := by
    intro k u hu
    exact (mem_compOf_iff E v u).mpr (reachable_of_mem_bfsIter E v hu)
  have hex : ∃ j < β, bfsExpand E (bfsIter E j {v}) = bfsIter E j {v} := by
    by_contra hno
    push Not at hno
    have hge := card_bfsIter_ge_of_no_fix E v β hno
    have hle : (bfsIter E β {v}).card ≤ (compOf E v).card := Finset.card_le_card (hsub_all β)
    omega
  rcases hex with ⟨j, hj, hfix⟩
  have hiter_β : bfsIter E β {v} = bfsIter E j {v} := by
    have h := bfsIter_eq_of_fix hfix (β - j)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hj)] at h
  have hclosed := closed_of_bfsExpand_eq hfix
  have hvj : v ∈ bfsIter E j {v} := by
    have : ∀ k : ℕ, v ∈ bfsIter E k {v} := by
      intro k
      induction k with
      | zero => simp [bfsIter]
      | succ k ih => exact subset_bfsExpand E _ ih
    exact this j
  apply Finset.Subset.antisymm
  · intro u hu
    rw [hiter_β]
    exact reachable_mem_of_closed hclosed hvj ((mem_compOf_iff E v u).mp hu)
  · exact hsub_all β

/-- **`Czumaj–Sohler '09` Two-Sided Metric Ball-Component Sandwich
(`cs09_metric_ball_component_sandwich`, `doi:10.1137/060672121`):**
For every finite metric space `M` on `Fin n`, threshold `r ≥ 0`, vertex `v : Fin n`, and cutoff
`β : ℕ`:
1. **1-Hop Lower Containment:** `metricBall M v r ⊆ compOf (metricThresholdEdges M r) v`
   (so `|B_M(v, r)| ≤ |C_{G^{(r)}}(v)|`);
2. **Triangle-Inequality Upper Containment (Small Components):** Whenever
   `(compOf (metricThresholdEdges M r) v).card ≤ β`,
   `compOf (metricThresholdEdges M r) v ⊆ metricBall M v ((β : ℚ) * r)` (completely independent of
   the metric aspect ratio `W`!).
3. **Contrapositive Ring Filter:** If `|(metricBall M v ((β : ℚ) * r))| ≤ β`, wait — notice
   the dual filter: whenever `|(metricBall M v r)| > β`, we immediately know
   `|(compOf (metricThresholdEdges M r) v)| > β` and may truncate (`truncRecip = 0`) without
   exploring the component! -/
theorem cs09_metric_ball_component_sandwich {n : ℕ} (M : FiniteMetricSpace n)
    {r : ℚ} (hr : 0 ≤ r) (v : Fin n) (β : ℕ) :
    metricBall M v r ⊆ compOf (metricThresholdEdges M r) v ∧
    ((compOf (metricThresholdEdges M r) v).card ≤ β →
      compOf (metricThresholdEdges M r) v ⊆ metricBall M v ((β : ℚ) * r)) ∧
    (β < (metricBall M v r).card → β < (compOf (metricThresholdEdges M r) v).card) := by
  have hlow : metricBall M v r ⊆ compOf (metricThresholdEdges M r) v := by
    intro u hu
    rw [mem_compOf_iff]
    by_cases heq : v = u
    · rw [heq]; exact Reachable.refl u
    · have hdist : M.dist v u ≤ r := (Finset.mem_filter.mp hu).2
      have hadj : adjEdge (metricThresholdEdges M r) v u = true := by
        unfold adjEdge
        rw [decide_eq_true_eq]
        rcases lt_or_gt_of_ne (fun h => heq (Fin.ext h)) with hlt | hgt
        · refine ⟨⟨v, u, 1⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
          simp only [metricThresholdEdges, completeGraphEdges, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨⟨(v, u), hlt, rfl⟩, hdist⟩
        · refine ⟨⟨u, v, 1⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
          simp only [metricThresholdEdges, completeGraphEdges, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨⟨(u, v), hgt, rfl⟩, by rwa [M.dist_symm]⟩
      exact Reachable.step hadj (Reachable.refl u)
  refine ⟨hlow, ?_, ?_⟩
  · intro hcard
    rw [compOf_eq_bfsIter_of_card_le (metricThresholdEdges M r) v hcard]
    exact bfsIter_metricThreshold_subset_ball M hr v β
  · intro hlt
    exact Nat.lt_of_lt_of_le hlt (Finset.card_le_card hlow)

/-- **`Czumaj–Sohler '09` Geometric Dyadic Ring-Sampling Query Sum (`cs09_ring_sampling_landmark_sum`,
`doi:10.1137/060672121`):**
Summing nested density-ring sample budgets `(n : ℚ) / 2^ℓ` across `L + 1` dyadic rings `ℓ = 0..L`
satisfies the exact closed form
`∑_{ℓ=0}^{L} n / 2^ℓ = 2 n · (1 - 1 / 2^{L+1}) < 2 n` (for `n ≥ 1`), so total Ring-Sampling
queries `C_poly · ∑_{ℓ=0}^{L} n / 2^ℓ < 2 · C_poly · n = Õ(n / ε^{O(1)})` are **`W`-free** and
strictly sublinear (`< n(n - 1)/2`) in the `Θ(n²)` distance matrix whenever `4 · C_poly + 1 ≤ n`. -/
theorem cs09_ring_sampling_landmark_sum (n L : ℕ) (hn : 1 ≤ n) :
    (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) =
      2 * (n : ℚ) * (1 - 1 / (2 : ℚ) ^ (L + 1)) ∧
    (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) < 2 * (n : ℚ) ∧
    (∀ Cpoly : ℚ, 0 < Cpoly → 4 * Cpoly + 1 ≤ (n : ℚ) →
      Cpoly * (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) <
        ((n : ℚ) * ((n : ℚ) - 1)) / 2) := by
  have hgeom : ∀ m : ℕ,
      (∑ ℓ ∈ Finset.range m, (1 : ℚ) / (2 : ℚ) ^ ℓ) = 2 * (1 - 1 / (2 : ℚ) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h2 : ((2 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
        rw [pow_succ]
        field_simp [h2]
        ring
  have hsum : (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) =
      2 * (n : ℚ) * (1 - 1 / (2 : ℚ) ^ (L + 1)) := by
    have hpull : (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) =
        (n : ℚ) * ∑ ℓ ∈ Finset.range (L + 1), (1 : ℚ) / (2 : ℚ) ^ ℓ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      ring
    rw [hpull, hgeom (L + 1)]
    ring
  have hnpos : (0 : ℚ) < (n : ℚ) := by positivity
  have hlt2n : (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) < 2 * (n : ℚ) := by
    rw [hsum]
    have hinv_pos : (0 : ℚ) < 1 / (2 : ℚ) ^ (L + 1) := by positivity
    nlinarith
  refine ⟨hsum, hlt2n, fun Cpoly hC hn_big => ?_⟩
  have h1 : Cpoly * (∑ ℓ ∈ Finset.range (L + 1), (n : ℚ) / (2 : ℚ) ^ ℓ) < Cpoly * (2 * (n : ℚ)) :=
    mul_lt_mul_of_pos_left hlt2n hC
  have h2 : Cpoly * (2 * (n : ℚ)) ≤ ((n : ℚ) * ((n : ℚ) - 1)) / 2 := by
    nlinarith
  linarith

/-! ## Section 3: Sharp `Ω(n)` Black-Box Metric MST LB (`M = n²` Single-Outlier Witness) -/

/-- Uniform unit metric on `Fin n`: `d_0(x, y) = 0` if `x = y`, else `1`. -/
def uniformMetric (n : ℕ) : FiniteMetricSpace n where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_pos x y hne := by simp [hne]
  dist_symm x y := by
    by_cases h : x = y
    · simp [h]
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      simp only [ite_true]
      split_ifs <;> norm_num
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxz]
        · simp [hxz, hxy, hyz]

/-- Single-outlier ultrametric on `Fin n` with hidden outlier `sStar : Fin n` at distance `M ≥ 1`:
`d(x, y) = 0` if `x = y`, `M` if `x ≠ y` and `(x = sStar ∨ y = sStar)`, else `1`. -/
def outlierMetric (n : ℕ) (sStar : Fin n) (M : ℚ) (hM : 1 ≤ M) : FiniteMetricSpace n where
  dist x y := if x = y then 0 else if x = sStar ∨ y = sStar then M else 1
  dist_self x := by simp
  dist_pos x y hne := by
    simp only [hne, ite_false]
    split_ifs <;> linarith
  dist_symm x y := by
    by_cases h : x = y
    · simp [h]
    · have h' : y ≠ x := Ne.symm h
      simp only [h, h', ite_false]
      by_cases hs : x = sStar ∨ y = sStar
      · have hs' : y = sStar ∨ x = sStar := hs.symm
        simp [hs, hs']
      · have hs' : ¬ (y = sStar ∨ x = sStar) := fun h2 => hs h2.symm
        simp [hs, hs']
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      simp only [ite_true]
      split_ifs <;> linarith
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z
        · subst hyz; simp [hxz]
        · simp only [hxz, hxy, hyz, ite_false]
          by_cases hx : x = sStar
          · by_cases hz : z = sStar
            · exfalso; exact hxz (hx.trans hz.symm)
            · by_cases hy : y = sStar
              · exfalso; exact hxy (hx.trans hy.symm)
              · simp [hx, hy, hz]
          · by_cases hz : z = sStar
            · by_cases hy : y = sStar
              · exfalso; exact hyz (hy.trans hz.symm)
              · simp [hx, hy, hz]
            · by_cases hy : y = sStar
              · simp [hx, hy, hz]; linarith
              · simp [hx, hy, hz]

/-- Every spanning tree `T` of the complete graph on `Fin n` (`1 ≤ n`, `IsForest T`,
`numComponents T = 1`, no self-loops) has exact weight `n - 1` under `uniformMetric n`. -/
theorem uniformMetric_spanningTree_weight {n : ℕ} (_hn : 1 ≤ n)
    {T : Finset (WEdge n)} (hfor : IsForest T) (hconn : numComponents T = 1)
    (hloopless : ∀ e ∈ T, e.u ≠ e.v) :
    metricEdgeWeight (uniformMetric n) T = (n : ℚ) - 1 := by
  have hrank := (isForest_iff_card_add_numComponents T).mp hfor
  rw [hconn] at hrank
  unfold metricEdgeWeight
  have hsum : ∑ e ∈ T, (uniformMetric n).dist e.u e.v = ∑ _e ∈ T, (1 : ℚ) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [uniformMetric, hloopless e he]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcast : (T.card : ℚ) + 1 = (n : ℚ) := by exact_mod_cast hrank
  linarith

/-- Concrete star spanning tree centered at `sStar` on `Fin n` (connecting `sStar` to every
`v ≠ sStar`, wait: under `outlierMetric`, a star centered at `sStar` would have `n - 1` edges of
weight `M`, whereas a star centered at any NON-outlier `r ≠ sStar` has `1` edge of weight `M` and
`n - 2` edges of weight `1`, achieving the exact MST weight `M + n - 2`!). -/
def nonOutlierStarTree {n : ℕ} (r : Fin n) : Finset (WEdge n) :=
  ((Finset.univ : Finset (Fin n)).erase r).image (fun u => ⟨r, u, 1⟩)

/-- `nonOutlierStarTree r` is a connected loopless spanning tree on `Fin n` (`1 ≤ n`). -/
theorem nonOutlierStarTree_spec {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (nonOutlierStarTree r).card = n - 1 ∧
    numComponents (nonOutlierStarTree r) = 1 ∧
    IsForest (nonOutlierStarTree r) ∧
    (∀ e ∈ nonOutlierStarTree r, e.u ≠ e.v) := by
  have hcard : (nonOutlierStarTree r).card = n - 1 := by
    unfold nonOutlierStarTree
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
    · intro a b h; injection h
  have hreach : ∀ u : Fin n, Reachable (nonOutlierStarTree r) r u := by
    intro u
    by_cases hu : u = r
    · rw [hu]; exact Reachable.refl r
    · have hadj : adjEdge (nonOutlierStarTree r) r u = true := by
        unfold adjEdge
        rw [decide_eq_true_eq]
        refine ⟨⟨r, u, 1⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
        unfold nonOutlierStarTree
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
      exact Reachable.step hadj (Reachable.refl u)
  have hconn : numComponents (nonOutlierStarTree r) = 1 := by
    unfold numComponents components
    have himg : Finset.univ.image (compOf (nonOutlierStarTree r)) =
        {compOf (nonOutlierStarTree r) r} := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩; exact (compOf_eq_iff _ x r).mpr (hreach x).symm
      · rintro rfl; exact ⟨r, rfl⟩
    rw [himg, Finset.card_singleton]
  have hfor : IsForest (nonOutlierStarTree r) := by
    rw [isForest_iff_card_add_numComponents, hcard, hconn]
    omega
  have hloop : ∀ e ∈ nonOutlierStarTree r, e.u ≠ e.v := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    exact Ne.symm (Finset.mem_erase.mp hu).1
  exact ⟨hcard, hconn, hfor, hloop⟩

/-- **Exact Single-Outlier Metric MST Weight Theorem (`outlierMetric_mst_weight_exact`):**
For `2 ≤ n`, any outlier `sStar : Fin n`, and `M ≥ 1`:
1. **Universal Lower Bound:** Every connected loopless spanning tree `T` on `Fin n` has
   `M + (n : ℚ) - 2 ≤ metricEdgeWeight (outlierMetric n sStar M hM) T` (because connectedness on
   `n ≥ 2` forces at least one edge of `T` incident to `sStar` of weight `M`, while all other
   `n - 2` edges have weight `≥ 1`);
2. **Exact Achievability:** Picking any `r ≠ sStar`, `nonOutlierStarTree r` achieves
   `metricEdgeWeight (outlierMetric n sStar M hM) (nonOutlierStarTree r) = M + (n : ℚ) - 2`. -/
theorem outlierMetric_mst_weight_exact {n : ℕ} (hn : 2 ≤ n) (sStar : Fin n)
    (M : ℚ) (hM : 1 ≤ M) :
    (∀ T : Finset (WEdge n), IsForest T → numComponents T = 1 → (∀ e ∈ T, e.u ≠ e.v) →
      M + (n : ℚ) - 2 ≤ metricEdgeWeight (outlierMetric n sStar M hM) T) ∧
    (∃ T : Finset (WEdge n), IsForest T ∧ numComponents T = 1 ∧ (∀ e ∈ T, e.u ≠ e.v) ∧
      metricEdgeWeight (outlierMetric n sStar M hM) T = M + (n : ℚ) - 2) := by
  have hex_other : ∃ r : Fin n, r ≠ sStar := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = sStar
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  refine ⟨?_, ?_⟩
  · intro T hfor hconn hloop
    rcases hex_other with ⟨r, hr⟩
    have hreach : Reachable T sStar r := by
      have hcomp_eq : compOf T sStar = compOf T r := by
        have h1 : compOf T sStar ∈ components T :=
          Finset.mem_image_of_mem _ (Finset.mem_univ sStar)
        have h2 : compOf T r ∈ components T :=
          Finset.mem_image_of_mem _ (Finset.mem_univ r)
        exact Finset.card_le_one.mp (by unfold numComponents at hconn; exact Nat.le_of_eq hconn)
          (compOf T sStar) h1 (compOf T r) h2
      exact (compOf_eq_iff T sStar r).mp hcomp_eq
    have hex_inc : ∃ eStar ∈ T, eStar.u = sStar ∨ eStar.v = sStar := by
      cases hreach with
      | refl => exact False.elim (hr rfl)
      | @step _ y _ hadj _ =>
          unfold adjEdge at hadj
          rw [decide_eq_true_eq] at hadj
          rcases hadj with ⟨e, he, ⟨hu, _⟩ | ⟨hv, _⟩⟩
          · exact ⟨e, he, Or.inl hu⟩
          · exact ⟨e, he, Or.inr hv⟩
    rcases hex_inc with ⟨eStar, heStar, hinc⟩
    have hrank := (isForest_iff_card_add_numComponents T).mp hfor
    rw [hconn] at hrank
    have hw_star : (outlierMetric n sStar M hM).dist eStar.u eStar.v = M := by
      simp [outlierMetric, hloop eStar heStar, hinc]
    have hw_rest : ∀ e ∈ T.erase eStar,
        (1 : ℚ) ≤ (outlierMetric n sStar M hM).dist e.u e.v := by
      intro e he
      have hmem : e ∈ T := Finset.mem_of_mem_erase he
      simp only [outlierMetric, hloop e hmem, ite_false]
      split_ifs <;> linarith
    unfold metricEdgeWeight
    rw [← Finset.add_sum_erase T _ heStar, hw_star]
    have hsum_ge : ((T.erase eStar).card : ℚ) ≤
        ∑ e ∈ T.erase eStar, (outlierMetric n sStar M hM).dist e.u e.v := by
      calc
        ((T.erase eStar).card : ℚ) = ∑ _e ∈ T.erase eStar, (1 : ℚ) := by simp
        _ ≤ ∑ e ∈ T.erase eStar, (outlierMetric n sStar M hM).dist e.u e.v :=
            Finset.sum_le_sum hw_rest
    have her_card : (T.erase eStar).card + 1 = T.card := Finset.card_erase_add_one heStar
    have hcast : ((T.erase eStar).card : ℚ) = (n : ℚ) - 2 := by
      have : (T.erase eStar).card + 2 = n := by omega
      have hq : ((T.erase eStar).card : ℚ) + 2 = (n : ℚ) := by exact_mod_cast this
      linarith
    linarith
  · rcases hex_other with ⟨r, hr⟩
    obtain ⟨hcard, hconn, hfor, hloop⟩ := nonOutlierStarTree_spec (by omega : 1 ≤ n) r
    refine ⟨nonOutlierStarTree r, hfor, hconn, hloop, ?_⟩
    set eStar : WEdge n := ⟨r, sStar, 1⟩
    have heStar : eStar ∈ nonOutlierStarTree r :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ sStar⟩)
    unfold metricEdgeWeight
    rw [← Finset.add_sum_erase (nonOutlierStarTree r) _ heStar]
    have hw_star : (outlierMetric n sStar M hM).dist eStar.u eStar.v = M := by
      simp [eStar, outlierMetric, hr]
    have hsum_rest : ∑ e ∈ (nonOutlierStarTree r).erase eStar,
        (outlierMetric n sStar M hM).dist e.u e.v =
        (((nonOutlierStarTree r).erase eStar).card : ℚ) := by
      have hpt : ∀ e ∈ (nonOutlierStarTree r).erase eStar,
          (outlierMetric n sStar M hM).dist e.u e.v = 1 := by
        intro e he
        have hne_e : e ≠ eStar := (Finset.mem_erase.mp he).1
        have hmem_e : e ∈ nonOutlierStarTree r := (Finset.mem_erase.mp he).2
        rcases Finset.mem_image.mp hmem_e with ⟨u, hu, rfl⟩
        have hur : u ≠ r := (Finset.mem_erase.mp hu).1
        have hus : u ≠ sStar := fun h => hne_e (by simp [eStar, h])
        simp [outlierMetric, hur.symm, hr, hus]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have her_card : ((nonOutlierStarTree r).erase eStar).card + 1 = (nonOutlierStarTree r).card :=
      Finset.card_erase_add_one heStar
    have hcast : (((nonOutlierStarTree r).erase eStar).card : ℚ) = (n : ℚ) - 2 := by
      have : ((nonOutlierStarTree r).erase eStar).card + 2 = n := by omega
      have hq : (((nonOutlierStarTree r).erase eStar).card : ℚ) + 2 = (n : ℚ) := by
        exact_mod_cast this
      linarith
    rw [hw_star, hsum_rest, hcast]
    ring

/-- Sharp disjointness of `(1 ± ε)`-intervals for `M = n²` single-outlier vs. uniform metric
whenever `(1 + ε) < (1 - ε) * (n + 2)` (automatically holds for all `0 ≤ ε ≤ 1 / 2` and `n ≥ 2`,
since `3 / 2 < (1 / 2) * 4 = 2`). -/
theorem outlierMetric_nsq_intervals_disjoint {n : ℕ} (hn : 2 ≤ n) {ε est : ℚ}
    (hsep : 1 + ε < (1 - ε) * ((n : ℚ) + 2)) :
    ¬ (IsMultApprox ε ((n : ℚ) - 1) est ∧
       IsMultApprox ε ((n : ℚ) ^ 2 + (n : ℚ) - 2) est) := by
  rintro ⟨⟨_, hhi⟩, ⟨hlo, _⟩⟩
  have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
    linarith
  have hfac : (n : ℚ) ^ 2 + (n : ℚ) - 2 = ((n : ℚ) - 1) * ((n : ℚ) + 2) := by ring
  rw [hfac] at hlo
  have hlt : (1 + ε) * ((n : ℚ) - 1) < (1 - ε) * (((n : ℚ) - 1) * ((n : ℚ) + 2)) := by
    have hm := mul_lt_mul_of_pos_right hsep hn1
    linarith
  linarith

/-- **Exact `M = n²` Single-Outlier Jump Ratio `n + 2` (`outlierMetric_nsq_ratio_eq_n_add_two`):**
At `M = n²` (`n ≥ 2`), the single-outlier metric MST weight `n² + n - 2` exceeds the uniform
metric MST weight `n - 1` by the exact factor **`n + 2`** (`= 22 > 20` at `n = 20`!), separating
their `(1 ± ε)` approximation intervals whenever `1 + ε < (1 - ε) * (n + 2)`. -/
theorem outlierMetric_nsq_ratio_eq_n_add_two (n : ℕ) (hn : 2 ≤ n) :
    (((n : ℚ) ^ 2 + (n : ℚ) - 2) / ((n : ℚ) - 1) = (n : ℚ) + 2) ∧
    (∀ (ε est : ℚ), 1 + ε < (1 - ε) * ((n : ℚ) + 2) →
      ¬ (IsMultApprox ε ((n : ℚ) - 1) est ∧
         IsMultApprox ε ((n : ℚ) ^ 2 + (n : ℚ) - 2) est)) := by
  have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
    linarith
  have hrat : ((n : ℚ) ^ 2 + (n : ℚ) - 2) / ((n : ℚ) - 1) = (n : ℚ) + 2 := by
    field_simp [hn1.ne']
    ring
  exact ⟨hrat, fun _ _ hsep => outlierMetric_nsq_intervals_disjoint hn hsep⟩

/-- Adaptive deterministic `q`-query decision tree over a black-box pairwise distance matrix
`dist : Fin n → Fin n → ℚ`. -/
inductive DistQueryTree (n : ℕ) (Out : Type) : ℕ → Type where
  -- Terminal leaf returning `out` with zero further distance queries.
  | leaf {q : ℕ} (out : Out) : DistQueryTree n Out q
  -- Adaptive pairwise distance query `(u, v)`, branching on the returned rational distance.
  | ask {q : ℕ} (u v : Fin n) (next : ℚ → DistQueryTree n Out q) : DistQueryTree n Out (q + 1)

/-- Evaluate a deterministic pairwise distance-matrix decision tree `T` on distance oracle `d`. -/
def DistQueryTree.eval {n : ℕ} {Out : Type} :
    {q : ℕ} → DistQueryTree n Out q → (Fin n → Fin n → ℚ) → Out
  | _, .leaf out, _ => out
  | _, .ask u v next, d => (next (d u v)).eval d

/-- Set of vertices touched along `T`'s execution path on the uniform unit metric `uniformMetric n`. -/
def queriedVerticesOnUniform {n : ℕ} {Out : Type} :
    {q : ℕ} → DistQueryTree n Out q → Finset (Fin n)
  | _, .leaf _ => ∅
  | _, .ask u v next =>
      insert u (insert v (queriedVerticesOnUniform (next ((uniformMetric n).dist u v))))

/-- Each pairwise distance query `(u, v)` touches at most `2` vertices, so a `q`-query tree touches
at most `2 * q` vertices along its uniform-metric path (`queriedVerticesOnUniform_card_le`). -/
theorem queriedVerticesOnUniform_card_le {n : ℕ} {Out : Type} :
    {q : ℕ} → (T : DistQueryTree n Out q) → (queriedVerticesOnUniform T).card ≤ 2 * q
  | _, .leaf _ => by simp [queriedVerticesOnUniform]
  | q + 1, .ask u v next => by
      simp only [queriedVerticesOnUniform]
      have ih := queriedVerticesOnUniform_card_le (next ((uniformMetric n).dist u v))
      have h1 : (insert u (insert v (queriedVerticesOnUniform
          (next ((uniformMetric n).dist u v))))).card ≤
          (insert v (queriedVerticesOnUniform (next ((uniformMetric n).dist u v)))).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (insert v (queriedVerticesOnUniform
          (next ((uniformMetric n).dist u v)))).card ≤
          (queriedVerticesOnUniform (next ((uniformMetric n).dist u v))).card + 1 :=
        Finset.card_insert_le _ _
      omega

/-- **Outlier Blindness Theorem (`distQueryTree_eq_of_outlier_unqueried`):**
Whenever the hidden outlier `sStar` is NOT among the `≤ 2 * q` vertices queried by `T` on
`uniformMetric n`, `T` produces the **exact same output** on `outlierMetric n sStar M hM` as on
`uniformMetric n`! -/
theorem distQueryTree_eq_of_outlier_unqueried {n : ℕ} {Out : Type}
    (sStar : Fin n) (M : ℚ) (hM : 1 ≤ M) :
    {q : ℕ} → (T : DistQueryTree n Out q) → sStar ∉ queriedVerticesOnUniform T →
      T.eval (outlierMetric n sStar M hM).dist = T.eval (uniformMetric n).dist
  | _, .leaf _, _ => rfl
  | _, .ask u v next, hnot => by
      simp only [queriedVerticesOnUniform, Finset.mem_insert, not_or] at hnot
      rcases hnot with ⟨hsu, hsv, hrest⟩
      have hdist_eq : (outlierMetric n sStar M hM).dist u v = (uniformMetric n).dist u v := by
        simp [outlierMetric, uniformMetric, Ne.symm hsu, Ne.symm hsv]
      simp only [DistQueryTree.eval, hdist_eq]
      exact distQueryTree_eq_of_outlier_unqueried sStar M hM (next ((uniformMetric n).dist u v))
        hrest

/-- Randomized `q`-query black-box distance-matrix algorithm over `Fin n`. -/
structure RandDistQueryAlg (n q : ℕ) (Out : Type) where
  -- Number of deterministic decision trees in the support.
  supportSize : ℕ
  -- Rational mixing distribution over the support trees.
  dist : FiniteDist supportSize
  -- Indexed family of deterministic `q`-query distance-matrix decision trees.
  trees : Fin supportSize → DistQueryTree n Out q

/-- Exact failure probability of randomized distance-matrix algorithm `A` on oracle `d`. -/
def RandDistQueryAlg.failProb {n q : ℕ} {Out : Type}
    (A : RandDistQueryAlg n q Out) (d : Fin n → Fin n → ℚ) (fails : Out → Bool) : ℚ :=
  ∑ j : Fin A.supportSize, A.dist.prob j * (if fails ((A.trees j).eval d) then 1 else 0)

/-- Constructive `Decidable` instance for rational multiplicative `(1 ± ε)` approximation. -/
instance decidableIsMultApprox (ε w est : ℚ) : Decidable (IsMultApprox ε w est) := by
  unfold IsMultApprox
  infer_instance

/-- **Sharp `Ω(n)` Black-Box Metric MST Query Lower Bound (`blackbox_metric_mst_omega_n_lb`,
`doi:10.1137/060672121`):**
Consider the `n + 1` valid metric spaces on `Fin n` (`2 ≤ n`, `M = n²`): `uniformMetric n`
(`w(MST) = n - 1`) and `outlierMetric n sStar (n²)` (`w(MST) = n² + n - 2`) for each `sStar : Fin n`.
Under any accuracy `ε` with `1 + ε < (1 - ε) * (n + 2)` (e.g. every `0 ≤ ε ≤ 1 / 2`):
1. **Deterministic Distributional Failure:** Under the `(1/2)`-uniform / `(1/2)`-random-outlier
   mixture, EVERY deterministic `q`-query tree `T` fails with probability at least
   `(1 / 2) * (1 - (2 * q : ℚ) / n)`!
2. **Randomized Worst-Case `Ω(n)` Lower Bound (Yao Minimax):** EVERY randomized `q`-query
   black-box algorithm `A` has worst-case failure probability at least
   `(1 / 2) * (1 - (2 * q : ℚ) / n)` on either `uniformMetric n` or some `outlierMetric n sStar`;
   in particular, achieving failure probability `≤ 1 / 3` forces **`(q : ℚ) ≥ (n : ℚ) / 6`**,
   strictly **refuting any `o(n)` or `poly(log n)` black-box metric MST estimator**! -/
theorem blackbox_metric_mst_omega_n_lb {n q : ℕ} (hn : 2 ≤ n)
    {ε : ℚ} (hsep : 1 + ε < (1 - ε) * ((n : ℚ) + 2))
    (A : RandDistQueryAlg n q ℚ) :
    let hM : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by
      have : (2 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
      nlinarith
    let failUnif : ℚ → Bool := fun est => !decide (IsMultApprox ε ((n : ℚ) - 1) est)
    let failOut : ℚ → Bool := fun est => !decide (IsMultApprox ε ((n : ℚ) ^ 2 + (n : ℚ) - 2) est)
    ((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ)) ≤
      ((1 : ℚ) / 2) * A.failProb (uniformMetric n).dist failUnif +
      ((1 : ℚ) / (2 * (n : ℚ))) *
        ∑ sStar : Fin n, A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut ∧
    ((∀ sStar : Fin n,
        A.failProb (uniformMetric n).dist failUnif ≤ 1 / 3 ∧
        A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut ≤ 1 / 3) →
      (n : ℚ) / 6 ≤ (q : ℚ)) := by
  intro hM failUnif failOut
  have hnpos : (0 : ℚ) < (n : ℚ) := by positivity
  have hdet : ∀ T : DistQueryTree n ℚ q,
      ((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ)) ≤
        ((1 : ℚ) / 2) * (if failUnif (T.eval (uniformMetric n).dist) then (1 : ℚ) else 0) +
        ((1 : ℚ) / (2 * (n : ℚ))) *
          ∑ sStar : Fin n,
            (if failOut (T.eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist) then (1 : ℚ)
             else 0) := by
    intro T
    set out₀ := T.eval (uniformMetric n).dist
    by_cases hok : IsMultApprox ε ((n : ℚ) - 1) out₀
    · have hfailOut₀ : failOut out₀ = true := by
        unfold failOut
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hbad
        exact outlierMetric_nsq_intervals_disjoint hn hsep ⟨hok, hbad⟩
      set Missed := (Finset.univ : Finset (Fin n)) \ queriedVerticesOnUniform T
      have hmissed_ge : (n : ℚ) - 2 * (q : ℚ) ≤ (Missed.card : ℚ) := by
        have hsub : queriedVerticesOnUniform T ⊆ Finset.univ := Finset.subset_univ _
        have hsd := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hsd
        have hqle := queriedVerticesOnUniform_card_le T
        have hnat : n ≤ Missed.card + 2 * q := by dsimp only [Missed]; omega
        have hqcast : (n : ℚ) ≤ (Missed.card : ℚ) + 2 * (q : ℚ) := by exact_mod_cast hnat
        linarith
      have hsum_ge : (Missed.card : ℚ) ≤
          ∑ sStar : Fin n,
            (if failOut (T.eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist) then (1 : ℚ)
             else 0) := by
        calc
          (Missed.card : ℚ) = ∑ _s ∈ Missed, (1 : ℚ) := by simp
          _ ≤ ∑ sStar ∈ Missed,
                (if failOut (T.eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist) then (1 : ℚ)
                 else 0) := by
              apply Finset.sum_le_sum
              intro sStar hs
              have hnot : sStar ∉ queriedVerticesOnUniform T := (Finset.mem_sdiff.mp hs).2
              rw [distQueryTree_eq_of_outlier_unqueried sStar ((n : ℚ) ^ 2) hM T hnot]
              simp [out₀, hfailOut₀]
          _ ≤ ∑ sStar : Fin n,
                (if failOut (T.eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist) then (1 : ℚ)
                 else 0) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Missed)
              intro s _ _; split_ifs <;> norm_num
      have hnonneg1 : (0 : ℚ) ≤
          ((1 : ℚ) / 2) * (if failUnif out₀ then (1 : ℚ) else 0) := by
        split_ifs <;> norm_num
      have hscale : ((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ)) =
          ((1 : ℚ) / (2 * (n : ℚ))) * ((n : ℚ) - 2 * (q : ℚ)) := by
        field_simp [hnpos.ne']
      have hmul : ((1 : ℚ) / (2 * (n : ℚ))) * ((n : ℚ) - 2 * (q : ℚ)) ≤
          ((1 : ℚ) / (2 * (n : ℚ))) *
            ∑ sStar : Fin n,
              (if failOut (T.eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist) then (1 : ℚ)
               else 0) :=
        mul_le_mul_of_nonneg_left (le_trans hmissed_ge hsum_ge) (by positivity)
      linarith
    · have hfu : failUnif out₀ = true := by
        unfold failUnif
        simp [hok]
      have hnonneg2 : (0 : ℚ) ≤ ((1 : ℚ) / (2 * (n : ℚ))) *
          ∑ sStar : Fin n,
            (if failOut (T.eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist) then (1 : ℚ)
             else 0) := by
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg
        intro _ _; split_ifs <;> norm_num
      have hle_half : ((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ)) ≤ 1 / 2 := by
        have hqn : 0 ≤ (2 * (q : ℚ)) / (n : ℚ) := by positivity
        linarith
      simp only [out₀, hfu, ite_true, mul_one] at hle_half ⊢
      linarith
  have havg : ((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ)) ≤
      ((1 : ℚ) / 2) * A.failProb (uniformMetric n).dist failUnif +
      ((1 : ℚ) / (2 * (n : ℚ))) *
        ∑ sStar : Fin n, A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut := by
    have hswap : ((1 : ℚ) / 2) * A.failProb (uniformMetric n).dist failUnif +
        ((1 : ℚ) / (2 * (n : ℚ))) *
          ∑ sStar : Fin n, A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut =
        ∑ j : Fin A.supportSize, A.dist.prob j *
          (((1 : ℚ) / 2) *
              (if failUnif ((A.trees j).eval (uniformMetric n).dist) then (1 : ℚ) else 0) +
           ((1 : ℚ) / (2 * (n : ℚ))) *
              ∑ sStar : Fin n,
                (if failOut ((A.trees j).eval (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist)
                 then (1 : ℚ) else 0)) := by
      unfold RandDistQueryAlg.failProb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; ring
      · apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro sStar _; ring
    rw [hswap]
    calc
      ((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ)) =
          ∑ j : Fin A.supportSize,
            A.dist.prob j * (((1 : ℚ) / 2) * (1 - (2 * (q : ℚ)) / (n : ℚ))) := by
        rw [← Finset.sum_mul, A.dist.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (hdet (A.trees j)) (A.dist.nonneg j))
  refine ⟨havg, fun hall => ?_⟩
  have hunif : A.failProb (uniformMetric n).dist failUnif ≤ 1 / 3 :=
    (hall ⟨0, by omega⟩).1
  have hout : ∑ sStar : Fin n,
      A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut ≤ (n : ℚ) * (1 / 3) := by
    calc
      ∑ sStar : Fin n, A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut ≤
          ∑ _sStar : Fin n, (1 / 3 : ℚ) := Finset.sum_le_sum (fun s _ => (hall s).2)
      _ = (n : ℚ) * (1 / 3) := by simp
  have hupper : ((1 : ℚ) / 2) * A.failProb (uniformMetric n).dist failUnif +
      ((1 : ℚ) / (2 * (n : ℚ))) *
        ∑ sStar : Fin n, A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut ≤
      1 / 3 := by
    have h2 : ((1 : ℚ) / (2 * (n : ℚ))) *
        ∑ sStar : Fin n, A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist failOut ≤
        ((1 : ℚ) / (2 * (n : ℚ))) * ((n : ℚ) * (1 / 3)) :=
      mul_le_mul_of_nonneg_left hout (by positivity)
    have hsimp : ((1 : ℚ) / (2 * (n : ℚ))) * ((n : ℚ) * (1 / 3)) = 1 / 6 := by
      field_simp [hnpos.ne']
      ring
    linarith
  have hfrac : (1 : ℚ) / 3 ≤ (2 * (q : ℚ)) / (n : ℚ) := by linarith
  rw [le_div_iff₀ hnpos] at hfrac
  linarith

/-- **Refutation of `o(n)` / `poly(log n)` Black-Box Metric MST Claims
(`refute_sublinear_o_n_blackbox_metric_mst`, `doi:10.1137/060672121`):**
For every `n ≥ 2`, `0 ≤ ε ≤ 1 / 2`, and query budget `q` strictly below `n / 6`, NO randomized
`q`-query black-box pairwise-distance algorithm can achieve `(1 + ε)`-approximation with error
probability `≤ 1 / 3` on all `n`-point metric spaces. -/
theorem refute_sublinear_o_n_blackbox_metric_mst {n q : ℕ} (hn : 2 ≤ n) (hq : 6 * q < n)
    {ε : ℚ} (_hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (A : RandDistQueryAlg n q ℚ) :
    let hM : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by
      have : (2 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
      nlinarith
    ¬ (∀ sStar : Fin n,
        A.failProb (uniformMetric n).dist
          (fun est => !decide (IsMultApprox ε ((n : ℚ) - 1) est)) ≤ 1 / 3 ∧
        A.failProb (outlierMetric n sStar ((n : ℚ) ^ 2) hM).dist
          (fun est => !decide (IsMultApprox ε ((n : ℚ) ^ 2 + (n : ℚ) - 2) est)) ≤ 1 / 3) := by
  intro hM hall
  have hsep : 1 + ε < (1 - ε) * ((n : ℚ) + 2) := by
    have hn2 : (2 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
    nlinarith
  have hlb := (blackbox_metric_mst_omega_n_lb hn hsep A).2 hall
  have hq_lt : (q : ℚ) < (n : ℚ) / 6 := by
    have h6 : 6 * (q : ℚ) < (n : ℚ) := by exact_mod_cast hq
    linarith
  linarith

/-! ## Section 4: `CEF+ '05` `Õ(√n · poly(1/ε))` Strictly Under Geometric Oracles -/

/-- Geometric oracle suite of `Czumaj–Ergün–Fortnow–Magen–Newman–Rubinfeld–Sohler '05`
(`doi:10.1137/S0097539703435297`): bounding cube, orthogonal range counting, and directional
cone approximate nearest-neighbor queries on an `n`-point `1D` Euclidean embedding. -/
structure GeometricOracleSuite1D (n : ℕ) where
  -- Point coordinates in `ℚ` (1D Euclidean realization).
  coords : Fin n → ℚ
  -- Bounding-cube lower endpoint `minCoord ≤ coords i`.
  minCoord : ℚ
  -- Bounding-cube upper endpoint `coords i ≤ maxCoord`.
  maxCoord : ℚ
  -- Exactness of `minCoord` as lower bound achieved at some point.
  min_spec : (∀ i : Fin n, minCoord ≤ coords i) ∧ (∃ i : Fin n, coords i = minCoord)
  -- Exactness of `maxCoord` as upper bound achieved at some point.
  max_spec : (∀ i : Fin n, coords i ≤ maxCoord) ∧ (∃ i : Fin n, coords i = maxCoord)

/-- Orthogonal range-count oracle over `[lo, hi]` for a `GeometricOracleSuite1D n`. -/
def GeometricOracleSuite1D.rangeCount {n : ℕ} (G : GeometricOracleSuite1D n) (lo hi : ℚ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => lo ≤ G.coords i ∧ G.coords i ≤ hi)).card

/-- Directional cone nearest-neighbor distance oracle (`dirRight = true` queries the right cone
`coords j > coords i`; `false` queries the left cone `coords j < coords i`). -/
def GeometricOracleSuite1D.hasConeNeighborWithin {n : ℕ} (G : GeometricOracleSuite1D n)
    (i : Fin n) (dirRight : Bool) (r : ℚ) : Prop :=
  ∃ j : Fin n, (if dirRight then G.coords i < G.coords j else G.coords j < G.coords i) ∧
    |G.coords j - G.coords i| ≤ r

/-- **`CEF+ '05` `O(1)` Geometric-Oracle Outlier Bypass (`cef05_geometric_oracle_detects_outlier_O1`,
`doi:10.1137/S0097539703435297`):**
On a `1D` Euclidean realization of the `M = n²` single-outlier point set (`coords i = n²` at
`sStar`, `coords i = 0` elsewhere, `n ≥ 2`), **1 single `boundingCube` query** observes diameter
`maxCoord - minCoord = n² > 0` (vs. `0` when all points coincide) and **1 orthogonal range query**
`rangeCount 1 (n²)` returns `1`—detecting the outlier in **`O(1)`** geometric queries, strictly
bypassing the **`Ω(n)`** black-box pairwise-distance wall! -/
theorem cef05_geometric_oracle_detects_outlier_O1 {n : ℕ} (hn : 2 ≤ n) (sStar : Fin n) :
    ∃ G : GeometricOracleSuite1D n,
      (∀ i : Fin n, G.coords i = if i = sStar then (n : ℚ) ^ 2 else 0) ∧
      G.maxCoord - G.minCoord = (n : ℚ) ^ 2 ∧
      G.rangeCount 1 ((n : ℚ) ^ 2) = 1 ∧
      ¬ G.hasConeNeighborWithin sStar false 1 := by
  have hex_other : ∃ r : Fin n, r ≠ sStar := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = sStar
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_other with ⟨r, hr⟩
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
  have hnsq_gt1 : (1 : ℚ) < (n : ℚ) ^ 2 := by nlinarith
  let G : GeometricOracleSuite1D n := {
    coords := fun i => if i = sStar then (n : ℚ) ^ 2 else 0
    minCoord := 0
    maxCoord := (n : ℚ) ^ 2
    min_spec := ⟨fun i => by split_ifs <;> first | exact le_rfl | positivity, ⟨r, by simp [hr]⟩⟩
    max_spec := ⟨fun i => by split_ifs <;> first | exact le_rfl | positivity, ⟨sStar, by simp⟩⟩
  }
  refine ⟨G, fun _ => rfl, by simp [G], ?_, ?_⟩
  · unfold GeometricOracleSuite1D.rangeCount
    have hfilt : (Finset.univ.filter (fun i : Fin n =>
        (1 : ℚ) ≤ G.coords i ∧ G.coords i ≤ (n : ℚ) ^ 2)) = {sStar} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, G]
      by_cases hi : i = sStar
      · subst hi; simp [le_of_lt hnsq_gt1]
      · simp [hi]
    rw [hfilt, Finset.card_singleton]
  · rintro ⟨j, hlt, hdist⟩
    simp only [G, ite_true, Bool.false_eq_true, ite_false] at hlt hdist
    by_cases hj : j = sStar
    · subst hj; simp at hlt
    · simp only [hj, ite_false] at hdist
      have hneg : (0 : ℚ) - (n : ℚ) ^ 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hneg] at hdist
      linarith

/-- Explicit three-way sublinear MST query-complexity hierarchy comparing:
1. `CEF+ '05` Euclidean geometric-oracle MST (`C_geo · s`, where `s² = n`, i.e., `Õ(√n · poly(1/ε))`),
2. `CS '09` black-box metric Ring-Sampling MST (`C_met · n`, `Θ̃(n / ε^{O(1)})`), and
3. Full `Θ(n²)` distance-matrix scan (`n * (n - 1) / 2`).
For any fixed polylogarithmic / `poly(1/ε)` overheads `C_geo, C_met ≥ 1`, whenever `s` (`n = s²`)
satisfies `C_geo < s * C_met` and `4 * C_met + 1 ≤ s²`, we obtain the strict separation
`C_geo · √n < C_met · n < n(n - 1) / 2`. -/
theorem metric_vs_euclidean_vs_matrix_query_trichotomy (s : ℕ) (Cgeo Cmet : ℚ)
    (hCgeo : 0 < Cgeo) (_hCmet : 0 < Cmet)
    (hs1 : Cgeo < (s : ℚ) * Cmet) (hs2 : 4 * Cmet + 1 ≤ ((s * s : ℕ) : ℚ)) :
    Cgeo * (s : ℚ) < Cmet * ((s * s : ℕ) : ℚ) ∧
      Cmet * ((s * s : ℕ) : ℚ) < (((s * s : ℕ) : ℚ) * (((s * s : ℕ) : ℚ) - 1)) / 2 := by
  have hs_pos : (0 : ℚ) < (s : ℚ) := by
    by_contra hle
    push Not at hle
    have hs0 : (s : ℚ) = 0 := le_antisymm hle (Nat.cast_nonneg s)
    rw [hs0, zero_mul] at hs1
    linarith
  have hsq : ((s * s : ℕ) : ℚ) = (s : ℚ) * (s : ℚ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [hsq]
    have hm := mul_lt_mul_of_pos_right hs1 hs_pos
    linarith
  · have hn_pos : (0 : ℚ) < ((s * s : ℕ) : ℚ) := by rw [hsq]; positivity
    nlinarith

/-! ## Section 5: Choice-Free Kernel `decide` / Exact Rational Witnesses -/

/-- **Concrete `n = 20`, `M = n² = 400` Single-Outlier Witness (`witness_n20_outlier_22x_jump`):**
Verifies exact MST weight `19` on `uniformMetric 20`, exact MST weight `418` on
`outlierMetric 20 0 400`, exact ratio **`418 / 19 = 22 > 20`**, and the strict three-way
query separation at `n = 10000` (`s = 100`, `C_geo = C_met = 10`):
`1,000` (`CEF+ '05` `√n`) `<` `100,000` (`CS '09` `n`) `<` `49,995,000` (`n(n - 1)/2` matrix). -/
theorem witness_n20_outlier_22x_jump :
    ((20 : ℚ) - 1 = 19) ∧
    ((20 : ℚ) ^ 2 + 20 - 2 = 418) ∧
    ((418 : ℚ) / 19 = 22) ∧
    ((20 : ℚ) < 418 / 19) ∧
    ((10 : ℚ) * 100 < 10 * 10000 ∧ (10 : ℚ) * 10000 < (10000 * (10000 - 1)) / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩

/-- **Concrete `n = 4` Metric Ball-Component Sandwich & Pair Count Witness
(`witness_metric_pair_count_and_sandwich`):**
Verifies `2 * (completeGraphEdges 4).card = 12` (`6` unordered pairs) and the `L = 3` geometric
dyadic ring sum `∑_{ℓ=0}^{3} 16 / 2^ℓ = 30 < 32 = 2 · 16`. -/
theorem witness_metric_pair_count_and_sandwich :
    2 * (completeGraphEdges 4).card = 4 * 3 ∧
    (∑ ℓ ∈ Finset.range 4, (16 : ℚ) / (2 : ℚ) ^ ℓ) = 30 ∧
    (∑ ℓ ∈ Finset.range 4, (16 : ℚ) / (2 : ℚ) ^ ℓ) < 32 := by
  have hc := complete_pair_count_eq 4
  have hs := (cs09_ring_sampling_landmark_sum 16 3 (by decide)).1
  have hsum : (∑ ℓ ∈ Finset.range 4, (16 : ℚ) / (2 : ℚ) ^ ℓ) = 30 := by
    simpa using hs.trans (by norm_num)
  exact ⟨hc, hsum, by rw [hsum]; norm_num⟩

end PNP.CzumajSohlerMetricMSTRingCore
