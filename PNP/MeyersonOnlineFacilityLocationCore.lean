/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Meyerson '01` Distance-Proportional Randomized Online Facility Location Core

This module formalizes Adam Meyerson's distance-proportional randomized online facility location
algorithm from *"Online facility location"*, *Proceedings 42nd IEEE Symposium on Foundations of
Computer Science (FOCS 2001)*, pp. 426–431, `doi:10.1109/sfcs.2001.959917`, establishing both its
worst-case `O(log n)` adversarial competitive ratio and its `8`-competitive random-order collapse,
together with sharp quantitative separation witnesses.

## Main Components

1. **Metric Spaces, Nearest-Facility Distance, & Single-Step Expectation (`Section 1`):**
   - Defines finite rational metric spaces `MetricData X`, nearest-open distance `minDist`, and
     Meyerson's distance-proportional opening probability `meyersonProb f δ = min (δ / f) 1`.
   - Proves exact single-step expectation identities and regularity bounds for
     `meyersonStepExp f δ = p · f + (1 - p) · δ`: upper bounds `≤ min(f, 2 δ)`, monotonicity,
     `2`-Lipschitz continuity (`meyersonStepExp_lipschitz_two`), triangle perturbation
     (`meyersonStepExp_triangle`), and the stopping-time cancellation inequality
     `(1 - p) · δ - p · f ≤ 0` (`meyerson_stop_ineq`).

2. **Exact Recursive Markov Execution & Adaptive Stopping-Time Potential (`Section 2`):**
   - Models the exact expectation over all `2^n` randomized coin-flip trajectories of Meyerson's
     algorithm via `meyersonWeightedCost` (with separate opening/connection weights `wOpen, wConn`
     and arbitrary client subset predicates `P`), together with `meyersonExpCost`,
     `meyersonOpenCost`, and `meyersonConnCost`.
   - Proves exact linearity and subset additivity, the post-opening bound
     (`meyerson_post_opening_bound`), and the general adaptive stopping-time pre+post potential
     theorem (`meyerson_pre_post_bound`), handling arbitrary adaptive interleaving across clusters.

3. **`Meyerson '01` Adversarial `O(log n)` Competitive Ratio (`Section 3`):**
   - Partitions each optimal cluster `C*` (center `c*`, size `m ≥ 1`, total optimal distance `D*`,
     average `A = D* / m`) into `L + 1` concentric rings `R_0, ..., R_L` with `L = Nat.clog 2 m`.
   - Applies `meyerson_pre_post_bound` per ring to prove `meyerson01_adversarial_log_competitive`:
     for every finite metric, arrival sequence of length `n`, and optimal clustering `opt`,
     `meyersonExpCost ≤ (2 * Nat.clog 2 n + 8) * opt.totalCost`.

4. **`Meyerson '01` Random-Order `8`-Competitive Collapse (`Section 4`):**
   - Averages `meyersonExpCost` uniformly over all `n!` arrival permutations `Equiv.Perm (Fin n)`.
   - Proves the exact prefix-preserving pair-swap lemma (`meyerson_pair_swap_before_bound`) for
     `b < g` and the monotone-facility post-partner lemma (`meyerson_after_partner_bound`) for
     `g < b`, combining them via the involution `π ↦ Equiv.swap b g * π`.
   - Splits every optimal cluster at its distance median into the closest `⌈m/2⌉` core `G` and
     farthest `⌊m/2⌋` fringe `B`, pairing `B ↪ G` to prove
     `meyerson01_random_order_eight_competitive`:
     `meyersonRandomOrderCost ≤ 6 * opt.facCost + 8 * opt.connCost ≤ 8 * opt.totalCost`.

5. **Concrete Separation Witnesses (`Section 5`):**
   - **Naive deterministic threshold collapse (`51/2`) vs. `Meyerson '01` (`< 5/4`):** on the
     two-point metric (`f = 1`, `d(A, B) = 1/2`, `1` client at `A` followed by `100` clients at
     `B`, `OPT = 2`), the naive deterministic threshold rule ("open iff `δ ≥ f`") pays `51`
     (ratio `51/2`), whereas Meyerson's exact recursive expected cost is
     `5/2 - (3/2) * (1/2)^100` (ratio `5/4 - (3/4) * (1/2)^100 < 5/4`).
   - **Random-order leaf-before-root collapse (`9/10` on `T_{3, 2}`):** proves generally that in
     a uniform random arrival order of `1` root, `L` leaves, and arbitrary intermediate demands,
     at least one leaf precedes the root with exact probability `L / (L + 1)` — giving exact
     probability `9 / 10` on `T_{3, 2}` (both over the `10` root+leaf demands and over all `13`
     tree demands).

## References & External Prior-Art Credits

- Adam Meyerson (2001), *"Online facility location"*, *Proceedings 42nd IEEE Symposium on
  Foundations of Computer Science (FOCS 2001)*, pp. 426–431, `doi:10.1109/sfcs.2001.959917`.
- External Lean 4 prior art credited and strictly deducted (zero external online facility location
  formalizations; offline/game-theoretic facility location only):
  - https://github.com/facebookresearch/atlas-lean/tree/2ad3174227de761d00a1151ad6bd8703c5eaef53
    (`Domains/OperationsResearch/FacilityLocation/FacilityLocationLP.lean`:
    offline LP weak duality only);
  - https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
    (`PaperLib/Computability/Complexity/FacilityLocationHardness.lean`:
    offline decision `NP`-completeness only);
  - https://github.com/cslib-community/cslib-frontier/tree/5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa
    (`CslibFrontier/GameTheory/Cooperative/FacilityLocationCostSharing.lean` and
    `CslibFrontier/GameTheory/Mechanism/FacilityLocation/Basic.lean`:
    cooperative cost sharing and strategyproof mechanism design only);
  - https://github.com/zianyan233/circle-facility-location/tree/e12e14279ae050ad888061ac8d9a76e7d40a704b
    (`lean/CircleFacilityLocation.lean`) and
    https://github.com/zianyan233/euclidean-lp-facility-location/tree/2e7a8febf62357664d0da053e3e150258fb88d64
    (`lean/EuclideanLpFacility.lean`: strategyproof mechanism design only).
-/

set_option autoImplicit false

namespace PNP.MeyersonOnlineFacilityLocationCore

open scoped BigOperators
open Finset

/-! ## Section 1: Finite Metric Data, Nearest-Open Distance, & Single-Step Expectation -/

/-- A finite-value rational metric space structure on `X`: nonnegativity, zero self-distance,
symmetry, and the triangle inequality. -/
structure MetricData (X : Type*) where
  -- Rational distance function between points of `X`.
  dist : X → X → ℚ
  -- Self-distance vanishes identically.
  dist_self : ∀ x : X, dist x x = 0
  -- Distance is symmetric.
  dist_symm : ∀ x y : X, dist x y = dist y x
  -- Distance is nonnegative.
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y
  -- Triangle inequality on all triples of points.
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z

/-- Distance from point `x` to the nearest open facility in a nonempty finite set `F`. -/
def minDist {X : Type*} (M : MetricData X) (F : Finset X) (hF : F.Nonempty) (x : X) : ℚ :=
  F.inf' hF (fun y => M.dist x y)

/-- `minDist` is always nonnegative. -/
theorem minDist_nonneg {X : Type*} (M : MetricData X) (F : Finset X) (hF : F.Nonempty)
    (x : X) : 0 ≤ minDist M F hF x := by
  unfold minDist
  exact Finset.le_inf' hF _ (fun y _ => M.dist_nonneg x y)

/-- `minDist` is at most the distance to any specific open facility `y ∈ F`. -/
theorem minDist_le {X : Type*} (M : MetricData X) {F : Finset X} (hF : F.Nonempty)
    {y : X} (hy : y ∈ F) (x : X) : minDist M F hF x ≤ M.dist x y :=
  Finset.inf'_le (fun z => M.dist x z) hy

/-- Opening additional facilities can only decrease `minDist`. -/
theorem minDist_mono {X : Type*} (M : MetricData X) {F F' : Finset X}
    (hF : F.Nonempty) (hF' : F'.Nonempty) (hsub : F ⊆ F') (x : X) :
    minDist M F' hF' x ≤ minDist M F hF x := by
  unfold minDist
  exact Finset.le_inf' hF _ (fun y hy => Finset.inf'_le (fun z => M.dist x z) (hsub hy))

/-- Inserting a new facility `a` cannot increase `minDist`. -/
theorem minDist_insert_le {X : Type*} [DecidableEq X] (M : MetricData X)
    {F : Finset X} (hF : F.Nonempty) (a x : X) :
    minDist M (insert a F) (Finset.insert_nonempty a F) x ≤ minDist M F hF x :=
  minDist_mono M hF (Finset.insert_nonempty a F) (Finset.subset_insert a F) x

/-- Triangle inequality for nearest-open distance: `minDist F x ≤ d(x, y) + minDist F y`. -/
theorem minDist_triangle_le {X : Type*} (M : MetricData X) (F : Finset X) (hF : F.Nonempty)
    (x y : X) : minDist M F hF x ≤ M.dist x y + minDist M F hF y := by
  obtain ⟨z, hz, hmin⟩ := Finset.exists_mem_eq_inf' hF (fun z => M.dist y z)
  have h1 : minDist M F hF x ≤ M.dist x z := minDist_le M hF hz x
  have h2 : M.dist x z ≤ M.dist x y + M.dist y z := M.dist_triangle x y z
  unfold minDist at h1 ⊢
  linarith

/-- On a singleton open set `{y}`, `minDist` equals `M.dist x y`. -/
@[simp]
theorem minDist_singleton {X : Type*} (M : MetricData X) (y x : X) :
    minDist M {y} (Finset.singleton_nonempty y) x = M.dist x y := by
  unfold minDist
  simp

/-- If `x` already hosts an open facility (`x ∈ F`), then `minDist M F hF x = 0`. -/
theorem minDist_eq_zero_of_mem {X : Type*} (M : MetricData X) {F : Finset X}
    (hF : F.Nonempty) {x : X} (hx : x ∈ F) : minDist M F hF x = 0 := by
  have h1 := minDist_le M hF hx x
  have h2 := minDist_nonneg M F hF x
  rw [M.dist_self] at h1
  linarith

/-- Meyerson's distance-proportional opening probability `p = min (δ / f) 1`. -/
def meyersonProb (f δ : ℚ) : ℚ :=
  min (δ / f) 1

/-- Single-step expected total cost `p · f + (1 - p) · δ` of Meyerson's rule at distance `δ`. -/
def meyersonStepExp (f δ : ℚ) : ℚ :=
  meyersonProb f δ * f + (1 - meyersonProb f δ) * δ

/-- `meyersonProb f δ` is nonnegative whenever `0 < f` and `0 ≤ δ`. -/
theorem meyersonProb_nonneg {f δ : ℚ} (hf : 0 < f) (hδ : 0 ≤ δ) :
    0 ≤ meyersonProb f δ := by
  unfold meyersonProb
  exact le_min (div_nonneg hδ (le_of_lt hf)) (by norm_num)

/-- `meyersonProb f δ` is at most `1`. -/
theorem meyersonProb_le_one (f δ : ℚ) : meyersonProb f δ ≤ 1 :=
  min_le_right _ _

/-- Expected single-step opening cost `p · f` is at most `δ`. -/
theorem meyersonProb_mul_le_dist {f δ : ℚ} (hf : 0 < f) :
    meyersonProb f δ * f ≤ δ := by
  unfold meyersonProb
  calc
    min (δ / f) 1 * f ≤ (δ / f) * f :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hf)
    _ = δ := div_mul_cancel₀ δ (ne_of_gt hf)

/-- Expected single-step opening cost `p · f` is at most `f`. -/
theorem meyersonProb_mul_le_f {f δ : ℚ} (hf : 0 < f) :
    meyersonProb f δ * f ≤ f := by
  calc
    meyersonProb f δ * f ≤ 1 * f :=
      mul_le_mul_of_nonneg_right (meyersonProb_le_one f δ) (le_of_lt hf)
    _ = f := one_mul f

/-- **Stopping-Time Cancellation Inequality (`meyerson_stop_ineq`):**
At every step with `0 < f` and `0 ≤ δ`, `(1 - p) · δ - p · f ≤ 0`, so expected single-step
connection cost never exceeds expected single-step opening cost. -/
theorem meyerson_stop_ineq {f δ : ℚ} (hf : 0 < f) (hδ : 0 ≤ δ) :
    (1 - meyersonProb f δ) * δ - meyersonProb f δ * f ≤ 0 := by
  unfold meyersonProb
  by_cases h : δ ≤ f
  · have hdiv : δ / f ≤ 1 := (div_le_one hf).mpr h
    rw [min_eq_left hdiv]
    have hmul : (δ / f) * f = δ := div_mul_cancel₀ δ (ne_of_gt hf)
    have hsq : 0 ≤ δ * (δ / f) := mul_nonneg hδ (div_nonneg hδ (le_of_lt hf))
    linarith
  · push Not at h
    have hdiv : 1 ≤ δ / f := (one_le_div hf).mpr (le_of_lt h)
    rw [min_eq_right hdiv]
    linarith

/-- Single-step expected cost `meyersonStepExp f δ` is bounded above by `2 * δ`. -/
theorem meyersonStepExp_le_two_mul {f δ : ℚ} (hf : 0 < f) (hδ : 0 ≤ δ) :
    meyersonStepExp f δ ≤ 2 * δ := by
  unfold meyersonStepExp
  have h1 := meyersonProb_mul_le_dist hf (δ := δ)
  have hp := meyersonProb_nonneg hf hδ
  have h2 : (1 - meyersonProb f δ) * δ ≤ δ := by nlinarith
  linarith

/-- Single-step expected cost `meyersonStepExp f δ` never exceeds `f`. -/
theorem meyersonStepExp_le_f {f δ : ℚ} (hf : 0 < f) :
    meyersonStepExp f δ ≤ f := by
  unfold meyersonStepExp meyersonProb
  by_cases h : δ ≤ f
  · have hdiv : δ / f ≤ 1 := (div_le_one hf).mpr h
    rw [min_eq_left hdiv]
    have hmul : (δ / f) * f = δ := div_mul_cancel₀ δ (ne_of_gt hf)
    have hsq : 0 ≤ (f - δ) ^ 2 / f := div_nonneg (sq_nonneg _) (le_of_lt hf)
    have hid : f - (δ + (1 - δ / f) * δ) = (f - δ) ^ 2 / f := by
      field_simp [ne_of_gt hf]
      ring
    linarith
  · push Not at h
    have hdiv : 1 ≤ δ / f := (one_le_div hf).mpr (le_of_lt h)
    rw [min_eq_right hdiv]
    linarith

/-- Closed form of `meyersonStepExp f δ` in the sub-threshold regime `δ ≤ f`. -/
theorem meyersonStepExp_eq_of_le {f δ : ℚ} (hf : 0 < f) (h : δ ≤ f) :
    meyersonStepExp f δ = 2 * δ - δ ^ 2 / f := by
  unfold meyersonStepExp meyersonProb
  rw [min_eq_left ((div_le_one hf).mpr h)]
  field_simp [ne_of_gt hf]
  ring

/-- Closed form of `meyersonStepExp f δ` in the saturated regime `f ≤ δ`. -/
theorem meyersonStepExp_eq_of_ge {f δ : ℚ} (hf : 0 < f) (h : f ≤ δ) :
    meyersonStepExp f δ = f := by
  unfold meyersonStepExp meyersonProb
  rw [min_eq_right ((one_le_div hf).mpr h)]
  ring

/-- **Monotonicity & `2`-Lipschitz Continuity of `meyersonStepExp`:**
For all `0 < f` and `0 ≤ δ₁ ≤ δ₂`,
`0 ≤ meyersonStepExp f δ₂ - meyersonStepExp f δ₁ ≤ 2 * (δ₂ - δ₁)`. -/
theorem meyersonStepExp_lipschitz_two {f δ₁ δ₂ : ℚ} (hf : 0 < f)
    (h1 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) :
    meyersonStepExp f δ₁ ≤ meyersonStepExp f δ₂ ∧
    meyersonStepExp f δ₂ - meyersonStepExp f δ₁ ≤ 2 * (δ₂ - δ₁) := by
  have hne : f ≠ 0 := ne_of_gt hf
  by_cases h2f : δ₂ ≤ f
  · have h1f : δ₁ ≤ f := le_trans h12 h2f
    rw [meyersonStepExp_eq_of_le hf h1f, meyersonStepExp_eq_of_le hf h2f]
    have hdiff :
        (2 * δ₂ - δ₂ ^ 2 / f) - (2 * δ₁ - δ₁ ^ 2 / f) =
          (δ₂ - δ₁) * (2 * f - (δ₁ + δ₂)) / f := by
      field_simp [hne]
      ring
    have hnum_nonneg : 0 ≤ (δ₂ - δ₁) * (2 * f - (δ₁ + δ₂)) :=
      mul_nonneg (by linarith) (by linarith)
    have hnum_le : (δ₂ - δ₁) * (2 * f - (δ₁ + δ₂)) ≤ 2 * (δ₂ - δ₁) * f := by
      nlinarith
    constructor
    · have : 0 ≤ (δ₂ - δ₁) * (2 * f - (δ₁ + δ₂)) / f := div_nonneg hnum_nonneg (le_of_lt hf)
      linarith
    · have : (δ₂ - δ₁) * (2 * f - (δ₁ + δ₂)) / f ≤ 2 * (δ₂ - δ₁) :=
        (div_le_iff₀ hf).mpr hnum_le
      linarith
  · push Not at h2f
    rw [meyersonStepExp_eq_of_ge hf (le_of_lt h2f)]
    by_cases h1f : δ₁ ≤ f
    · rw [meyersonStepExp_eq_of_le hf h1f]
      have hdiff : f - (2 * δ₁ - δ₁ ^ 2 / f) = (f - δ₁) ^ 2 / f := by
        field_simp [hne]
        ring
      have hge0 : 0 ≤ (f - δ₁) ^ 2 / f := div_nonneg (sq_nonneg _) (le_of_lt hf)
      have hsq_le : (f - δ₁) ^ 2 ≤ (f - δ₁) * f := by nlinarith
      have hdiv_le : (f - δ₁) ^ 2 / f ≤ f - δ₁ := (div_le_iff₀ hf).mpr hsq_le
      constructor <;> linarith
    · push Not at h1f
      rw [meyersonStepExp_eq_of_ge hf (le_of_lt h1f)]
      constructor <;> linarith

/-- Triangle perturbation bound for `meyersonStepExp`:
if `δ₁ ≤ Δ + δ₂` with `0 ≤ δ₁, δ₂, Δ`, then
`meyersonStepExp f δ₁ ≤ meyersonStepExp f δ₂ + 2 * Δ`. -/
theorem meyersonStepExp_triangle {f δ₁ δ₂ Δ : ℚ} (hf : 0 < f)
    (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂) (hΔ : 0 ≤ Δ) (htri : δ₁ ≤ Δ + δ₂) :
    meyersonStepExp f δ₁ ≤ meyersonStepExp f δ₂ + 2 * Δ := by
  have hmono := (meyersonStepExp_lipschitz_two hf h1 htri).1
  have hlip := (meyersonStepExp_lipschitz_two hf h2 (by linarith : δ₂ ≤ Δ + δ₂)).2
  linarith

/-! ## Section 2: Exact Recursive Markov Execution & Adaptive Stopping-Time Potential -/

/-- Exact recursive Markov expectation of Meyerson's algorithm over all `2^|xs|` coin-flip
trajectories on labeled sequence `xs : List (X × ι)`, weighting facility openings by `wOpen` and
connections by `wConn` on clients satisfying predicate `P : ι → Bool`. -/
def meyersonWeightedCost {X ι : Type*} [DecidableEq X]
    (M : MetricData X) (f wOpen wConn : ℚ) (P : ι → Bool) :
    Finset X → List (X × ι) → ℚ
  | _, [] => 0
  | F, (x, i) :: xs =>
      let wO := if P i then wOpen else 0
      let wC := if P i then wConn else 0
      if hF : F.Nonempty then
        let δ := minDist M F hF x
        let p := meyersonProb f δ
        p * (wO * f + meyersonWeightedCost M f wOpen wConn P (insert x F) xs) +
        (1 - p) * (wC * δ + meyersonWeightedCost M f wOpen wConn P F xs)
      else
        wO * f + meyersonWeightedCost M f wOpen wConn P {x} xs

/-- Total expected cost (opening + connection) of Meyerson's algorithm across all clients. -/
def meyersonExpCost {X ι : Type*} [DecidableEq X]
    (M : MetricData X) (f : ℚ) (F : Finset X) (xs : List (X × ι)) : ℚ :=
  meyersonWeightedCost M f 1 1 (fun _ => true) F xs

/-- Expected facility opening cost incurred by clients satisfying `P`. -/
def meyersonOpenCost {X ι : Type*} [DecidableEq X]
    (M : MetricData X) (f : ℚ) (P : ι → Bool) (F : Finset X) (xs : List (X × ι)) : ℚ :=
  meyersonWeightedCost M f 1 0 P F xs

/-- Expected connection cost incurred by clients satisfying `P`. -/
def meyersonConnCost {X ι : Type*} [DecidableEq X]
    (M : MetricData X) (f : ℚ) (P : ι → Bool) (F : Finset X) (xs : List (X × ι)) : ℚ :=
  meyersonWeightedCost M f 0 1 P F xs

/-- Expected total cost incurred by a single labeled client `j`. -/
def meyersonClientCost {X ι : Type*} [DecidableEq X] [DecidableEq ι]
    (M : MetricData X) (f : ℚ) (j : ι) (F : Finset X) (xs : List (X × ι)) : ℚ :=
  meyersonWeightedCost M f 1 1 (fun i => decide (i = j)) F xs

/-- Nonnegativity of `meyersonWeightedCost` under nonnegative weights. -/
theorem meyersonWeightedCost_nonneg {X ι : Type*} [DecidableEq X]
    (M : MetricData X) {f wO wC : ℚ} (hf : 0 < f) (hwO : 0 ≤ wO) (hwC : 0 ≤ wC)
    (P : ι → Bool) (F : Finset X) (xs : List (X × ι)) :
    0 ≤ meyersonWeightedCost M f wO wC P F xs := by
  induction xs generalizing F with
  | nil => simp [meyersonWeightedCost]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hwO' : 0 ≤ (if P i = true then wO else 0) := by split_ifs <;> linarith
      have hwC' : 0 ≤ (if P i = true then wC else 0) := by split_ifs <;> linarith
      by_cases hF : F.Nonempty
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        have hδ := minDist_nonneg M F hF x
        have hp0 := meyersonProb_nonneg hf hδ
        have hp1 := meyersonProb_le_one f (minDist M F hF x)
        have h1 := ih (insert x F)
        have h2 := ih F
        have ha : 0 ≤ (if P i = true then wO else 0) * f +
            meyersonWeightedCost M f wO wC P (insert x F) tl := by
          nlinarith
        have hb : 0 ≤ (if P i = true then wC else 0) * minDist M F hF x +
            meyersonWeightedCost M f wO wC P F tl := by
          nlinarith
        nlinarith
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        have h1 := ih {x}
        nlinarith

/-- Exact linearity of `meyersonWeightedCost` in the opening and connection weights. -/
theorem meyersonWeightedCost_linear {X ι : Type*} [DecidableEq X]
    (M : MetricData X) (f wO wC : ℚ) (P : ι → Bool) (F : Finset X) (xs : List (X × ι)) :
    meyersonWeightedCost M f wO wC P F xs =
      wO * meyersonOpenCost M f P F xs + wC * meyersonConnCost M f P F xs := by
  induction xs generalizing F with
  | nil => simp [meyersonWeightedCost, meyersonOpenCost, meyersonConnCost]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      unfold meyersonOpenCost meyersonConnCost at ih ⊢
      by_cases hF : F.Nonempty
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        rw [ih (insert x F), ih F]
        cases P i <;> (simp; ring)
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        rw [ih {x}]
        cases P i <;> simp
        ring

/-- Exact zero cost when predicate `P` holds on no element of `xs`. -/
theorem meyersonWeightedCost_eq_zero_of_forall_false {X ι : Type*} [DecidableEq X]
    (M : MetricData X) (f wO wC : ℚ) (P : ι → Bool) (F : Finset X) (xs : List (X × ι))
    (hfalse : ∀ p ∈ xs, P p.2 = false) :
    meyersonWeightedCost M f wO wC P F xs = 0 := by
  induction xs generalizing F with
  | nil => simp [meyersonWeightedCost]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hi : P i = false := hfalse (x, i) (by simp)
      have htl : ∀ p ∈ tl, P p.2 = false := fun p hp => hfalse p (by simp [hp])
      by_cases hF : F.Nonempty
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte, hi, Bool.false_eq_true, ↓reduceIte]
        rw [ih (insert x F) htl, ih F htl]; ring
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte, hi, Bool.false_eq_true, ↓reduceIte]
        rw [ih {x} htl]; ring

/-- Monotonicity of `meyersonWeightedCost` with respect to predicate inclusion. -/
theorem meyersonWeightedCost_mono_pred {X ι : Type*} [DecidableEq X]
    (M : MetricData X) {f wO wC : ℚ} (hf : 0 < f) (hwO : 0 ≤ wO) (hwC : 0 ≤ wC)
    {P₁ P₂ : ι → Bool} (himp : ∀ i, P₁ i = true → P₂ i = true)
    (F : Finset X) (xs : List (X × ι)) :
    meyersonWeightedCost M f wO wC P₁ F xs ≤ meyersonWeightedCost M f wO wC P₂ F xs := by
  induction xs generalizing F with
  | nil => simp [meyersonWeightedCost]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hO : (if P₁ i = true then wO else 0) ≤ (if P₂ i = true then wO else 0) := by
        cases h1 : P₁ i
        · cases P₂ i <;> simp [hwO]
        · rw [himp i h1]
      have hC : (if P₁ i = true then wC else 0) ≤ (if P₂ i = true then wC else 0) := by
        cases h1 : P₁ i
        · cases P₂ i <;> simp [hwC]
        · rw [himp i h1]
      by_cases hF : F.Nonempty
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        have hδ := minDist_nonneg M F hF x
        have hp0 := meyersonProb_nonneg hf hδ
        have hp1 := meyersonProb_le_one f (minDist M F hF x)
        have h1 := ih (insert x F)
        have h2 := ih F
        have hA : (if P₁ i = true then wO else 0) * f +
            meyersonWeightedCost M f wO wC P₁ (insert x F) tl ≤
            (if P₂ i = true then wO else 0) * f +
            meyersonWeightedCost M f wO wC P₂ (insert x F) tl := by nlinarith
        have hB : (if P₁ i = true then wC else 0) * minDist M F hF x +
            meyersonWeightedCost M f wO wC P₁ F tl ≤
            (if P₂ i = true then wC else 0) * minDist M F hF x +
            meyersonWeightedCost M f wO wC P₂ F tl := by nlinarith
        nlinarith
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        have h1 := ih {x}
        nlinarith

/-- Exact finite-partition additivity of `meyersonWeightedCost`: if `S : Finset α` partitions
every client matching `Q` into a unique piece `P a`, then `meyersonWeightedCost` splits as an
exact finite sum over `a ∈ S`. -/
theorem meyersonWeightedCost_sum_partition {X ι α : Type*} [DecidableEq X]
    (M : MetricData X) (f wO wC : ℚ) (S : Finset α) (Q : ι → Bool) (P : α → ι → Bool)
    (hpart : ∀ i : ι,
      (∑ a ∈ S, (if P a i = true then (1 : ℚ) else 0)) = if Q i = true then 1 else 0)
    (F : Finset X) (xs : List (X × ι)) :
    meyersonWeightedCost M f wO wC Q F xs =
      ∑ a ∈ S, meyersonWeightedCost M f wO wC (P a) F xs := by
  induction xs generalizing F with
  | nil => simp [meyersonWeightedCost]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hO : ∑ a ∈ S, (if P a i = true then wO else 0) = if Q i = true then wO else 0 := by
        have h1 := congrArg (· * wO) (hpart i)
        rw [Finset.sum_mul] at h1
        simpa [ite_mul, one_mul, zero_mul] using h1
      have hC : ∑ a ∈ S, (if P a i = true then wC else 0) = if Q i = true then wC else 0 := by
        have h1 := congrArg (· * wC) (hpart i)
        rw [Finset.sum_mul] at h1
        simpa [ite_mul, one_mul, zero_mul] using h1
      by_cases hF : F.Nonempty
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        rw [ih (insert x F), ih F]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, hO, hC]
      · simp only [meyersonWeightedCost, hF, ↓reduceDIte]
        rw [ih {x}]
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hO]

/-- **Post-Opening Potential Bound (`meyerson_post_opening_bound`):**
Once `F` already contains a facility `y` within distance `r` of center `c`, every subsequent
client `(x, i)` matching `P` faces distance `δ ≤ d(x, c) + r`, so its weighted expected cost is
bounded by `(wO + wC) · (d(x, c) + r)`. -/
theorem meyerson_post_opening_bound {X ι : Type*} [DecidableEq X]
    (M : MetricData X) {f wO wC r : ℚ} (hf : 0 < f) (hwO : 0 ≤ wO) (hwC : 0 ≤ wC)
    (P : ι → Bool) (c : X) (F : Finset X) (hopen : ∃ y ∈ F, M.dist y c ≤ r)
    (xs : List (X × ι)) :
    meyersonWeightedCost M f wO wC P F xs ≤
      (wO + wC) * ((xs.filter (fun q => P q.2)).map (fun q => M.dist q.1 c + r)).sum := by
  induction xs generalizing F with
  | nil => simp [meyersonWeightedCost]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      obtain ⟨y, hyF, hyr⟩ := hopen
      have hF : F.Nonempty := ⟨y, hyF⟩
      have hopenIns : ∃ z ∈ insert x F, M.dist z c ≤ r := ⟨y, Finset.mem_insert_of_mem hyF, hyr⟩
      have hopenSame : ∃ z ∈ F, M.dist z c ≤ r := ⟨y, hyF, hyr⟩
      have hδ : minDist M F hF x ≤ M.dist x c + r := by
        calc
          minDist M F hF x ≤ M.dist x y := minDist_le M hF hyF x
          _ ≤ M.dist x c + M.dist c y := M.dist_triangle x c y
          _ = M.dist x c + M.dist y c := by rw [M.dist_symm c y]
          _ ≤ M.dist x c + r := by linarith
      have hδ0 := minDist_nonneg M F hF x
      have hp0 := meyersonProb_nonneg hf hδ0
      have hp1 := meyersonProb_le_one f (minDist M F hF x)
      have hpf := meyersonProb_mul_le_dist hf (δ := minDist M F hF x)
      have htl1 := ih (insert x F) hopenIns
      have htl2 := ih F hopenSame
      simp only [meyersonWeightedCost, hF, ↓reduceDIte]
      cases hPi : P i
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, List.filter_cons,
          hPi]
        set B := (wO + wC) * ((tl.filter (fun q => P q.2)).map (fun q => M.dist q.1 c + r)).sum
        nlinarith
      · simp only [↓reduceIte, List.filter_cons, hPi, List.map_cons, List.sum_cons]
        set B := (wO + wC) * ((tl.filter (fun q => P q.2)).map (fun q => M.dist q.1 c + r)).sum
        have hstepO : meyersonProb f (minDist M F hF x) * (wO * f) ≤ wO * (M.dist x c + r) := by
          have : meyersonProb f (minDist M F hF x) * (wO * f) =
              wO * (meyersonProb f (minDist M F hF x) * f) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (le_trans hpf hδ) hwO
        have hstepC : (1 - meyersonProb f (minDist M F hF x)) * (wC * minDist M F hF x) ≤
            wC * (M.dist x c + r) := by
          have h1 : (1 - meyersonProb f (minDist M F hF x)) * minDist M F hF x ≤
              minDist M F hF x := by nlinarith
          have h2 : (1 - meyersonProb f (minDist M F hF x)) * (wC * minDist M F hF x) =
              wC * ((1 - meyersonProb f (minDist M F hF x)) * minDist M F hF x) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left (le_trans h1 hδ) hwC
        have hcomb :
            meyersonProb f (minDist M F hF x) *
                meyersonWeightedCost M f wO wC P (insert x F) tl +
            (1 - meyersonProb f (minDist M F hF x)) *
                meyersonWeightedCost M f wO wC P F tl ≤ B := by
          nlinarith
        linarith

/-- Helper: sum of `M.dist q.1 c + r` over a list `L` splits into `sum of M.dist q.1 c` plus
`L.length * r`. -/
theorem list_sum_add_const {X ι : Type*} (M : MetricData X) (c : X) (r : ℚ)
    (L : List (X × ι)) :
    (L.map (fun q => M.dist q.1 c + r)).sum =
      (L.map (fun q => M.dist q.1 c)).sum + (L.length : ℚ) * r := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- **Adaptive Stopping-Time Pre+Post Potential Theorem (`meyerson_pre_post_bound`):**
For any subset predicate `P` whose clients in `xs` all lie within radius `r` of center `c`,
any initial open set `F`, and arbitrary adaptive interleaving with clients outside `P`,
if `xs` contains `s ≥ 1` clients matching `P`, then:
`meyersonWeightedCost M f wO wC P F xs ≤ (wO + wC) * (f + ∑_{q ∈ xs, P} d(q, c) + (s - 1) * r)`. -/
theorem meyerson_pre_post_bound {X ι : Type*} [DecidableEq X]
    (M : MetricData X) {f wO wC r : ℚ} (hf : 0 < f) (hwO : 0 ≤ wO) (hwC : 0 ≤ wC)
    (hr : 0 ≤ r) (P : ι → Bool) (c : X) (F : Finset X) (xs : List (X × ι))
    (hrad : ∀ q ∈ xs, P q.2 = true → M.dist q.1 c ≤ r)
    (hne : 0 < (xs.filter (fun q => P q.2)).length) :
    meyersonWeightedCost M f wO wC P F xs ≤
      (wO + wC) * (f + ((xs.filter (fun q => P q.2)).map (fun q => M.dist q.1 c)).sum +
        (((xs.filter (fun q => P q.2)).length - 1 : ℕ) : ℚ) * r) := by
  induction xs generalizing F with
  | nil => simp at hne
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hrad_tl : ∀ q ∈ tl, P q.2 = true → M.dist q.1 c ≤ r :=
        fun q hq hPq => hrad q (by simp [hq]) hPq
      cases hPi : P i
      · -- Client outside `P`: convex combination of IH on `tl`
        have hne_tl : 0 < (tl.filter (fun q => P q.2)).length := by
          simpa [List.filter_cons, hPi] using hne
        simp only [meyersonWeightedCost, hPi, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add,
          List.filter_cons]
        split_ifs with hF
        · have hδ0 := minDist_nonneg M F hF x
          have hp0 := meyersonProb_nonneg hf hδ0
          have hp1 := meyersonProb_le_one f (minDist M F hF x)
          have h1 := ih (insert x F) hrad_tl hne_tl
          have h2 := ih F hrad_tl hne_tl
          nlinarith
        · exact ih {x} hrad_tl hne_tl
      · -- Client in `P`: `M.dist x c ≤ r`
        have hxrad : M.dist x c ≤ r := hrad (x, i) (by simp) hPi
        have hxc0 : 0 ≤ M.dist x c := M.dist_nonneg x c
        simp only [List.filter_cons, hPi, ↓reduceIte, List.map_cons, List.sum_cons,
          List.length_cons, Nat.add_sub_cancel]
        set S_tl := ((tl.filter (fun q => P q.2)).map (fun q => M.dist q.1 c)).sum
        set s_tl := (tl.filter (fun q => P q.2)).length
        have hpost : meyersonWeightedCost M f wO wC P (insert x F) tl ≤
            (wO + wC) * (S_tl + (s_tl : ℚ) * r) := by
          have hp := meyerson_post_opening_bound M hf hwO hwC P c (insert x F)
            ⟨x, Finset.mem_insert_self x F, hxrad⟩ tl
          rwa [list_sum_add_const M c r (tl.filter (fun q => P q.2))] at hp
        have hpre_tl : meyersonWeightedCost M f wO wC P F tl ≤
            (wO + wC) * (f + S_tl + (s_tl : ℚ) * r) := by
          by_cases hs : s_tl = 0
          · have hfalse : ∀ q ∈ tl, P q.2 = false := by
              intro q hq
              by_contra hne_f
              have htrue : P q.2 = true := by cases hqP : P q.2 <;> simp_all
              have hmem : q ∈ tl.filter (fun q => P q.2) := List.mem_filter.mpr ⟨hq, htrue⟩
              have hpos : 0 < (tl.filter (fun q => P q.2)).length := List.length_pos_of_mem hmem
              omega
            rw [meyersonWeightedCost_eq_zero_of_forall_false M f wO wC P F tl hfalse]
            have hS0 : 0 ≤ S_tl := by
              apply List.sum_nonneg
              intro v hv
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
              exact M.dist_nonneg q.1 c
            have hs0 : (s_tl : ℚ) = 0 := by exact_mod_cast hs
            rw [hs0, zero_mul, add_zero]
            nlinarith
          · have hpos : 0 < s_tl := Nat.pos_of_ne_zero hs
            have hih := ih F hrad_tl hpos
            have hle : ((s_tl - 1 : ℕ) : ℚ) ≤ (s_tl : ℚ) := by
              exact_mod_cast Nat.sub_le s_tl 1
            have hrmul : ((s_tl - 1 : ℕ) : ℚ) * r ≤ (s_tl : ℚ) * r :=
              mul_le_mul_of_nonneg_right hle hr
            nlinarith
        simp only [meyersonWeightedCost, hPi, ↓reduceIte]
        by_cases hF : F.Nonempty
        · simp only [hF, ↓reduceDIte]
          have hδ0 := minDist_nonneg M F hF x
          have hp0 := meyersonProb_nonneg hf hδ0
          have hp1 := meyersonProb_le_one f (minDist M F hF x)
          have hstop := meyerson_stop_ineq hf hδ0
          set p := meyersonProb f (minDist M F hF x)
          set δ := minDist M F hF x
          set B := (wO + wC) * (S_tl + (s_tl : ℚ) * r)
          have hstep1 :
              p * (wO * f + meyersonWeightedCost M f wO wC P (insert x F) tl) +
              (1 - p) * (wC * δ + meyersonWeightedCost M f wO wC P F tl) ≤
              p * (wO * f + B) + (1 - p) * (wC * δ + (wO + wC) * f + B) := by
            have hpre_eq : (wO + wC) * (f + S_tl + (s_tl : ℚ) * r) = (wO + wC) * f + B := by ring
            rw [hpre_eq] at hpre_tl
            nlinarith
          have hstep2 :
              p * (wO * f + B) + (1 - p) * (wC * δ + (wO + wC) * f + B) =
              B + (wO + wC) * f + wC * ((1 - p) * δ - p * f) := by ring
          have hstep3 : wC * ((1 - p) * δ - p * f) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hwC hstop
          have hstep4 : B + (wO + wC) * f ≤
              (wO + wC) * (f + (M.dist x c + S_tl) + (s_tl : ℚ) * r) := by
            have : (wO + wC) * (f + (M.dist x c + S_tl) + (s_tl : ℚ) * r) -
                (B + (wO + wC) * f) = (wO + wC) * M.dist x c := by ring
            nlinarith
          linarith
        · simp only [hF, ↓reduceDIte]
          have hpostSing : meyersonWeightedCost M f wO wC P {x} tl ≤
              (wO + wC) * (S_tl + (s_tl : ℚ) * r) := by
            have hp := meyerson_post_opening_bound M hf hwO hwC P c {x}
              ⟨x, Finset.mem_singleton_self x, hxrad⟩ tl
            rwa [list_sum_add_const M c r (tl.filter (fun q => P q.2))] at hp
          nlinarith

/-! ## Section 3: `Meyerson '01` Adversarial `O(log n)` Competitive Ratio -/

/-- An offline reference clustering for `n` clients `clients : Fin n → X` with nonempty open
facility set `centers : Finset X` and assignment `assign : Fin n → X` into `centers`. -/
structure OptClustering {X : Type*} (n : ℕ) (clients : Fin n → X) where
  -- Set of facilities opened by the offline solution.
  centers : Finset X
  -- Assignment of each client to an open facility in `centers`.
  assign : Fin n → X
  -- Every client is assigned to an open center.
  assign_mem : ∀ j : Fin n, assign j ∈ centers

/-- Facility opening cost `|centers| · f` of an offline clustering. -/
def OptClustering.facCost {X : Type*} {n : ℕ} {clients : Fin n → X}
    (opt : OptClustering n clients) (f : ℚ) : ℚ :=
  (opt.centers.card : ℚ) * f

/-- Total client connection cost `∑_j d(clients j, assign j)` of an offline clustering. -/
def OptClustering.connCost {X : Type*} {n : ℕ} {clients : Fin n → X}
    (opt : OptClustering n clients) (M : MetricData X) : ℚ :=
  ∑ j : Fin n, M.dist (clients j) (opt.assign j)

/-- Total cost (opening + connection) of an offline clustering. -/
def OptClustering.totalCost {X : Type*} {n : ℕ} {clients : Fin n → X}
    (opt : OptClustering n clients) (M : MetricData X) (f : ℚ) : ℚ :=
  opt.facCost f + opt.connCost M

/-- Concentric ring index `k ∈ {0, ..., L}` around optimal center `c*` with average distance `A`:
ring `0` contains `d ≤ A`, and ring `k ≥ 1` contains `2^(k-1) A < d ≤ 2^k A`. -/
def concentricRingIdx (A : ℚ) (L : ℕ) (d : ℚ) : Fin (L + 1) :=
  let rec go : ℕ → Fin (L + 1)
    | 0 => ⟨0, Nat.zero_lt_succ L⟩
    | k + 1 =>
        if hk : k + 1 ≤ L then
          if d ≤ (2 : ℚ) ^ k * A then go k else ⟨k + 1, Nat.lt_succ_of_le hk⟩
        else go k
  go L

/-- Recursive helper properties of `concentricRingIdx`: upper and lower ring radius bounds. -/
private theorem concentricRingIdx_go_bounds (A d : ℚ) (L : ℕ) (k : ℕ) (hk : k ≤ L)
    (hd : d ≤ (2 : ℚ) ^ k * A) :
    let idx := concentricRingIdx.go A L d k
    d ≤ (2 : ℚ) ^ idx.val * A ∧
    (0 < idx.val → (2 : ℚ) ^ (idx.val - 1) * A < d) := by
  induction k with
  | zero =>
      simp only [concentricRingIdx.go, pow_zero, one_mul] at hd ⊢
      exact ⟨hd, fun h => by omega⟩
  | succ k ih =>
      simp only [concentricRingIdx.go, hk, ↓reduceDIte]
      split_ifs with hle
      · exact ih (Nat.le_of_succ_le hk) hle
      · push Not at hle
        exact ⟨hd, fun _ => by simpa using hle⟩

/-- Upper and lower geometric ring bounds for `concentricRingIdx A L d` whenever `d ≤ 2^L * A`. -/
theorem concentricRingIdx_bounds {A d : ℚ} {L : ℕ} (hd : d ≤ (2 : ℚ) ^ L * A) :
    d ≤ (2 : ℚ) ^ (concentricRingIdx A L d).val * A ∧
    (0 < (concentricRingIdx A L d).val →
      (2 : ℚ) ^ ((concentricRingIdx A L d).val - 1) * A < d) :=
  concentricRingIdx_go_bounds A d L L (le_refl L) hd

/-- List-sum identity over `List.ofFn` filtered by a predicate `P : Fin n → Bool`. -/
theorem list_ofFn_filter_sum_eq {α : Type*} (n : ℕ) (f : Fin n → α) (P : Fin n → Bool)
    (g : α → ℚ) :
    (((List.ofFn fun j : Fin n => (f j, j)).filter (fun q => P q.2)).map
        (fun q => g q.1)).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => P j = true), g (f j) := by
  have h1 :
      (((List.ofFn fun j : Fin n => (f j, j)).filter (fun (q : α × Fin n) => P q.2)).map
          (fun (q : α × Fin n) => g q.1)).sum =
      (((List.finRange n).filter (fun j => P j)).map (fun j => g (f j))).sum := by
    rw [List.ofFn_eq_map, List.filter_map, List.map_map]
    rfl
  rw [h1]
  have hnodup : ((List.finRange n).filter (fun j => P j)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.sum_toFinset _ hnodup]
  congr 1
  ext j
  simp

/-- List-length identity over `List.ofFn` filtered by a predicate `P : Fin n → Bool`. -/
theorem list_ofFn_filter_length_eq {α : Type*} (n : ℕ) (f : Fin n → α) (P : Fin n → Bool) :
    ((List.ofFn fun j : Fin n => (f j, j)).filter (fun q => P q.2)).length =
      (Finset.univ.filter (fun j : Fin n => P j = true)).card := by
  have h1 :
      ((List.ofFn fun j : Fin n => (f j, j)).filter (fun q => P q.2)).length =
      ((List.finRange n).filter (fun j => P j)).length := by
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    rfl
  rw [h1]
  have hnodup : ((List.finRange n).filter (fun j => P j)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp

/-- **Single-Cluster Concentric-Ring Adversarial Bound (`meyerson01_cluster_ring_bound`):**
For any single optimal cluster `C ⊆ Fin n` with center `c*`, size `m = C.card ≥ 1`, and total
connection cost `D = ∑_{j ∈ C} d(clients j, c*)`, Meyerson's expected cost on `C` (under any
arbitrary arrival order interleaved with all other clusters) satisfies:
`meyersonWeightedCost M f 1 1 (· ∈ C) F xs ≤ (2 * Nat.clog 2 m + 2) * f + 8 * D`. -/
theorem meyerson01_cluster_ring_bound {X : Type*} [DecidableEq X]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) {n : ℕ} (clients : Fin n → X)
    (C : Finset (Fin n)) (hC : C.Nonempty) (cstar : X) (F : Finset X) :
    let xs := List.ofFn fun j : Fin n => (clients j, j)
    let D := ∑ j ∈ C, M.dist (clients j) cstar
    meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ C)) F xs ≤
      (2 * (Nat.clog 2 C.card : ℚ) + 2) * f + 8 * D := by
  intro xs D
  set m := C.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hC
  have hm_qpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  set L := Nat.clog 2 m
  set A : ℚ := D / (m : ℚ)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg (fun j _ => M.dist_nonneg (clients j) cstar)
  have hA_nonneg : 0 ≤ A := div_nonneg hD_nonneg (le_of_lt hm_qpos)
  have hm_le_pow : m ≤ 2 ^ L := Nat.le_pow_clog (by norm_num : 1 < 2) m
  have hm_qle : (m : ℚ) ≤ (2 : ℚ) ^ L := by exact_mod_cast hm_le_pow
  have hring_fit : ∀ j ∈ C, M.dist (clients j) cstar ≤ (2 : ℚ) ^ L * A := by
    intro j hj
    have hj_le_D : M.dist (clients j) cstar ≤ D :=
      Finset.single_le_sum (fun i _ => M.dist_nonneg (clients i) cstar) hj
    have hD_eq : D = (m : ℚ) * A := by
      dsimp only [A]
      field_simp [ne_of_gt hm_qpos]
    rw [hD_eq] at hj_le_D
    exact le_trans hj_le_D (mul_le_mul_of_nonneg_right hm_qle hA_nonneg)
  -- Partition `C` into `L + 1` rings `P k`
  let P : Fin (L + 1) → Fin n → Bool := fun k j =>
    decide (j ∈ C ∧ concentricRingIdx A L (M.dist (clients j) cstar) = k)
  have hpart : ∀ j : Fin n,
      (∑ k : Fin (L + 1), (if P k j = true then (1 : ℚ) else 0)) =
        if decide (j ∈ C) = true then 1 else 0 := by
    intro j
    by_cases hj : j ∈ C
    · simp only [P, hj, true_and, decide_true, ↓reduceIte]
      rw [Finset.sum_eq_single (concentricRingIdx A L (M.dist (clients j) cstar))]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [P, hj]
  rw [meyersonWeightedCost_sum_partition M f 1 1 Finset.univ (fun j => decide (j ∈ C)) P hpart F xs]
  -- Bound each ring `k : Fin (L + 1)`
  have hring_bound : ∀ k : Fin (L + 1),
      meyersonWeightedCost M f 1 1 (P k) F xs ≤
        2 * f + (if k.val = 0 then 2 * D else 0) +
          6 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => P k j = true),
            M.dist (clients j) cstar := by
    intro k
    set Rk := Finset.univ.filter (fun j : Fin n => P k j = true)
    have hRk_sub : Rk ⊆ C := by
      intro j hj
      simp only [Rk, Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq] at hj
      exact hj.1
    have hD_Rk_nonneg : 0 ≤ ∑ j ∈ Rk, M.dist (clients j) cstar :=
      Finset.sum_nonneg (fun j _ => M.dist_nonneg (clients j) cstar)
    by_cases hRk_empty : Rk = ∅
    · have hfalse : ∀ q ∈ xs, P k q.2 = false := by
        intro q _
        by_contra hne
        have htrue : P k q.2 = true := by cases hqP : P k q.2 <;> simp_all
        have hmem : q.2 ∈ Rk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
        rw [hRk_empty] at hmem
        exact Finset.notMem_empty _ hmem
      rw [meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 (P k) F xs hfalse]
      split_ifs <;> linarith
    · have hRk_ne : Rk.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRk_empty
      have hlen_eq : (xs.filter (fun q => P k q.2)).length = Rk.card :=
        list_ofFn_filter_length_eq n clients (P k)
      have hsum_eq : ((xs.filter (fun q => P k q.2)).map (fun q => M.dist q.1 cstar)).sum =
          ∑ j ∈ Rk, M.dist (clients j) cstar :=
        list_ofFn_filter_sum_eq n clients (P k) (fun x => M.dist x cstar)
      have hlen_pos : 0 < (xs.filter (fun q => P k q.2)).length := by
        rw [hlen_eq]; exact Finset.card_pos.mpr hRk_ne
      set rk : ℚ := (2 : ℚ) ^ k.val * A
      have hrk_nonneg : 0 ≤ rk := mul_nonneg (by positivity) hA_nonneg
      have hrad : ∀ q ∈ xs, P k q.2 = true → M.dist q.1 cstar ≤ rk := by
        intro q hq hPk
        have hqx : q.1 = clients q.2 := by
          simp only [xs, List.mem_ofFn] at hq
          obtain ⟨j, rfl⟩ := hq
          rfl
        rw [hqx]
        simp only [P, decide_eq_true_eq] at hPk
        have hbd := (concentricRingIdx_bounds (hring_fit q.2 hPk.1)).1
        rw [hPk.2] at hbd
        exact hbd
      have hpre := meyerson_pre_post_bound M hf (wO := 1) (wC := 1) (by norm_num) (by norm_num)
        hrk_nonneg (P k) cstar F xs hrad hlen_pos
      rw [hsum_eq, hlen_eq] at hpre
      have hcard_le : ((Rk.card - 1 : ℕ) : ℚ) ≤ (Rk.card : ℚ) := by
        exact_mod_cast Nat.sub_le Rk.card 1
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have hrk_eq : rk = A := by simp [rk, hk0]
        have hRk_le_m : (Rk.card : ℚ) ≤ (m : ℚ) := by
          exact_mod_cast Finset.card_le_card hRk_sub
        have hcard_A : (Rk.card : ℚ) * A ≤ D := by
          have h1 : (Rk.card : ℚ) * A ≤ (m : ℚ) * A := mul_le_mul_of_nonneg_right hRk_le_m hA_nonneg
          have h2 : (m : ℚ) * A = D := by dsimp only [A]; field_simp [ne_of_gt hm_qpos]
          linarith
        rw [hrk_eq] at hpre
        nlinarith
      · simp only [hk0, ↓reduceIte, add_zero]
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hrk_le_2d : ∀ j ∈ Rk, rk ≤ 2 * M.dist (clients j) cstar := by
          intro j hj
          simp only [Rk, Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq] at hj
          have hlo := (concentricRingIdx_bounds (hring_fit j hj.1)).2
          rw [hj.2] at hlo
          have hlt := hlo hk_pos
          have hpow : (2 : ℚ) ^ k.val = 2 * (2 : ℚ) ^ (k.val - 1) := by
            cases hkv : k.val with
            | zero => omega
            | succ t => simp [pow_succ, mul_comm]
          have : rk = 2 * ((2 : ℚ) ^ (k.val - 1) * A) := by dsimp only [rk]; rw [hpow]; ring
          linarith
        have hcard_rk : (Rk.card : ℚ) * rk ≤ 2 * ∑ j ∈ Rk, M.dist (clients j) cstar := by
          calc
            (Rk.card : ℚ) * rk = ∑ _j ∈ Rk, rk := by simp
            _ ≤ ∑ j ∈ Rk, 2 * M.dist (clients j) cstar := Finset.sum_le_sum hrk_le_2d
            _ = 2 * ∑ j ∈ Rk, M.dist (clients j) cstar := by rw [← Finset.mul_sum]
        nlinarith
  -- Sum the ring bounds over `k : Fin (L + 1)`
  have hsum_rings :
      ∑ k : Fin (L + 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => P k j = true),
          M.dist (clients j) cstar) = D := by
    have hrewrite : ∀ k : Fin (L + 1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => P k j = true), M.dist (clients j) cstar =
        ∑ j : Fin n, (if P k j = true then (1 : ℚ) else 0) * M.dist (clients j) cstar := by
      intro k
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin n, ∑ k : Fin (L + 1),
          (if P k j = true then (1 : ℚ) else 0) * M.dist (clients j) cstar
        = ∑ j : Fin n,
          (∑ k : Fin (L + 1), (if P k j = true then (1 : ℚ) else 0)) *
            M.dist (clients j) cstar := by
            congr 1; ext j; rw [← Finset.sum_mul]
      _ = ∑ j : Fin n, (if decide (j ∈ C) = true then (1 : ℚ) else 0) *
            M.dist (clients j) cstar := by
            congr 1; ext j; rw [hpart j]
      _ = D := by
            dsimp only [D]
            symm
            calc
              ∑ j ∈ C, M.dist (clients j) cstar
                = ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ C), M.dist (clients j) cstar := by
                    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
              _ = ∑ j : Fin n, (if j ∈ C then M.dist (clients j) cstar else 0) :=
                    Finset.sum_filter _ _
              _ = ∑ j : Fin n, (if decide (j ∈ C) = true then (1 : ℚ) else 0) *
                    M.dist (clients j) cstar := by
                    apply Finset.sum_congr rfl
                    intro j _
                    simp only [decide_eq_true_eq]
                    split_ifs <;> simp
  have hsum_k0 : ∑ k : Fin (L + 1), (if k.val = 0 then 2 * D else 0) = 2 * D := by
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1))]
    · simp
    · intro k _ hne
      have hk0 : k.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc
    ∑ k : Fin (L + 1), meyersonWeightedCost M f 1 1 (P k) F xs
      ≤ ∑ k : Fin (L + 1),
          (2 * f + (if k.val = 0 then 2 * D else 0) +
            6 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => P k j = true),
              M.dist (clients j) cstar) := Finset.sum_le_sum (fun k _ => hring_bound k)
    _ = (∑ _k : Fin (L + 1), 2 * f) +
        (∑ k : Fin (L + 1), (if k.val = 0 then 2 * D else 0)) +
        6 * (∑ k : Fin (L + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => P k j = true),
            M.dist (clients j) cstar) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ((L + 1 : ℕ) : ℚ) * (2 * f) + 2 * D + 6 * D := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            hsum_k0, hsum_rings]
    _ = (2 * (L : ℚ) + 2) * f + 8 * D := by
          push_cast; ring

/-- **`Meyerson '01` Worst-Case Adversarial `O(log n)` Competitive Ratio Theorem
(`meyerson01_adversarial_log_competitive`):**
For any finite rational metric space `M`, any opening cost `f > 0`, any arrival sequence
`clients : Fin n → X`, and any offline clustering `opt : OptClustering n clients`, Meyerson's
exact recursive expected cost satisfies:
`meyersonExpCost M f ∅ xs ≤ (2 * Nat.clog 2 n + 8) * opt.totalCost M f`. -/
theorem meyerson01_adversarial_log_competitive {X : Type*} [DecidableEq X]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) {n : ℕ} (clients : Fin n → X)
    (opt : OptClustering n clients) :
    meyersonExpCost M f ∅ (List.ofFn fun j : Fin n => (clients j, j)) ≤
      (2 * (Nat.clog 2 n : ℚ) + 8) * opt.totalCost M f := by
  set xs := List.ofFn fun j : Fin n => (clients j, j)
  unfold meyersonExpCost
  let P : X → Fin n → Bool := fun c j => decide (opt.assign j = c)
  have hpart : ∀ j : Fin n,
      (∑ c ∈ opt.centers, (if P c j = true then (1 : ℚ) else 0)) =
        if (fun _ => true) j = true then 1 else 0 := by
    intro j
    simp only [↓reduceIte, P]
    rw [Finset.sum_eq_single (opt.assign j)]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (opt.assign_mem j) h
  rw [meyersonWeightedCost_sum_partition M f 1 1 opt.centers (fun _ => true) P hpart ∅ xs]
  have hcluster : ∀ c ∈ opt.centers,
      meyersonWeightedCost M f 1 1 (P c) ∅ xs ≤
        (2 * (Nat.clog 2 n : ℚ) + 2) * f +
          8 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
            M.dist (clients j) c := by
    intro c _
    set Cc := Finset.univ.filter (fun j : Fin n => opt.assign j = c)
    have hP_eq : P c = fun j => decide (j ∈ Cc) := by
      funext j; simp [P, Cc]
    rw [hP_eq]
    by_cases hCc : Cc.Nonempty
    · have hbd := meyerson01_cluster_ring_bound M hf clients Cc hCc c ∅
      have hcard_le : Cc.card ≤ n := by
        calc
          Cc.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      have hclog : (Nat.clog 2 Cc.card : ℚ) ≤ (Nat.clog 2 n : ℚ) := by
        exact_mod_cast Nat.clog_mono_right 2 hcard_le
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hCc
      have hfalse : ∀ q ∈ xs, decide (q.2 ∈ Cc) = false := by
        intro q _; simp [hCc]
      rw [meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ ∅ xs hfalse]
      simp only [hCc, Finset.sum_empty, mul_zero, add_zero]
      positivity
  have hsum_conn :
      ∑ c ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
          M.dist (clients j) c = opt.connCost M := by
    unfold OptClustering.connCost
    have h1 : ∀ c ∈ opt.centers,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), M.dist (clients j) c =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
          M.dist (clients j) (opt.assign j) := by
      intro c _
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hj]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => opt.assign_mem j)]
  have hconn_nonneg : 0 ≤ opt.connCost M :=
    Finset.sum_nonneg (fun j _ => M.dist_nonneg (clients j) (opt.assign j))
  have hfac_nonneg : 0 ≤ opt.facCost f := by
    unfold OptClustering.facCost; positivity
  calc
    ∑ c ∈ opt.centers, meyersonWeightedCost M f 1 1 (P c) ∅ xs
      ≤ ∑ c ∈ opt.centers,
          ((2 * (Nat.clog 2 n : ℚ) + 2) * f +
            8 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
              M.dist (clients j) c) := Finset.sum_le_sum hcluster
    _ = (2 * (Nat.clog 2 n : ℚ) + 2) * opt.facCost f + 8 * opt.connCost M := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            hsum_conn]
          unfold OptClustering.facCost; ring
    _ ≤ (2 * (Nat.clog 2 n : ℚ) + 8) * (opt.facCost f + opt.connCost M) := by
          have hclog0 : (0 : ℚ) ≤ (Nat.clog 2 n : ℚ) := Nat.cast_nonneg _
          nlinarith
    _ = (2 * (Nat.clog 2 n : ℚ) + 8) * opt.totalCost M f := rfl

/-! ## Section 4: `Meyerson '01` Random-Order `8`-Competitive Collapse -/

/-- Exact expected cost of Meyerson's algorithm averaged uniformly over all `n!` arrival
permutations `π : Equiv.Perm (Fin n)`. -/
def meyersonRandomOrderCost {X : Type*} [DecidableEq X]
    (M : MetricData X) (f : ℚ) {n : ℕ} (clients : Fin n → X) : ℚ :=
  (∑ π : Equiv.Perm (Fin n),
    meyersonExpCost M f ∅ (List.ofFn fun t : Fin n => (clients (π t), π t))) /
    (Nat.factorial n : ℚ)

/-- **Prefix-Preserving Pair-Swap Lemma (`meyerson_pair_swap_list`):**
Given a common prefix `xs₁` containing neither `b` nor `g`, and tails `xs₂` (excluding `b`) and
`xs₂'` (excluding `g`), swapping `b` and `g` at the head of the suffix satisfies:
`meyersonClientCost M f b F (xs₁ ++ (x_b, b) :: xs₂) ≤`
`meyersonClientCost M f g F (xs₁ ++ (x_g, g) :: xs₂') + 2 * M.dist x_b x_g`. -/
theorem meyerson_pair_swap_list {X ι : Type*} [DecidableEq X] [DecidableEq ι]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) (b g : ι) (x_b x_g : X)
    (F : Finset X) (xs₁ xs₂ xs₂' : List (X × ι))
    (hb₁ : ∀ q ∈ xs₁, q.2 ≠ b) (hg₁ : ∀ q ∈ xs₁, q.2 ≠ g)
    (hb₂ : ∀ q ∈ xs₂, q.2 ≠ b) (hg₂ : ∀ q ∈ xs₂', q.2 ≠ g) :
    meyersonClientCost M f b F (xs₁ ++ (x_b, b) :: xs₂) ≤
      meyersonClientCost M f g F (xs₁ ++ (x_g, g) :: xs₂') + 2 * M.dist x_b x_g := by
  induction xs₁ generalizing F with
  | nil =>
      simp only [List.nil_append, meyersonClientCost, meyersonWeightedCost, decide_true, ↓reduceIte,
        one_mul]
      have hzb1 : meyersonWeightedCost M f 1 1 (fun i => decide (i = b)) (insert x_b F) xs₂ = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ xs₂
          (fun q hq => by simp [hb₂ q hq])
      have hzb2 : meyersonWeightedCost M f 1 1 (fun i => decide (i = b)) F xs₂ = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ xs₂
          (fun q hq => by simp [hb₂ q hq])
      have hzb3 : meyersonWeightedCost M f 1 1 (fun i => decide (i = b)) {x_b} xs₂ = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ xs₂
          (fun q hq => by simp [hb₂ q hq])
      have hzg1 : meyersonWeightedCost M f 1 1 (fun i => decide (i = g)) (insert x_g F) xs₂' = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ xs₂'
          (fun q hq => by simp [hg₂ q hq])
      have hzg2 : meyersonWeightedCost M f 1 1 (fun i => decide (i = g)) F xs₂' = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ xs₂'
          (fun q hq => by simp [hg₂ q hq])
      have hzg3 : meyersonWeightedCost M f 1 1 (fun i => decide (i = g)) {x_g} xs₂' = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ xs₂'
          (fun q hq => by simp [hg₂ q hq])
      by_cases hF : F.Nonempty
      · simp only [hF, ↓reduceDIte, hzb1, hzb2, hzg1, hzg2, add_zero]
        exact meyersonStepExp_triangle hf (minDist_nonneg M F hF x_b)
          (minDist_nonneg M F hF x_g) (M.dist_nonneg x_b x_g)
          (minDist_triangle_le M F hF x_b x_g)
      · simp only [hF, ↓reduceDIte, hzb3, hzg3, add_zero]
        linarith [M.dist_nonneg x_b x_g]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hib : i ≠ b := hb₁ (x, i) (by simp)
      have hig : i ≠ g := hg₁ (x, i) (by simp)
      have hb₁' : ∀ q ∈ tl, q.2 ≠ b := fun q hq => hb₁ q (by simp [hq])
      have hg₁' : ∀ q ∈ tl, q.2 ≠ g := fun q hq => hg₁ q (by simp [hq])
      simp only [List.cons_append, meyersonClientCost, meyersonWeightedCost,
        decide_eq_false hib, decide_eq_false hig, Bool.false_eq_true, ↓reduceIte,
        zero_mul, zero_add]
      by_cases hF : F.Nonempty
      · simp only [hF, ↓reduceDIte]
        have hδ0 := minDist_nonneg M F hF x
        have hp0 := meyersonProb_nonneg hf hδ0
        have hp1 := meyersonProb_le_one f (minDist M F hF x)
        have h1 := ih (insert x F) hb₁' hg₁'
        have h2 := ih F hb₁' hg₁'
        unfold meyersonClientCost at h1 h2
        nlinarith
      · simp only [hF, ↓reduceDIte]
        exact ih {x} hb₁' hg₁'

/-- Post-partner tail bound: if a single copy of `(x_b, b)` appears in `xs` and `F` is nonempty,
then `meyersonClientCost M f b F xs ≤ 2 * minDist M F hF x_b`. -/
theorem meyerson_single_client_le_two_minDist {X ι : Type*} [DecidableEq X] [DecidableEq ι]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) (b : ι) (x_b : X)
    (F : Finset X) (hF : F.Nonempty) (xs : List (X × ι))
    (huniq : (xs.filter (fun q => decide (q.2 = b))).length ≤ 1)
    (hloc : ∀ q ∈ xs, q.2 = b → q.1 = x_b) :
    meyersonClientCost M f b F xs ≤ 2 * minDist M F hF x_b := by
  induction xs generalizing F with
  | nil =>
      simp only [meyersonClientCost, meyersonWeightedCost]
      linarith [minDist_nonneg M F hF x_b]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      by_cases hib : i = b
      · subst hib
        have hx : x = x_b := hloc (x, i) (by simp) rfl
        subst hx
        have htl_none : ∀ q ∈ tl, q.2 ≠ i := by
          intro q hq heq
          have hmem : q ∈ tl.filter (fun q => decide (q.2 = i)) :=
            List.mem_filter.mpr ⟨hq, by simp [heq]⟩
          have hpos : 0 < (tl.filter (fun q => decide (q.2 = i))).length :=
            List.length_pos_of_mem hmem
          simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at huniq
          omega
        simp only [meyersonClientCost, meyersonWeightedCost, hF, ↓reduceDIte, decide_true,
          ↓reduceIte, one_mul]
        rw [meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ tl
              (fun q hq => by simp [htl_none q hq]),
            meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ _ tl
              (fun q hq => by simp [htl_none q hq]),
            add_zero, add_zero]
        exact meyersonStepExp_le_two_mul hf (minDist_nonneg M F hF x)
      · have huniq_tl : (tl.filter (fun q => decide (q.2 = b))).length ≤ 1 := by
          simpa [List.filter_cons, decide_eq_false hib] using huniq
        have hloc_tl : ∀ q ∈ tl, q.2 = b → q.1 = x_b := fun q hq => hloc q (by simp [hq])
        simp only [meyersonClientCost, meyersonWeightedCost, hF, ↓reduceDIte,
          decide_eq_false hib, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
        have hδ0 := minDist_nonneg M F hF x
        have hp0 := meyersonProb_nonneg hf hδ0
        have hp1 := meyersonProb_le_one f (minDist M F hF x)
        have h1 := ih (insert x F) (Finset.insert_nonempty x F) huniq_tl hloc_tl
        have h2 := ih F hF huniq_tl hloc_tl
        have hmono := minDist_insert_le M hF x x_b
        unfold meyersonClientCost at h1 h2
        nlinarith

/-- **Post-Partner Monotone-Facility Lemma (`meyerson_after_partner_list`):**
Whenever partner `(x_g, g)` arrives before `(x_b, b)` (`xs = xs₁ ++ (x_g, g) :: xs₂`),
every trajectory leaves either `x_g` open (distance `≤ d(x_b, x_g)`) or `F` containing the
pre-`g` facility set (distance `≤ d(x_b, x_g) + conn(g)`), yielding:
`meyersonClientCost M f b F (xs₁ ++ (x_g, g) :: xs₂) ≤`
`2 * M.dist x_b x_g + 2 * meyersonConnCost M f (· == g) F (xs₁ ++ (x_g, g) :: xs₂)`. -/
theorem meyerson_after_partner_list {X ι : Type*} [DecidableEq X] [DecidableEq ι]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) (b g : ι) (hbg : b ≠ g) (x_b x_g : X)
    (F : Finset X) (xs₁ xs₂ : List (X × ι))
    (hb₁ : ∀ q ∈ xs₁, q.2 ≠ b) (hg₁ : ∀ q ∈ xs₁, q.2 ≠ g)
    (hg₂ : ∀ q ∈ xs₂, q.2 ≠ g)
    (huniq₂ : (xs₂.filter (fun q => decide (q.2 = b))).length ≤ 1)
    (hloc₂ : ∀ q ∈ xs₂, q.2 = b → q.1 = x_b) :
    meyersonClientCost M f b F (xs₁ ++ (x_g, g) :: xs₂) ≤
      2 * M.dist x_b x_g +
        2 * meyersonConnCost M f (fun i => decide (i = g)) F (xs₁ ++ (x_g, g) :: xs₂) := by
  induction xs₁ generalizing F with
  | nil =>
      simp only [List.nil_append, meyersonClientCost, meyersonConnCost, meyersonWeightedCost,
        decide_eq_false hbg.symm, decide_true, Bool.false_eq_true, ↓reduceIte,
        zero_mul, zero_add, one_mul]
      have hzg1 : meyersonWeightedCost M f 0 1 (fun i => decide (i = g)) (insert x_g F) xs₂ = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 0 1 _ _ xs₂
          (fun q hq => by simp [hg₂ q hq])
      have hzg2 : meyersonWeightedCost M f 0 1 (fun i => decide (i = g)) F xs₂ = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 0 1 _ _ xs₂
          (fun q hq => by simp [hg₂ q hq])
      have hzg3 : meyersonWeightedCost M f 0 1 (fun i => decide (i = g)) {x_g} xs₂ = 0 :=
        meyersonWeightedCost_eq_zero_of_forall_false M f 0 1 _ _ xs₂
          (fun q hq => by simp [hg₂ q hq])
      by_cases hF : F.Nonempty
      · simp only [hF, ↓reduceDIte, hzg1, hzg2, add_zero, mul_zero, zero_add]
        have hδ0 := minDist_nonneg M F hF x_g
        have hp0 := meyersonProb_nonneg hf hδ0
        have hp1 := meyersonProb_le_one f (minDist M F hF x_g)
        have h1 : meyersonClientCost M f b (insert x_g F) xs₂ ≤ 2 * M.dist x_b x_g := by
          calc
            meyersonClientCost M f b (insert x_g F) xs₂
              ≤ 2 * minDist M (insert x_g F) (Finset.insert_nonempty x_g F) x_b :=
                meyerson_single_client_le_two_minDist M hf b x_b _ _ xs₂ huniq₂ hloc₂
            _ ≤ 2 * M.dist x_b x_g := by
                linarith [minDist_le M (Finset.insert_nonempty x_g F)
                  (Finset.mem_insert_self x_g F) x_b]
        have h2 : meyersonClientCost M f b F xs₂ ≤
            2 * M.dist x_b x_g + 2 * minDist M F hF x_g := by
          calc
            meyersonClientCost M f b F xs₂
              ≤ 2 * minDist M F hF x_b :=
                meyerson_single_client_le_two_minDist M hf b x_b F hF xs₂ huniq₂ hloc₂
            _ ≤ 2 * (M.dist x_b x_g + minDist M F hF x_g) := by
                linarith [minDist_triangle_le M F hF x_b x_g]
            _ = 2 * M.dist x_b x_g + 2 * minDist M F hF x_g := by ring
        unfold meyersonClientCost at h1 h2
        nlinarith
      · simp only [hF, ↓reduceDIte, hzg3, mul_zero, add_zero]
        calc
          meyersonWeightedCost M f 1 1 (fun i => decide (i = b)) {x_g} xs₂
            ≤ 2 * minDist M {x_g} (Finset.singleton_nonempty x_g) x_b :=
              meyerson_single_client_le_two_minDist M hf b x_b _ _ xs₂ huniq₂ hloc₂
          _ = 2 * M.dist x_b x_g := by rw [minDist_singleton]
  | cons hd tl ih =>
      rcases hd with ⟨x, i⟩
      have hib : i ≠ b := hb₁ (x, i) (by simp)
      have hig : i ≠ g := hg₁ (x, i) (by simp)
      have hb₁' : ∀ q ∈ tl, q.2 ≠ b := fun q hq => hb₁ q (by simp [hq])
      have hg₁' : ∀ q ∈ tl, q.2 ≠ g := fun q hq => hg₁ q (by simp [hq])
      simp only [List.cons_append, meyersonClientCost, meyersonConnCost, meyersonWeightedCost,
        decide_eq_false hib, decide_eq_false hig, Bool.false_eq_true, ↓reduceIte,
        zero_mul, zero_add]
      by_cases hF : F.Nonempty
      · simp only [hF, ↓reduceDIte]
        have hδ0 := minDist_nonneg M F hF x
        have hp0 := meyersonProb_nonneg hf hδ0
        have hp1 := meyersonProb_le_one f (minDist M F hF x)
        have h1 := ih (insert x F) hb₁' hg₁'
        have h2 := ih F hb₁' hg₁'
        unfold meyersonClientCost meyersonConnCost at h1 h2
        nlinarith
      · simp only [hF, ↓reduceDIte]
        exact ih {x} hb₁' hg₁'

/-- Decomposition of the permutation-ordered list `List.ofFn (fun t => (clients (π t), π t))`
at the unique position `t₀ = π.symm j` where client `j` arrives. -/
private theorem list_ofFn_perm_split {X : Type*} {n : ℕ} (clients : Fin n → X)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ (xs₁ xs₂ : List (X × Fin n)),
      (List.ofFn fun t : Fin n => (clients (π t), π t)) = xs₁ ++ (clients j, j) :: xs₂ ∧
      xs₁.length = (π.symm j).val ∧
      (∀ t : Fin n, t < π.symm j → (clients (π t), π t) ∈ xs₁) ∧
      (∀ q ∈ xs₁, ∃ t : Fin n, t < π.symm j ∧ q = (clients (π t), π t)) ∧
      (∀ q ∈ xs₂, ∃ t : Fin n, π.symm j < t ∧ q = (clients (π t), π t)) := by
  set L := List.ofFn fun t : Fin n => (clients (π t), π t)
  set idx := (π.symm j).val
  have hidx_lt : idx < L.length := by simp [L, idx]
  refine ⟨L.take idx, L.drop (idx + 1), ?_, ?_, ?_, ?_, ?_⟩
  · have hget : L[idx]'hidx_lt = (clients j, j) := by
      simp [L, idx]
    rw [← hget, List.cons_getElem_drop_succ, List.take_append_drop]
  · simp [L, idx, Nat.le_of_lt (π.symm j).isLt]
  · intro t ht
    have ht_lt : t.val < (L.take idx).length := by
      simp [L, idx, Nat.le_of_lt (π.symm j).isLt]; exact ht
    have hmem := List.getElem_mem ht_lt
    have hget : (L.take idx)[t.val]'ht_lt = (clients (π t), π t) := by
      rw [List.getElem_take]; simp [L]
    rwa [hget] at hmem
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk_lt_idx : k < idx := by
      have : (L.take idx).length ≤ idx := List.length_take_le idx L
      omega
    have hk_lt_n : k < n := lt_trans hk_lt_idx (π.symm j).isLt
    refine ⟨⟨k, hk_lt_n⟩, hk_lt_idx, ?_⟩
    rw [List.getElem_take]
    simp [L]
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk_bound : idx + 1 + k < n := by
      simp only [List.length_drop, L, List.length_ofFn] at hk
      omega
    refine ⟨⟨idx + 1 + k, hk_bound⟩, ?_, ?_⟩
    · change idx < idx + 1 + k; omega
    · rw [List.getElem_drop]
      simp [L]

/-- Helper: in `List.ofFn (fun t => (clients (π t), π t))`, the prefix of length `idx` matches
between `π` and `Equiv.swap b g * π` whenever `idx ≤ min (π.symm b) (π.symm g)`. -/
private theorem list_ofFn_take_swap_eq {X : Type*} {n : ℕ} (clients : Fin n → X)
    (π : Equiv.Perm (Fin n)) {b g : Fin n} (idx : ℕ)
    (hb : idx ≤ (π.symm b).val) (hg : idx ≤ (π.symm g).val) :
    (List.ofFn fun t : Fin n => (clients (π t), π t)).take idx =
      (List.ofFn fun t : Fin n =>
        (clients ((Equiv.swap b g * π) t), (Equiv.swap b g * π) t)).take idx := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    rw [List.getElem_take, List.getElem_take]
    simp only [List.getElem_ofFn, Equiv.Perm.coe_mul, Function.comp_apply]
    have hk_lt : k < idx := by
      have : ((List.ofFn fun t : Fin n => (clients (π t), π t)).take idx).length ≤ idx :=
        List.length_take_le _ _
      omega
    have hne_b : π ⟨k, by simp at hk₁; omega⟩ ≠ b := by
      intro heq
      have : (π.symm b).val = k := by
        have := congrArg π.symm heq
        simp only [Equiv.symm_apply_apply] at this
        exact congrArg Fin.val this.symm
      omega
    have hne_g : π ⟨k, by simp at hk₁; omega⟩ ≠ g := by
      intro heq
      have : (π.symm g).val = k := by
        have := congrArg π.symm heq
        simp only [Equiv.symm_apply_apply] at this
        exact congrArg Fin.val this.symm
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hne_b hne_g]

/-- **Random-Order Pair-Reduction Theorem (`meyerson_pair_random_order_bound`):**
For any two distinct clients `b ≠ g : Fin n`, averaging over all `n!` permutations yields:
`∑_π cost_π(b) ≤ ∑_π (open_π(g) + 3 · conn_π(g)) + n! · (2 · d(clients b, clients g))`. -/
theorem meyerson_pair_random_order_bound {X : Type*} [DecidableEq X]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) {n : ℕ} (clients : Fin n → X)
    {b g : Fin n} (hbg : b ≠ g) :
    (∑ π : Equiv.Perm (Fin n),
        meyersonClientCost M f b ∅ (List.ofFn fun t : Fin n => (clients (π t), π t))) ≤
      (∑ π : Equiv.Perm (Fin n),
        meyersonWeightedCost M f 1 3 (fun i => decide (i = g)) ∅
          (List.ofFn fun t : Fin n => (clients (π t), π t))) +
      (Nat.factorial n : ℚ) * (2 * M.dist (clients b) (clients g)) := by
  let seq : Equiv.Perm (Fin n) → List (X × Fin n) :=
    fun π => List.ofFn fun t : Fin n => (clients (π t), π t)
  set S_bg := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π.symm b < π.symm g)
  set S_gb := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π.symm g < π.symm b)
  -- Partition `Equiv.Perm (Fin n)` into `S_bg ⊔ S_gb`
  have hdisj : Disjoint S_bg S_gb := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [S_bg, S_gb, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : S_bg ∪ S_gb = Finset.univ := by
    ext π
    simp only [S_bg, S_gb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : π.symm b ≠ π.symm g := fun h => hbg (π.symm.injective h)
    exact lt_or_gt_of_ne hne
  -- Involution `φ(π) = Equiv.swap b g * π` maps `S_bg` bijectively onto `S_gb`
  let φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π => Equiv.swap b g * π
  have hφ_symm_b : ∀ π, (φ π).symm b = π.symm g := by
    intro π; simp [φ, Equiv.Perm.mul_def]
  have hφ_symm_g : ∀ π, (φ π).symm g = π.symm b := by
    intro π; simp [φ, Equiv.Perm.mul_def]
  have hφ_inv : ∀ π, φ (φ π) = π := by
    intro π; simp [φ, ← mul_assoc]
  have hφ_maps : ∀ π ∈ S_bg, φ π ∈ S_gb := by
    intro π hπ
    simp only [S_bg, S_gb, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [hφ_symm_g, hφ_symm_b]; exact hπ
  have hφ_maps' : ∀ π ∈ S_gb, φ π ∈ S_bg := by
    intro π hπ
    simp only [S_bg, S_gb, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [hφ_symm_b, hφ_symm_g]; exact hπ
  -- Part 1 (`b < g`): swap `b` and `g` to compare with `cost_{φ π}(g) + 2 d(b, g)`
  have hpart1_step : ∀ π ∈ S_bg,
      meyersonClientCost M f b ∅ (seq π) ≤
        meyersonClientCost M f g ∅ (seq (φ π)) + 2 * M.dist (clients b) (clients g) := by
    intro π hπ
    simp only [S_bg, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨xs₁, xs₂, hseq1, hlen1, _, hxs₁, hxs₂⟩ := list_ofFn_perm_split clients π b
    obtain ⟨ys₁, ys₂, hseq2, hlen2, _, hys₁, hys₂⟩ := list_ofFn_perm_split clients (φ π) g
    have heq_prefix : xs₁ = ys₁ := by
      have htake1 : xs₁ = (seq π).take (π.symm b).val := by
        dsimp only [seq]
        rw [hseq1, List.take_left' hlen1]
      have htake2 : ys₁ = (seq (φ π)).take (π.symm b).val := by
        have hlen2' : ys₁.length = (π.symm b).val := by rw [hlen2, hφ_symm_g]
        dsimp only [seq]
        rw [hseq2, List.take_left' hlen2']
      rw [htake1, htake2]
      exact list_ofFn_take_swap_eq clients π (π.symm b).val (le_refl _) (le_of_lt hπ)
    dsimp only [seq]
    rw [hseq1, hseq2, ← heq_prefix]
    apply meyerson_pair_swap_list M hf b g (clients b) (clients g) ∅ xs₁ xs₂ ys₂
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hxs₁ q hq
      have : t = π.symm b := by simpa using congrArg π.symm heq
      exact lt_irrefl _ (this ▸ ht)
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hxs₁ q hq
      have : t = π.symm g := by simpa using congrArg π.symm heq
      exact lt_asymm hπ (this ▸ ht)
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hxs₂ q hq
      have : t = π.symm b := by simpa using congrArg π.symm heq
      exact lt_irrefl _ (this ▸ ht)
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hys₂ q hq
      have : t = (φ π).symm g := by simpa using congrArg (φ π).symm heq
      exact lt_irrefl _ (this ▸ ht)
  have hpart1 :
      (∑ π ∈ S_bg, meyersonClientCost M f b ∅ (seq π)) ≤
        (∑ π ∈ S_gb, meyersonClientCost M f g ∅ (seq π)) +
          (S_bg.card : ℚ) * (2 * M.dist (clients b) (clients g)) := by
    have hbij : ∑ π ∈ S_bg, meyersonClientCost M f g ∅ (seq (φ π)) =
        ∑ π ∈ S_gb, meyersonClientCost M f g ∅ (seq π) := by
      apply Finset.sum_bij (fun π _ => φ π) hφ_maps
      · intro π₁ _ π₂ _ h; have := congrArg φ h; simpa [hφ_inv] using this
      · intro π hπ; exact ⟨φ π, hφ_maps' π hπ, hφ_inv π⟩
      · intro _ _; rfl
    calc
      ∑ π ∈ S_bg, meyersonClientCost M f b ∅ (seq π)
        ≤ ∑ π ∈ S_bg, (meyersonClientCost M f g ∅ (seq (φ π)) +
            2 * M.dist (clients b) (clients g)) := Finset.sum_le_sum hpart1_step
      _ = (∑ π ∈ S_bg, meyersonClientCost M f g ∅ (seq (φ π))) +
            (S_bg.card : ℚ) * (2 * M.dist (clients b) (clients g)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by rw [hbij]
  -- Part 2 (`g < b`): monotone-facility post-partner bound
  have hpart2_step : ∀ π ∈ S_gb,
      meyersonClientCost M f b ∅ (seq π) ≤
        2 * M.dist (clients b) (clients g) +
          2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π) := by
    intro π hπ
    simp only [S_gb, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨xs₁, xs₂, hseq, _, _, hxs₁, hxs₂⟩ := list_ofFn_perm_split clients π g
    dsimp only [seq]
    rw [hseq]
    have hnodup_seq : ((seq π).map Prod.snd).Nodup := by
      have hmap : (seq π).map Prod.snd = (List.finRange n).map π := by
        simp [seq, List.ofFn_eq_map, List.map_map, Function.comp_def]
      rw [hmap]
      exact (List.nodup_finRange n).map π.injective
    have hnodup_xs₂ : (xs₂.map Prod.snd).Nodup := by
      dsimp only [seq] at hnodup_seq
      rw [hseq, List.map_append, List.map_cons] at hnodup_seq
      exact (List.nodup_append.mp hnodup_seq).2.1.of_cons
    have huniq₂ : (xs₂.filter (fun q => decide (q.2 = b))).length ≤ 1 := by
      have h1 : (xs₂.filter (fun q => decide (q.2 = b))).map Prod.snd =
          (xs₂.map Prod.snd).filter (fun i => decide (i = b)) := by
        rw [List.filter_map]; rfl
      have hlen : (xs₂.filter (fun q => decide (q.2 = b))).length =
          ((xs₂.map Prod.snd).filter (fun i => decide (i = b))).length := by
        rw [← h1, List.length_map]
      rw [hlen]
      have hnd := hnodup_xs₂.filter (fun i => decide (i = b))
      cases hl : (xs₂.map Prod.snd).filter (fun i => decide (i = b)) with
      | nil => simp
      | cons a rest =>
          rw [hl] at hnd
          cases rest with
          | nil => simp
          | cons a' rest' =>
              have ha : a = b := by
                have : a ∈ (xs₂.map Prod.snd).filter (fun i => decide (i = b)) := by
                  rw [hl]; simp
                simpa using (List.mem_filter.mp this).2
              have ha' : a' = b := by
                have : a' ∈ (xs₂.map Prod.snd).filter (fun i => decide (i = b)) := by
                  rw [hl]; simp
                simpa using (List.mem_filter.mp this).2
              rw [ha, ha'] at hnd
              exact absurd (by simp) (List.nodup_cons.mp hnd).1
    apply meyerson_after_partner_list M hf b g hbg (clients b) (clients g) ∅ xs₁ xs₂
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hxs₁ q hq
      have : t = π.symm b := by simpa using congrArg π.symm heq
      exact lt_asymm hπ (this ▸ ht)
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hxs₁ q hq
      have : t = π.symm g := by simpa using congrArg π.symm heq
      exact lt_irrefl _ (this ▸ ht)
    · intro q hq heq
      obtain ⟨t, ht, rfl⟩ := hxs₂ q hq
      have : t = π.symm g := by simpa using congrArg π.symm heq
      exact lt_irrefl _ (this ▸ ht)
    · exact huniq₂
    · intro q hq heq
      obtain ⟨t, _, rfl⟩ := hxs₂ q hq
      dsimp at heq ⊢
      rw [heq]
  have hpart2 :
      (∑ π ∈ S_gb, meyersonClientCost M f b ∅ (seq π)) ≤
        (S_gb.card : ℚ) * (2 * M.dist (clients b) (clients g)) +
          ∑ π ∈ S_gb, 2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π) := by
    calc
      ∑ π ∈ S_gb, meyersonClientCost M f b ∅ (seq π)
        ≤ ∑ π ∈ S_gb, (2 * M.dist (clients b) (clients g) +
            2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π)) :=
          Finset.sum_le_sum hpart2_step
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  -- Combine `S_bg` and `S_gb`, noting `S_bg.card + S_gb.card = n!`
  have hcard_tot : (S_bg.card : ℚ) + (S_gb.card : ℚ) = (Nat.factorial n : ℚ) := by
    have h1 : S_bg.card + S_gb.card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h2 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
      simp [Fintype.card_perm]
    exact_mod_cast h1.trans h2
  have hsum_gb_le :
      ∑ π ∈ S_gb, (meyersonClientCost M f g ∅ (seq π) +
          2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π)) ≤
      ∑ π : Equiv.Perm (Fin n),
        meyersonWeightedCost M f 1 3 (fun i => decide (i = g)) ∅ (seq π) := by
    have heq_term : ∀ π : Equiv.Perm (Fin n),
        meyersonClientCost M f g ∅ (seq π) +
          2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π) =
        meyersonWeightedCost M f 1 3 (fun i => decide (i = g)) ∅ (seq π) := by
      intro π
      unfold meyersonClientCost
      rw [meyersonWeightedCost_linear M f 1 1, meyersonWeightedCost_linear M f 1 3]
      ring
    simp_rw [heq_term]
    exact Finset.sum_le_univ_sum_of_nonneg (fun π =>
      meyersonWeightedCost_nonneg M hf (by norm_num) (by norm_num) _ ∅ (seq π))
  have hsplit :
      (∑ π : Equiv.Perm (Fin n), meyersonClientCost M f b ∅ (seq π)) =
        (∑ π ∈ S_bg, meyersonClientCost M f b ∅ (seq π)) +
        (∑ π ∈ S_gb, meyersonClientCost M f b ∅ (seq π)) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsum_add :
      (∑ π ∈ S_gb, meyersonClientCost M f g ∅ (seq π)) +
      (∑ π ∈ S_gb, 2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π)) =
      ∑ π ∈ S_gb, (meyersonClientCost M f g ∅ (seq π) +
        2 * meyersonConnCost M f (fun i => decide (i = g)) ∅ (seq π)) :=
    (Finset.sum_add_distrib).symm
  linarith [hsplit, hpart1, hpart2, hsum_add, hsum_gb_le,
    show ((S_bg.card : ℚ) + (S_gb.card : ℚ)) * (2 * M.dist (clients b) (clients g)) =
      (Nat.factorial n : ℚ) * (2 * M.dist (clients b) (clients g)) by rw [hcard_tot]]

/-- **Single-Cluster Random-Order `6 f + 8 D*` Bound (`meyerson01_cluster_random_order_bound`):**
For any nonempty optimal cluster `C ⊆ Fin n` with center `c*` and optimal connection cost
`D = ∑_{j ∈ C} d(clients j, c*)`, summing Meyerson's expected cost on `C` over all `n!`
permutations yields:
`∑_π cost_π(C) ≤ n! * (6 * f + 8 * D)`. -/
theorem meyerson01_cluster_random_order_bound {X : Type*} [DecidableEq X]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) {n : ℕ} (clients : Fin n → X)
    (C : Finset (Fin n)) (hC : C.Nonempty) (cstar : X) :
    (∑ π : Equiv.Perm (Fin n),
        meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ C)) ∅
          (List.ofFn fun t : Fin n => (clients (π t), π t))) ≤
      (Nat.factorial n : ℚ) * (6 * f + 8 * ∑ j ∈ C, M.dist (clients j) cstar) := by
  let seq : Equiv.Perm (Fin n) → List (X × Fin n) :=
    fun π => List.ofFn fun t : Fin n => (clients (π t), π t)
  -- Sort `C` by nondecreasing distance to `cstar` via `List.mergeSort`
  set s := C.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hC
  let cmp : Fin n → Fin n → Bool := fun a b =>
    decide (M.dist (clients a) cstar ≤ M.dist (clients b) cstar)
  let sorted : List (Fin n) := C.toList.mergeSort cmp
  have hperm : sorted.Perm C.toList := List.mergeSort_perm C.toList cmp
  have hsorted_len : sorted.length = s := by
    rw [hperm.length_eq, Finset.length_toList]
  have hsorted_nodup : sorted.Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList C)
  have hsorted_pw : List.Pairwise (fun a b => cmp a b = true) sorted :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _)
      C.toList
  let elem : Fin s → Fin n := fun i => sorted[i.val]'(by omega)
  have helem_mem : ∀ i : Fin s, elem i ∈ C := by
    intro i
    have hm : elem i ∈ sorted := List.getElem_mem (by omega)
    exact (Finset.mem_toList).mp (hperm.mem_iff.mp hm)
  have helem_inj : Function.Injective elem := by
    intro i j hij
    have h1 : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hsorted_nodup).mp hij
    exact Fin.ext h1
  have helem_surj : ∀ x ∈ C, ∃ i : Fin s, elem i = x := by
    intro x hx
    have hmem : x ∈ sorted := hperm.mem_iff.mpr (Finset.mem_toList.mpr hx)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, by omega⟩, rfl⟩
  have helem_mono : ∀ {i j : Fin s}, i ≤ j →
      M.dist (clients (elem i)) cstar ≤ M.dist (clients (elem j)) cstar := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · have hpw := List.pairwise_iff_getElem.mp hsorted_pw i.val j.val (by omega) (by omega) hlt
      simpa [cmp, elem] using hpw
  -- Split `C` at median index `m = (s + 1) / 2`, `k = s - m = s / 2`
  set m := (s + 1) / 2
  set k := s - m
  have hm_pos : 0 < m := by omega
  have hm_le_s : m ≤ s := by omega
  have hk_le_m : k ≤ m := by omega
  have hm_sub_le_k : m - 1 ≤ k := by omega
  let G : Finset (Fin n) := (Finset.univ : Finset (Fin m)).image (fun i => elem ⟨i.val, by omega⟩)
  let B : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image (fun i => elem ⟨m + i.val, by omega⟩)
  have hG_card : G.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := helem_inj hab
      exact Fin.ext (by simpa using congrArg Fin.val this)
  have hdisj_GB : Disjoint G B := by
    rw [Finset.disjoint_left]
    intro x hxG hxB
    simp only [G, B, Finset.mem_image, Finset.mem_univ, true_and] at hxG hxB
    obtain ⟨a, rfl⟩ := hxG
    obtain ⟨b, hb⟩ := hxB
    have := congrArg Fin.val (helem_inj hb)
    dsimp at this
    omega
  have hunion_GB : G ∪ B = C := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hG | hB
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hG; exact helem_mem _
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB; exact helem_mem _
    · intro hx
      obtain ⟨idx, hx_eq⟩ := helem_surj x hx
      by_cases hlt : idx.val < m
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, ?_⟩
        simpa [Fin.eta] using hx_eq
      · apply Finset.mem_union_right
        have hge : m ≤ idx.val := Nat.le_of_not_lt hlt
        refine Finset.mem_image.mpr ⟨⟨idx.val - m, by omega⟩, Finset.mem_univ _, ?_⟩
        have hidx : (⟨m + (idx.val - m), by omega⟩ : Fin s) = idx := Fin.ext (by dsimp; omega)
        rw [hidx]; exact hx_eq
  -- Median radius `r = d(elem (m - 1), cstar)`
  set r : ℚ := M.dist (clients (elem ⟨m - 1, by omega⟩)) cstar
  have hr_nonneg : 0 ≤ r := M.dist_nonneg _ _
  have hG_rad : ∀ j ∈ G, M.dist (clients j) cstar ≤ r := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact helem_mono (show (⟨a.val, by omega⟩ : Fin s) ≤ ⟨m - 1, by omega⟩ from by
      change a.val ≤ m - 1; omega)
  have hB_rad : ∀ j ∈ B, r ≤ M.dist (clients j) cstar := by
    intro j hj
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    exact helem_mono (show (⟨m - 1, by omega⟩ : Fin s) ≤ ⟨m + b.val, by omega⟩ from by
      change m - 1 ≤ m + b.val; omega)
  -- Split `cost(C) = cost(G) + ∑_{i < k} cost(b_i)`
  have hsplit_C : ∀ π : Equiv.Perm (Fin n),
      meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ C)) ∅ (seq π) =
        meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ G)) ∅ (seq π) +
        ∑ i : Fin k, meyersonClientCost M f (elem ⟨m + i.val, by omega⟩) ∅ (seq π) := by
    intro π
    -- First split `C` into `G` and `B`
    have hGB_part : ∀ j : Fin n,
        (∑ tag ∈ ({false, true} : Finset Bool),
          (if (if tag then decide (j ∈ B) else decide (j ∈ G)) = true then (1 : ℚ) else 0)) =
        if decide (j ∈ C) = true then 1 else 0 := by
      intro j
      rw [Finset.sum_pair (by decide : false ≠ true)]
      by_cases hjG : j ∈ G
      · have hjB : j ∉ B := Finset.disjoint_left.mp hdisj_GB hjG
        have hjC : j ∈ C := hunion_GB ▸ Finset.mem_union_left B hjG
        simp [hjG, hjB, hjC]
      · by_cases hjB : j ∈ B
        · have hjC : j ∈ C := hunion_GB ▸ Finset.mem_union_right G hjB
          simp [hjG, hjB, hjC]
        · have hjC : j ∉ C := by rw [← hunion_GB]; simp [hjG, hjB]
          simp [hjG, hjB, hjC]
    rw [meyersonWeightedCost_sum_partition M f 1 1 ({false, true} : Finset Bool)
          (fun j => decide (j ∈ C)) (fun tag j => if tag then decide (j ∈ B) else decide (j ∈ G))
          hGB_part ∅ (seq π),
        Finset.sum_pair (by decide : false ≠ true)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    -- Next split `B` into singletons `elem (m + i)` for `i : Fin k`
    have hB_part : ∀ j : Fin n,
        (∑ i : Fin k, (if decide (j = elem ⟨m + i.val, by omega⟩) = true then (1 : ℚ) else 0)) =
        if decide (j ∈ B) = true then 1 else 0 := by
      intro j
      by_cases hjB : j ∈ B
      · simp only [hjB, decide_true, ↓reduceIte]
        obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hjB
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hne
          have hne_val : j ≠ elem ⟨m + i.val, by omega⟩ := by
            intro heq
            have h1 : elem ⟨m + i₀.val, by omega⟩ = elem ⟨m + i.val, by omega⟩ :=
              hi₀.trans heq
            have h2 := congrArg Fin.val (helem_inj h1)
            dsimp at h2
            exact hne (Fin.ext (by omega))
          simp [hne_val]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hjB, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        have hne : j ≠ elem ⟨m + i.val, by omega⟩ := by
          intro heq; subst heq
          exact hjB (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        simp [hne]
    exact meyersonWeightedCost_sum_partition M f 1 1 Finset.univ
      (fun j => decide (j ∈ B)) (fun (i : Fin k) j => decide (j = elem ⟨m + i.val, by omega⟩))
      hB_part ∅ (seq π)
  -- Apply `meyerson_pair_random_order_bound` to each pair `(b_i, g_i)` for `i : Fin k`
  let pairB : Fin k → Fin n := fun i => elem ⟨m + i.val, by omega⟩
  let pairG : Fin k → Fin n := fun i => elem ⟨i.val, by omega⟩
  have hpair_ne : ∀ i : Fin k, pairB i ≠ pairG i := by
    intro i heq
    have := congrArg Fin.val (helem_inj heq)
    dsimp at this; omega
  have hpair_sum :
      ∑ i : Fin k, ∑ π : Equiv.Perm (Fin n), meyersonClientCost M f (pairB i) ∅ (seq π) ≤
      (∑ π : Equiv.Perm (Fin n),
        meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π)) +
      (Nat.factorial n : ℚ) * (2 * ∑ i : Fin k, M.dist (clients (pairB i)) (clients (pairG i))) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => meyerson_pair_random_order_bound M hf clients (hpair_ne i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    -- Bound `∑_{i : Fin k} weighted(1, 3, g_i)` by `weighted(1, 3, G)`
    let G_sub : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image pairG
    have hGsub_le : ∀ π : Equiv.Perm (Fin n),
        ∑ i : Fin k, meyersonWeightedCost M f 1 3 (fun j => decide (j = pairG i)) ∅ (seq π) ≤
        meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π) := by
      intro π
      have hpart_Gsub : ∀ j : Fin n,
          (∑ i : Fin k, (if decide (j = pairG i) = true then (1 : ℚ) else 0)) =
          if decide (j ∈ G_sub) = true then 1 else 0 := by
        intro j
        by_cases hj : j ∈ G_sub
        · simp only [hj, decide_true, ↓reduceIte]
          obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hj
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hne
            have : j ≠ pairG i := fun heq => by
              have h2 := congrArg Fin.val (helem_inj (hi₀.trans heq))
              dsimp at h2; exact hne (Fin.ext h2.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _
          have : j ≠ pairG i := fun heq => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
          simp [this]
      rw [← meyersonWeightedCost_sum_partition M f 1 3 Finset.univ
        (fun j => decide (j ∈ G_sub)) (fun i j => decide (j = pairG i)) hpart_Gsub ∅ (seq π)]
      apply meyersonWeightedCost_mono_pred M hf (by norm_num) (by norm_num)
      intro j hj
      simp only [decide_eq_true_eq] at hj ⊢
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩
    have h2 :
        ∑ i : Fin k, ∑ π : Equiv.Perm (Fin n),
          meyersonWeightedCost M f 1 3 (fun j => decide (j = pairG i)) ∅ (seq π) ≤
        ∑ π : Equiv.Perm (Fin n),
          meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun π _ => hGsub_le π)
    linarith
  -- Bound `∑_{i : Fin k} d(pairB i, pairG i) ≤ D_B + D_G = D`
  set D_G := ∑ j ∈ G, M.dist (clients j) cstar
  set D_B := ∑ j ∈ B, M.dist (clients j) cstar
  have hD_split : D_G + D_B = ∑ j ∈ C, M.dist (clients j) cstar := by
    rw [← Finset.sum_union hdisj_GB, hunion_GB]
  have hpair_dist :
      ∑ i : Fin k, M.dist (clients (pairB i)) (clients (pairG i)) ≤ D_B + D_G := by
    have htri : ∀ i : Fin k,
        M.dist (clients (pairB i)) (clients (pairG i)) ≤
          M.dist (clients (pairB i)) cstar + M.dist (clients (pairG i)) cstar := by
      intro i
      calc
        M.dist (clients (pairB i)) (clients (pairG i))
          ≤ M.dist (clients (pairB i)) cstar + M.dist cstar (clients (pairG i)) :=
            M.dist_triangle _ _ _
        _ = M.dist (clients (pairB i)) cstar + M.dist (clients (pairG i)) cstar := by
            rw [M.dist_symm cstar]
    have hsum_B : ∑ i : Fin k, M.dist (clients (pairB i)) cstar = D_B := by
      dsimp only [D_B, B, pairB]
      rw [Finset.sum_image]
      intro a _ b _ hab
      have h2 := congrArg Fin.val (helem_inj hab)
      dsimp at h2; exact Fin.ext (by omega)
    have hsum_G : ∑ i : Fin k, M.dist (clients (pairG i)) cstar ≤ D_G := by
      have hsub : (Finset.univ : Finset (Fin k)).image pairG ⊆ G := by
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩
      calc
        ∑ i : Fin k, M.dist (clients (pairG i)) cstar
          = ∑ j ∈ (Finset.univ : Finset (Fin k)).image pairG, M.dist (clients j) cstar := by
              rw [Finset.sum_image]
              intro a _ b _ hab
              have h2 := congrArg Fin.val (helem_inj hab)
              dsimp at h2; exact Fin.ext h2
        _ ≤ D_G := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun j _ _ => M.dist_nonneg (clients j) cstar)
    calc
      ∑ i : Fin k, M.dist (clients (pairB i)) (clients (pairG i))
        ≤ ∑ i : Fin k, (M.dist (clients (pairB i)) cstar + M.dist (clients (pairG i)) cstar) :=
          Finset.sum_le_sum (fun i _ => htri i)
      _ = (∑ i : Fin k, M.dist (clients (pairB i)) cstar) +
          (∑ i : Fin k, M.dist (clients (pairG i)) cstar) := Finset.sum_add_distrib
      _ ≤ D_B + D_G := by linarith
  -- Bound `(m - 1) * r ≤ k * r ≤ D_B`
  have hmr_le_DB : ((m - 1 : ℕ) : ℚ) * r ≤ D_B := by
    have hB_card : B.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h2 := congrArg Fin.val (helem_inj hab)
        dsimp at h2; exact Fin.ext (by omega)
    have hkr : (k : ℚ) * r ≤ D_B := by
      calc
        (k : ℚ) * r = ∑ _j ∈ B, r := by rw [Finset.sum_const, hB_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ B, M.dist (clients j) cstar := Finset.sum_le_sum hB_rad
    have hle : ((m - 1 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hm_sub_le_k
    nlinarith
  -- Bound per-permutation `weighted(1,1,G) + weighted(1,3,G) = weighted(2,4,G) ≤ 6(f + D_G + (m-1)r)`
  have hG_per_perm : ∀ π : Equiv.Perm (Fin n),
      meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ G)) ∅ (seq π) +
      meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π) ≤
        6 * (f + D_G + ((m - 1 : ℕ) : ℚ) * r) := by
    intro π
    have hlin :
        meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ G)) ∅ (seq π) +
        meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π) =
        meyersonWeightedCost M f 2 4 (fun j => decide (j ∈ G)) ∅ (seq π) := by
      rw [meyersonWeightedCost_linear M f 1 1, meyersonWeightedCost_linear M f 1 3,
        meyersonWeightedCost_linear M f 2 4]
      ring
    rw [hlin]
    -- Compute filter length and sum on `seq π` via `π` bijection
    have hlen_π : ((seq π).filter (fun q => decide (q.2 ∈ G))).length = m := by
      rw [show (seq π).filter (fun q => decide (q.2 ∈ G)) =
          ((List.ofFn fun t : Fin n => (clients (π t), t)).filter
            (fun q => decide (π q.2 ∈ G))).map (fun q => (q.1, π q.2)) from by
        simp only [seq, List.ofFn_eq_map, List.filter_map, List.map_map]
        rfl]
      rw [List.length_map, list_ofFn_filter_length_eq n (fun t => clients (π t))
        (fun t => decide (π t ∈ G))]
      have hcard_eq : (Finset.univ.filter (fun t : Fin n => decide (π t ∈ G) = true)).card =
          G.card := by
        apply Finset.card_bij (fun t _ => π t)
        · intro t ht; simpa using ht
        · intro a _ b _ h; exact π.injective h
        · intro j hj; exact ⟨π.symm j, by simp [hj], by simp⟩
      rw [hcard_eq, hG_card]
    have hsum_π : (((seq π).filter (fun q => decide (q.2 ∈ G))).map
        (fun q => M.dist q.1 cstar)).sum = D_G := by
      rw [show (seq π).filter (fun q => decide (q.2 ∈ G)) =
          ((List.ofFn fun t : Fin n => (clients (π t), t)).filter
            (fun q => decide (π q.2 ∈ G))).map (fun q => (q.1, π q.2)) from by
        simp only [seq, List.ofFn_eq_map, List.filter_map, List.map_map]
        rfl]
      rw [List.map_map]
      have h1 := list_ofFn_filter_sum_eq n (fun t => clients (π t))
        (fun t => decide (π t ∈ G)) (fun x => M.dist x cstar)
      change (((List.ofFn fun t : Fin n => (clients (π t), t)).filter
        (fun q => decide (π q.2 ∈ G))).map (fun q => M.dist q.1 cstar)).sum = D_G
      rw [h1]
      dsimp only [D_G]
      apply Finset.sum_bij (fun t _ => π t)
      · intro t ht; simpa using ht
      · intro a _ b _ h; exact π.injective h
      · intro j hj; exact ⟨π.symm j, by simp [hj], by simp⟩
      · intro _ _; rfl
    have hrad_π : ∀ q ∈ seq π, decide (q.2 ∈ G) = true → M.dist q.1 cstar ≤ r := by
      intro q hq hqG
      simp only [seq, List.mem_ofFn] at hq
      obtain ⟨t, rfl⟩ := hq
      exact hG_rad (π t) (by simpa using hqG)
    have hbd := meyerson_pre_post_bound M hf (wO := 2) (wC := 4) (by norm_num) (by norm_num)
      hr_nonneg (fun j => decide (j ∈ G)) cstar ∅ (seq π) hrad_π (by rw [hlen_π]; exact hm_pos)
    rw [hlen_π, hsum_π] at hbd
    linarith
  -- Assemble all terms!
  have hfact_card :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℚ) = (Nat.factorial n : ℚ) := by
    simp [Fintype.card_perm]
  have hG_sum :
      (∑ π : Equiv.Perm (Fin n),
        meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ G)) ∅ (seq π)) +
      (∑ π : Equiv.Perm (Fin n),
        meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π)) ≤
      (Nat.factorial n : ℚ) * (6 * (f + D_G + ((m - 1 : ℕ) : ℚ) * r)) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ π : Equiv.Perm (Fin n),
          (meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ G)) ∅ (seq π) +
           meyersonWeightedCost M f 1 3 (fun j => decide (j ∈ G)) ∅ (seq π))
        ≤ ∑ _π : Equiv.Perm (Fin n), 6 * (f + D_G + ((m - 1 : ℕ) : ℚ) * r) :=
          Finset.sum_le_sum (fun π _ => hG_per_perm π)
      _ = (Nat.factorial n : ℚ) * (6 * (f + D_G + ((m - 1 : ℕ) : ℚ) * r)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hfact_card]
  have htot :
      (∑ π : Equiv.Perm (Fin n),
          meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ C)) ∅ (seq π)) =
      (∑ π : Equiv.Perm (Fin n),
          meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ G)) ∅ (seq π)) +
      (∑ i : Fin k, ∑ π : Equiv.Perm (Fin n),
          meyersonClientCost M f (pairB i) ∅ (seq π)) := by
    simp_rw [hsplit_C, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hfact_nonneg : (0 : ℚ) ≤ (Nat.factorial n : ℚ) := Nat.cast_nonneg _
  nlinarith [htot, hpair_sum, hG_sum, hpair_dist, hmr_le_DB, hD_split]

/-- **`Meyerson '01` Random-Order `8`-Competitive Collapse Theorem
(`meyerson01_random_order_eight_competitive`):**
Under a uniformly random arrival order `π : Equiv.Perm (Fin n)`, Meyerson's expected cost
collapses from `O(log n)` to an unconditional constant factor `≤ 8`:
`meyersonRandomOrderCost M f clients ≤ 6 * opt.facCost f + 8 * opt.connCost M ≤ 8 * opt.totalCost M f`. -/
theorem meyerson01_random_order_eight_competitive {X : Type*} [DecidableEq X]
    (M : MetricData X) {f : ℚ} (hf : 0 < f) {n : ℕ} (clients : Fin n → X)
    (opt : OptClustering n clients) :
    meyersonRandomOrderCost M f clients ≤ 6 * opt.facCost f + 8 * opt.connCost M ∧
    meyersonRandomOrderCost M f clients ≤ 8 * opt.totalCost M f := by
  let seq : Equiv.Perm (Fin n) → List (X × Fin n) :=
    fun π => List.ofFn fun t : Fin n => (clients (π t), π t)
  have hfact_pos : (0 : ℚ) < (Nat.factorial n : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let P : X → Fin n → Bool := fun c j => decide (opt.assign j = c)
  have hpart : ∀ j : Fin n,
      (∑ c ∈ opt.centers, (if P c j = true then (1 : ℚ) else 0)) =
        if (fun _ => true) j = true then 1 else 0 := by
    intro j
    simp only [↓reduceIte, P]
    rw [Finset.sum_eq_single (opt.assign j)]
    · simp
    · intro c _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (opt.assign_mem j) h
  have hsplit_perm : ∀ π : Equiv.Perm (Fin n),
      meyersonExpCost M f ∅ (seq π) =
        ∑ c ∈ opt.centers, meyersonWeightedCost M f 1 1 (P c) ∅ (seq π) := fun π =>
    meyersonWeightedCost_sum_partition M f 1 1 opt.centers (fun _ => true) P hpart ∅ (seq π)
  have hsum_bound :
      (∑ π : Equiv.Perm (Fin n), meyersonExpCost M f ∅ (seq π)) ≤
        (Nat.factorial n : ℚ) * (6 * opt.facCost f + 8 * opt.connCost M) := by
    simp_rw [hsplit_perm]
    rw [Finset.sum_comm]
    have hper_c : ∀ c ∈ opt.centers,
        (∑ π : Equiv.Perm (Fin n), meyersonWeightedCost M f 1 1 (P c) ∅ (seq π)) ≤
        (Nat.factorial n : ℚ) * (6 * f +
          8 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
            M.dist (clients j) c) := by
      intro c _
      set Cc := Finset.univ.filter (fun j : Fin n => opt.assign j = c)
      have hP_eq : P c = fun j => decide (j ∈ Cc) := by funext j; simp [P, Cc]
      rw [hP_eq]
      by_cases hCc : Cc.Nonempty
      · exact meyerson01_cluster_random_order_bound M hf clients Cc hCc c
      · rw [Finset.not_nonempty_iff_eq_empty] at hCc
        have hzero : ∀ π : Equiv.Perm (Fin n),
            meyersonWeightedCost M f 1 1 (fun j => decide (j ∈ Cc)) ∅ (seq π) = 0 := fun π =>
          meyersonWeightedCost_eq_zero_of_forall_false M f 1 1 _ ∅ (seq π)
            (fun q _ => by simp [hCc])
        simp_rw [hzero, Finset.sum_const_zero]
        simp only [hCc, Finset.sum_empty, mul_zero, add_zero]
        positivity
    have hsum_conn :
        ∑ c ∈ opt.centers,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
            M.dist (clients j) c = opt.connCost M := by
      unfold OptClustering.connCost
      have h1 : ∀ c ∈ opt.centers,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c), M.dist (clients j) c =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
            M.dist (clients j) (opt.assign j) := by
        intro c _
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hj]
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => opt.assign_mem j)]
    calc
      ∑ c ∈ opt.centers, ∑ π : Equiv.Perm (Fin n), meyersonWeightedCost M f 1 1 (P c) ∅ (seq π)
        ≤ ∑ c ∈ opt.centers, (Nat.factorial n : ℚ) * (6 * f +
            8 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
              M.dist (clients j) c) := Finset.sum_le_sum hper_c
      _ = (Nat.factorial n : ℚ) *
          (∑ c ∈ opt.centers, (6 * f +
            8 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => opt.assign j = c),
              M.dist (clients j) c)) := by rw [← Finset.mul_sum]
      _ = (Nat.factorial n : ℚ) * (6 * opt.facCost f + 8 * opt.connCost M) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_conn]
          unfold OptClustering.facCost; ring
  have h1 : meyersonRandomOrderCost M f clients ≤ 6 * opt.facCost f + 8 * opt.connCost M := by
    unfold meyersonRandomOrderCost
    exact (div_le_iff₀ hfact_pos).mpr (by linarith)
  have hfac_nonneg : 0 ≤ opt.facCost f := by unfold OptClustering.facCost; positivity
  exact ⟨h1, by unfold OptClustering.totalCost; linarith⟩

/-! ## Section 5: Concrete Separation Witnesses (`< 5/4` vs. `51/2` & `9/10` on `T_{3, 2}`) -/

/-- Two-point rational metric on `Bool` (`false` = `A`, `true` = `B`) with distance `1/2`. -/
def twoPointHalfMetric : MetricData Bool where
  dist x y := if x = y then 0 else 1 / 2
  dist_self x := by simp
  dist_symm x y := by cases x <;> cases y <;> norm_num
  dist_nonneg x y := by split_ifs <;> norm_num
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num

/-- Naive deterministic threshold algorithm: opens at arriving client `x` iff `F = ∅` or
`minDist M F hF x ≥ f`, never accumulating repeated demand below threshold `f`. -/
def naiveDetThresholdCost {X : Type*} [DecidableEq X]
    (M : MetricData X) (f : ℚ) : Finset X → List X → ℚ
  | _, [] => 0
  | F, x :: xs =>
      if hF : F.Nonempty then
        let δ := minDist M F hF x
        if f ≤ δ then
          f + naiveDetThresholdCost M f (insert x F) xs
        else
          δ + naiveDetThresholdCost M f F xs
      else
        f + naiveDetThresholdCost M f {x} xs

/-- Exact closed form for the naive deterministic threshold cost on `false :: replicate k true`
with `f = 1` and `d(false, true) = 1/2`: `1 + k / 2`. -/
theorem naiveDetThresholdCost_twoPoint (k : ℕ) :
    naiveDetThresholdCost twoPointHalfMetric 1 ∅ (false :: List.replicate k true) =
      1 + (k : ℚ) / 2 := by
  have hloop : ∀ m : ℕ,
      naiveDetThresholdCost twoPointHalfMetric 1 {false} (List.replicate m true) = (m : ℚ) / 2 := by
    intro m
    induction m with
    | zero => simp [naiveDetThresholdCost]
    | succ m ih =>
        have hne : ({false} : Finset Bool).Nonempty := Finset.singleton_nonempty false
        have hdist : minDist twoPointHalfMetric {false} hne true = 1 / 2 := by
          rw [minDist_singleton]; simp [twoPointHalfMetric]
        simp only [List.replicate_succ, naiveDetThresholdCost, hne, ↓reduceDIte, hdist]
        split_ifs with h
        · norm_num at h
        · rw [ih]; push_cast; ring
  simp only [naiveDetThresholdCost, Finset.not_nonempty_empty, ↓reduceDIte, hloop]

/-- Exact closed form for Meyerson's expected cost on `replicate k (true, ())` starting from open
set `{false}` with `f = 1`, `d(false, true) = 1/2`: `(3/2) * (1 - (1/2)^k)`. -/
theorem meyerson_twoPoint_tail_exact (k : ℕ) :
    meyersonExpCost twoPointHalfMetric 1 {false} (List.replicate k (true, ())) =
      (3 / 2 : ℚ) * (1 - (1 / 2 : ℚ) ^ k) := by
  have hzero : ∀ m : ℕ,
      meyersonExpCost twoPointHalfMetric 1 {true, false} (List.replicate m (true, ())) = 0 := by
    intro m
    induction m with
    | zero => simp [meyersonExpCost, meyersonWeightedCost]
    | succ m ih =>
        have hne : ({true, false} : Finset Bool).Nonempty := ⟨true, by simp⟩
        have hdist : minDist twoPointHalfMetric {true, false} hne true = 0 :=
          minDist_eq_zero_of_mem twoPointHalfMetric hne (by simp)
        have hins : insert true ({true, false} : Finset Bool) = {true, false} := by
          ext b; simp
        unfold meyersonExpCost at ih ⊢
        simp only [List.replicate_succ, meyersonWeightedCost, hne, ↓reduceDIte, hdist, hins,
          meyersonProb, zero_div, ↓reduceIte, one_mul, ih]
        norm_num
  induction k with
  | zero => simp [meyersonExpCost, meyersonWeightedCost]
  | succ k ih =>
      have hne : ({false} : Finset Bool).Nonempty := Finset.singleton_nonempty false
      have hdist : minDist twoPointHalfMetric {false} hne true = 1 / 2 := by
        rw [minDist_singleton]; simp [twoPointHalfMetric]
      have hprob : meyersonProb 1 (1 / 2 : ℚ) = 1 / 2 := by
        unfold meyersonProb; norm_num
      have hzero_k := hzero k
      unfold meyersonExpCost at ih hzero_k ⊢
      simp only [List.replicate_succ, meyersonWeightedCost, hne, ↓reduceDIte, hdist, hprob,
        ↓reduceIte, one_mul, hzero_k, ih]
      change (1 / 2 : ℚ) * (1 + 0) + (1 - 1 / 2) * (1 / 2 + (3 / 2) * (1 - (1 / 2) ^ k)) =
        (3 / 2) * (1 - (1 / 2) ^ (k + 1))
      ring

/-- **Verified `< 5/4` vs. `51/2` Two-Point Separation Witness
(`meyerson01_sub_five_fourths_vs_naive_51_halves`):**
On `twoPointHalfMetric` (`f = 1`, `d(A, B) = 1/2`, `1` client at `A` followed by `100` clients at
`B`, offline optimum `OPT = 2`):
1. Naive deterministic threshold (`open iff δ ≥ f`) incurs exact cost `51`, competitive ratio
   **`51 / 2`**;
2. `Meyerson '01` incurs exact expected cost `5/2 - (3/2) * (1/2)^100 < 5/2`, competitive ratio
   **`< 5 / 4`**. -/
theorem meyerson01_sub_five_fourths_vs_naive_51_halves :
    let seqDet : List Bool := false :: List.replicate 100 true
    let seqMey : List (Bool × Unit) := (false, ()) :: List.replicate 100 (true, ())
    let optCost : ℚ := 2
    naiveDetThresholdCost twoPointHalfMetric 1 ∅ seqDet = 51 ∧
    naiveDetThresholdCost twoPointHalfMetric 1 ∅ seqDet / optCost = 51 / 2 ∧
    meyersonExpCost twoPointHalfMetric 1 ∅ seqMey = 5 / 2 - (3 / 2) * (1 / 2 : ℚ) ^ 100 ∧
    meyersonExpCost twoPointHalfMetric 1 ∅ seqMey / optCost < 5 / 4 := by
  dsimp only
  have hnaive : naiveDetThresholdCost twoPointHalfMetric 1 ∅ (false :: List.replicate 100 true) =
      51 := by
    rw [naiveDetThresholdCost_twoPoint 100]; norm_num
  have hmey : meyersonExpCost twoPointHalfMetric 1 ∅
      ((false, ()) :: List.replicate 100 (true, ())) = 5 / 2 - (3 / 2) * (1 / 2 : ℚ) ^ 100 := by
    have htail := meyerson_twoPoint_tail_exact 100
    unfold meyersonExpCost at htail ⊢
    simp only [meyersonWeightedCost, Finset.not_nonempty_empty, ↓reduceDIte, ↓reduceIte,
      one_mul, htail]
    ring
  refine ⟨hnaive, by rw [hnaive], hmey, ?_⟩
  rw [hmey]
  have hpow_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ 100 := by positivity
  linarith

/-- **General Random-Order Leaf-Before-Root Probability (`random_order_leaf_before_root_prob`):**
Given `N` total demands containing a designated root `root : Fin N` and a disjoint set `leaves`
of `L` leaf demands (`root ∉ leaves`, `leaves.card = L`), the exact number of arrival permutations
`π : Equiv.Perm (Fin N)` in which at least one leaf arrives before `root` satisfies:
`|(π | ∃ j ∈ leaves, π.symm j < π.symm root)| * (L + 1) = L * N!`. -/
theorem random_order_leaf_before_root_prob {N : ℕ} (root : Fin N) (leaves : Finset (Fin N))
    (hroot : root ∉ leaves) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        ∃ j ∈ leaves, π.symm j < π.symm root)).card : ℚ) / (Nat.factorial N : ℚ) =
      (leaves.card : ℚ) / ((leaves.card : ℚ) + 1) := by
  set S : Finset (Fin N) := insert root leaves
  have hS_card : S.card = leaves.card + 1 := Finset.card_insert_of_notMem hroot
  -- Count permutations where `root` arrives strictly first among `S`
  let firstInS : Equiv.Perm (Fin N) → Fin N := fun π =>
    π ((S.image π.symm).min' (Finset.Nonempty.image ⟨root, Finset.mem_insert_self _ _⟩ _))
  have hfirst_mem : ∀ π : Equiv.Perm (Fin N), firstInS π ∈ S := by
    intro π
    have hmem := Finset.min'_mem (S.image π.symm)
      (Finset.Nonempty.image ⟨root, Finset.mem_insert_self _ _⟩ _)
    obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp hmem
    change π _ ∈ S
    rw [← hxeq, Equiv.apply_symm_apply]
    exact hxS
  have hfirst_eq_iff : ∀ (π : Equiv.Perm (Fin N)) (x : Fin N), x ∈ S →
      (firstInS π = x ↔ ∀ y ∈ S, π.symm x ≤ π.symm y) := by
    intro π x hxS
    set m := (S.image π.symm).min' (Finset.Nonempty.image ⟨root, Finset.mem_insert_self _ _⟩ _)
    constructor
    · intro h y hyS
      have hmx : m = π.symm x := by
        have := congrArg π.symm h
        simpa [firstInS] using this
      rw [← hmx]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y, hyS, rfl⟩)
    · intro hle
      have hm_le : m ≤ π.symm x := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
      have hx_le : π.symm x ≤ m := by
        have hmem := Finset.min'_mem (S.image π.symm)
          (Finset.Nonempty.image ⟨root, Finset.mem_insert_self _ _⟩ _)
        obtain ⟨y, hyS, hyeq⟩ := Finset.mem_image.mp hmem
        have hmy : m = π.symm y := hyeq.symm
        rw [hmy]; exact hle y hyS
      have hmx : m = π.symm x := le_antisymm hm_le hx_le
      change π m = x
      rw [hmx, Equiv.apply_symm_apply]
  -- By symmetry via `Equiv.swap root x`, every `x ∈ S` is first in `S` equally often
  have heq_card : ∀ x ∈ S,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = x)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = root)).card := by
    intro x hxS
    have hroot_mem_S : root ∈ S := Finset.mem_insert_self root leaves
    apply Finset.card_bij (fun π _ => Equiv.swap root x * π)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [hfirst_eq_iff _ root hroot_mem_S]
      have hle := (hfirst_eq_iff π x hxS).mp hπ
      intro y hyS
      have hswap_y : Equiv.swap root x y ∈ S := by
        by_cases hyr : y = root
        · subst hyr; simpa using hxS
        · by_cases hyx : y = x
          · subst hyx; simpa using hroot_mem_S
          · rw [Equiv.swap_apply_of_ne_of_ne hyr hyx]; exact hyS
      have h1 : (Equiv.swap root x * π).symm root = π.symm x := by
        simp [Equiv.Perm.mul_def]
      have h2 : (Equiv.swap root x * π).symm y = π.symm (Equiv.swap root x y) := by
        simp [Equiv.Perm.mul_def]
      rw [h1, h2]
      exact hle _ hswap_y
    · intro π₁ _ π₂ _ h
      have := congrArg (fun σ => Equiv.swap root x * σ) h
      simpa [← mul_assoc] using this
    · intro σ hσ
      refine ⟨Equiv.swap root x * σ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [hfirst_eq_iff _ x hxS]
      have hle := (hfirst_eq_iff σ root hroot_mem_S).mp hσ
      intro y hyS
      have hswap_y : Equiv.swap root x y ∈ S := by
        by_cases hyr : y = root
        · subst hyr; simpa using hxS
        · by_cases hyx : y = x
          · subst hyx; simpa using hroot_mem_S
          · rw [Equiv.swap_apply_of_ne_of_ne hyr hyx]; exact hyS
      have h1 : (Equiv.swap root x * σ).symm x = σ.symm root := by
        simp [Equiv.Perm.mul_def]
      have h2 : (Equiv.swap root x * σ).symm y = σ.symm (Equiv.swap root x y) := by
        simp [Equiv.Perm.mul_def]
      rw [h1, h2]
      exact hle _ hswap_y
  -- Sum over `x ∈ S` equals `N!`
  have hroot_card_mul :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = root)).card * S.card =
        Nat.factorial N := by
    have hsum :
        ∑ x ∈ S, (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = x)).card =
          (Finset.univ : Finset (Equiv.Perm (Fin N))).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (fun π _ => hfirst_mem π)]
    rw [Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    simpa [Fintype.card_perm] using hsum
  -- Complement identity: `(∃ j ∈ leaves, π.symm j < π.symm root) ↔ firstInS π ≠ root`
  have hcomp_set :
      Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        ∃ j ∈ leaves, π.symm j < π.symm root) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π ≠ root) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ne_eq, hfirst_eq_iff π root (Finset.mem_insert_self _ _)]
    constructor
    · rintro ⟨j, hj, hlt⟩ hall
      have := hall j (Finset.mem_insert_of_mem hj)
      exact not_le_of_gt hlt this
    · intro hnot
      push Not at hnot
      obtain ⟨y, hyS, hlt⟩ := hnot
      rcases Finset.mem_insert.mp hyS with rfl | hyl
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨y, hyl, hlt⟩
  have hcard_sum :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = root)).card +
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π ≠ root)).card =
        Nat.factorial N := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) (p := fun π => firstInS π = root)
    simpa [Fintype.card_perm] using h1
  rw [hcomp_set]
  have hfact_pos : (0 : ℚ) < (Nat.factorial N : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hden_pos : (0 : ℚ) < (leaves.card : ℚ) + 1 := by positivity
  rw [div_eq_div_iff (ne_of_gt hfact_pos) (ne_of_gt hden_pos)]
  have h1q : ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = root)).card : ℚ) *
      ((leaves.card : ℚ) + 1) = (Nat.factorial N : ℚ) := by
    have := congrArg (Nat.cast (R := ℚ)) hroot_card_mul
    rw [hS_card] at this
    simpa [Nat.cast_mul, Nat.cast_add] using this
  have h2q : ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π = root)).card : ℚ) +
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) => firstInS π ≠ root)).card : ℚ) =
      (Nat.factorial N : ℚ) := by
    exact_mod_cast hcard_sum
  nlinarith

/-- **Verified `9 / 10` Leaf-Before-Root Probability on `T_{3, 2}`
(`meyerson01_t32_leaf_before_root_nine_tenths`):**
On the Fotakis tree `T_{3, 2}` (`1` root demand, `3` level-`1` demands, and `9 = 3^2` leaf
demands), a uniformly random arrival order places at least one leaf demand strictly before the
root demand with exact probability **`9 / 10`** — verified both over the `10` root+leaf demands
(`Fin 10`) and over all `13 = 1 + 3 + 9` tree demands (`Fin 13`). -/
theorem meyerson01_t32_leaf_before_root_nine_tenths :
    let leaves10 : Finset (Fin 10) := Finset.univ.filter (fun j : Fin 10 => 1 ≤ j.val)
    let leaves13 : Finset (Fin 13) := Finset.univ.filter (fun j : Fin 13 => 4 ≤ j.val)
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin 10) =>
        ∃ j ∈ leaves10, π.symm j < π.symm 0)).card : ℚ) / (Nat.factorial 10 : ℚ) = 9 / 10 ∧
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin 13) =>
        ∃ j ∈ leaves13, π.symm j < π.symm 0)).card : ℚ) / (Nat.factorial 13 : ℚ) = 9 / 10 := by
  dsimp only
  have h10_not : (0 : Fin 10) ∉ Finset.univ.filter (fun j : Fin 10 => 1 ≤ j.val) := by simp
  have h13_not : (0 : Fin 13) ∉ Finset.univ.filter (fun j : Fin 13 => 4 ≤ j.val) := by simp
  have h10_card : (Finset.univ.filter (fun j : Fin 10 => 1 ≤ j.val)).card = 9 := by decide
  have h13_card : (Finset.univ.filter (fun j : Fin 13 => 4 ≤ j.val)).card = 9 := by decide
  constructor
  · rw [random_order_leaf_before_root_prob (0 : Fin 10) _ h10_not, h10_card]; norm_num
  · rw [random_order_leaf_before_root_prob (0 : Fin 13) _ h13_not, h13_card]; norm_num

end PNP.MeyersonOnlineFacilityLocationCore
