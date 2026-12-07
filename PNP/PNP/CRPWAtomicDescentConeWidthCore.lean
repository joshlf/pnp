/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic Norms, Descent Cones, and Gaussian Width Bounds (`CRPW '12`)

This module formalizes the convex-geometric recovery framework of Chandrasekaran, Recht, Parrilo,
and Willsky (*The Convex Geometry of Linear Inverse Problems*, *Found. Comput. Math.* 12(6):805–849,
2012, `doi:10.1007/s10208-012-9135-7`):

1. **Atomic Bodies, Atomic Gauges, and Dual Norms (`Section 1`):**
   - Defines `atomicBody A = convexHull ℝ A`, the Minkowski atomic gauge `atomicGauge A = gauge
     (atomicBody A)`, and the dual atomic norm `dualAtomicNorm A`.
   - Proves subadditivity, positive homogeneity, symmetry, definiteness under boundedness and
     symmetry, the dual-hull supremum equality `dualAtomicNorm_eq_sup_atomicBody`, the Hölder pairing
     inequality `inner_le_dualAtomicNorm_mul_atomicGauge`, and the exact subdifferential
     characterization `isAtomicSubgradient_iff_isSubgradient`.
2. **Descent Cones, Tangent Cones `T_A(x)`, and Polar Cones (`Section 2`):**
   - Defines `descentCone f x`, proves convexity into `descentPointedCone`, constructs the closed
     tangent cone `atomicTangentCone` as a `ProperCone ℝ E`, and defines `polarCone` with the
     bipolar theorem `polarCone_polarCone` and subdifferential polarity inclusions.
3. **Nullspace-Descent Optimality Characterization (`Section 3`):**
   - Proves `crpw_prop_2_1_nullspace_descent_iff` (`IsUniqueConvexMinimizer Φ f x₀ ↔ ∀ d, Φ d = 0 →
     d ∈ descentCone f x₀ → d = 0`), tangent-cone sufficiency `crpw_tangentCone_disjoint_ker_implies_unique`,
     dual-certificate sufficiency `dualCertificate_implies_tangentCone_recovery`, and the finite-dimensional
     pointed converse `crpw_finiteDim_pointed_converse_dual_certificate` via Carathéodory compactness and
     Hahn–Banach separation.
4. **Gaussian Width and Normal-Cone Distance Bounds (`Section 4`):**
   - Defines `gaussianWidth`, `conicGaussianWidth`, and `conicGaussianSphereWidth` with respect to
     `ProbabilityTheory.stdGaussian E`.
   - Proves `integral_norm_sq_stdGaussian_eq_finrank` (`∫ ‖g‖² dγ = dim E`), pointwise polar-cone
     support bounds `sSup_inner_cone_ball_le_dist_polar`, `crpw_prop_3_6_width_le_dist_polar`
     (`w(C ∩ B) ≤ ∫ ‖g - y‖ dγ` for all `y ∈ C°`), squared-width bounds, and Gordon's escape-condition
     recovery theorem `gordon_escape_implies_recovery`.
5. **Concrete Rational and `decide` Witnesses (`Section 5`):**
   - Certifies explicit `ℚ³ → ℚ²` `ℓ₁`-atomic recovery (`crpw_success_witness_decide`,
     `crpw_success_nullspace_empty_rat`) vs. non-recovery (`crpw_failure_witness_decide`).

## Prior-Art Attribution

This development complements (without duplicating) the Lean 4 atomic-gauge, nullspace,
and compressed-sensing formalizations in `https://github.com/google-deepmind/formal-papers`
(`AtomicGauge.lean`, `GelfandBernstein/*`) and `https://github.com/cslib-community/cslib-frontier`
(`NullSpaceAndCoherence.lean`, `SparkAndGelfandWidth.lean`).
-/

set_option autoImplicit false

namespace PNP.CRPWAtomicDescentConeWidthCore

open scoped BigOperators Pointwise InnerProductSpace RealInnerProductSpace
open Set MeasureTheory ProbabilityTheory

/-! ## Section 1: Atomic Bodies, Atomic Gauges, and Dual Atomic Norms -/

section AtomicGauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex hull of the atom set `A`, serving as the atomic unit ball `conv(A)`. -/
def atomicBody (A : Set E) : Set E :=
  convexHull ℝ A

/-- Atomic norm (Minkowski gauge of `conv(A)`) induced by an atom set `A`. -/
noncomputable def atomicGauge (A : Set E) (x : E) : ℝ :=
  gauge (atomicBody A) x

/-- Dual atomic norm `‖y‖_A^* = sup_{a ∈ A} ⟨y, a⟩`. -/
noncomputable def dualAtomicNorm (A : Set E) (y : E) : ℝ :=
  sSup ((fun a : E => ⟪y, a⟫_ℝ) '' A)

/-- Convexity of the atomic body `atomicBody A`. -/
theorem convex_atomicBody (A : Set E) : Convex ℝ (atomicBody A) :=
  convex_convexHull ℝ A

/-- If `A` is bounded by `R`, every point in `atomicBody A` has norm at most `R`. -/
theorem norm_le_of_mem_atomicBody {A : Set E} {R : ℝ}
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) {z : E} (hz : z ∈ atomicBody A) : ‖z‖ ≤ R := by
  have hsub : atomicBody A ⊆ Metric.closedBall (0 : E) R :=
    convexHull_min (fun a ha => by simpa [Metric.mem_closedBall, dist_zero_right] using hA a ha)
      (convex_closedBall (0 : E) R)
  have hmem := hsub hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- If `A` is symmetric (`a ∈ A → -a ∈ A`), then `atomicBody A` is symmetric. -/
theorem symmetric_atomicBody {A : Set E} (hSymm : ∀ a ∈ A, -a ∈ A) :
    ∀ z ∈ atomicBody A, -z ∈ atomicBody A := by
  intro z hz
  have hsub : atomicBody A ⊆ (-1 : ℝ) • atomicBody A := by
    refine convexHull_min (fun a ha => ?_) ((convex_atomicBody A).smul (-1))
    refine ⟨-a, subset_convexHull ℝ A (hSymm a ha), ?_⟩
    simp
  obtain ⟨w, hw, hzw⟩ := hsub hz
  have hneg : -z = w := by
    rw [← hzw]
    simp
  rw [hneg]
  exact hw

/-- If `A` is nonempty and symmetric, then `0 ∈ atomicBody A`. -/
theorem zero_mem_atomicBody_of_symmetric {A : Set E} (hAne : A.Nonempty)
    (hSymm : ∀ a ∈ A, -a ∈ A) : (0 : E) ∈ atomicBody A := by
  obtain ⟨a, ha⟩ := hAne
  have h1 : a ∈ atomicBody A := subset_convexHull ℝ A ha
  have h2 : -a ∈ atomicBody A := subset_convexHull ℝ A (hSymm a ha)
  have hmid : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-a)) ∈ atomicBody A :=
    (convex_atomicBody A) h1 h2 (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_neg, add_neg_cancel] using hmid

/-- Nonnegativity of `atomicGauge A x`. -/
theorem atomicGauge_nonneg (A : Set E) (x : E) : 0 ≤ atomicGauge A x :=
  gauge_nonneg x

/-- Value of `atomicGauge A` at `0`. -/
@[simp]
theorem atomicGauge_zero (A : Set E) : atomicGauge A 0 = 0 :=
  gauge_zero

/-- Positive homogeneity of `atomicGauge A` for `0 ≤ c`. -/
theorem atomicGauge_smul_nonneg (A : Set E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    atomicGauge A (c • x) = c * atomicGauge A x := by
  simpa [atomicGauge] using gauge_smul_of_nonneg (s := atomicBody A) hc x

/-- Symmetry of `atomicGauge A` when `A` is symmetric. -/
theorem atomicGauge_neg {A : Set E} (hSymm : ∀ a ∈ A, -a ∈ A) (x : E) :
    atomicGauge A (-x) = atomicGauge A x :=
  gauge_neg (symmetric_atomicBody hSymm) x

/-- Triangle inequality for `atomicGauge A` when `atomicBody A` is absorbent. -/
theorem atomicGauge_add_le {A : Set E} (hAbs : Absorbent ℝ (atomicBody A)) (x y : E) :
    atomicGauge A (x + y) ≤ atomicGauge A x + atomicGauge A y :=
  gauge_add_le (convex_atomicBody A) hAbs x y

/-- Every atom in `A` satisfies `atomicGauge A a ≤ 1`. -/
theorem atomicGauge_le_one_of_mem {A : Set E} {a : E} (ha : a ∈ A) :
    atomicGauge A a ≤ 1 :=
  gauge_le_one_of_mem (subset_convexHull ℝ A ha)

/-- Every point in `atomicBody A` satisfies `atomicGauge A z ≤ 1`. -/
theorem atomicGauge_le_one_of_mem_body {A : Set E} {z : E} (hz : z ∈ atomicBody A) :
    atomicGauge A z ≤ 1 :=
  gauge_le_one_of_mem hz

/-- Boundedness of `A` gives a linear lower bound `‖x‖ ≤ R * atomicGauge A x`. -/
theorem norm_le_radius_mul_atomicGauge {A : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hAbs : Absorbent ℝ (atomicBody A)) (x : E) :
    ‖x‖ ≤ R * atomicGauge A x := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hlt : atomicGauge A x < atomicGauge A x + (ε / (R + 1)) := by
    have : 0 < ε / (R + 1) := div_pos hε (by linarith)
    linarith
  obtain ⟨r, hr0, hr_lt, z, hz, hzx⟩ := exists_lt_of_gauge_lt hAbs hlt
  have hnorm_z : ‖z‖ ≤ R := norm_le_of_mem_atomicBody hA hz
  have hnorm_x : ‖x‖ = r * ‖z‖ := by
    rw [← hzx, norm_smul, Real.norm_of_nonneg hr0.le]
  rcases hR.eq_or_lt with rfl | hRpos
  · have hle0 : ‖x‖ ≤ 0 := by
      rw [hnorm_x]
      exact mul_nonpos_of_nonneg_of_nonpos hr0.le hnorm_z
    linarith
  · calc
      ‖x‖ = r * ‖z‖ := hnorm_x
      _ ≤ r * R := mul_le_mul_of_nonneg_left hnorm_z hr0.le
      _ < (atomicGauge A x + ε / (R + 1)) * R := mul_lt_mul_of_pos_right hr_lt hRpos
      _ = R * atomicGauge A x + ε * (R / (R + 1)) := by ring
      _ ≤ R * atomicGauge A x + ε := by
        have hfrac : R / (R + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        nlinarith

/-- Strict positivity of `atomicGauge A x` at nonzero `x` when `A` is bounded and absorbent. -/
theorem atomicGauge_pos_of_ne_zero {A : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hAbs : Absorbent ℝ (atomicBody A)) {x : E} (hx : x ≠ 0) :
    0 < atomicGauge A x := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hbd := norm_le_radius_mul_atomicGauge hR hA hAbs x
  rcases hR.eq_or_lt with rfl | hRpos
  · linarith
  · by_contra hle
    push Not at hle
    have hmul : R * atomicGauge A x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR hle
    linarith

/-- Definiteness of `atomicGauge A`: `atomicGauge A x = 0 ↔ x = 0` for bounded absorbent `A`. -/
theorem atomicGauge_eq_zero_iff {A : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hAbs : Absorbent ℝ (atomicBody A)) (x : E) :
    atomicGauge A x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    exact absurd hx (ne_of_gt (atomicGauge_pos_of_ne_zero hR hA hAbs hne))
  · rintro rfl
    exact atomicGauge_zero A

/-- Convexity of `atomicGauge A` on `Set.univ` when `atomicBody A` is absorbent. -/
theorem convexOn_atomicGauge {A : Set E}
    (hAbs : Absorbent ℝ (atomicBody A)) : ConvexOn ℝ Set.univ (atomicGauge A) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  calc
    atomicGauge A (a • x + b • y)
        ≤ atomicGauge A (a • x) + atomicGauge A (b • y) :=
      atomicGauge_add_le hAbs (a • x) (b • y)
    _ = a * atomicGauge A x + b * atomicGauge A y := by
      rw [atomicGauge_smul_nonneg A ha x, atomicGauge_smul_nonneg A hb y]
    _ = a • atomicGauge A x + b • atomicGauge A y := rfl

/-- Boundedness of `(fun a => ⟪y, a⟫) '' A` when `A` is bounded. -/
theorem bddAbove_inner_image {A : Set E} {R : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R) (y : E) :
    BddAbove ((fun a : E => ⟪y, a⟫) '' A) := by
  refine ⟨‖y‖ * R, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (real_inner_le_norm y a).trans (mul_le_mul_of_nonneg_left (hA a ha) (norm_nonneg y))

/-- Supremum of `⟪y, ·⟫` over `atomicBody A = conv(A)` equals `dualAtomicNorm A y`. -/
theorem dualAtomicNorm_eq_sup_atomicBody {A : Set E} (hAne : A.Nonempty) {R : ℝ}
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (y : E) :
    dualAtomicNorm A y = sSup ((fun z : E => ⟪y, z⟫) '' atomicBody A) := by
  have hBddA := bddAbove_inner_image hA y
  have hBddBody := bddAbove_inner_image (fun z hz => norm_le_of_mem_atomicBody hA hz) y
  have hNeA : ((fun a : E => ⟪y, a⟫) '' A).Nonempty := hAne.image _
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup hBddBody hNeA (Set.image_mono (subset_convexHull ℝ A))
  · refine csSup_le (hAne.mono (subset_convexHull ℝ A) |>.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ι, _, w, a, hw0, hw1, ha, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hz
    dsimp only
    rw [← hsum, inner_sum]
    calc
      ∑ i : ι, ⟪y, w i • a i⟫
          = ∑ i : ι, w i * ⟪y, a i⟫ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_right]
      _ ≤ ∑ i : ι, w i * dualAtomicNorm A y := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (le_csSup hBddA ⟨a i, ha i, rfl⟩) (hw0 i)
      _ = (∑ i : ι, w i) * dualAtomicNorm A y := by rw [Finset.sum_mul]
      _ = dualAtomicNorm A y := by rw [hw1, one_mul]

/-- Nonnegativity of `dualAtomicNorm A y` when `A` is nonempty and symmetric. -/
theorem dualAtomicNorm_nonneg_of_symmetric {A : Set E} (hAne : A.Nonempty)
    (hSymm : ∀ a ∈ A, -a ∈ A) {R : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R) (y : E) :
    0 ≤ dualAtomicNorm A y := by
  obtain ⟨a, ha⟩ := hAne
  have hBddA := bddAbove_inner_image hA y
  have hpos : ⟪y, a⟫ ≤ dualAtomicNorm A y := le_csSup hBddA ⟨a, ha, rfl⟩
  have hneg_raw : ⟪y, -a⟫ ≤ dualAtomicNorm A y := le_csSup hBddA ⟨-a, hSymm a ha, rfl⟩
  have hneg : -⟪y, a⟫ ≤ dualAtomicNorm A y := by
    rw [inner_neg_right] at hneg_raw
    exact hneg_raw
  linarith

/-- Atomic Hölder inequality: `⟪y, x⟫_ℝ ≤ dualAtomicNorm A y * atomicGauge A x`. -/
theorem inner_le_dualAtomicNorm_mul_atomicGauge {A : Set E} (hAne : A.Nonempty)
    (hSymm : ∀ a ∈ A, -a ∈ A) {R : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R)
    (hAbs : Absorbent ℝ (atomicBody A)) (y x : E) :
    ⟪y, x⟫ ≤ dualAtomicNorm A y * atomicGauge A x := by
  have hDnn := dualAtomicNorm_nonneg_of_symmetric hAne hSymm hA y
  have hEq := dualAtomicNorm_eq_sup_atomicBody hAne hA y
  have hBddBody := bddAbove_inner_image (fun z hz => norm_le_of_mem_atomicBody hA hz) y
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hlt : atomicGauge A x < atomicGauge A x + ε / (dualAtomicNorm A y + 1) := by
    have : 0 < ε / (dualAtomicNorm A y + 1) := div_pos hε (by linarith)
    linarith
  obtain ⟨r, hr0, hr_lt, z, hz, hzx⟩ := exists_lt_of_gauge_lt hAbs hlt
  have hinner_z : ⟪y, z⟫ ≤ dualAtomicNorm A y := by
    rw [hEq]
    exact le_csSup hBddBody ⟨z, hz, rfl⟩
  dsimp only at hzx
  rcases hDnn.eq_or_lt with hD0 | hDpos
  · have hle0 : ⟪y, x⟫ ≤ 0 := by
      rw [← hzx, real_inner_smul_right]
      have hinner0 : ⟪y, z⟫ ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hr0.le hinner0
    rw [← hD0, zero_mul, zero_add]
    exact hle0.trans_lt hε
  · calc
      ⟪y, x⟫ = ⟪y, r • z⟫ := by rw [hzx]
      _ = r * ⟪y, z⟫ := real_inner_smul_right y z r
      _ ≤ r * dualAtomicNorm A y := mul_le_mul_of_nonneg_left hinner_z hr0.le
      _ < (atomicGauge A x + ε / (dualAtomicNorm A y + 1)) * dualAtomicNorm A y :=
        mul_lt_mul_of_pos_right hr_lt hDpos
      _ = dualAtomicNorm A y * atomicGauge A x +
          ε * (dualAtomicNorm A y / (dualAtomicNorm A y + 1)) := by ring
      _ ≤ dualAtomicNorm A y * atomicGauge A x + ε := by
        have hfrac : dualAtomicNorm A y / (dualAtomicNorm A y + 1) ≤ 1 :=
          (div_le_one (by linarith)).2 (by linarith)
        nlinarith

/-- General convex subgradient predicate: `y ∈ ∂f(x)`. -/
def IsSubgradient (f : E → ℝ) (x y : E) : Prop :=
  ∀ z : E, f x + ⟪y, z - x⟫ ≤ f z

/-- Atomic-norm subgradient predicate (`CRPW '12` §2): `‖y‖_A^* ≤ 1` and `⟪y, x⟫ = ‖x‖_A`. -/
def IsAtomicSubgradient (A : Set E) (x y : E) : Prop :=
  dualAtomicNorm A y ≤ 1 ∧ ⟪y, x⟫ = atomicGauge A x

/-- Exact equivalence between `IsAtomicSubgradient A x y` and `IsSubgradient (atomicGauge A) x y`. -/
theorem isAtomicSubgradient_iff_isSubgradient {A : Set E} (hAne : A.Nonempty)
    (hSymm : ∀ a ∈ A, -a ∈ A) {R : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R)
    (hAbs : Absorbent ℝ (atomicBody A)) (x y : E) :
    IsAtomicSubgradient A x y ↔ IsSubgradient (atomicGauge A) x y := by
  constructor
  · rintro ⟨hDual, hEq⟩ z
    have hHold := inner_le_dualAtomicNorm_mul_atomicGauge hAne hSymm hA hAbs y z
    have hGaugeNonneg : 0 ≤ atomicGauge A z := atomicGauge_nonneg A z
    have hProd : dualAtomicNorm A y * atomicGauge A z ≤ 1 * atomicGauge A z :=
      mul_le_mul_of_nonneg_right hDual hGaugeNonneg
    rw [inner_sub_right, hEq]
    linarith
  · intro hSub
    refine ⟨?_, ?_⟩
    · refine csSup_le (hAne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have h1 := hSub (x + a)
      have htri : atomicGauge A (x + a) ≤ atomicGauge A x + atomicGauge A a :=
        atomicGauge_add_le hAbs x a
      have ha1 : atomicGauge A a ≤ 1 := atomicGauge_le_one_of_mem ha
      have hsub_x : x + a - x = a := by abel
      rw [hsub_x] at h1
      linarith
    · have hz0 := hSub 0
      have hz2 := hSub ((2 : ℝ) • x)
      have h2g : atomicGauge A ((2 : ℝ) • x) = 2 * atomicGauge A x :=
        atomicGauge_smul_nonneg A (by norm_num) x
      have hsub0 : (0 : E) - x = -x := by abel
      have hsub2 : (2 : ℝ) • x - x = x := by
        rw [two_smul]
        abel
      rw [hsub0, inner_neg_right, atomicGauge_zero] at hz0
      rw [hsub2, h2g] at hz2
      linarith

end AtomicGauge

/-! ## Section 2: Descent Cones, Tangent Cones `T_A(x)`, and Polar Cones -/

section Cones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Descent cone `D(f, x) = { d | ∃ t > 0, f (x + t • d) ≤ f x }` of a function `f` at `x`. -/
def descentCone (f : E → ℝ) (x : E) : Set E :=
  { d : E | ∃ t : ℝ, 0 < t ∧ f (x + t • d) ≤ f x }

/-- Zero always belongs to `descentCone f x`. -/
theorem zero_mem_descentCone (f : E → ℝ) (x : E) : (0 : E) ∈ descentCone f x :=
  ⟨1, one_pos, by simp⟩

/-- `descentCone f x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_descentCone {f : E → ℝ} {x d : E} (hd : d ∈ descentCone f x)
    {c : ℝ} (hc : 0 ≤ c) : c • d ∈ descentCone f x := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simpa using zero_mem_descentCone f x
  · obtain ⟨t, ht, hft⟩ := hd
    refine ⟨t / c, div_pos ht hcpos, ?_⟩
    have hsm : (t / c) • (c • d) = t • d := by
      rw [smul_smul, div_mul_cancel₀ _ hcpos.ne']
    rwa [hsm]

/-- Convexity of `f` makes `descentCone f x` closed under addition. -/
theorem add_mem_descentCone {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x d₁ d₂ : E}
    (h1 : d₁ ∈ descentCone f x) (h2 : d₂ ∈ descentCone f x) :
    d₁ + d₂ ∈ descentCone f x := by
  obtain ⟨t₁, ht1, hf1⟩ := h1
  obtain ⟨t₂, ht2, hf2⟩ := h2
  have hsum : 0 < t₁ + t₂ := add_pos ht1 ht2
  let t : ℝ := (t₁ * t₂) / (t₁ + t₂)
  have ht : 0 < t := div_pos (mul_pos ht1 ht2) hsum
  let α : ℝ := t₂ / (t₁ + t₂)
  let β : ℝ := t₁ / (t₁ + t₂)
  have hα : 0 ≤ α := div_nonneg ht2.le hsum.le
  have hβ : 0 ≤ β := div_nonneg ht1.le hsum.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    field_simp [hsum.ne']
    ring
  have hcomb : x + t • (d₁ + d₂) = α • (x + t₁ • d₁) + β • (x + t₂ • d₂) := by
    have hαt1 : α * t₁ = t := by
      dsimp [α, t]
      ring
    have hβt2 : β * t₂ = t := by
      dsimp [β, t]
      ring
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, hαt1, hβt2]
    have hx : α • x + β • x = x := by
      rw [← add_smul, hαβ, one_smul]
    calc
      x + (t • d₁ + t • d₂) = (α • x + β • x) + (t • d₁ + t • d₂) := by rw [hx]
      _ = (α • x + t • d₁) + (β • x + t • d₂) := by abel
  refine ⟨t, ht, ?_⟩
  rw [hcomb]
  have hconv := hf.2 (Set.mem_univ (x + t₁ • d₁)) (Set.mem_univ (x + t₂ • d₂)) hα hβ hαβ
  calc
    f (α • (x + t₁ • d₁) + β • (x + t₂ • d₂))
        ≤ α • f (x + t₁ • d₁) + β • f (x + t₂ • d₂) := hconv
    _ ≤ α * f x + β * f x := by
      change α * f (x + t₁ • d₁) + β * f (x + t₂ • d₂) ≤ _
      gcongr
    _ = (α + β) * f x := by ring
    _ = f x := by rw [hαβ, one_mul]

/-- The descent cone of a convex function packaged as a `PointedCone ℝ E`. -/
def descentPointedCone (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (x : E) : PointedCone ℝ E where
  carrier := descentCone f x
  zero_mem' := zero_mem_descentCone f x
  add_mem' h1 h2 := add_mem_descentCone hf h1 h2
  smul_mem' c _ hd := smul_mem_descentCone hd c.2

/-- The atomic descent cone `D_A(x)` packaged as a `PointedCone ℝ E`. -/
noncomputable def atomicDescentCone {A : Set E}
    (hAbs : Absorbent ℝ (atomicBody A)) (x : E) : PointedCone ℝ E :=
  descentPointedCone (atomicGauge A) (convexOn_atomicGauge hAbs) x

/-- The atomic tangent cone `T_A(x) = cl(D_A(x))` (`CRPW '12` Def. 2.2) as a `ProperCone ℝ E`. -/
noncomputable def atomicTangentCone {A : Set E}
    (hAbs : Absorbent ℝ (atomicBody A)) (x : E) : ProperCone ℝ E where
  toSubmodule := (atomicDescentCone hAbs x).closure
  isClosed' := isClosed_closure

/-- Every descent direction belongs to `atomicTangentCone`. -/
theorem descentCone_subset_atomicTangentCone {A : Set E}
    (hAbs : Absorbent ℝ (atomicBody A)) (x : E) :
    descentCone (atomicGauge A) x ⊆ (atomicTangentCone hAbs x : Set E) :=
  subset_closure

/-- The polar cone `K° = { y : E | ∀ x ∈ K, ⟪y, x⟫_ℝ ≤ 0 }` as a `ProperCone ℝ E`. -/
noncomputable def polarCone [CompleteSpace E] (K : Set E) : ProperCone ℝ E :=
  ProperCone.innerDual (-K)

/-- Membership characterization for `polarCone K`. -/
@[simp]
theorem mem_polarCone [CompleteSpace E] {K : Set E} {y : E} :
    y ∈ polarCone K ↔ ∀ x ∈ K, ⟪y, x⟫ ≤ 0 := by
  change (∀ ⦃x : E⦄, x ∈ -K → 0 ≤ ⟪x, y⟫) ↔ ∀ x ∈ K, ⟪y, x⟫ ≤ 0
  constructor
  · intro h x hx
    have h1 : 0 ≤ ⟪-x, y⟫ := h (by simpa using hx)
    rw [inner_neg_left, real_inner_comm] at h1
    linarith
  · intro h x hx
    have hnx : -x ∈ K := by simpa using hx
    have h1 := h (-x) hnx
    rw [inner_neg_right, real_inner_comm] at h1
    linarith

/-- Antitonicity of `polarCone`: larger sets have smaller polar cones. -/
theorem polarCone_antitone [CompleteSpace E] {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) :
    polarCone K₂ ≤ polarCone K₁ :=
  fun _ hy => mem_polarCone.2 fun x hx => mem_polarCone.1 hy x (h hx)

/-- The polar cone of `closure K` equals the polar cone of `K`. -/
theorem polarCone_closure_eq [CompleteSpace E] (K : Set E) :
    polarCone (closure K) = polarCone K := by
  ext y
  refine ⟨fun hy => mem_polarCone.2 fun x hx => mem_polarCone.1 hy x (subset_closure hx), ?_⟩
  intro hy
  refine mem_polarCone.2 fun x hx => ?_
  have hclosed : IsClosed ((fun z : E => ⟪y, z⟫) ⁻¹' Set.Iic 0) :=
    isClosed_Iic.preimage (continuous_const.inner continuous_id)
  exact (closure_minimal (fun z hz => mem_polarCone.1 hy z hz) hclosed) hx

/-- Bipolar theorem `polarCone (polarCone C) = C` for every closed convex cone `C` in a Hilbert space. -/
theorem polarCone_polarCone [CompleteSpace E] (C : ProperCone ℝ E) :
    polarCone (polarCone (C : Set E) : Set E) = C := by
  ext x
  rw [mem_polarCone]
  have hiff : (∀ x_1 ∈ (polarCone (C : Set E) : Set E), ⟪x, x_1⟫ ≤ 0) ↔
      (∀ z : E, z ∈ ProperCone.innerDual (C : Set E) → 0 ≤ ⟪z, x⟫) := by
    constructor
    · intro h z hz
      have hneg : -z ∈ (polarCone (C : Set E) : Set E) := by
        refine mem_polarCone.2 fun w hw => ?_
        have hzw := ProperCone.mem_innerDual.1 hz hw
        rw [inner_neg_left, real_inner_comm]
        linarith
      have hxz := h (-z) hneg
      rw [inner_neg_right, real_inner_comm] at hxz
      linarith
    · intro h y hy
      have hneg : -y ∈ ProperCone.innerDual (C : Set E) := by
        refine ProperCone.mem_innerDual.2 fun w hw => ?_
        have hyw := mem_polarCone.1 hy w hw
        rw [inner_neg_right, real_inner_comm]
        linarith
      have hxy := h (-y) hneg
      rw [inner_neg_left, real_inner_comm] at hxy
      linarith
  rw [hiff]
  have hbid := ProperCone.innerDual_innerDual C
  have hmem : (∀ z : E, z ∈ ProperCone.innerDual (C : Set E) → 0 ≤ ⟪z, x⟫) ↔
      x ∈ ProperCone.innerDual (ProperCone.innerDual (C : Set E) : Set E) := by
    constructor
    · intro h
      exact ProperCone.mem_innerDual.2 fun z hz => h z hz
    · intro h z hz
      exact ProperCone.mem_innerDual.1 h hz
  rw [hmem, hbid]

/-- Normal cone of `f` at `x`, defined as the polar cone of `descentCone f x`. -/
noncomputable def normalCone [CompleteSpace E] (f : E → ℝ) (x : E) : ProperCone ℝ E :=
  polarCone (descentCone f x)

/-- Every convex subgradient belongs to `normalCone f x`. -/
theorem subgradient_mem_normalCone [CompleteSpace E] {f : E → ℝ} {x y : E}
    (hy : IsSubgradient f x y) : y ∈ normalCone f x := by
  refine mem_polarCone.2 fun d hd => ?_
  obtain ⟨t, ht, hft⟩ := hd
  have hsub := hy (x + t • d)
  have hdiff : x + t • d - x = t • d := by abel
  rw [hdiff, real_inner_smul_right] at hsub
  have hmul : t * ⟪y, d⟫ ≤ 0 := by linarith
  exact le_of_not_gt fun hpos => absurd (mul_pos ht hpos) (not_lt.2 hmul)

/-- Every nonnegative multiple of an atomic subgradient lies in `(T_A(x))°`. -/
theorem smul_atomicSubgradient_mem_polar_tangentCone [CompleteSpace E] {A : Set E}
    (hAne : A.Nonempty) (hSymm : ∀ a ∈ A, -a ∈ A) {R : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R)
    (hAbs : Absorbent ℝ (atomicBody A))
    {x y : E} (hy : IsAtomicSubgradient A x y) {t : ℝ} (ht : 0 ≤ t) :
    t • y ∈ polarCone (atomicTangentCone hAbs x : Set E) := by
  have hsub : IsSubgradient (atomicGauge A) x y :=
    (isAtomicSubgradient_iff_isSubgradient hAne hSymm hA hAbs x y).1 hy
  have hy_norm : y ∈ normalCone (atomicGauge A) x := subgradient_mem_normalCone hsub
  have hty_norm : t • y ∈ polarCone (descentCone (atomicGauge A) x) :=
    (polarCone _).smul_mem hy_norm ht
  change t • y ∈ polarCone (closure (descentCone (atomicGauge A) x))
  rwa [polarCone_closure_eq]

end Cones

/-! ## Section 3: `CRPW '12` Optimality and Recovery Characterization -/

section Optimality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Uniqueness of `x₀` as a minimizer of `f` subject to linear measurements `Φ x = Φ x₀`. -/
def IsUniqueConvexMinimizer (Φ : E →ₗ[ℝ] F) (f : E → ℝ) (x₀ : E) : Prop :=
  ∀ x : E, Φ x = Φ x₀ → f x ≤ f x₀ → x = x₀

/-- **CRPW Proposition 2.1 (Nullspace–Descent Equivalence):**
`x₀` is the unique minimizer of `f` on `{x | Φ x = Φ x₀}` iff `ker(Φ) ∩ D(f, x₀) = {0}`. -/
theorem crpw_prop_2_1_nullspace_descent_iff (Φ : E →ₗ[ℝ] F) (f : E → ℝ) (x₀ : E) :
    IsUniqueConvexMinimizer Φ f x₀ ↔
      ∀ d : E, Φ d = 0 → d ∈ descentCone f x₀ → d = 0 := by
  constructor
  · intro hUniq d hdKer hdDesc
    obtain ⟨t, ht, hft⟩ := hdDesc
    have hPhi : Φ (x₀ + t • d) = Φ x₀ := by
      rw [map_add, map_smul, hdKer, smul_zero, add_zero]
    have hEq := hUniq (x₀ + t • d) hPhi hft
    have htd : t • d = 0 := by
      have := congrArg (fun z => z - x₀) hEq
      simpa using this
    exact (smul_eq_zero.1 htd).resolve_left ht.ne'
  · intro hKer x hPhi hx
    have hsub : x - x₀ ∈ descentCone f x₀ := ⟨1, one_pos, by simpa using hx⟩
    have hker : Φ (x - x₀) = 0 := by rw [map_sub, hPhi, sub_self]
    have h0 := hKer (x - x₀) hker hsub
    exact sub_eq_zero.1 h0

/-- Sufficiency of tangent-cone disjointness `ker(Φ) ∩ T_A(x₀) = {0}` for unique atomic recovery. -/
theorem crpw_tangentCone_disjoint_ker_implies_unique (Φ : E →ₗ[ℝ] F) {A : Set E}
    (hAbs : Absorbent ℝ (atomicBody A)) (x₀ : E)
    (hDisj : ∀ d : E, Φ d = 0 → d ∈ atomicTangentCone hAbs x₀ → d = 0) :
    IsUniqueConvexMinimizer Φ (atomicGauge A) x₀ :=
  (crpw_prop_2_1_nullspace_descent_iff Φ (atomicGauge A) x₀).2 fun d hdKer hdDesc =>
    hDisj d hdKer (descentCone_subset_atomicTangentCone hAbs x₀ hdDesc)

/-- Dual-certificate sufficiency: a strict polar vector in `range(Φ^*)` forces `ker(Φ) ∩ C = {0}`. -/
theorem dualCertificate_implies_tangentCone_recovery [CompleteSpace E] [CompleteSpace F]
    (Φ : E →L[ℝ] F) {A : Set E} (hAbs : Absorbent ℝ (atomicBody A)) (x₀ : E)
    (hCert : ∃ z : F, ∀ d ∈ atomicTangentCone hAbs x₀, d ≠ 0 →
      ⟪ContinuousLinearMap.adjoint Φ z, d⟫ < 0) :
    (∀ d : E, Φ d = 0 → d ∈ atomicTangentCone hAbs x₀ → d = 0) ∧
      IsUniqueConvexMinimizer Φ.toLinearMap (atomicGauge A) x₀ := by
  obtain ⟨z, hz⟩ := hCert
  have hDisj : ∀ d : E, Φ d = 0 → d ∈ atomicTangentCone hAbs x₀ → d = 0 := by
    intro d hdPhi hdT
    by_contra hd0
    have hlt := hz d hdT hd0
    have heq : ⟪ContinuousLinearMap.adjoint Φ z, d⟫ = ⟪z, Φ d⟫ :=
      ContinuousLinearMap.adjoint_inner_left Φ d z
    rw [heq, hdPhi, inner_zero_right] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  exact ⟨hDisj, crpw_tangentCone_disjoint_ker_implies_unique Φ.toLinearMap hAbs x₀ hDisj⟩

private theorem isCompact_stdSimplex_fin (k : ℕ) :
    IsCompact { w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } := by
  have hS1 : IsClosed (⋂ i : Fin k, { w : Fin k → ℝ | 0 ≤ w i }) :=
    isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
  have hS2 : IsClosed { w : Fin k → ℝ | ∑ i, w i = 1 } :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hEqSimp : { w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } =
      (⋂ i : Fin k, { w : Fin k → ℝ | 0 ≤ w i }) ∩ { w : Fin k → ℝ | ∑ i, w i = 1 } := by
    ext w
    simp
  have hClosed : IsClosed { w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } :=
    hEqSimp ▸ hS1.inter hS2
  have hSubset : { w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } ⊆
      Metric.closedBall (0 : Fin k → ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hwi_nn : 0 ≤ w i := hw.1 i
    have hwi_le : w i ≤ 1 := hw.2 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    rw [Real.norm_of_nonneg hwi_nn]
    exact hwi_le
  exact (isCompact_closedBall (0 : Fin k → ℝ) 1).of_isClosed_subset hClosed hSubset

private theorem isCompact_convexHull_finiteDim [FiniteDimensional ℝ F] {S : Set F}
    (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  by_cases hSne : S.Nonempty
  · let k := Module.finrank ℝ F + 1
    let Δ := { w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }
    let g : (Fin k → ℝ) × (Fin k → F) → F := fun p => ∑ i : Fin k, p.1 i • p.2 i
    have hKprod : IsCompact (Δ ×ˢ Set.pi Set.univ fun _ : Fin k => S) :=
      (isCompact_stdSimplex_fin k).prod (isCompact_univ_pi fun _ => hS)
    have hgCont : Continuous g := by
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp continuous_fst).smul
        ((continuous_apply i).comp continuous_snd)
    have hImg : g '' (Δ ×ˢ Set.pi Set.univ fun _ : Fin k => S) = convexHull ℝ S := by
      ext y
      constructor
      · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
          fun i _ => subset_convexHull ℝ S (hz i (Set.mem_univ i))
      · intro hy
        obtain ⟨ι, hFin, z, w, hzRange, hAff, hwPos, hwSum, rfl⟩ :=
          eq_pos_convex_span_of_mem_convexHull hy
        let _ : Fintype ι := hFin
        have hCardSub : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
          AffineIndependent.card_le_finrank_succ hAff
        have hCard : Fintype.card ι ≤ k :=
          hCardSub.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e : ι ↪ Fin k :=
          (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hCard)
        obtain ⟨s0, hs0⟩ := hSne
        let w' : Fin k → ℝ := fun j =>
          if hj : ∃ i : ι, e i = j then w hj.choose else 0
        let z' : Fin k → F := fun j =>
          if hj : ∃ i : ι, e i = j then z hj.choose else s0
        refine ⟨⟨w', z'⟩, ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
        · dsimp only [w']
          split_ifs with hj
          · exact (hwPos hj.choose).le
          · exact le_rfl
        · have hmap : ∑ j : Fin k, w' j = ∑ i : ι, w' (e i) := by
            rw [← Finset.sum_image (f := fun j => w' j) (g := e) (fun a _ b _ hab => e.injective hab)]
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjMem => ?_).symm
            have hnex : ¬∃ i : ι, e i = j := fun ⟨i, hi⟩ =>
              hjMem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
            dsimp only [w']
            exact dite_eq_right hnex
          rw [hmap]
          have hwe : ∀ i : ι, w' (e i) = w i := fun i => by
            dsimp only [w']
            split_ifs with hex
            · exact congrArg w (e.injective hex.choose_spec)
            · exact absurd ⟨i, rfl⟩ hex
          simp_rw [hwe]
          exact hwSum
        · dsimp only [z']
          split_ifs with hj
          · exact hzRange ⟨hj.choose, rfl⟩
          · exact hs0
        · dsimp only [g]
          have hmap : ∑ j : Fin k, w' j • z' j = ∑ i : ι, w' (e i) • z' (e i) := by
            rw [← Finset.sum_image (f := fun j => w' j • z' j) (g := e)
              (fun a _ b _ hab => e.injective hab)]
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjMem => ?_).symm
            have hnex : ¬∃ i : ι, e i = j := fun ⟨i, hi⟩ =>
              hjMem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
            dsimp only [w']
            rw [dite_eq_right hnex, zero_smul]
          rw [hmap]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [w', z']
          split_ifs with hex
          · have hic : hex.choose = i := e.injective hex.choose_spec
            rw [hic]
          · exact absurd ⟨i, rfl⟩ hex
    rw [← hImg]
    exact hKprod.image hgCont
  · rw [Set.not_nonempty_iff_eq_empty.1 hSne, convexHull_empty]
    exact isCompact_empty

/-- **Finite-Dimensional Pointed Converse (`CRPW '12` Prop. 2.2):**
When `C : ProperCone ℝ E` is pointed (`C ∩ (-C) = {0}`), `ker(Φ) ∩ C = {0}` in finite dimensions
implies the existence of a strict dual certificate `z : F` with `⟪Φ^* z, d⟫ < 0` on `C \ {0}`. -/
theorem crpw_finiteDim_pointed_converse_dual_certificate
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (Φ : E →L[ℝ] F) (C : ProperCone ℝ E)
    (hPointed : ∀ d : E, d ∈ C → -d ∈ C → d = 0)
    (hDisj : ∀ d : E, Φ d = 0 → d ∈ C → d = 0) :
    ∃ z : F, ∀ d ∈ C, d ≠ 0 → ⟪ContinuousLinearMap.adjoint Φ z, d⟫ < 0 := by
  let S : Set E := (C : Set E) ∩ Metric.sphere (0 : E) 1
  have hSCompact : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left C.isClosed
  let K : Set F := convexHull ℝ (Φ '' S)
  have hKCompact : IsCompact K := isCompact_convexHull_finiteDim (hSCompact.image Φ.continuous)
  have hKConvex : Convex ℝ K := convex_convexHull ℝ (Φ '' S)
  have h0NotMem : (0 : F) ∉ K := by
    classical
    intro h0
    obtain ⟨ι, _, w, y, hw0, hw1, hyMem, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h0
    have huExists : ∀ i : ι, ∃ u ∈ S, Φ u = y i := fun i => hyMem i
    choose u huS huy using huExists
    let x : E := ∑ i : ι, w i • u i
    have hxC : x ∈ C :=
      C.toPointedCone.sum_mem fun i _ => C.smul_mem (huS i).1 (hw0 i)
    have hxPhi : Φ x = 0 := by
      rw [map_sum]
      simp_rw [map_smul, huy]
      exact hsum
    have hx0 : x = 0 := hDisj x hxPhi hxC
    have hexPos : ∃ i₀ : ι, 0 < w i₀ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw0 i)
      linarith
    obtain ⟨i₀, hi0⟩ := hexPos
    have hInC : w i₀ • u i₀ ∈ C := C.smul_mem (huS i₀).1 hi0.le
    have hNegInC : -(w i₀ • u i₀) ∈ C := by
      have hsplit : -(w i₀ • u i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • u i := by
        have hsum_erase := Finset.add_sum_erase Finset.univ (fun i => w i • u i) (Finset.mem_univ i₀)
        change w i₀ • u i₀ + ∑ i ∈ Finset.univ.erase i₀, w i • u i = x at hsum_erase
        rw [hx0] at hsum_erase
        exact (eq_neg_of_add_eq_zero_right hsum_erase).symm
      rw [hsplit]
      exact C.toPointedCone.sum_mem fun i _ => C.smul_mem (huS i).1 (hw0 i)
    have hzero_term := hPointed (w i₀ • u i₀) hInC hNegInC
    have hu0 : u i₀ = 0 := (smul_eq_zero.1 hzero_term).resolve_left hi0.ne'
    have hnorm := (huS i₀).2
    rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hnorm
    norm_num at hnorm
  have hDisjSing : Disjoint ({(0 : F)} : Set F) K :=
    Set.disjoint_singleton_left.2 h0NotMem
  obtain ⟨f, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton (0 : F)) isCompact_singleton
      hKConvex hKCompact.isClosed hDisjSing
  have hf0 : f 0 = 0 := map_zero f
  have hu0 : (0 : ℝ) < u := by simpa [hf0] using hu (0 : F) (Set.mem_singleton 0)
  let z : F := -((InnerProductSpace.toDual ℝ F).symm f)
  refine ⟨z, fun d hdC hdNe => ?_⟩
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.2 hdNe
  let dHat : E := (‖d‖⁻¹) • d
  have hdHatS : dHat ∈ S := by
    refine ⟨C.smul_mem hdC (inv_nonneg.2 hnorm_pos.le), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hFdHatK : Φ dHat ∈ K := subset_convexHull ℝ (Φ '' S) ⟨dHat, hdHatS, rfl⟩
  have hfv : v < f (Φ dHat) := hv (Φ dHat) hFdHatK
  have hpos_f : 0 < f (Φ dHat) := lt_trans (lt_trans hu0 huv) hfv
  have hinner_neg : ⟪z, Φ dHat⟫_ℝ < 0 := by
    have hz_eq : ⟪z, Φ dHat⟫_ℝ = -f (Φ dHat) := by
      simp only [z, inner_neg_left]
      rw [InnerProductSpace.toDual_symm_apply]
    linarith
  have hdEq : d = ‖d‖ • dHat := by
    dsimp [dHat]
    rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  rw [ContinuousLinearMap.adjoint_inner_left, hdEq, map_smul, real_inner_smul_right]
  exact mul_neg_of_pos_of_neg hnorm_pos hinner_neg

end Optimality

/-! ## Section 4: Gaussian Width, Polar Distance Bounds, and Gordon Escape -/

section GaussianWidthBase

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Support function `h_S(g) = sup_{x ∈ S} ⟨g, x⟩`. -/
noncomputable def supportFun (S : Set E) (g : E) : ℝ :=
  sSup ((fun x : E => ⟪g, x⟫) '' S)

/-- Boundedness of `(⟪g, ·⟫) '' S` when `S` is norm-bounded. -/
theorem bddAbove_supportFun_of_bounded {S : Set E} {R : ℝ} (hS : ∀ x ∈ S, ‖x‖ ≤ R) (g : E) :
    BddAbove ((fun x : E => ⟪g, x⟫) '' S) := by
  refine ⟨‖g‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (real_inner_le_norm g x).trans (mul_le_mul_of_nonneg_left (hS x hx) (norm_nonneg g))

/-- Lipschitz bound `|h_S(g₁) - h_S(g₂)| ≤ R * ‖g₁ - g₂‖` for nonempty `R`-bounded sets `S`. -/
theorem abs_supportFun_sub_le {S : Set E} (hSne : S.Nonempty) {R : ℝ}
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) (g₁ g₂ : E) :
    |supportFun S g₁ - supportFun S g₂| ≤ R * ‖g₁ - g₂‖ := by
  have hhalf : ∀ u v : E, supportFun S u - supportFun S v ≤ R * ‖u - v‖ := by
    intro u v
    have hBv := bddAbove_supportFun_of_bounded hS v
    have hNeu : ((fun x : E => ⟪u, x⟫) '' S).Nonempty := hSne.image _
    have hle : supportFun S u ≤ supportFun S v + R * ‖u - v‖ := by
      refine csSup_le hNeu ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ⟪u, x⟫ = ⟪v, x⟫ + ⟪u - v, x⟫ := by
        rw [← inner_add_left]
        simp [sub_eq_add_neg]
      have h2 : ⟪v, x⟫ ≤ supportFun S v := le_csSup hBv ⟨x, hx, rfl⟩
      have h3 : ⟪u - v, x⟫ ≤ R * ‖u - v‖ := by
        calc
          ⟪u - v, x⟫ ≤ ‖u - v‖ * ‖x‖ := real_inner_le_norm (u - v) x
          _ ≤ ‖u - v‖ * R := mul_le_mul_of_nonneg_left (hS x hx) (norm_nonneg _)
          _ = R * ‖u - v‖ := mul_comm _ _
      linarith
    linarith
  rw [abs_le]
  refine ⟨?_, hhalf g₁ g₂⟩
  have h21 := hhalf g₂ g₁
  rw [norm_sub_rev] at h21
  linarith

/-- Continuity of `supportFun S` for nonempty bounded sets `S`. -/
theorem continuous_supportFun {S : Set E} (hSne : S.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) : Continuous (supportFun S) := by
  refine continuous_iff_continuousAt.2 fun g => Metric.continuousAt_iff.2 fun ε hε => ?_
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun {g'} hg' => ?_⟩
  rw [Real.dist_eq]
  have hdist : ‖g' - g‖ < ε / (R + 1) := by simpa [dist_eq_norm] using hg'
  calc
    |supportFun S g' - supportFun S g| ≤ R * ‖g' - g‖ := abs_supportFun_sub_le hSne hS g' g
    _ ≤ R * (ε / (R + 1)) := mul_le_mul_of_nonneg_left hdist.le hR
    _ = ε * (R / (R + 1)) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) hε
    _ = ε := mul_one ε

/-- Pointwise polar-cone distance bound: for every `y ∈ C°` and `g : E`,
`sup_{u ∈ C ∩ B₂} ⟨g, u⟩ ≤ ‖g - y‖`. -/
theorem sSup_inner_cone_ball_le_dist_polar [CompleteSpace E] (C : ProperCone ℝ E) {y : E}
    (hy : y ∈ polarCone (C : Set E)) (g : E) :
    supportFun ((C : Set E) ∩ Metric.closedBall (0 : E) 1) g ≤ ‖g - y‖ := by
  have hNe : ((C : Set E) ∩ Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨0, C.zero_mem, Metric.mem_closedBall_self zero_le_one⟩
  refine csSup_le (hNe.image _) ?_
  rintro _ ⟨u, ⟨huC, huB⟩, rfl⟩
  have hPol : ⟪y, u⟫ ≤ 0 := mem_polarCone.1 hy u huC
  have hNorm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using huB
  calc
    ⟪g, u⟫ = ⟪g - y, u⟫ + ⟪y, u⟫ := by
      rw [← inner_add_left]
      simp
    _ ≤ ⟪g - y, u⟫ := by linarith
    _ ≤ ‖g - y‖ * ‖u‖ := real_inner_le_norm (g - y) u
    _ ≤ ‖g - y‖ * 1 := mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
    _ = ‖g - y‖ := mul_one _

/-- **Gordon Escape Recovery Theorem (`CRPW '12` Cor. 3.3):**
If `Φ : E →ₗ[ℝ] F` has strictly positive minimum gain on `C ∩ S^{N-1}` (e.g., from Gordon's
escape-through-a-mesh bound `a_m - w(C ∩ S^{N-1}) > 0`), then `ker(Φ) ∩ C = {0}` and every point
`x₀` with `T_A(x₀) ≤ C` is uniquely recovered by atomic-gauge minimization. -/
theorem gordon_escape_implies_recovery (Φ : E →ₗ[ℝ] F) {A : Set E}
    (hAbs : Absorbent ℝ (atomicBody A)) (x₀ : E)
    {c : ℝ} (hc : 0 < c)
    (hGain : ∀ u ∈ (atomicTangentCone hAbs x₀ : Set E) ∩ Metric.sphere (0 : E) 1,
      c ≤ ‖Φ u‖) :
    (∀ d : E, Φ d = 0 → d ∈ atomicTangentCone hAbs x₀ → d = 0) ∧
      IsUniqueConvexMinimizer Φ (atomicGauge A) x₀ := by
  have hDisj : ∀ d : E, Φ d = 0 → d ∈ atomicTangentCone hAbs x₀ → d = 0 := by
    intro d hdPhi hdT
    by_contra hd0
    have hnorm : 0 < ‖d‖ := norm_pos_iff.2 hd0
    let u : E := (‖d‖⁻¹) • d
    have huMem : u ∈ (atomicTangentCone hAbs x₀ : Set E) ∩ Metric.sphere (0 : E) 1 := by
      refine ⟨(atomicTangentCone hAbs x₀).smul_mem hdT (inv_nonneg.2 hnorm.le), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have hΦu : Φ u = 0 := by
      dsimp [u]
      rw [map_smul, hdPhi, smul_zero]
    have hgain := hGain u huMem
    rw [hΦu, norm_zero] at hgain
    linarith
  exact ⟨hDisj, crpw_tangentCone_disjoint_ker_implies_unique Φ hAbs x₀ hDisj⟩

end GaussianWidthBase

section GaussianWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian width `w(S) = 𝔼_{g ~ 𝒩(0, I)}[sup_{x ∈ S} ⟨g, x⟩]`. -/
noncomputable def gaussianWidth (S : Set E) : ℝ :=
  ∫ g : E, supportFun S g ∂(stdGaussian E)

/-- Conic Gaussian width `w(C ∩ B₂)`. -/
noncomputable def conicGaussianWidth (C : ProperCone ℝ E) : ℝ :=
  gaussianWidth ((C : Set E) ∩ Metric.closedBall (0 : E) 1)

/-- Conic spherical Gaussian width `w(C ∩ S^{N-1})`. -/
noncomputable def conicGaussianSphereWidth (C : ProperCone ℝ E) : ℝ :=
  gaussianWidth ((C : Set E) ∩ Metric.sphere (0 : E) 1)

/-- Integrability of `supportFun S` under `stdGaussian E` for nonempty bounded sets `S`. -/
theorem integrable_supportFun {S : Set E} (hSne : S.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) : Integrable (supportFun S) (stdGaussian E) := by
  have ⟨x₀, hx₀⟩ := hSne
  have hCont := continuous_supportFun hSne hR hS
  have hImg0 : (fun x : E => ⟪(0 : E), x⟫) '' S = {0} := by
    ext y
    simp only [inner_zero_left, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨x₀, hx₀, h.symm⟩⟩
  have h0 : supportFun S 0 = 0 := by
    simp only [supportFun, hImg0, csSup_singleton]
  have hBound : ∀ g : E, ‖supportFun S g‖ ≤ R * ‖g‖ := fun g => by
    have h := abs_supportFun_sub_le hSne hS g 0
    simpa [h0, Real.norm_eq_abs] using h
  have hIntNorm : Integrable (fun g : E => R * ‖g‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.const_mul R
  exact hIntNorm.mono' hCont.aestronglyMeasurable (ae_of_all _ hBound)

/-- Monotonicity of `gaussianWidth` on nonempty bounded sets. -/
theorem gaussianWidth_mono {S T : Set E} (hSne : S.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hTbd : ∀ x ∈ T, ‖x‖ ≤ R) (hST : S ⊆ T) :
    gaussianWidth S ≤ gaussianWidth T := by
  have hSbd : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx => hTbd x (hST hx)
  refine integral_mono (integrable_supportFun hSne hR hSbd)
    (integrable_supportFun (hSne.mono hST) hR hTbd) fun g => ?_
  exact csSup_le_csSup (bddAbove_supportFun_of_bounded hTbd g) (hSne.image _) (Set.image_mono hST)

/-- Integrability of `‖g‖ ^ 2` under `stdGaussian E`. -/
theorem integrable_norm_sq_stdGaussian :
    Integrable (fun g : E => ‖g‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.integrable_sq

/-- Second moment of the Euclidean norm under `stdGaussian E` equals `Module.finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian_eq_finrank :
    ∫ g : E, ‖g‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : (fun g : E => ‖g‖ ^ 2) = fun g => ∑ i, ⟪b i, g⟫ ^ 2 := by
    ext g
    exact (b.sum_sq_inner_right g).symm
  rw [hsum, integral_finsetSum]
  · have hterm : ∀ i : Fin (Module.finrank ℝ E),
        ∫ g : E, ⟪b i, g⟫ ^ 2 ∂(stdGaussian E) = 1 := by
      intro i
      let L : StrongDual ℝ E := innerSL ℝ (b i)
      have hL : (fun g : E => ⟪b i, g⟫ ^ 2) = fun g => (L g) ^ 2 := rfl
      have hVar := variance_dual_stdGaussian L
      have hMean : (stdGaussian E)[L] = 0 := integral_strongDual_stdGaussian L
      have hMemLp : MemLp L 2 (stdGaussian E) :=
        IsGaussian.memLp_dual (stdGaussian E) L 2 (by norm_num)
      have hVarEq : Var[L; stdGaussian E] = ∫ g : E, (L g) ^ 2 ∂(stdGaussian E) := by
        rw [variance_eq_integral hMemLp.aemeasurable]
        simp [hMean]
      have hNormL : ‖L‖ = 1 := by
        dsimp [L]
        rw [innerSL_apply_norm]
        exact b.orthonormal.norm_eq_one i
      rw [hL, ← hVarEq, hVar, hNormL, one_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro i _
    have hMemLp : MemLp (innerSL ℝ (b i)) 2 (stdGaussian E) :=
      IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (b i)) 2 (by norm_num)
    exact hMemLp.integrable_sq

/-- **CRPW Proposition 3.6 (Polar-Cone Distance Bound for Gaussian Width):**
For any `C : ProperCone ℝ E` and `y ∈ C°`, `w(C ∩ B₂) ≤ 𝔼[‖g - y‖₂]`. -/
theorem crpw_prop_3_6_width_le_dist_polar (C : ProperCone ℝ E) {y : E}
    (hy : y ∈ polarCone (C : Set E)) :
    conicGaussianWidth C ≤ ∫ g : E, ‖g - y‖ ∂(stdGaussian E) := by
  have hNe : ((C : Set E) ∩ Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨0, C.zero_mem, Metric.mem_closedBall_self zero_le_one⟩
  have hBd : ∀ u ∈ ((C : Set E) ∩ Metric.closedBall (0 : E) 1), ‖u‖ ≤ 1 := fun u hu => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
  have hIntL : Integrable (supportFun ((C : Set E) ∩ Metric.closedBall (0 : E) 1))
      (stdGaussian E) := integrable_supportFun hNe zero_le_one hBd
  have hIntR : Integrable (fun g : E => ‖g - y‖) (stdGaussian E) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).sub (integrable_const y)).norm
  exact integral_mono hIntL hIntR (sSup_inner_cone_ball_le_dist_polar C hy)

/-- Squared conic Gaussian width upper bound via second moment of `‖g - y‖` for any `y ∈ C°`. -/
theorem crpw_width_sq_le_expected_dist_sq (C : ProperCone ℝ E) {y : E}
    (hy : y ∈ polarCone (C : Set E)) :
    (conicGaussianWidth C) ^ 2 ≤ ∫ g : E, ‖g - y‖ ^ 2 ∂(stdGaussian E) := by
  have h0 : 0 ≤ conicGaussianWidth C := by
    have hBd : ∀ u ∈ ((C : Set E) ∩ Metric.closedBall (0 : E) 1), ‖u‖ ≤ 1 := fun u hu => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
    refine integral_nonneg fun g => ?_
    exact le_csSup (bddAbove_supportFun_of_bounded hBd g)
      ⟨0, ⟨C.zero_mem, Metric.mem_closedBall_self zero_le_one⟩, inner_zero_right g⟩
  have h1 := crpw_prop_3_6_width_le_dist_polar C hy
  have hInt1 : Integrable (fun g : E => ‖g - y‖) (stdGaussian E) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).sub (integrable_const y)).norm
  have hInt2 : Integrable (fun g : E => ‖g - y‖ ^ 2) (stdGaussian E) := by
    have hMem : MemLp (fun g : E => g - y) 2 (stdGaussian E) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian E)).sub (memLp_const y)
    exact hMem.norm.integrable_sq
  let m : ℝ := ∫ u : E, ‖u - y‖ ∂(stdGaussian E)
  have hJ : m ^ 2 ≤ ∫ g : E, ‖g - y‖ ^ 2 ∂(stdGaussian E) := by
    have hnonneg : 0 ≤ ∫ g : E, (‖g - y‖ - m) ^ 2 ∂(stdGaussian E) :=
      integral_nonneg fun _ => sq_nonneg _
    let f1 : E → ℝ := fun g => ‖g - y‖ ^ 2
    let f2 : E → ℝ := fun g => (2 * m) * ‖g - y‖
    let f3 : E → ℝ := fun _ => m ^ 2
    have hEq : (fun g : E => (‖g - y‖ - m) ^ 2) = fun g => (f1 g - f2 g) + f3 g := by
      ext g
      dsimp only [f1, f2, f3]
      ring
    have hIntSub : Integrable (fun g => f1 g - f2 g) (stdGaussian E) :=
      hInt2.sub (hInt1.const_mul (2 * m))
    have hAdd : ∫ g : E, ((f1 g - f2 g) + f3 g) ∂(stdGaussian E) =
        (∫ g : E, (f1 g - f2 g) ∂(stdGaussian E)) + ∫ g : E, f3 g ∂(stdGaussian E) :=
      integral_add hIntSub (integrable_const (m ^ 2))
    have hSub : ∫ g : E, (f1 g - f2 g) ∂(stdGaussian E) =
        (∫ g : E, f1 g ∂(stdGaussian E)) - ∫ g : E, f2 g ∂(stdGaussian E) :=
      integral_sub hInt2 (hInt1.const_mul (2 * m))
    have hMul : ∫ g : E, f2 g ∂(stdGaussian E) = (2 * m) * m := by
      simpa [f2, m] using integral_const_mul (2 * m) (fun g : E => ‖g - y‖)
    have hConst : ∫ g : E, f3 g ∂(stdGaussian E) = m ^ 2 := by
      simp [f3]
    rw [hEq, hAdd, hSub, hMul, hConst] at hnonneg
    dsimp only [f1] at hnonneg
    linarith
  exact (pow_le_pow_left₀ h0 h1 2).trans hJ

/-- Dimension upper bound: `(conicGaussianWidth C) ^ 2 ≤ Module.finrank ℝ E` for every cone `C`. -/
theorem conicGaussianWidth_sq_le_finrank (C : ProperCone ℝ E) :
    (conicGaussianWidth C) ^ 2 ≤ (Module.finrank ℝ E : ℝ) := by
  have h := crpw_width_sq_le_expected_dist_sq C (polarCone (C : Set E)).zero_mem
  simpa [sub_zero, integral_norm_sq_stdGaussian_eq_finrank] using h

end GaussianWidth

/-! ## Section 5: Concrete Rational and `decide` Atomic Recovery Witnesses -/

section ConcreteWitnesses

/-- Rational `ℓ₁` norm on `ℚ³`. -/
def l1NormRat3 (x : Fin 3 → ℚ) : ℚ :=
  |x 0| + |x 1| + |x 2|

/-- Rational `ℓ∞` dual norm on `ℚ³`. -/
def lInfNormRat3 (y : Fin 3 → ℚ) : ℚ :=
  max (|y 0|) (max (|y 1|) (|y 2|))

/-- Rational inner product on `ℚ³`. -/
def dotRat3 (u v : Fin 3 → ℚ) : ℚ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Successful sensing matrix `Φ₁ : ℚ³ → ℚ²` with rows `[2, 1, 1]` and `[0, 1, -1]`. -/
def crpwSuccessPhi (x : Fin 3 → ℚ) : Fin 2 → ℚ :=
  ![2 * x 0 + x 1 + x 2, x 1 - x 2]

/-- Failed sensing matrix `Φ₂ : ℚ³ → ℚ²` with rows `[1, 2, 0]` and `[0, 0, 1]`. -/
def crpwFailurePhi (x : Fin 3 → ℚ) : Fin 2 → ℚ :=
  ![x 0 + 2 * x 1, x 2]

/-- Canonical 1-sparse signal `x₀ = (1, 0, 0) ∈ ℚ³`. -/
def crpwSignalX0 : Fin 3 → ℚ :=
  ![1, 0, 0]

/-- Dual certificate `y₁ = Φ₁ᵀ (1/2, 0) = (1, 1/2, 1/2)` for `crpwSuccessPhi` at `x₀`. -/
def crpwSuccessDualVec : Fin 3 → ℚ :=
  ![1, 1 / 2, 1 / 2]

/-- Perturbed vector `x' = (1/2, 1/4, 0)` defeating `crpwFailurePhi` (`‖x'‖₁ = 3/4 < 1`). -/
def crpwFailureAlt : Fin 3 → ℚ :=
  ![1 / 2, 1 / 4, 0]

/-- Exact rational dual certificate for `crpwSuccessPhi` and strict `ℓ₁`-descent failure for
`crpwFailurePhi` on `crpwSignalX0 = (1, 0, 0)`. -/
theorem crpw_witness_pair_rat :
    -- (1) Dual certificate properties for successful recovery under `Φ₁`:
    (l1NormRat3 crpwSignalX0 = 1 ∧
      lInfNormRat3 crpwSuccessDualVec = 1 ∧
      dotRat3 crpwSuccessDualVec crpwSignalX0 = 1 ∧
      |crpwSuccessDualVec 1| < 1 ∧ |crpwSuccessDualVec 2| < 1) ∧
    -- (2) Failure witness under `Φ₂`: same measurements, strictly smaller `ℓ₁` norm (`3/4 < 1`):
    (crpwFailureAlt ≠ crpwSignalX0 ∧
      crpwFailurePhi crpwFailureAlt = crpwFailurePhi crpwSignalX0 ∧
      l1NormRat3 crpwFailureAlt = 3 / 4 ∧
      l1NormRat3 crpwFailureAlt < l1NormRat3 crpwSignalX0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · norm_num [l1NormRat3, crpwSignalX0]
  · norm_num [lInfNormRat3, crpwSuccessDualVec]
  · norm_num [dotRat3, crpwSuccessDualVec, crpwSignalX0]
  · norm_num [crpwSuccessDualVec]
  · norm_num [crpwSuccessDualVec]
  · intro h
    have h0 := congrFun h 0
    norm_num [crpwFailureAlt, crpwSignalX0] at h0
  · ext i
    fin_cases i <;> norm_num [crpwFailurePhi, crpwFailureAlt, crpwSignalX0]
  · norm_num [l1NormRat3, crpwFailureAlt]
  · norm_num [l1NormRat3, crpwFailureAlt, crpwSignalX0]

/-- Choice-free `decide` witness (scaled by `4` in `ℤ³`) certifying both the dual certificate
for `Φ₁` and the strict `ℓ₁`-descent failure (`3 < 4`) for `Φ₂`. -/
theorem crpw_witness_pair_decide :
    let x0 : Fin 3 → Int := ![4, 0, 0]
    let y1 : Fin 3 → Int := ![4, 2, 2]
    let xAlt : Fin 3 → Int := ![2, 1, 0]
    (Int.natAbs (x0 0) + Int.natAbs (x0 1) + Int.natAbs (x0 2) = 4 ∧
      y1 0 * x0 0 + y1 1 * x0 1 + y1 2 * x0 2 = 16 ∧
      Int.natAbs (y1 1) < 4 ∧ Int.natAbs (y1 2) < 4) ∧
    (xAlt 0 ≠ x0 0 ∧
      xAlt 0 + 2 * xAlt 1 = x0 0 + 2 * x0 1 ∧ xAlt 2 = x0 2 ∧
      Int.natAbs (xAlt 0) + Int.natAbs (xAlt 1) + Int.natAbs (xAlt 2) = 3 ∧
      (3 : Nat) < 4) := by
  decide

/-- Choice-free `decide` check over bounded integer perturbations `[-4, 4]³`: every nonzero `d` in
`ker(Φ₁)` violates the `ℓ₁` descent-cone inequality at `x₀ = (1, 0, 0)`. -/
theorem crpw_success_bounded_grid_decide :
    ∀ a ∈ Finset.Icc (-4 : Int) 4,
      ∀ b ∈ Finset.Icc (-4 : Int) 4,
        ∀ c ∈ Finset.Icc (-4 : Int) 4,
          (2 * a + b + c = 0 ∧ b - c = 0) →
          a + |b| + |c| ≤ 0 →
          (a = 0 ∧ b = 0 ∧ c = 0) := by
  decide

/-- Full rational nullspace–descent disjointness `ker(Φ₁) ∩ T_{ℓ₁}(x₀) = {0}` over all `ℚ³`:
every `d ∈ ℚ³` with `Φ₁ d = 0` and `d 0 + |d 1| + |d 2| ≤ 0` satisfies `d = 0`. -/
theorem crpw_success_nullspace_empty_rat (d : Fin 3 → ℚ)
    (hKer : crpwSuccessPhi d = 0)
    (hDesc : d 0 + |d 1| + |d 2| ≤ 0) :
    d = 0 := by
  have h0 : 2 * d 0 + d 1 + d 2 = 0 := by
    simpa [crpwSuccessPhi] using congrFun hKer 0
  have h1 : d 1 - d 2 = 0 := by
    simpa [crpwSuccessPhi] using congrFun hKer 1
  have hd12 : d 1 = d 2 := sub_eq_zero.1 h1
  have hd0 : d 0 = -d 1 := by linarith
  have hpos : d 1 = 0 := by
    rcases le_total 0 (d 1) with hge | hle
    · have ha : |d 1| = d 1 := abs_of_nonneg hge
      have hb : |d 2| = d 1 := by rw [← hd12, ha]
      rw [hd0, ha, hb] at hDesc
      linarith
    · have ha : |d 1| = -d 1 := abs_of_nonpos hle
      have hb : |d 2| = -d 1 := by rw [← hd12, ha]
      rw [hd0, ha, hb] at hDesc
      linarith
  ext i
  fin_cases i
  · simp [hd0, hpos]
  · simp [hpos]
  · simp [← hd12, hpos]

/-- Failure witness for `crpwFailurePhi`: exhibits nonzero `d = (-1/2, 1/4, 0)` in
`ker(Φ₂) ∩ D_{ℓ₁}(x₀)` and strictly lower `ℓ₁` objective at `x' = (1/2, 1/4, 0)`. -/
theorem crpw_failure_nonempty_nullspace_descent :
    let d : Fin 3 → ℚ := crpwFailureAlt - crpwSignalX0
    d ≠ 0 ∧ crpwFailurePhi d = 0 ∧
      l1NormRat3 (crpwSignalX0 + 1 • d) < l1NormRat3 crpwSignalX0 := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [d, crpwFailureAlt, crpwSignalX0] at h0
  · ext i
    fin_cases i <;> norm_num [d, crpwFailurePhi, crpwFailureAlt, crpwSignalX0]
  · norm_num [d, l1NormRat3, crpwFailureAlt, crpwSignalX0]

end ConcreteWitnesses

end PNP.CRPWAtomicDescentConeWidthCore
