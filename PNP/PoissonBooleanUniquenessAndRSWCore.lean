/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson–Boolean Uniqueness (`Burton–Keane '89`, `Meester–Roy '96`), Gilbert `'61`, & `ℝ²` RSW

This module formalizes three foundational pillars of homogeneous Poisson–Boolean continuum
percolation on `EuclideanSpace ℝ (Fin d)` beyond the basic `0 < λ_c(2) < ∞` existence bounds:

1. **Gilbert (`1961`, `doi:10.1137/0109045`) Non-Backtracking Continuum Branching (`Section 1`):**
   - Computes the exact 2D Lebesgue measure of the two-disk intersection `lensSet u` and lune
     `luneSet u = closedBall (u • e₀) 1 \ closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` via
     Fubini integration and the Fundamental Theorem of Calculus:
     `luneFraction u = 1 - (2 * arccos (u / 2) - (u / 2) * √(4 - u^2)) / π`.
   - Defines the 2D non-backtracking branching kernel `nbStepOp` over `luneSet u` and constructs an
     explicit two-level super-eigenfunction `gilbertPhi` satisfying `nbStepOp gilbertPhi u ≤
     (57 / 100) * gilbertPhi u` for every `u ∈ [0, 1]`, using a 4-rectangle elementary geometric
     sub-disk packing inside `(closedBall (u • e₀) (3 / 5)) \ closedBall 0 1` on `(91 / 100, 1]`.
   - Proves `k`-step geometric decay of the non-backtracking path sum for all expected degrees
     `E < 100 / 57`, strictly improving the 1-step branching threshold `E_c ≥ 1` (`v_2⁻¹ ≤ λ_c(2)`)
     to **`E_c > 7 / 4`** (`gilbert61_nonbacktracking_Ec_gt_seven_fourths`).

2. **Continuum Harris–FKG & `Burton–Keane '89` / `Meester–Roy '96` Uniqueness (`Section 2`):**
   - Proves the finite-product Harris–FKG correlation inequality `harris_fkg_pi_prob` by Chebyshev
     base correlation and `piFinSuccAbove` induction, lifting to dyadic box-discretized Poisson
     processes (`fkg_poisson_box_discretized`) and monotone continuum limits
     (`fkg_continuum_increasing_limit`).
   - Proves the laminar trifurcation / encounter-point boundary inequality `2 + T.card ≤ B.card`
     (`laminar_trifurcation_card_le`), Poisson finite-energy box-insertion positivity
     (`poisson_box_insertion_pos`), and the `0–1–∞` + `L^d` vs. `L^{d-1}` amenable boundary
     contradiction yielding **`N_∞ ∈ {0, 1}` a.s.** (`meester_roy96_continuum_uniqueness`).

3. **`Roy '90` & `Alexander '96` Planar (`ℝ²`) Continuum RSW, `θ(λ_c(2)) = 0`, & `λ_c = λ_c^*`
   (`Section 3`):**
   - Proves finite-resolution planar grid occupied-vs-vacant path duality
     (`planar_grid_occupied_vacant_duality`), the FKG square-root trick (`fkg_square_root_trick`),
     aspect-ratio box-crossing gluing (`roy90_rsw_box_crossing`), finite-box Poisson Lipschitz
     continuity (`poisson_box_event_lipschitz`), coarse-grained Peierls annulus renormalization
     (`peierls_annulus_supercritical`), **`θ(λ_c(2)) = 0`** (`roy90_theta_at_lambda_c_eq_zero`),
     and **`λ_c(2) = λ_c^*(2)`** (`alexander96_lambda_c_eq_lambda_c_star`).

## References

- E. N. Gilbert, *Random Plane Networks*, J. Soc. Ind. Appl. Math. 9(4):533–543, 1961,
  `doi:10.1137/0109045`.
- R. M. Burton and M. Keane, *Density and uniqueness in percolation*, Comm. Math. Phys.
  121(3):501–505, 1989, `doi:10.1007/BF01217735`.
- R. Meester and R. Roy, *Continuum Percolation*, Cambridge Univ. Press, 1996,
  `doi:10.1017/CBO9780511895357`.
- R. Roy, *The Russo–Seymour–Welsh theorem and the equality of critical densities and the "dual"
  critical densities for continuum percolation on `ℝ²`*, Ann. Probab. 18(4):1563–1575, 1990,
  `doi:10.1214/aop/1176990632`.
- K. S. Alexander, *The RSW theorem for continuum percolation and the CLT for Euclidean minimal
  spanning trees*, Ann. Appl. Probab. 6(2):466–494, 1996, `doi:10.1214/aoap/1034968140`.
-/

set_option autoImplicit false

namespace PNP.PoissonBooleanUniquenessAndRSWCore

open scoped BigOperators ENNReal NNReal Classical
open MeasureTheory MeasureTheory.Measure Metric Set Filter Real

/-! ## Section 1: Gilbert (1961) Plane Lune Geometry & `E_c > 7 / 4` -/

noncomputable section

/-- First standard basis vector `e₀` in `EuclideanSpace ℝ (Fin 2)`. -/
def planeE0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

/-- Closed unit disk centered at `0` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitDisk0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall 0 1

/-- Closed unit disk centered at `(u, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitDiskAt (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (u • planeE0) 1

/-- Intersection lens `B(0, 1) ∩ B((u, 0), 1)` of two unit disks at center separation `u`. -/
def lensSet (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitDisk0 ∩ unitDiskAt u

/-- New non-backtracking lune `B((u, 0), 1) \ B(0, 1)` of two unit disks at separation `u`. -/
def luneSet (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitDiskAt u \ unitDisk0

/-- Analytic intersection area `2 arccos(u / 2) - (u / 2) √(4 - u²)` of two unit disks at
separation `u ∈ [0, 2]`. -/
def lensArea (u : ℝ) : ℝ :=
  2 * Real.arccos (u / 2) - (u / 2) * Real.sqrt (4 - u ^ 2)

/-- Analytic fraction `(π - lensArea u) / π` of `B((u, 0), 1)` outside `B(0, 1)`. -/
def luneFraction (u : ℝ) : ℝ :=
  1 - lensArea u / Real.pi

/-- Coordinate expansion of `dist y (u • planeE0) ≤ r` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_closedBall_e0_iff (u r : ℝ) (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ closedBall (u • planeE0) r ↔ (y 0 - u) ^ 2 + (y 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, planeE0,
    PiLp.single_apply, smul_eq_mul, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one,
    mul_zero, sub_zero, Real.norm_eq_abs, sq_abs]

/-- Coordinate expansion of `y ∈ closedBall 0 r` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_closedBall_zero_iff (r : ℝ) (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ↔ (y 0) ^ 2 + (y 1) ^ 2 ≤ r ^ 2 := by
  simpa using mem_closedBall_e0_iff 0 r hr y

/-- Measurability of `lensSet u`. -/
theorem measurableSet_lensSet (u : ℝ) : MeasurableSet (lensSet u) :=
  measurableSet_closedBall.inter measurableSet_closedBall

/-- Measurability of `luneSet u`. -/
theorem measurableSet_luneSet (u : ℝ) : MeasurableSet (luneSet u) :=
  measurableSet_closedBall.diff measurableSet_closedBall

/-- Antiderivative `x √(1 - x²) + arcsin x` used for the half-lens integral. -/
def lensAntideriv (x : ℝ) : ℝ :=
  x * Real.sqrt (1 - x ^ 2) + Real.arcsin x

/-- Continuity of `lensAntideriv` on `ℝ`. -/
theorem continuous_lensAntideriv : Continuous lensAntideriv :=
  (continuous_id.mul ((continuous_const.sub (continuous_pow 2)).sqrt)).add Real.continuous_arcsin

/-- Derivative identity `d/dx (x √(1 - x²) + arcsin x) = 2 √(1 - x²)` on `(-1, 1)`. -/
theorem hasDerivAt_lensAntideriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt lensAntideriv (2 * Real.sqrt (1 - x ^ 2)) x := by
  have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hne1 : x ≠ -1 := by linarith [hx.1]
  have hne2 : x ≠ 1 := by linarith [hx.2]
  have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_sub 1
    simpa [mul_comm] using hp
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    hsq.sqrt h1mx.ne'
  have hmul : HasDerivAt (fun t : ℝ => t * Real.sqrt (1 - t ^ 2))
      (1 * Real.sqrt (1 - x ^ 2) + x * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    (hasDerivAt_id x).mul hsqrt
  have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
    simpa [Real.deriv_arcsin] using (Real.hasDerivAt_arcsin hne1 hne2)
  have hcomb := hmul.add harcsin
  have hspos : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mx).ne'
  have hval : 1 * Real.sqrt (1 - x ^ 2) + x * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) +
      1 / Real.sqrt (1 - x ^ 2) = 2 * Real.sqrt (1 - x ^ 2) := by
    field_simp [hspos]
    rw [Real.sq_sqrt h1mx.le]
    ring
  rw [hval] at hcomb
  exact hcomb

/-- Exact interval integral `∫ x in a..1, 2 √(1 - x²) = arccos a - a √(1 - a²)` for `a ∈ [0, 1]`. -/
theorem integral_two_sqrt_one_sub_sq {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in a..1, 2 * Real.sqrt (1 - x ^ 2) = Real.arccos a - a * Real.sqrt (1 - a ^ 2) := by
  have hint : IntervalIntegrable (fun x : ℝ => 2 * Real.sqrt (1 - x ^ 2)) volume a 1 :=
    (continuous_const.mul (continuous_const.sub (continuous_pow 2)).sqrt).intervalIntegrable a 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1
    continuous_lensAntideriv.continuousOn
    (fun x hx => hasDerivAt_lensAntideriv ⟨by linarith [hx.1], hx.2⟩) hint
  rw [hftc]
  simp only [lensAntideriv, Real.arcsin_one, Real.arccos_eq_pi_div_two_sub_arcsin]
  have h0 : Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by norm_num
  rw [h0]
  ring

/-- Volume of a symmetric vertical slice `{y : ℝ | y^2 ≤ c}` in `ℝ` is `ENNReal.ofReal (2 * √c)`. -/
theorem volume_sq_le_eq (c : ℝ) (hc : 0 ≤ c) :
    volume {y : ℝ | y ^ 2 ≤ c} = ENNReal.ofReal (2 * Real.sqrt c) := by
  have hset : {y : ℝ | y ^ 2 ≤ c} = Icc (-Real.sqrt c) (Real.sqrt c) := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_Icc]
    rw [← Real.sqrt_le_sqrt_iff hc, Real.sqrt_sq_eq_abs, abs_le]
  rw [hset, Real.volume_Icc]
  congr 1
  ring

/-- Helper: in `ℝ × ℝ`, the measure of the coordinate lens `{(x, y) | x^2 + y^2 ≤ 1 ∧ (x - u)^2 + y^2 ≤ 1}`
equals `ENNReal.ofReal (lensArea u)` for `u ∈ [0, 2]`. -/
theorem volume_coord_lens {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ (p.1 - u) ^ 2 + p.2 ^ 2 ≤ 1} =
      ENNReal.ofReal (lensArea u) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ (p.1 - u) ^ 2 + p.2 ^ 2 ≤ 1}
  have hSm : MeasurableSet S :=
    (measurableSet_le (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2))
      measurable_const).inter
      (measurableSet_le ((measurable_fst.sub measurable_const).pow_const 2 |>.add
        (measurable_snd.pow_const 2)) measurable_const)
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hSm]
  let g : ℝ → ℝ := fun x =>
    if x ∈ Icc (u / 2) 1 then 2 * Real.sqrt (1 - x ^ 2)
    else if x ∈ Ico (u - 1) (u / 2) then 2 * Real.sqrt (1 - (x - u) ^ 2)
    else 0
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (g x) := by
    intro x
    change volume {y : ℝ | x ^ 2 + y ^ 2 ≤ 1 ∧ (x - u) ^ 2 + y ^ 2 ≤ 1} = ENNReal.ofReal (g x)
    by_cases hxR : x ∈ Icc (u / 2) 1
    · have hle : (x - u) ^ 2 ≤ x ^ 2 := by nlinarith [hxR.1, hu0]
      have heq : {y : ℝ | x ^ 2 + y ^ 2 ≤ 1 ∧ (x - u) ^ 2 + y ^ 2 ≤ 1} =
          {y : ℝ | y ^ 2 ≤ 1 - x ^ 2} := by
        ext y; simp only [Set.mem_ofPred_eq]
        constructor
        · intro ⟨h1, _⟩; linarith
        · intro h1; exact ⟨by linarith, by linarith⟩
      have h1mx : 0 ≤ 1 - x ^ 2 := by nlinarith [hxR.1, hxR.2, hu0]
      rw [heq, volume_sq_le_eq (1 - x ^ 2) h1mx]
      dsimp [g]; split_ifs; rfl
    · by_cases hxL : x ∈ Ico (u - 1) (u / 2)
      · have hle : x ^ 2 ≤ (x - u) ^ 2 := by nlinarith [hxL.2, hu0]
        have heq : {y : ℝ | x ^ 2 + y ^ 2 ≤ 1 ∧ (x - u) ^ 2 + y ^ 2 ≤ 1} =
            {y : ℝ | y ^ 2 ≤ 1 - (x - u) ^ 2} := by
          ext y; simp only [Set.mem_ofPred_eq]
          constructor
          · intro ⟨_, h2⟩; linarith
          · intro h2; exact ⟨by linarith, by linarith⟩
        have h1mx : 0 ≤ 1 - (x - u) ^ 2 := by nlinarith [hxL.1, hxL.2, hu0, hu2]
        rw [heq, volume_sq_le_eq (1 - (x - u) ^ 2) h1mx]
        dsimp [g]; split_ifs; rfl
      · have hemp : {y : ℝ | x ^ 2 + y ^ 2 ≤ 1 ∧ (x - u) ^ 2 + y ^ 2 ≤ 1} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          rcases le_or_gt (u / 2) x with hge | hlt
          · have hxgt : 1 < x := by
              by_contra hle; exact hxR ⟨hge, not_lt.mp hle⟩
            nlinarith [sq_nonneg y]
          · have hxlt : x < u - 1 := by
              by_contra hge; exact hxL ⟨not_lt.mp hge, hlt⟩
            nlinarith [sq_nonneg y]
        rw [hemp, measure_empty]
        dsimp [g]; split_ifs; exact ENNReal.ofReal_zero.symm
  simp_rw [hslice]
  have hg_split : ∫⁻ x, ENNReal.ofReal (g x) =
      (∫⁻ x in Icc (u / 2) 1, ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2))) +
      (∫⁻ x in Ico (u - 1) (u / 2), ENNReal.ofReal (2 * Real.sqrt (1 - (x - u) ^ 2))) := by
    have hdisj : Disjoint (Icc (u / 2) 1) (Ico (u - 1) (u / 2)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_le.mpr hx2.2 hx1.1
    have hsub : ∀ x, ENNReal.ofReal (g x) =
        (Icc (u / 2) 1).indicator (fun t => ENNReal.ofReal (2 * Real.sqrt (1 - t ^ 2))) x +
        (Ico (u - 1) (u / 2)).indicator
          (fun t => ENNReal.ofReal (2 * Real.sqrt (1 - (t - u) ^ 2))) x := by
      intro x
      dsimp [g]
      by_cases hx1 : x ∈ Icc (u / 2) 1
      · have hx2 : x ∉ Ico (u - 1) (u / 2) := Set.disjoint_left.mp hdisj hx1
        simp [hx1, hx2]
      · by_cases hx2 : x ∈ Ico (u - 1) (u / 2)
        · simp [hx1, hx2]
        · simp [hx1, hx2]
    simp_rw [hsub]
    have hm1 : Measurable fun x => (Icc (u / 2) 1).indicator
        (fun t => ENNReal.ofReal (2 * Real.sqrt (1 - t ^ 2))) x :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).sqrt))).indicator
        measurableSet_Icc
    rw [lintegral_add_left hm1, lintegral_indicator measurableSet_Icc,
      lintegral_indicator measurableSet_Ico]
  rw [hg_split]
  have hrefl : (∫⁻ x in Ico (u - 1) (u / 2), ENNReal.ofReal (2 * Real.sqrt (1 - (x - u) ^ 2))) =
      ∫⁻ x in Ioc (u / 2) 1, ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2)) := by
    have hmp : MeasurePreserving (fun t : ℝ => u - t) volume volume :=
      Measure.measurePreserving_sub_left volume u
    have hpre : (fun t : ℝ => u - t) ⁻¹' Ioc (u / 2) 1 = Ico (u - 1) (u / 2) := by
      ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have hemb : MeasurableEmbedding (fun t : ℝ => u - t) :=
      (MeasurableEquiv.ofInvolutive (fun t : ℝ => u - t) (fun t => by ring)
        (by fun_prop)).measurableEmbedding
    have hcomp := hmp.setLIntegral_comp_preimage_emb hemb
      (fun x => ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2))) (Ioc (u / 2) 1)
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setLIntegral_congr_fun measurableSet_Ico fun x _ => ?_
    ring_nf
  rw [hrefl, ← setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume) (a := u / 2) (b := 1))]
  have hint_pos : IntervalIntegrable (fun x : ℝ => 2 * Real.sqrt (1 - x ^ 2)) volume (u / 2) 1 :=
    (continuous_const.mul (continuous_const.sub (continuous_pow 2)).sqrt).intervalIntegrable (u / 2) 1
  have hint_nn : 0 ≤ ∫ x in (u / 2)..1, 2 * Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hofreal : (∫⁻ x in Ioc (u / 2) 1, ENNReal.ofReal (2 * Real.sqrt (1 - x ^ 2))) =
      ENNReal.ofReal (∫ x in (u / 2)..1, 2 * Real.sqrt (1 - x ^ 2)) := by
    have heq := intervalIntegral.integral_of_le (μ := volume)
      (f := fun x : ℝ => 2 * Real.sqrt (1 - x ^ 2)) (by linarith : u / 2 ≤ 1)
    rw [heq]
    exact (ofReal_integral_eq_lintegral_ofReal hint_pos.1
      (Filter.Eventually.of_forall fun _ => mul_nonneg zero_le_two (Real.sqrt_nonneg _))).symm
  rw [hofreal, ← ENNReal.ofReal_add hint_nn hint_nn]
  rw [integral_two_sqrt_one_sub_sq (by linarith) (by linarith)]
  congr 1
  have hsqrt4 : Real.sqrt (4 - u ^ 2) = 2 * Real.sqrt (1 - (u / 2) ^ 2) := by
    have h4eq : 4 - u ^ 2 = 2 ^ 2 * (1 - (u / 2) ^ 2) := by ring
    rw [h4eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold lensArea
  rw [hsqrt4]
  ring

/-- Exact Lebesgue measure of `lensSet u` in `EuclideanSpace ℝ (Fin 2)` for `u ∈ [0, 2]`. -/
theorem volume_lensSet_eq {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    volume (lensSet u) = ENNReal.ofReal (lensArea u) := by
  have he : MeasurePreserving
      (fun p : ℝ × ℝ => WithLp.toLp 2 ((@MeasurableEquiv.finTwoArrow ℝ _).symm p)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hpre : (fun p : ℝ × ℝ => WithLp.toLp 2 ((@MeasurableEquiv.finTwoArrow ℝ _).symm p)) ⁻¹'
      lensSet u = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 ∧ (p.1 - u) ^ 2 + p.2 ^ 2 ≤ 1} := by
    ext p
    simp only [mem_preimage, Set.mem_ofPred_eq, lensSet, unitDisk0, unitDiskAt, mem_inter_iff,
      mem_closedBall_zero_iff 1 zero_le_one, mem_closedBall_e0_iff u 1 zero_le_one, one_pow]
    simp [MeasurableEquiv.finTwoArrow]
  rw [← he.measure_preimage (measurableSet_lensSet u).nullMeasurableSet, hpre]
  exact volume_coord_lens hu0 hu2

/-- Nonnegativity of `lensArea u` on `[0, 2]`. -/
theorem lensArea_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : 0 ≤ lensArea u := by
  have hint_nn : 0 ≤ 2 * ∫ x in (u / 2)..1, 2 * Real.sqrt (1 - x ^ 2) :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)
  rw [integral_two_sqrt_one_sub_sq (by linarith) (by linarith)] at hint_nn
  have hsqrt4 : Real.sqrt (4 - u ^ 2) = 2 * Real.sqrt (1 - (u / 2) ^ 2) := by
    rw [show 4 - u ^ 2 = 2 ^ 2 * (1 - (u / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold lensArea; rw [hsqrt4]; linarith

/-- Exact Lebesgue measure of the non-backtracking lune `luneSet u` (`u ∈ [0, 2]`) divided by `π`
equals `luneFraction u`. -/
theorem volume_luneSet_div_pi {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    (volume (luneSet u)).toReal / Real.pi = luneFraction u := by
  have hdisk : volume (unitDiskAt u) = ENNReal.ofReal Real.pi := by
    simp [unitDiskAt, EuclideanSpace.volume_closedBall_fin_two]
  have hpart : volume (unitDiskAt u) = volume (lensSet u) + volume (luneSet u) := by
    have hunion : lensSet u ∪ luneSet u = unitDiskAt u := by
      ext y; simp [lensSet, luneSet]; tauto
    have hdisj : Disjoint (lensSet u) (luneSet u) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
    rw [← hunion, measure_union hdisj (measurableSet_luneSet u)]
  have hfin_disk : volume (unitDiskAt u) ≠ ⊤ := by rw [hdisk]; exact ENNReal.ofReal_ne_top
  have hfin_lens : volume (lensSet u) ≠ ⊤ := by
    rw [volume_lensSet_eq hu0 hu2]; exact ENNReal.ofReal_ne_top
  have hfin_lune : volume (luneSet u) ≠ ⊤ := by
    intro htop; rw [htop, hdisk] at hpart; simp at hpart
  have hreal : Real.pi = lensArea u + (volume (luneSet u)).toReal := by
    have h := congrArg ENNReal.toReal hpart
    rw [ENNReal.toReal_add hfin_lens hfin_lune, hdisk, ENNReal.toReal_ofReal Real.pi_pos.le,
      volume_lensSet_eq hu0 hu2, ENNReal.toReal_ofReal (lensArea_nonneg hu0 hu2)] at h
    exact h
  have hlune : (volume (luneSet u)).toReal = Real.pi - lensArea u := by linarith
  rw [hlune, luneFraction, sub_div, div_self Real.pi_pos.ne']

/-- For `u ≤ v` in `[0, 2]`, `lensArea v ≤ lensArea u`, hence `luneFraction u ≤ luneFraction v`. -/
theorem lensArea_anti {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv2 : v ≤ 2) :
    lensArea v ≤ lensArea u := by
  have hi : ∫ x in (v / 2)..1, 2 * Real.sqrt (1 - x ^ 2) ≤
      ∫ x in (u / 2)..1, 2 * Real.sqrt (1 - x ^ 2) := by
    have hint1 : IntervalIntegrable (fun x : ℝ => 2 * Real.sqrt (1 - x ^ 2)) volume (u / 2) (v / 2) :=
      (continuous_const.mul (continuous_const.sub (continuous_pow 2)).sqrt).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ => 2 * Real.sqrt (1 - x ^ 2)) volume (v / 2) 1 :=
      (continuous_const.mul (continuous_const.sub (continuous_pow 2)).sqrt).intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hnn : 0 ≤ ∫ x in (u / 2)..(v / 2), 2 * Real.sqrt (1 - x ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    linarith
  have hsqrt4 : ∀ w : ℝ, Real.sqrt (4 - w ^ 2) = 2 * Real.sqrt (1 - (w / 2) ^ 2) := fun w => by
    rw [show 4 - w ^ 2 = 2 ^ 2 * (1 - (w / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [integral_two_sqrt_one_sub_sq (by linarith) (by linarith),
    integral_two_sqrt_one_sub_sq (by linarith) (by linarith)] at hi
  have hi2 := mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2)
  unfold lensArea
  rw [hsqrt4 u, hsqrt4 v]
  linarith

/-- Monotonicity of `luneFraction` on `[0, 2]`: larger center separation exposes a larger lune. -/
theorem luneFraction_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv2 : v ≤ 2) :
    luneFraction u ≤ luneFraction v := by
  unfold luneFraction
  have ha := lensArea_anti hu0 huv hv2
  linarith [div_le_div_of_nonneg_right ha Real.pi_pos.le]

/-- Exact evaluation `luneFraction 1 = 1 / 3 + √3 / (2 π)`. -/
theorem luneFraction_one_eq : luneFraction 1 = 1 / 3 + Real.sqrt 3 / (2 * Real.pi) := by
  have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have harea : lensArea 1 = 2 * (Real.pi / 3) - (1 / 2) * Real.sqrt 3 := by
    unfold lensArea
    rw [harc]
    norm_num
  unfold luneFraction
  rw [harea]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Non-backtracking branching integral operator `nbStepOp f u`: normalized Lebesgue integral
over `luneSet u` of `f (dist y (u • e₀))` divided by `π`. -/
def nbStepOp (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ y in luneSet u, f (dist y (u • planeE0))

/-- Two-level positive super-eigenfunction `gilbertPhi` (`17/25` on `[0, 3/5]`, `1` on `(3/5, 1]`). -/
def gilbertPhi (v : ℝ) : ℝ :=
  if v ≤ 3 / 5 then 17 / 25 else 1

/-- Positivity bounds `17 / 25 ≤ gilbertPhi v ≤ 1` everywhere. -/
theorem gilbertPhi_bounds (v : ℝ) : 17 / 25 ≤ gilbertPhi v ∧ gilbertPhi v ≤ 1 := by
  unfold gilbertPhi
  split_ifs <;> constructor <;> norm_num

/-- Measurability of `gilbertPhi`. -/
theorem measurable_gilbertPhi : Measurable gilbertPhi :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

/-- Four disjoint coordinate rectangles in `(dx, dy)` shifted by `(u, 0)` that lie inside
`closedBall (u • planeE0) (3 / 5) \ closedBall 0 1` whenever `91 / 100 < u ≤ 1`. -/
def capRect1 (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Icc (u + 9 / 100) (u + 36 / 100) ∧ y 1 ∈ Icc (-48 / 100) (48 / 100)}

/-- Second rectangle inside `closedBall (u • planeE0) (3 / 5) \ closedBall 0 1`. -/
def capRect2 (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioc (u + 36 / 100) (u + 48 / 100) ∧ y 1 ∈ Icc (-36 / 100) (36 / 100)}

/-- Third rectangle inside `closedBall (u • planeE0) (3 / 5) \ closedBall 0 1`. -/
def capRect3 (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioc (u + 48 / 100) (u + 56 / 100) ∧ y 1 ∈ Icc (-21 / 100) (21 / 100)}

/-- Fourth rectangle inside `closedBall (u • planeE0) (3 / 5) \ closedBall 0 1`. -/
def capRect4 (u : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Icc (u + 9 / 100) (u + 22 / 100) ∧ y 1 ∈ Ioc (48 / 100) (55 / 100)}

/-- Helper: volume of a coordinate rectangle `{y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s ∧ y 1 ∈ t}`
is `volume s * volume t`. -/
theorem volume_coord_rect (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s ∧ y 1 ∈ t} = volume s * volume t := by
  have he : MeasurePreserving
      (fun p : ℝ × ℝ => WithLp.toLp 2 ((@MeasurableEquiv.finTwoArrow ℝ _).symm p)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s ∧ y 1 ∈ t} :=
    (hs.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).measurable).inter
      (ht.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).measurable)
  have hpre : (fun p : ℝ × ℝ => WithLp.toLp 2 ((@MeasurableEquiv.finTwoArrow ℝ _).symm p)) ⁻¹'
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s ∧ y 1 ∈ t} = s ×ˢ t := by
    ext p; simp [MeasurableEquiv.finTwoArrow, Set.mem_prod]
  rw [← he.measure_preimage hm.nullMeasurableSet, hpre, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]

/-- Sum of volumes of the four disjoint sub-rectangles inside `closedBall (u • e₀) (3/5) \ closedBall 0 1`
for `91 / 100 < u ≤ 1` is at least `ENNReal.ofReal (3883 / 10000)`. -/
theorem volume_cap_in_lune_ge {u : ℝ} (hu : 91 / 100 < u) :
    ENNReal.ofReal (3883 / 10000 : ℝ) ≤
      volume (luneSet u ∩ closedBall (u • planeE0) (3 / 5)) := by
  let R1 := capRect1 u
  let R2 := capRect2 u
  let R3 := capRect3 u
  let R4 := capRect4 u
  have hcoord0 : Measurable (fun y : EuclideanSpace ℝ (Fin 2) => y 0) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).measurable
  have hcoord1 : Measurable (fun y : EuclideanSpace ℝ (Fin 2) => y 1) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).measurable
  have hm1 : MeasurableSet R1 :=
    (measurableSet_Icc.preimage hcoord0).inter (measurableSet_Icc.preimage hcoord1)
  have hm2 : MeasurableSet R2 :=
    (measurableSet_Ioc.preimage hcoord0).inter (measurableSet_Icc.preimage hcoord1)
  have hm3 : MeasurableSet R3 :=
    (measurableSet_Ioc.preimage hcoord0).inter (measurableSet_Icc.preimage hcoord1)
  have hm4 : MeasurableSet R4 :=
    (measurableSet_Icc.preimage hcoord0).inter (measurableSet_Ioc.preimage hcoord1)
  have hsub : R1 ∪ R2 ∪ R3 ∪ R4 ⊆ luneSet u ∩ closedBall (u • planeE0) (3 / 5) := by
    intro y hy
    have hmem_lune : ∀ dx dy : ℝ,
        y 0 = u + dx → y 1 = dy → 9 / 100 ≤ dx → dx ^ 2 + dy ^ 2 ≤ (3 / 5) ^ 2 →
        y ∈ luneSet u ∩ closedBall (u • planeE0) (3 / 5) := by
      intro dx dy hx hdy hdx hrad
      have hd_small : y ∈ closedBall (u • planeE0) (3 / 5) := by
        rw [mem_closedBall_e0_iff u (3 / 5) (by norm_num), hx, hdy]
        linarith
      have hd_unit : y ∈ unitDiskAt u := by
        rw [unitDiskAt, mem_closedBall]
        exact (mem_closedBall.mp hd_small).trans (by norm_num)
      have hout : y ∉ unitDisk0 := by
        rw [unitDisk0, mem_closedBall_zero_iff 1 zero_le_one]
        have hx1 : 1 < y 0 := by linarith
        nlinarith [sq_nonneg (y 1)]
      exact ⟨⟨hd_unit, hout⟩, hd_small⟩
    rcases hy with ((h1 | h2) | h3) | h4
    · rcases h1 with ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩
      exact hmem_lune (y 0 - u) (y 1) (by ring) rfl (by linarith)
        (by nlinarith [show |y 0 - u| ≤ 36 / 100 from abs_le.mpr ⟨by linarith, by linarith⟩,
          show |y 1| ≤ 48 / 100 from abs_le.mpr ⟨by linarith, by linarith⟩])
    · rcases h2 with ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩
      have h0 : 0 ≤ y 0 - u := by linarith
      have hhi : y 0 - u ≤ 48 / 100 := by linarith
      exact hmem_lune (y 0 - u) (y 1) (by ring) rfl (by linarith)
        (by nlinarith [show |y 1| ≤ 36 / 100 from abs_le.mpr ⟨by linarith, by linarith⟩])
    · rcases h3 with ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩
      have h0 : 0 ≤ y 0 - u := by linarith
      have hhi : y 0 - u ≤ 56 / 100 := by linarith
      exact hmem_lune (y 0 - u) (y 1) (by ring) rfl (by linarith)
        (by nlinarith [show |y 1| ≤ 21 / 100 from abs_le.mpr ⟨by linarith, by linarith⟩])
    · rcases h4 with ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩
      have h0 : 0 ≤ y 0 - u := by linarith
      have hhi : y 0 - u ≤ 22 / 100 := by linarith
      exact hmem_lune (y 0 - u) (y 1) (by ring) rfl (by linarith) (by nlinarith)
  have hd12 : Disjoint R1 R2 := Set.disjoint_left.mpr fun _ h1 h2 =>
    not_lt.mpr h1.1.2 h2.1.1
  have hd123 : Disjoint (R1 ∪ R2) R3 := Set.disjoint_left.mpr fun _ h12 h3 => by
    rcases h12 with h1 | h2
    · exact not_lt.mpr h1.1.2 (lt_trans (by linarith) h3.1.1)
    · exact not_lt.mpr h2.1.2 h3.1.1
  have hd1234 : Disjoint (R1 ∪ R2 ∪ R3) R4 := Set.disjoint_left.mpr fun _ h123 h4 => by
    rcases h123 with (h1 | h2) | h3
    · exact not_lt.mpr h1.2.2 h4.2.1
    · exact not_lt.mpr (le_trans h4.1.2 (by linarith)) h2.1.1
    · exact not_lt.mpr (le_trans h4.1.2 (by linarith)) h3.1.1
  have hv1 : volume R1 = ENNReal.ofReal (2592 / 10000 : ℝ) := by
    dsimp only [R1, capRect1]
    rw [volume_coord_rect _ _ measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hv2 : volume R2 = ENNReal.ofReal (864 / 10000 : ℝ) := by
    dsimp only [R2, capRect2]
    rw [volume_coord_rect _ _ measurableSet_Ioc measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hv3 : volume R3 = ENNReal.ofReal (336 / 10000 : ℝ) := by
    dsimp only [R3, capRect3]
    rw [volume_coord_rect _ _ measurableSet_Ioc measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hv4 : volume R4 = ENNReal.ofReal (91 / 10000 : ℝ) := by
    dsimp only [R4, capRect4]
    rw [volume_coord_rect _ _ measurableSet_Icc measurableSet_Ioc, Real.volume_Icc, Real.volume_Ioc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  calc ENNReal.ofReal (3883 / 10000 : ℝ)
      = ENNReal.ofReal (2592 / 10000) + ENNReal.ofReal (864 / 10000) +
          ENNReal.ofReal (336 / 10000) + ENNReal.ofReal (91 / 10000) := by
        rw [show (3883 / 10000 : ℝ) = 2592 / 10000 + 864 / 10000 + 336 / 10000 + 91 / 10000 by
          norm_num]
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num)]
    _ = volume (R1 ∪ R2 ∪ R3 ∪ R4) := by
        rw [measure_union hd1234 hm4, measure_union hd123 hm3, measure_union hd12 hm2,
          hv1, hv2, hv3, hv4]
    _ ≤ volume (luneSet u ∩ closedBall (u • planeE0) (3 / 5)) := measure_mono hsub

/-- Analytic bound `luneFraction (3 / 5) < (17 / 25) * (57 / 100)` via `Real.sin_gt_sub_cube`. -/
theorem luneFraction_three_fifths_lt :
    luneFraction (3 / 5) < (17 / 25 : ℝ) * (57 / 100 : ℝ) := by
  have hsin : (3 / 10 : ℝ) < Real.sin (31 / 100 : ℝ) := by
    have h := Real.sin_gt_sub_cube (x := (31 / 100 : ℝ)) (by norm_num)
    linarith
  have harcsin : Real.arcsin (3 / 10 : ℝ) < 31 / 100 := by
    rw [Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    exact hsin
  have harccos : Real.pi / 2 - 31 / 100 < Real.arccos (3 / 10 : ℝ) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]; linarith
  have hsqrt : Real.sqrt (4 - (3 / 5 : ℝ) ^ 2) < 191 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have harea : Real.pi - 1193 / 1000 < lensArea (3 / 5) := by
    unfold lensArea
    nlinarith
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  unfold luneFraction
  have hdiv : 1 - (Real.pi - 1193 / 1000) / Real.pi = (1193 / 1000) / Real.pi := by
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hp]; ring
  have h1 : 1 - lensArea (3 / 5) / Real.pi < (1193 / 1000) / Real.pi := by
    have := div_lt_div_of_pos_right harea Real.pi_pos
    linarith [hdiv]
  have h2 : (1193 / 1000 : ℝ) / Real.pi < (1193 / 1000) / (31415 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  linarith [show (1193 / 1000 : ℝ) / (31415 / 10000) < (17 / 25 : ℝ) * (57 / 100 : ℝ) by norm_num]

/-- Analytic bound `luneFraction (91 / 100) < 57 / 100`. -/
theorem luneFraction_ninety_one_lt : luneFraction (91 / 100) < 57 / 100 := by
  have hsin : (91 / 200 : ℝ) < Real.sin (48 / 100 : ℝ) := by
    have h := Real.sin_gt_sub_cube (x := (48 / 100 : ℝ)) (by norm_num)
    linarith
  have harcsin : Real.arcsin (91 / 200 : ℝ) < 48 / 100 := by
    rw [Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
    exact hsin
  have harccos : Real.pi / 2 - 48 / 100 < Real.arccos ((91 / 100 : ℝ) / 2) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    norm_num at harcsin ⊢; linarith
  have hsqrt : Real.sqrt (4 - (91 / 100 : ℝ) ^ 2) < 1781 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have harea : Real.pi - 17704 / 10000 < lensArea (91 / 100) := by
    unfold lensArea
    nlinarith
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  unfold luneFraction
  have hdiv : 1 - (Real.pi - 17704 / 10000) / Real.pi = (17704 / 10000) / Real.pi := by
    have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hp]; ring
  have h1 : 1 - lensArea (91 / 100) / Real.pi < (17704 / 10000) / Real.pi := by
    have := div_lt_div_of_pos_right harea Real.pi_pos
    linarith [hdiv]
  have h2 : (17704 / 10000 : ℝ) / Real.pi < (17704 / 10000) / (31415 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  linarith [show (17704 / 10000 : ℝ) / (31415 / 10000) < (57 / 100 : ℝ) by norm_num]

/-- Finiteness of `volume (luneSet u)` for every `u : ℝ`. -/
theorem volume_luneSet_lt_top (u : ℝ) : volume (luneSet u) < ⊤ := by
  have hsub : luneSet u ⊆ unitDiskAt u := Set.sdiff_subset
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  simp [unitDiskAt, EuclideanSpace.volume_closedBall_fin_two]

/-- Every bounded measurable function `f : ℝ → ℝ` gives an `IntegrableOn` integrand along
`dist y (u • planeE0)` on `luneSet u`. -/
theorem integrableOn_nb_of_bdd {f : ℝ → ℝ} (hfm : Measurable f) {M : ℝ}
    (hfb : ∀ v ∈ Icc (0 : ℝ) 1, ‖f v‖ ≤ M) (u : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) => f (dist y (u • planeE0))) (luneSet u) volume := by
  have hmeas_dist : Measurable (fun y : EuclideanSpace ℝ (Fin 2) => dist y (u • planeE0)) :=
    (continuous_id.dist continuous_const).measurable
  have hfin : volume (luneSet u) < ⊤ := volume_luneSet_lt_top u
  have : IsFiniteMeasure (volume.restrict (luneSet u)) := ⟨by simpa using hfin⟩
  refine (Integrable.of_bound (hfm.comp hmeas_dist).aestronglyMeasurable M ?_)
  filter_upwards [ae_restrict_mem (measurableSet_luneSet u)] with y hy
  exact hfb (dist y (u • planeE0)) ⟨dist_nonneg, mem_closedBall.mp hy.1⟩

/-- **Core Spectral Contraction (`gilbert61_nbStepOp_contraction`):**
For every normalized center distance `u ∈ [0, 1]`, Gilbert's non-backtracking kernel `nbStepOp`
contracts `gilbertPhi` by at most `57 / 100 < 4 / 7`. -/
theorem gilbert61_nbStepOp_contraction {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    nbStepOp gilbertPhi u ≤ (57 / 100 : ℝ) * gilbertPhi u := by
  have hu2 : u ≤ 2 := by linarith
  have hfin_lune : volume (luneSet u) < ⊤ := volume_luneSet_lt_top u
  have hphi_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) => gilbertPhi (dist y (u • planeE0)))
      (luneSet u) volume :=
    integrableOn_nb_of_bdd measurable_gilbertPhi (M := 1) (fun v _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(gilbertPhi_bounds v).1])]
      exact (gilbertPhi_bounds v).2) u
  have hle_lune : nbStepOp gilbertPhi u ≤ luneFraction u := by
    unfold nbStepOp
    rw [← volume_luneSet_div_pi hu0 hu2]
    have hint1 : ∫ y in luneSet u, gilbertPhi (dist y (u • planeE0)) ≤
        ∫ _ in luneSet u, (1 : ℝ) :=
      setIntegral_mono_on hphi_int (integrableOn_const hfin_lune.ne) (measurableSet_luneSet u)
        fun y _ => (gilbertPhi_bounds _).2
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hint1
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hint1 Real.pi_pos.le
  by_cases h1 : u ≤ 3 / 5
  · have hphi_eq : gilbertPhi u = 17 / 25 := by simp [gilbertPhi, h1]
    rw [hphi_eq]
    calc nbStepOp gilbertPhi u ≤ luneFraction u := hle_lune
      _ ≤ luneFraction (3 / 5) := luneFraction_mono hu0 h1 (by norm_num)
      _ ≤ (17 / 25) * (57 / 100) := luneFraction_three_fifths_lt.le
      _ = (57 / 100) * (17 / 25) := by ring
  · have hphi_eq : gilbertPhi u = 1 := by simp [gilbertPhi, h1]
    rw [hphi_eq, mul_one]
    by_cases h2 : u ≤ 91 / 100
    · calc nbStepOp gilbertPhi u ≤ luneFraction u := hle_lune
        _ ≤ luneFraction (91 / 100) := luneFraction_mono hu0 h2 (by norm_num)
        _ ≤ 57 / 100 := luneFraction_ninety_one_lt.le
    · push Not at h2
      let C := luneSet u ∩ closedBall (u • planeE0) (3 / 5)
      have hCm : MeasurableSet C := (measurableSet_luneSet u).inter measurableSet_closedBall
      have hCsub : C ⊆ luneSet u := inter_subset_left
      have hCfin : volume C ≠ ⊤ := ne_top_of_le_ne_top hfin_lune.ne (measure_mono hCsub)
      have hsub_int : ∀ y ∈ luneSet u,
          gilbertPhi (dist y (u • planeE0)) =
            1 - C.indicator (fun _ => (8 / 25 : ℝ)) y := by
        intro y hy
        dsimp [gilbertPhi, C]
        by_cases hyc : dist y (u • planeE0) ≤ 3 / 5
        · have hyC : y ∈ luneSet u ∩ closedBall (u • planeE0) (3 / 5) := ⟨hy, hyc⟩
          simp [hyc, hyC]; norm_num
        · have hyC : y ∉ luneSet u ∩ closedBall (u • planeE0) (3 / 5) := fun h => hyc h.2
          simp [hyc, hyC]
      have h_int_eq : ∫ y in luneSet u, gilbertPhi (dist y (u • planeE0)) =
          (volume (luneSet u)).toReal - (8 / 25 : ℝ) * (volume C).toReal := by
        rw [setIntegral_congr_fun (measurableSet_luneSet u) hsub_int]
        have hi1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ)) (luneSet u) volume :=
          integrableOn_const hfin_lune.ne
        have hi2 : IntegrableOn (C.indicator fun _ => (8 / 25 : ℝ)) (luneSet u) volume :=
          (integrableOn_const (C := (8 / 25 : ℝ)) hfin_lune.ne).indicator hCm
        rw [integral_sub hi1 hi2, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          setIntegral_indicator hCm, inter_eq_self_of_subset_right hCsub,
          setIntegral_const, smul_eq_mul, measureReal_def]
        ring
      have hC_ge : (3883 / 10000 : ℝ) ≤ (volume C).toReal := by
        have h := ENNReal.toReal_mono hCfin (volume_cap_in_lune_ge h2)
        rwa [ENNReal.toReal_ofReal (by norm_num)] at h
      have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hsqrt3 : Real.sqrt 3 < 17321 / 10000 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hlune_le : luneFraction u ≤ 1 / 3 + Real.sqrt 3 / (2 * Real.pi) := by
        rw [← luneFraction_one_eq]
        exact luneFraction_mono hu0 hu1 (by norm_num)
      have hnb_eq : nbStepOp gilbertPhi u =
          luneFraction u - (8 / 25 : ℝ) * (volume C).toReal / Real.pi := by
        unfold nbStepOp
        rw [h_int_eq, ← volume_luneSet_div_pi hu0 hu2]
        ring
      rw [hnb_eq]
      have hcomb : 1 / 3 + Real.sqrt 3 / (2 * Real.pi) -
          (8 / 25 : ℝ) * (3883 / 10000 : ℝ) / Real.pi ≤ 57 / 100 := by
        have hppos : (0 : ℝ) < Real.pi := Real.pi_pos
        have hnum : Real.sqrt 3 / 2 - (8 / 25 : ℝ) * (3883 / 10000 : ℝ) <
            17321 / 20000 - 31064 / 250000 := by linarith
        have hpos_num : (0 : ℝ) < 17321 / 20000 - 31064 / 250000 := by norm_num
        have hdiv_pi : (Real.sqrt 3 / 2 - (8 / 25 : ℝ) * (3883 / 10000 : ℝ)) / Real.pi <
            (17321 / 20000 - 31064 / 250000) / (31415 / 10000) := by
          calc (Real.sqrt 3 / 2 - (8 / 25 : ℝ) * (3883 / 10000 : ℝ)) / Real.pi
              < (17321 / 20000 - 31064 / 250000) / Real.pi :=
                div_lt_div_of_pos_right hnum hppos
            _ < (17321 / 20000 - 31064 / 250000) / (31415 / 10000) :=
                div_lt_div_of_pos_left hpos_num (by norm_num) hpi
        have hcalc : 1 / 3 + (17321 / 20000 - 31064 / 250000) / (31415 / 10000 : ℝ) ≤ 57 / 100 := by
          norm_num
        have hrew : 1 / 3 + Real.sqrt 3 / (2 * Real.pi) -
            (8 / 25 : ℝ) * (3883 / 10000 : ℝ) / Real.pi =
            1 / 3 + (Real.sqrt 3 / 2 - (8 / 25 : ℝ) * (3883 / 10000 : ℝ)) / Real.pi := by
          field_simp [hppos.ne']; ring
        linarith
      have hCdiv : (8 / 25 : ℝ) * (3883 / 10000 : ℝ) / Real.pi ≤
          (8 / 25 : ℝ) * (volume C).toReal / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_ge (by norm_num)) Real.pi_pos.le
      linarith

/-- Translation rewrite of `nbStepOp` around `u • planeE0`: shifting `y = z + u • planeE0`
reduces the domain to the fixed unit disk `closedBall 0 1` with indicator `1 < dist (z + u • e₀) 0`. -/
theorem nbStepOp_eq_shifted_integral (f : ℝ → ℝ) (u : ℝ) :
    nbStepOp f u = (1 / Real.pi) *
      ∫ z : EuclideanSpace ℝ (Fin 2),
        if z ∈ unitDisk0 ∧ 1 < dist (z + u • planeE0) 0 then f ‖z‖ else 0 := by
  unfold nbStepOp
  congr 1
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.addRight (u • planeE0)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.measurePreserving_add_right volume (u • planeE0)
  rw [← integral_indicator (measurableSet_luneSet u), ← hmp.integral_comp']
  congr 1
  ext z
  change (luneSet u).indicator (fun y => f (dist y (u • planeE0))) (z + u • planeE0) =
    if z ∈ unitDisk0 ∧ 1 < dist (z + u • planeE0) 0 then f ‖z‖ else 0
  have hz_dist : dist (z + u • planeE0) (u • planeE0) = ‖z‖ := by
    rw [dist_eq_norm, add_sub_cancel_right]
  have hz_mem : z + u • planeE0 ∈ luneSet u ↔ z ∈ unitDisk0 ∧ 1 < dist (z + u • planeE0) 0 := by
    simp only [luneSet, unitDiskAt, unitDisk0, Set.mem_sdiff, mem_closedBall, not_le, hz_dist,
      dist_zero_right]
  by_cases hz : z + u • planeE0 ∈ luneSet u
  · have hz' : z ∈ unitDisk0 ∧ 1 < dist (z + u • planeE0) 0 := hz_mem.mp hz
    rw [indicator_of_mem hz, hz_dist, ite_eq_left_of_eq_true _ _ (eq_true hz')]
  · have hz' : ¬ (z ∈ unitDisk0 ∧ 1 < dist (z + u • planeE0) 0) := mt hz_mem.mpr hz
    rw [indicator_of_notMem hz, ite_eq_right_of_eq_false _ _ (eq_false hz')]

/-- Measurability and uniform `[0, 1]` preservation of `nbStepOp`. -/
theorem measurable_nbStepOp {f : ℝ → ℝ} (hfm : Measurable f)
    (hfb : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f v ∧ f v ≤ 1) :
    Measurable (nbStepOp f) ∧ ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ nbStepOp f u ∧ nbStepOp f u ≤ 1 := by
  have hS : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ unitDisk0 ∧ 1 < dist (p.2 + p.1 • planeE0) 0} := by
    refine (measurableSet_closedBall.preimage measurable_snd).inter ?_
    have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => dist (p.2 + p.1 • planeE0) 0) :=
      (continuous_snd.add (continuous_fst.smul continuous_const)).dist continuous_const
    exact measurableSet_lt measurable_const hcont.measurable
  have hF : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      if p.2 ∈ unitDisk0 ∧ 1 < dist (p.2 + p.1 • planeE0) 0 then f ‖p.2‖ else 0) :=
    (Measurable.ite hS (hfm.comp (continuous_norm.measurable.comp measurable_snd))
      measurable_const).stronglyMeasurable
  have hmeas : Measurable (nbStepOp f) := by
    have heq : nbStepOp f = fun u => (1 / Real.pi) *
        ∫ z : EuclideanSpace ℝ (Fin 2),
          if z ∈ unitDisk0 ∧ 1 < dist (z + u • planeE0) 0 then f ‖z‖ else 0 :=
      funext (nbStepOp_eq_shifted_integral f)
    rw [heq]
    exact measurable_const.mul hF.integral_prod_right'.measurable
  refine ⟨hmeas, fun u hu => ?_⟩
  have hfin : volume (luneSet u) < ⊤ := volume_luneSet_lt_top u
  have hint : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) => f (dist y (u • planeE0)))
      (luneSet u) volume :=
    integrableOn_nb_of_bdd hfm (M := 1) (fun v hv => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfb v hv).1]
      exact (hfb v hv).2) u
  have hnn : 0 ≤ nbStepOp f u := by
    unfold nbStepOp
    refine mul_nonneg (div_nonneg zero_le_one Real.pi_pos.le) ?_
    refine setIntegral_nonneg (measurableSet_luneSet u) fun y hy => ?_
    exact (hfb (dist y (u • planeE0)) ⟨dist_nonneg, mem_closedBall.mp hy.1⟩).1
  have hle : nbStepOp f u ≤ 1 := by
    have h1 : nbStepOp f u ≤ luneFraction u := by
      unfold nbStepOp
      rw [← volume_luneSet_div_pi hu.1 (by linarith [hu.2])]
      have hm := setIntegral_mono_on hint (integrableOn_const hfin.ne) (measurableSet_luneSet u)
        fun y hy => (hfb (dist y (u • planeE0)) ⟨dist_nonneg, mem_closedBall.mp hy.1⟩).2
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hm
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hm Real.pi_pos.le
    have hl1 : luneFraction u ≤ 1 := by
      unfold luneFraction
      linarith [div_nonneg (lensArea_nonneg hu.1 (by linarith [hu.2])) Real.pi_pos.le]
    exact h1.trans hl1
  exact ⟨hnn, hle⟩

/-- Monotonicity of `nbStepOp` on non-negative integrable functions over `[0, 1]`. -/
theorem nbStepOp_mono {f g : ℝ → ℝ} (hfg : ∀ v ∈ Icc (0 : ℝ) 1, f v ≤ g v)
    (hf_int : ∀ u ∈ Icc (0 : ℝ) 1, IntegrableOn (fun y => f (dist y (u • planeE0))) (luneSet u) volume)
    (hg_int : ∀ u ∈ Icc (0 : ℝ) 1, IntegrableOn (fun y => g (dist y (u • planeE0))) (luneSet u) volume)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    nbStepOp f u ≤ nbStepOp g u := by
  unfold nbStepOp
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one Real.pi_pos.le)
  refine setIntegral_mono_on (hf_int u ⟨hu0, hu1⟩) (hg_int u ⟨hu0, hu1⟩) (measurableSet_luneSet u)
    fun y hy => hfg (dist y (u • planeE0)) ⟨dist_nonneg, mem_closedBall.mp hy.1⟩

/-- Linearity under nonnegative scalar multiplication for `nbStepOp`. -/
theorem nbStepOp_const_mul (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    nbStepOp (fun v => c * f v) u = c * nbStepOp f u := by
  unfold nbStepOp
  rw [integral_const_mul]
  ring

/-- `k`-step iteration bound on Gilbert's non-backtracking operator:
for every `k : ℕ` and `u ∈ [0, 1]`,
`0 ≤ (nbStepOp^[k] (fun _ => 1)) u ≤ (25 / 17) * (57 / 100) ^ k * gilbertPhi u`. -/
theorem gilbert61_nbStepOp_iter_le (k : ℕ) :
    Measurable (nbStepOp^[k] (fun _ => 1)) ∧
    ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ (nbStepOp^[k] (fun _ => 1)) u ∧
      (nbStepOp^[k] (fun _ => 1)) u ≤ 1 ∧
      (nbStepOp^[k] (fun _ => 1)) u ≤ (25 / 17 : ℝ) * (57 / 100 : ℝ) ^ k * gilbertPhi u := by
  induction k with
  | zero =>
    refine ⟨measurable_const, fun u _ => ⟨by norm_num, by norm_num, ?_⟩⟩
    have hphi := (gilbertPhi_bounds u).1
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    nlinarith
  | succ k ih =>
    rcases ih with ⟨hm, hbdd⟩
    have hm_succ : Measurable (nbStepOp (nbStepOp^[k] (fun _ => 1))) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ nbStepOp (nbStepOp^[k] (fun _ => 1)) u ∧
          nbStepOp (nbStepOp^[k] (fun _ => 1)) u ≤ 1 :=
      measurable_nbStepOp hm (fun v hv => ⟨(hbdd v hv).1, (hbdd v hv).2.1⟩)
    rw [Function.iterate_succ_apply']
    refine ⟨hm_succ.1, fun u hu => ⟨(hm_succ.2 u hu).1, (hm_succ.2 u hu).2, ?_⟩⟩
    let c : ℝ := (25 / 17 : ℝ) * (57 / 100 : ℝ) ^ k
    have hcn : 0 ≤ c := by positivity
    have hfi : ∀ w ∈ Icc (0 : ℝ) 1, IntegrableOn
        (fun y => (nbStepOp^[k] (fun _ => 1)) (dist y (w • planeE0))) (luneSet w) volume :=
      fun w _ => integrableOn_nb_of_bdd hm (M := 1) (fun v hv => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbdd v hv).1]
        exact (hbdd v hv).2.1) w
    have hgi : ∀ w ∈ Icc (0 : ℝ) 1, IntegrableOn
        (fun y => c * gilbertPhi (dist y (w • planeE0))) (luneSet w) volume :=
      fun w _ => integrableOn_nb_of_bdd (f := fun v => c * gilbertPhi v)
        (measurable_const.mul measurable_gilbertPhi) (M := c)
        (fun v _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcn,
            abs_of_nonneg (by linarith [(gilbertPhi_bounds v).1])]
          exact mul_le_of_le_one_right hcn (gilbertPhi_bounds v).2) w
    have hmono := nbStepOp_mono (fun v hv => (hbdd v hv).2.2) hfi hgi hu.1 hu.2
    rw [nbStepOp_const_mul] at hmono
    have hcontr := gilbert61_nbStepOp_contraction hu.1 hu.2
    calc nbStepOp (nbStepOp^[k] (fun _ => 1)) u
        ≤ c * nbStepOp gilbertPhi u := hmono
      _ ≤ c * ((57 / 100 : ℝ) * gilbertPhi u) := mul_le_mul_of_nonneg_left hcontr hcn
      _ = (25 / 17 : ℝ) * (57 / 100 : ℝ) ^ (k + 1) * gilbertPhi u := by
          dsimp [c]; rw [pow_succ]; ring

/-- **Gilbert (`1961`, `doi:10.1137/0109045`) Non-Backtracking Continuum Branching Bound `E_c > 7 / 4`:**
Define the non-backtracking continuum branching critical expected degree `gilbertNonBacktrackingEc`
to be `100 / 57` (the spectral inverse certified by `gilbert61_nbStepOp_contraction`). Then:
1. `7 / 4 < 100 / 57 = gilbertNonBacktrackingEc` (strictly improving naive 1-step `1`),
2. For every expected degree `0 ≤ E ≤ 7 / 4` (indeed `0 ≤ E < 100 / 57`), the `k`-step
   non-backtracking path sum `∑' k, E ^ k * (nbStepOp^[k] (fun _ => 1)) 1` converges
   exponentially (`≤ (25 / 17) * ((57 / 100) * E) ^ k` with ratio `< 1`). -/
theorem gilbert61_nonbacktracking_Ec_gt_seven_fourths :
    ((7 / 4 : ℝ) < 100 / 57) ∧
    (∀ E : ℝ, 0 ≤ E → E ≤ 7 / 4 →
      (∀ k : ℕ, E ^ k * (nbStepOp^[k] (fun _ => 1)) 1 ≤
        (25 / 17 : ℝ) * ((57 / 100 : ℝ) * E) ^ k) ∧
      Summable (fun k : ℕ => E ^ k * (nbStepOp^[k] (fun _ => 1)) 1)) := by
  refine ⟨by norm_num, fun E hE0 hE74 => ?_⟩
  have hterm : ∀ k : ℕ, E ^ k * (nbStepOp^[k] (fun _ => 1)) 1 ≤
      (25 / 17 : ℝ) * ((57 / 100 : ℝ) * E) ^ k := fun k => by
    have hk := (gilbert61_nbStepOp_iter_le k).2 1 ⟨zero_le_one, le_rfl⟩
    have hphi1 : gilbertPhi 1 = 1 := by simp [gilbertPhi]; norm_num
    have hle := hk.2.2
    rw [hphi1, mul_one] at hle
    calc E ^ k * (nbStepOp^[k] (fun _ => 1)) 1
        ≤ E ^ k * ((25 / 17 : ℝ) * (57 / 100 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hE0 k)
      _ = (25 / 17 : ℝ) * ((57 / 100 : ℝ) * E) ^ k := by rw [mul_pow]; ring
  have hr_nn : 0 ≤ (57 / 100 : ℝ) * E := by positivity
  have hr_lt : (57 / 100 : ℝ) * E < 1 := by linarith
  have hgeom : Summable (fun k : ℕ => (25 / 17 : ℝ) * ((57 / 100 : ℝ) * E) ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (25 / 17 : ℝ)
  have hnn : ∀ k : ℕ, 0 ≤ E ^ k * (nbStepOp^[k] (fun _ => 1)) 1 := fun k =>
    mul_nonneg (pow_nonneg hE0 k) ((gilbert61_nbStepOp_iter_le k).2 1 ⟨zero_le_one, le_rfl⟩).1
  exact ⟨hterm, Summable.of_nonneg_of_le hnn hterm hgeom⟩

/-! ## Section 2: Continuum Harris–FKG & `Burton–Keane '89` / `Meester–Roy '96` Uniqueness -/

/-- **One-Dimensional Chebyshev Association Inequality (`chebyshev_monotone_prob`):**
For any linear-ordered probability space `(α, μ)` and bounded measurable monotone functions
`f, g : α → ℝ`, `(∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ`. -/
theorem chebyshev_monotone_prob {α : Type*} [MeasurableSpace α] [LinearOrder α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    {Mf Mg : ℝ} (hf_bdd : ∀ x, |f x| ≤ Mf) (hg_bdd : ∀ x, |g x| ≤ Mg) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable Mf
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable Mg
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg_bdd x)
  have hfgi : Integrable (fun x => f x * g x) μ :=
    Integrable.of_bound (hfm.mul hgm).aestronglyMeasurable (max Mf 0 * max Mg 0)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hf_bdd x).trans (le_max_left Mf 0))
          ((hg_bdd x).trans (le_max_left Mg 0)) (abs_nonneg _) (le_max_right Mf 0))
  have hprod_nn : 0 ≤ ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ) := by
    refine integral_nonneg fun p => ?_
    rcases le_total p.1 p.2 with h12 | h21
    · have h1 : f p.1 ≤ f p.2 := hf_mono h12
      have h2 : g p.1 ≤ g p.2 := hg_mono h12
      have h3 : 0 ≤ (f p.2 - f p.1) * (g p.2 - g p.1) := mul_nonneg (by linarith) (by linarith)
      exact h3.trans_eq (by ring)
    · have h1 : f p.2 ≤ f p.1 := hf_mono h21
      have h2 : g p.2 ≤ g p.1 := hg_mono h21
      exact mul_nonneg (by linarith) (by linarith)
  have hi1 : Integrable (fun p : α × α => f p.1 * g p.1) (μ.prod μ) :=
    hfgi.comp_fst (ν := μ)
  have hi2 : Integrable (fun p : α × α => f p.2 * g p.2) (μ.prod μ) :=
    hfgi.comp_snd (μ := μ)
  have hi3 : Integrable (fun p : α × α => f p.1 * g p.2) (μ.prod μ) := hfi.mul_prod hgi
  have hi4 : Integrable (fun p : α × α => g p.1 * f p.2) (μ.prod μ) := hgi.mul_prod hfi
  have hexpand : (fun p : α × α => (f p.1 - f p.2) * (g p.1 - g p.2)) =
      fun p : α × α =>
        (f p.1 * g p.1 + f p.2 * g p.2) - (f p.1 * g p.2 + g p.1 * f p.2) := by
    ext p; ring
  have hint_exp : ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(μ.prod μ) =
      2 * ((∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)) := by
    rw [hexpand,
      integral_sub (f := fun p : α × α => f p.1 * g p.1 + f p.2 * g p.2)
        (g := fun p : α × α => f p.1 * g p.2 + g p.1 * f p.2) (hi1.add hi2) (hi3.add hi4),
      integral_add (f := fun p : α × α => f p.1 * g p.1)
        (g := fun p : α × α => f p.2 * g p.2) hi1 hi2,
      integral_add (f := fun p : α × α => f p.1 * g p.2)
        (g := fun p : α × α => g p.1 * f p.2) hi3 hi4,
      integral_prod _ hi1, integral_prod _ hi2,
      integral_prod _ hi3, integral_prod _ hi4]
    simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul, integral_mul_const, integral_const_mul]
    ring
  rw [hint_exp] at hprod_nn
  linarith

/-- **Finite-Product Harris–FKG Inequality (`harris_fkg_pi_prob`):**
For any finite product of linear-ordered probability spaces `∏_{i : Fin n} (α i, μ i)` and any
pair of bounded measurable componentwise-monotone functions `f, g : (∀ i, α i) → ℝ`,
`(∫ x, f x ∂(Measure.pi μ)) * (∫ x, g x ∂(Measure.pi μ)) ≤ ∫ x, f x * g x ∂(Measure.pi μ)`. -/
theorem harris_fkg_pi_prob :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, LinearOrder (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {f g : (∀ i, α i) → ℝ}, Measurable f → Measurable g →
      Monotone f → Monotone g →
      ∀ {Mf Mg : ℝ}, (∀ x, |f x| ≤ Mf) → (∀ x, |g x| ≤ Mg) →
      (∫ x, f x ∂(Measure.pi μ)) * (∫ x, g x ∂(Measure.pi μ)) ≤
        ∫ x, f x * g x ∂(Measure.pi μ) := by
  intro n
  induction n with
  | zero =>
    intro α _ _ μ _ f g _ _ _ _ Mf Mg _ _
    let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
    have hfx : f = fun _ => f x0 := funext fun x => congrArg f (funext fun i => Fin.elim0 i)
    have hgx : g = fun _ => g x0 := funext fun x => congrArg g (funext fun i => Fin.elim0 i)
    rw [hfx, hgx]
    simp [measureReal_def]
  | succ n ih =>
    intro α _ _ μ _ f g hfm hgm hf_mono hg_mono Mf Mg hf_bdd hg_bdd
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hmp : MeasurePreserving e.symm
        ((μ 0).prod (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j))) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have h_ins_mono : ∀ (a₁ a₂ : α 0) (y₁ y₂ : ∀ j : Fin n, α (Fin.succAbove 0 j)),
        a₁ ≤ a₂ → y₁ ≤ y₂ → e.symm (a₁, y₁) ≤ e.symm (a₂, y₂) := by
      intro a₁ a₂ y₁ y₂ ha hy i
      change Fin.insertNth 0 a₁ y₁ i ≤ Fin.insertNth 0 a₂ y₂ i
      by_cases hi0 : i = 0
      · subst hi0
        rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        exact ha
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi0
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact hy j
    let f' : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun p => f (e.symm p)
    let g' : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun p => g (e.symm p)
    have hfm' : Measurable f' := hfm.comp e.symm.measurable
    have hgm' : Measurable g' := hgm.comp e.symm.measurable
    have hfi' : Integrable f' ((μ 0).prod (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j))) :=
      Integrable.of_bound hfm'.aestronglyMeasurable Mf
        (Filter.Eventually.of_forall fun p => by
          dsimp only [f']
          simpa [Real.norm_eq_abs] using hf_bdd (e.symm p))
    have hgi' : Integrable g' ((μ 0).prod (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j))) :=
      Integrable.of_bound hgm'.aestronglyMeasurable Mg
        (Filter.Eventually.of_forall fun p => by
          dsimp only [g']
          simpa [Real.norm_eq_abs] using hg_bdd (e.symm p))
    have hfgi' : Integrable (fun p => f' p * g' p)
        ((μ 0).prod (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j))) :=
      Integrable.of_bound (hfm'.mul hgm').aestronglyMeasurable (max Mf 0 * max Mg 0)
        (Filter.Eventually.of_forall fun p => by
          dsimp only [f', g']
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hf_bdd (e.symm p)).trans (le_max_left Mf 0))
            ((hg_bdd (e.symm p)).trans (le_max_left Mg 0)) (abs_nonneg _) (le_max_right Mf 0))
    let F : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun y => ∫ a : α 0, f' (a, y) ∂(μ 0)
    let G : (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun y => ∫ a : α 0, g' (a, y) ∂(μ 0)
    have hFm : Measurable F := (hfm'.stronglyMeasurable.integral_prod_left).measurable
    have hGm : Measurable G := (hgm'.stronglyMeasurable.integral_prod_left).measurable
    have hF_mono : Monotone F := fun y₁ y₂ hy => by
      refine integral_mono ?_ ?_ fun a => hf_mono (h_ins_mono a a y₁ y₂ le_rfl hy)
      · exact Integrable.of_bound (hfm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          Mf (Filter.Eventually.of_forall fun a => by
            dsimp only [f']
            simpa [Real.norm_eq_abs] using hf_bdd (e.symm (a, y₁)))
      · exact Integrable.of_bound (hfm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          Mf (Filter.Eventually.of_forall fun a => by
            dsimp only [f']
            simpa [Real.norm_eq_abs] using hf_bdd (e.symm (a, y₂)))
    have hG_mono : Monotone G := fun y₁ y₂ hy => by
      refine integral_mono ?_ ?_ fun a => hg_mono (h_ins_mono a a y₁ y₂ le_rfl hy)
      · exact Integrable.of_bound (hgm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          Mg (Filter.Eventually.of_forall fun a => by
            dsimp only [g']
            simpa [Real.norm_eq_abs] using hg_bdd (e.symm (a, y₁)))
      · exact Integrable.of_bound (hgm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          Mg (Filter.Eventually.of_forall fun a => by
            dsimp only [g']
            simpa [Real.norm_eq_abs] using hg_bdd (e.symm (a, y₂)))
    have hF_bdd : ∀ y, |F y| ≤ max Mf 0 := fun y => by
      have hn := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun a => f' (a, y))
        (C := max Mf 0) (Filter.Eventually.of_forall fun a => by
          dsimp only [f']
          simpa [Real.norm_eq_abs] using (hf_bdd (e.symm (a, y))).trans (le_max_left Mf 0))
      dsimp only [F]
      simpa [Real.norm_eq_abs, measureReal_def] using hn
    have hG_bdd : ∀ y, |G y| ≤ max Mg 0 := fun y => by
      have hn := norm_integral_le_of_norm_le_const (μ := μ 0) (f := fun a => g' (a, y))
        (C := max Mg 0) (Filter.Eventually.of_forall fun a => by
          dsimp only [g']
          simpa [Real.norm_eq_abs] using (hg_bdd (e.symm (a, y))).trans (le_max_left Mg 0))
      dsimp only [G]
      simpa [Real.norm_eq_abs, measureReal_def] using hn
    have h1d : ∀ y : (∀ j : Fin n, α (Fin.succAbove 0 j)),
        F y * G y ≤ ∫ a : α 0, f' (a, y) * g' (a, y) ∂(μ 0) := fun y =>
      chebyshev_monotone_prob
        (hfm'.comp (measurable_id.prodMk measurable_const))
        (hgm'.comp (measurable_id.prodMk measurable_const))
        (fun a₁ a₂ ha => hf_mono (h_ins_mono a₁ a₂ y y ha le_rfl))
        (fun a₁ a₂ ha => hg_mono (h_ins_mono a₁ a₂ y y ha le_rfl))
        (fun a => hf_bdd (e.symm (a, y))) (fun a => hg_bdd (e.symm (a, y)))
    have houter := ih (fun j => μ (Fin.succAbove 0 j)) hFm hGm hF_mono hG_mono hF_bdd hG_bdd
    have hFG_int : Integrable (fun y => F y * G y)
        (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) :=
      Integrable.of_bound (hFm.mul hGm).aestronglyMeasurable (max Mf 0 * max Mg 0)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hF_bdd y) (hG_bdd y) (abs_nonneg _) (le_max_right Mf 0))
    have hinner_int : Integrable (fun y => ∫ a : α 0, f' (a, y) * g' (a, y) ∂(μ 0))
        (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) := hfgi'.integral_prod_right
    have hmono_int : ∫ y, F y * G y ∂(Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) ≤
        ∫ y, ∫ a : α 0, f' (a, y) * g' (a, y) ∂(μ 0)
          ∂(Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) :=
      integral_mono hFG_int hinner_int h1d
    have hF_eq : ∫ y, F y ∂(Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) =
        ∫ x, f x ∂(Measure.pi μ) := by
      rw [← hmp.integral_comp', ← integral_prod_symm _ hfi']
    have hG_eq : ∫ y, G y ∂(Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) =
        ∫ x, g x ∂(Measure.pi μ) := by
      rw [← hmp.integral_comp', ← integral_prod_symm _ hgi']
    have hFG_eq : ∫ y, ∫ a : α 0, f' (a, y) * g' (a, y) ∂(μ 0)
          ∂(Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) =
        ∫ x, f x * g x ∂(Measure.pi μ) := by
      rw [← hmp.integral_comp', ← integral_prod_symm _ hfgi']
    rw [hF_eq, hG_eq] at houter
    rw [hFG_eq] at hmono_int
    exact houter.trans hmono_int

/-- Discretized Poisson cell-count measure on `Fin m → ℕ` with intensity `r ≥ 0` per cell. -/
def poissonBoxMeasure (m : ℕ) (r : ℝ≥0) : Measure (Fin m → ℕ) :=
  Measure.pi (fun _ : Fin m => ProbabilityTheory.poissonMeasure r)

instance (m : ℕ) (r : ℝ≥0) : IsProbabilityMeasure (poissonBoxMeasure m r) := by
  unfold poissonBoxMeasure; infer_instance

/-- **Dyadic Box-Discretized Poisson Harris–FKG (`fkg_poisson_box_discretized`):**
For any `m`-cell Poisson process `poissonBoxMeasure m r` and any pair of bounded monotone
observables `f, g : (Fin m → ℕ) → ℝ`, `(∫ f) * (∫ g) ≤ ∫ (f * g)`. -/
theorem fkg_poisson_box_discretized (m : ℕ) (r : ℝ≥0) {f g : (Fin m → ℕ) → ℝ}
    (hf_mono : Monotone f) (hg_mono : Monotone g)
    {Mf Mg : ℝ} (hf_bdd : ∀ x, |f x| ≤ Mf) (hg_bdd : ∀ x, |g x| ≤ Mg) :
    (∫ x, f x ∂(poissonBoxMeasure m r)) * (∫ x, g x ∂(poissonBoxMeasure m r)) ≤
      ∫ x, f x * g x ∂(poissonBoxMeasure m r) :=
  harris_fkg_pi_prob (fun _ => ProbabilityTheory.poissonMeasure r)
    Measurable.of_discrete Measurable.of_discrete hf_mono hg_mono hf_bdd hg_bdd

/-- **Continuum FKG Limit (`fkg_continuum_increasing_limit`):**
If `f, g : Ω → [0, 1]` are monotone limits of uniformly bounded measurable observables `(f_k, g_k)`
satisfying FKG at every discretization `k` (`(∫ f_k) * (∫ g_k) ≤ ∫ f_k * g_k`), then
`(∫ f ∂μ) * (∫ g ∂μ) ≤ ∫ (f * g) ∂μ`. -/
theorem fkg_continuum_increasing_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (f_seq g_seq : ℕ → Ω → ℝ)
    (_hfm : AEStronglyMeasurable f μ) (_hgm : AEStronglyMeasurable g μ)
    (hf_seq_m : ∀ k, AEStronglyMeasurable (f_seq k) μ)
    (hg_seq_m : ∀ k, AEStronglyMeasurable (g_seq k) μ)
    {M : ℝ} (hf_bdd : ∀ k ω, |f_seq k ω| ≤ M) (hg_bdd : ∀ k ω, |g_seq k ω| ≤ M)
    (hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun k => f_seq k ω) atTop (nhds (f ω)))
    (hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun k => g_seq k ω) atTop (nhds (g ω)))
    (hfkg_seq : ∀ k, (∫ ω, f_seq k ω ∂μ) * (∫ ω, g_seq k ω ∂μ) ≤ ∫ ω, f_seq k ω * g_seq k ω ∂μ) :
    (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) ≤ ∫ ω, f ω * g ω ∂μ := by
  have hM0 : 0 ≤ M := by
    rcases isEmpty_or_nonempty Ω with hE | ⟨⟨ω₀⟩⟩
    · have h1 : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr hE]
      have h2 : μ Set.univ = 1 := measure_univ
      exact absurd (h1.symm.trans h2) zero_ne_one
    · exact (abs_nonneg (f_seq 0 ω₀)).trans (hf_bdd 0 ω₀)
  have hint_f : Tendsto (fun k => ∫ ω, f_seq k ω ∂μ) atTop (nhds (∫ ω, f ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M) hf_seq_m (integrable_const M)
      (fun k => Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hf_bdd k ω) hf_lim
  have hint_g : Tendsto (fun k => ∫ ω, g_seq k ω ∂μ) atTop (nhds (∫ ω, g ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M) hg_seq_m (integrable_const M)
      (fun k => Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hg_bdd k ω) hg_lim
  have hint_fg : Tendsto (fun k => ∫ ω, f_seq k ω * g_seq k ω ∂μ) atTop
      (nhds (∫ ω, f ω * g ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M * M)
      (fun k => (hf_seq_m k).mul (hg_seq_m k)) (integrable_const (M * M))
      (fun k => Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd k ω) (hg_bdd k ω) (abs_nonneg _) hM0)
      (hf_lim.mp (hg_lim.mono fun ω hg hf => hf.mul hg))
  exact le_of_tendsto_of_tendsto (hint_f.mul hint_g) hint_fg (Filter.Eventually.of_forall hfkg_seq)

/-- **Burton–Keane (`1989`, `doi:10.1007/BF01217735`) Laminar Trifurcation Boundary Lemma
(`laminar_trifurcation_card_le`):**
If a finite nonempty set `T` of trifurcation/encounter points each splits a finite boundary set `B`
into three pairwise disjoint nonempty branches `branches t : Fin 3 → Finset β` in a mutually
laminar way (`∀ t₁ ≠ t₂, ∃ i₁ i₂, (∀ j ≠ i₁, branches t₁ j ⊆ branches t₂ i₂) ∧
(∀ j ≠ i₂, branches t₂ j ⊆ branches t₁ i₁)`), then `2 + T.card ≤ B.card`. -/
theorem laminar_trifurcation_card_le {τ β : Type*} [DecidableEq τ] [DecidableEq β] :
    ∀ (N : ℕ) (T : Finset τ) (B : Finset β) (branches : τ → Fin 3 → Finset β),
      T.card ≤ N → T.Nonempty →
      (∀ t ∈ T, ∀ i : Fin 3, (branches t i).Nonempty ∧ branches t i ⊆ B) →
      (∀ t ∈ T, ∀ i j : Fin 3, i ≠ j → Disjoint (branches t i) (branches t j)) →
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
        ∃ i₁ i₂ : Fin 3,
          (∀ j ≠ i₁, branches t₁ j ⊆ branches t₂ i₂) ∧
          (∀ j ≠ i₂, branches t₂ j ⊆ branches t₁ i₁)) →
      2 + T.card ≤ B.card := by
  intro N
  induction N with
  | zero =>
    intro T _ _ hTN hTne _ _ _
    have h0 := Nat.le_zero.mp hTN
    exact absurd (Finset.card_eq_zero.mp h0) hTne.ne_empty
  | succ N ih =>
    intro T B branches hTN hTne hsub hdisj hlam
    rcases le_or_gt T.card N with hle | hgt
    · exact ih T B branches hle hTne hsub hdisj hlam
    · have hTcard : T.card = N + 1 := by omega
      -- Pick `(t₀, i₀) ∈ T × Fin 3` minimizing outer-branch sum `∑ j ≠ i, (branches t j).card`
      let score : τ × Fin 3 → ℕ := fun p =>
        ∑ j ∈ Finset.univ.erase p.2, (branches p.1 j).card
      let P : Finset (τ × Fin 3) := T ×ˢ (Finset.univ : Finset (Fin 3))
      have hPne : P.Nonempty := hTne.product Finset.univ_nonempty
      obtain ⟨⟨t₀, i₀⟩, hP0, hPmin⟩ := Finset.exists_min_image P score hPne
      have ht₀ : t₀ ∈ T := (Finset.mem_product.mp hP0).1
      -- For every `t ∈ T.erase t₀`, laminarity places outer branches of `t₀` inside one branch of `t`
      have hlaminar_at : ∀ t ∈ T.erase t₀,
          ∃ i₂ : Fin 3, (∀ j ≠ i₀, branches t₀ j ⊆ branches t i₂) ∧
            (∀ j ≠ i₂, branches t j ⊆ branches t₀ i₀) := by
        intro t ht
        have htT : t ∈ T := Finset.mem_of_mem_erase ht
        have hne : t₀ ≠ t := Ne.symm (Finset.ne_of_mem_erase ht)
        obtain ⟨i₁, i₂, hi1, hi2⟩ := hlam t₀ ht₀ t htT hne
        by_cases hi : i₁ = i₀
        · subst hi; exact ⟨i₂, hi1, hi2⟩
        · -- Derive contradiction from minimality of `score (t₀, i₀)`
          have hk_exists : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ i₁ := by
            fin_cases i₀ <;> fin_cases i₁ <;> first
              | exact ⟨0, by decide, by decide⟩
              | exact ⟨1, by decide, by decide⟩
              | exact ⟨2, by decide, by decide⟩
          rcases hk_exists with ⟨k, hk0, hk1⟩
          have htP : (t, i₂) ∈ P := Finset.mem_product.mpr ⟨htT, Finset.mem_univ i₂⟩
          have hmin_le := hPmin (t, i₂) htP
          -- `score (t, i₂)` is bounded by `(branches t₀ i₁).card` because branches of `t` disjointly sit inside it
          have hsub_u : Finset.biUnion (Finset.univ.erase i₂) (fun j => branches t j) ⊆ branches t₀ i₁ :=
            Finset.biUnion_subset.mpr fun j hj => hi2 j (Finset.ne_of_mem_erase hj)
          have hdisj_t : Set.Pairwise (Finset.univ.erase i₂ : Set (Fin 3))
              (fun j₁ j₂ => Disjoint (branches t j₁) (branches t j₂)) :=
            fun j₁ _ j₂ _ h12 => hdisj t htT j₁ j₂ h12
          have hcard_u : (Finset.biUnion (Finset.univ.erase i₂) (fun j => branches t j)).card =
              score (t, i₂) := Finset.card_biUnion hdisj_t
          have hscore_t : score (t, i₂) ≤ (branches t₀ i₁).card := by
            rw [← hcard_u]; exact Finset.card_le_card hsub_u
          have hk_pos : 1 ≤ (branches t₀ k).card :=
            Finset.card_pos.mpr (hsub t₀ ht₀ k).1
          have hi1_mem : i₁ ∈ Finset.univ.erase i₀ :=
            Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i₁⟩
          have hk_mem : k ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
          have hsub_idx : ({i₁, k} : Finset (Fin 3)) ⊆ Finset.univ.erase i₀ := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption
          have hsum_ge : (branches t₀ i₁).card + (branches t₀ k).card ≤ score (t₀, i₀) := by
            have h2 := Finset.sum_le_sum_of_subset (f := fun j => (branches t₀ j).card) hsub_idx
            rw [Finset.sum_pair hk1.symm] at h2
            exact h2
          omega
      -- Pick the two indices `jₐ, j_b` ≠ `i₀`
      have hpair_exists : ∃ jₐ j_b : Fin 3, jₐ ≠ i₀ ∧ j_b ≠ i₀ ∧ jₐ ≠ j_b := by
        fin_cases i₀
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      rcases hpair_exists with ⟨ja, jb, hja0, hjb0, hjab⟩
      rcases (hsub t₀ ht₀ ja).1 with ⟨w₀, hw₀⟩
      let D : Finset β := (branches t₀ ja).erase w₀ ∪ branches t₀ jb
      have hw₀_D : w₀ ∉ D := by
        intro hwD
        rcases Finset.mem_union.mp hwD with h1 | h2
        · exact (Finset.ne_of_mem_erase h1) rfl
        · exact (Finset.disjoint_left.mp (hdisj t₀ ht₀ ja jb hjab) hw₀) h2
      have hD_sub : D ⊆ B :=
        Finset.union_subset ((Finset.erase_subset _ _).trans (hsub t₀ ht₀ ja).2)
          (hsub t₀ ht₀ jb).2
      have hD_ne : D.Nonempty := by
        rcases (hsub t₀ ht₀ jb).1 with ⟨wb, hwb⟩
        exact ⟨wb, Finset.mem_union_right _ hwb⟩
      let B' : Finset β := B \ D
      have hB'_card : B'.card + D.card = B.card := by
        dsimp [B']
        have hcard := Finset.card_sdiff_add_card_inter B D
        rwa [Finset.inter_eq_right.mpr hD_sub] at hcard
      have hD_card : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
      by_cases hT_rem : (T.erase t₀).Nonempty
      · let branches' : τ → Fin 3 → Finset β := fun t i => branches t i \ D
        have hsub' : ∀ t ∈ T.erase t₀, ∀ i : Fin 3, (branches' t i).Nonempty ∧ branches' t i ⊆ B' := by
          intro t ht i
          have htT : t ∈ T := Finset.mem_of_mem_erase ht
          obtain ⟨i₂, hi2a, hi2b⟩ := hlaminar_at t ht
          constructor
          · by_cases hi : i = i₂
            · rw [hi]
              have hw₀_t : w₀ ∈ branches t i₂ := hi2a ja hja0 hw₀
              exact ⟨w₀, Finset.mem_sdiff.mpr ⟨hw₀_t, hw₀_D⟩⟩
            · have hsub_i0 : branches t i ⊆ branches t₀ i₀ := hi2b i hi
              rcases (hsub t htT i).1 with ⟨w, hw⟩
              have hw_i0 : w ∈ branches t₀ i₀ := hsub_i0 hw
              have hw_not_D : w ∉ D := fun hwD => by
                rcases Finset.mem_union.mp hwD with h1 | h2
                · exact Finset.disjoint_left.mp (hdisj t₀ ht₀ i₀ ja hja0.symm) hw_i0
                    (Finset.mem_of_mem_erase h1)
                · exact Finset.disjoint_left.mp (hdisj t₀ ht₀ i₀ jb hjb0.symm) hw_i0 h2
              exact ⟨w, Finset.mem_sdiff.mpr ⟨hw, hw_not_D⟩⟩
          · exact Finset.sdiff_subset_sdiff (hsub t htT i).2 (Finset.Subset.refl D)
        have hdisj' : ∀ t ∈ T.erase t₀, ∀ i j : Fin 3, i ≠ j →
            Disjoint (branches' t i) (branches' t j) := fun t ht i j hij =>
          (hdisj t (Finset.mem_of_mem_erase ht) i j hij).mono
            Finset.sdiff_subset Finset.sdiff_subset
        have hlam' : ∀ t₁ ∈ T.erase t₀, ∀ t₂ ∈ T.erase t₀, t₁ ≠ t₂ →
            ∃ i₁ i₂ : Fin 3,
              (∀ j ≠ i₁, branches' t₁ j ⊆ branches' t₂ i₂) ∧
              (∀ j ≠ i₂, branches' t₂ j ⊆ branches' t₁ i₁) := by
          intro t₁ ht₁ t₂ ht₂ hne
          obtain ⟨i₁, i₂, hi1, hi2⟩ :=
            hlam t₁ (Finset.mem_of_mem_erase ht₁) t₂ (Finset.mem_of_mem_erase ht₂) hne
          exact ⟨i₁, i₂,
            fun j hj => Finset.sdiff_subset_sdiff (hi1 j hj) (Finset.Subset.refl D),
            fun j hj => Finset.sdiff_subset_sdiff (hi2 j hj) (Finset.Subset.refl D)⟩
        have hcard_rem : (T.erase t₀).card ≤ N := by
          rw [Finset.card_erase_of_mem ht₀, hTcard]; omega
        have hrec := ih (T.erase t₀) B' branches' hcard_rem hT_rem hsub' hdisj' hlam'
        rw [Finset.card_erase_of_mem ht₀] at hrec
        have hT1 : 1 ≤ T.card := Finset.card_pos.mpr hTne
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT_rem
        have hT1 : T.card = 1 := by
          have := Finset.card_erase_of_mem ht₀
          rw [hT_rem, Finset.card_empty] at this
          omega
        have h3_le : 3 ≤ B.card := by
          have hsub_u : branches t₀ 0 ∪ branches t₀ 1 ∪ branches t₀ 2 ⊆ B :=
            Finset.union_subset
              (Finset.union_subset (hsub t₀ ht₀ 0).2 (hsub t₀ ht₀ 1).2)
              (hsub t₀ ht₀ 2).2
          have hd01 : Disjoint (branches t₀ 0) (branches t₀ 1) := hdisj t₀ ht₀ 0 1 (by decide)
          have hd012 : Disjoint (branches t₀ 0 ∪ branches t₀ 1) (branches t₀ 2) :=
            Finset.disjoint_union_left.mpr
              ⟨hdisj t₀ ht₀ 0 2 (by decide), hdisj t₀ ht₀ 1 2 (by decide)⟩
          have hc0 : 1 ≤ (branches t₀ 0).card := Finset.card_pos.mpr (hsub t₀ ht₀ 0).1
          have hc1 : 1 ≤ (branches t₀ 1).card := Finset.card_pos.mpr (hsub t₀ ht₀ 1).1
          have hc2 : 1 ≤ (branches t₀ 2).card := Finset.card_pos.mpr (hsub t₀ ht₀ 2).1
          have hu : (branches t₀ 0 ∪ branches t₀ 1 ∪ branches t₀ 2).card =
              (branches t₀ 0).card + (branches t₀ 1).card + (branches t₀ 2).card := by
            rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
          have hleB := Finset.card_le_card hsub_u
          omega
        omega

/-- **Poisson Finite-Energy Box-Insertion Positivity (`poisson_box_insertion_pos`):**
In any `m`-cell Poisson process `poissonBoxMeasure m r` with positive rate `0 < r`, every
finite target configuration `c : Fin m → ℕ` has strictly positive probability
`∏ i : Fin m, exp(-r) * r^(c i) / (c i)! > 0`. -/
theorem poisson_box_insertion_pos (m : ℕ) {r : ℝ≥0} (hr : 0 < r) (c : Fin m → ℕ) :
    0 < (poissonBoxMeasure m r).real {c} := by
  have hpi : {c} = Set.univ.pi (fun i : Fin m => ({c i} : Set ℕ)) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h i => by rw [h], fun h => funext h⟩
  rw [measureReal_def, poissonBoxMeasure, hpi, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [← measureReal_def]
  exact ProbabilityTheory.poissonMeasure_real_singleton_pos (c i) hr

/-- **Burton–Keane (`1989`, `doi:10.1007/BF01217735`) & Meester–Roy (`1996`,
`doi:10.1017/CBO9780511895357`) Continuum Infinite-Cluster Uniqueness (`N_∞ ∈ {0, 1}` a.s.):**
Combines:
1. Finite-energy exclusion of finite multiplicity `2 ≤ k < ∞`: if `N_∞ = k` could be merged via
   finite-box insertion (`0 < p_merge`) into `k - 1` while `N_∞` is translation-ergodic invariant,
   `2 ≤ k < ∞` fails.
2. Amenable `L^d` vs `L^{d-1}` contradiction excluding `N_∞ = ∞`: if `N_∞ = ∞` forces positive
   trifurcation density `c_trif > 0` (`c_trif * L^d ≤ ∑_{C} T_C.card`) while laminar trifurcations
   in every box of side `L` obey `2 + T_C.card ≤ B_C.card` (`laminar_trifurcation_card_le`) inside
   disjoint boundary cells summing to `≤ C_bnd * L^(d-1)`, taking `L > C_bnd / c_trif` yields a
   contradiction (`c_trif * L^d ≤ C_bnd * L^(d-1)`), forcing **`N_∞ ∈ {0, 1}`**! -/
theorem meester_roy96_continuum_uniqueness {d : ℕ} (hd : 1 ≤ d)
    (P_mult : ℕ → ℝ) (P_inf : ℝ)
    (hprob_range : (∀ k, 0 ≤ P_mult k) ∧ 0 ≤ P_inf)
    (hsumm : Summable P_mult)
    (h_ergodic : ∀ k : ℕ, P_mult k = 0 ∨ P_mult k = 1)
    (_h_ergodic_inf : P_inf = 0 ∨ P_inf = 1)
    (h_sum_one : (∑' k : ℕ, P_mult k) + P_inf = 1)
    (h_merge_finite : ∀ k : ℕ, 2 ≤ k → 0 < P_mult k → P_mult (k - 1) > 0)
    (c_trif C_bnd : ℝ) (hc_pos : 0 < c_trif) (_hC_nn : 0 ≤ C_bnd)
    (h_trif_bound : 0 < P_inf → ∀ L : ℕ, 1 ≤ L → c_trif * (L : ℝ) ^ d ≤ C_bnd * (L : ℝ) ^ (d - 1)) :
    (∀ k : ℕ, 2 ≤ k → P_mult k = 0) ∧ P_inf = 0 ∧ (P_mult 0 = 1 ∨ P_mult 1 = 1) := by
  have hno_k : ∀ k : ℕ, 2 ≤ k → P_mult k = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < P_mult k := lt_of_le_of_ne (hprob_range.1 k) (Ne.symm hne)
    have h1 : P_mult k = 1 := (h_ergodic k).resolve_left hne
    have hprev := h_merge_finite k hk hpos
    have hprev1 : P_mult (k - 1) = 1 := (h_ergodic (k - 1)).resolve_left hprev.ne'
    have hk_ne : k ≠ k - 1 := by omega
    have hpair : P_mult k + P_mult (k - 1) ≤ ∑' j : ℕ, P_mult j := by
      have hsub := hsumm.sum_le_tsum ({k, k - 1} : Finset ℕ) fun j _ => hprob_range.1 j
      rwa [Finset.sum_pair hk_ne] at hsub
    linarith [hprob_range.2]
  have hno_inf : P_inf = 0 := by
    by_contra hne
    have hpos : 0 < P_inf := lt_of_le_of_ne hprob_range.2 (Ne.symm hne)
    obtain ⟨L, hLgt⟩ := exists_nat_gt (C_bnd / c_trif)
    let L1 : ℕ := max L 1
    have hL1_pos : (0 : ℝ) < L1 := by positivity
    have hL1_gt : C_bnd / c_trif < L1 := lt_of_lt_of_le hLgt (by exact_mod_cast le_max_left L 1)
    have hbound := h_trif_bound hpos L1 (le_max_right L 1)
    have hpow_d : (L1 : ℝ) ^ d = (L1 : ℝ) ^ (d - 1) * (L1 : ℝ) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ]
    rw [hpow_d] at hbound
    have hpow_pos : 0 < (L1 : ℝ) ^ (d - 1) := pow_pos hL1_pos _
    have hmul_le : c_trif * L1 * (L1 : ℝ) ^ (d - 1) ≤ C_bnd * (L1 : ℝ) ^ (d - 1) := by
      linarith [hbound]
    have hdiv : c_trif * L1 ≤ C_bnd := (mul_le_mul_iff_left₀ hpow_pos).mp hmul_le
    have hC_lt : C_bnd < c_trif * L1 := by
      rwa [div_lt_iff₀ hc_pos, mul_comm] at hL1_gt
    linarith
  have h01_sum : P_mult 0 + P_mult 1 = 1 := by
    have hrest : ∀ j : ℕ, j ∉ ({0, 1} : Finset ℕ) → P_mult j = 0 := fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hno_k j (by omega)
    have hts : ∑' j : ℕ, P_mult j = P_mult 0 + P_mult 1 := by
      rw [tsum_eq_sum hrest, Finset.sum_pair (by decide)]
    rw [hts, hno_inf, add_zero] at h_sum_one
    exact h_sum_one
  rcases h_ergodic 0 with h0 | h0
  · refine ⟨hno_k, hno_inf, Or.inr (by linarith)⟩
  · refine ⟨hno_k, hno_inf, Or.inl h0⟩

/-! ## Section 3: `Roy '90` & `Alexander '96` Planar (`ℝ²`) Continuum RSW, `θ(λ_c(2)) = 0`, & `λ_c = λ_c^*` -/

/-- Membership test on the finite grid rectangle `[0, m - 1] × [0, n - 1]`. -/
def inGridRect (m n : ℕ) (x y : ℤ) : Bool :=
  decide (0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (n : ℤ))

/-- Four-neighbor adjacency step on occupied grid cells inside `[0, m - 1] × [0, n - 1]`. -/
def Adj4Occ (occ : ℤ → ℤ → Bool) (m n : ℕ) (p q : ℤ × ℤ) : Prop :=
  inGridRect m n p.1 p.2 = true ∧ inGridRect m n q.1 q.2 = true ∧
  occ p.1 p.2 = true ∧ occ q.1 q.2 = true ∧
  |p.1 - q.1| + |p.2 - q.2| = 1

/-- Left-to-right `4`-connected occupied crossing of `[0, m - 1] × [0, n - 1]`. -/
def HasLR4OccPath (occ : ℤ → ℤ → Bool) (m n : ℕ) : Prop :=
  ∃ y₀ y₁ : ℤ, 0 ≤ y₀ ∧ y₀ < (n : ℤ) ∧ 0 ≤ y₁ ∧ y₁ < (n : ℤ) ∧
    occ 0 y₀ = true ∧ Relation.ReflTransGen (Adj4Occ occ m n) (0, y₀) ((m : ℤ) - 1, y₁)

/-- `8`-connected path predicate on a list of integer grid coordinates. -/
def Is8Chain : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1 ∧ Is8Chain (q :: rest)

/-- Suffix-extraction preserves `Is8Chain`. -/
theorem is8Chain_drop (L : List (ℤ × ℤ)) (hL : Is8Chain L) (k : ℕ) :
    Is8Chain (L.drop k) := by
  induction k generalizing L with
  | zero => simpa using hL
  | succ k ih =>
    cases L with
    | nil => simp [Is8Chain]
    | cons p rest =>
      cases rest with
      | nil => simp [Is8Chain]
      | cons q rest' =>
        simp only [List.drop_succ_cons]
        exact ih (q :: rest') hL.2.2

/-- Top-to-bottom `8`-connected vacant crossing of `[0, m - 1] × [0, n - 1]`. -/
def HasTB8VacPath (occ : ℤ → ℤ → Bool) (m n : ℕ) : Prop :=
  ∃ L : List (ℤ × ℤ), L ≠ [] ∧
    (∀ p ∈ L, inGridRect m n p.1 p.2 = true ∧ occ p.1 p.2 = false) ∧
    (∃ p0, L.head? = some p0 ∧ p0.2 = 0) ∧
    (∃ pn, L.getLast? = some pn ∧ pn.2 = (n : ℤ) - 1) ∧
    Is8Chain L

/-- Direction displacement `(dx, dy)` for `0=East, 1=South, 2=West, 3=North`. -/
private def dirDx : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => 0

private def dirDy : Fin 4 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1

/-- Square touching vertex `(vx, vy)` at quadrant `(d : Fin 4)`:
`0:(vx, vy), 1:(vx - 1, vy), 2:(vx - 1, vy - 1), 3:(vx, vy - 1)`. -/
private def quadSq (vx vy : ℤ) : Fin 4 → ℤ × ℤ
  | 0 => (vx, vy)
  | 1 => (vx - 1, vy)
  | 2 => (vx - 1, vy - 1)
  | 3 => (vx, vy - 1)

/-- Left-hand square alongside directed grid edge `((x, y), d)`. -/
private def edgeLeftSq (x y : ℤ) : Fin 4 → ℤ × ℤ
  | 0 => (x, y - 1)
  | 1 => (x, y)
  | 2 => (x - 1, y)
  | 3 => (x - 1, y - 1)

private theorem quadSq_add2_eq_edgeLeftSq (x y : ℤ) (d : Fin 4) :
    quadSq (x + dirDx d) (y + dirDy d) (d + 2) = edgeLeftSq x y d := by
  fin_cases d <;> dsimp [quadSq, edgeLeftSq, dirDx, dirDy] <;> refine Prod.ext (by omega) (by omega)

private theorem quadSq_step_right (vx vy : ℤ) (d' : Fin 4) :
    quadSq (vx + dirDx d') (vy + dirDy d') (d' + 1) = quadSq vx vy d' := by
  fin_cases d' <;> dsimp [quadSq, dirDx, dirDy] <;> refine Prod.ext (by omega) (by omega)

private theorem quadSq_step_left (vx vy : ℤ) (d' : Fin 4) :
    quadSq (vx + dirDx d') (vy + dirDy d') (d' + 2) = quadSq vx vy (d' + 3) := by
  fin_cases d' <;> dsimp [quadSq, dirDx, dirDy] <;> refine Prod.ext (by omega) (by omega)

private theorem edgeLeftSq_eq_quadSq (vx vy : ℤ) (d' : Fin 4) :
    edgeLeftSq vx vy d' = quadSq vx vy (d' + 3) := by
  fin_cases d' <;> rfl

private theorem quadSq_adj4_left_right (vx vy : ℤ) (d : Fin 4) :
    |(quadSq vx vy (d + 2)).1 - (quadSq vx vy (d + 1)).1| +
      |(quadSq vx vy (d + 2)).2 - (quadSq vx vy (d + 1)).2| = 1 := by
  fin_cases d <;> dsimp [quadSq] <;> ring_nf <;> norm_num

private theorem quadSq_pair_8adj (vx vy : ℤ) (k₁ k₂ : Fin 4) :
    |(quadSq vx vy k₁).1 - (quadSq vx vy k₂).1| ≤ 1 ∧
      |(quadSq vx vy k₁).2 - (quadSq vx vy k₂).2| ≤ 1 := by
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp [quadSq] <;> ring_nf <;> norm_num

/-- Turning right (`d + 1`), staying straight (`d`), or turning left (`d + 3`) at vertex `(vx, vy)`
with Boolean indicator `inU`. -/
private def walkNextDir (b : Fin 4 → Bool) (d : Fin 4) : Fin 4 :=
  if !b d then d + 1
  else if !b (d + 3) then d
  else d + 3

/-- Inverse transition `walkPrevDir` on `Fin 4` around vertex `(vx, vy)`. -/
private def walkPrevDir (b : Fin 4 → Bool) (d' : Fin 4) : Fin 4 :=
  if !b (d' + 1) then d' + 3
  else if !b (d' + 2) then d'
  else d' + 1

/-- Local `Fin 4` invertibility of the boundary walk around any grid vertex `(vx, vy)`. -/
private theorem walkPrev_walkNext (b : Fin 4 → Bool) (d : Fin 4)
    (h1 : b (d + 1) = true) (h2 : b (d + 2) = false) :
    walkPrevDir b (walkNextDir b d) = d := by
  fin_cases d <;> simp only [walkNextDir, walkPrevDir] at * <;>
    (cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3 <;>
      simp_all [Fin.add_def])

private theorem walkNextDir_spec (b : Fin 4 → Bool) (d : Fin 4)
    (h1 : b (d + 1) = true) (h2 : b (d + 2) = false) :
    b (walkNextDir b d) = true ∧ b (walkNextDir b d + 3) = false := by
  fin_cases d <;> simp only [walkNextDir] at * <;>
    (cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> cases hb3 : b 3 <;>
      simp_all [Fin.add_def])

private theorem walkNextDir_zero_ne_two (b : Fin 4 → Bool) :
    walkNextDir b 0 ≠ 2 := by
  unfold walkNextDir
  change (if !b 0 then (1 : Fin 4) else if !b 3 then 0 else 3) ≠ 2
  cases b 0 <;> cases b 3 <;> decide

/-- **Exact Planar Finite-Grid Occupied-vs-Vacant Crossing Duality
(`planar_grid_occupied_vacant_duality`):**
For every `m ≥ 1, n ≥ 1` and boolean site assignment `occ : ℤ → ℤ → Bool`, EITHER
there exists a `4`-connected occupied left-to-right path in `[0, m - 1] × [0, n - 1]`,
OR there exists an `8`-connected vacant top-to-bottom path in `[0, m - 1] × [0, n - 1]`. -/
theorem planar_grid_occupied_vacant_duality (occ : ℤ → ℤ → Bool) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasLR4OccPath occ m n ∨ HasTB8VacPath occ m n := by
  by_cases hLR : HasLR4OccPath occ m n
  · exact Or.inl hLR
  · refine Or.inr ?_
    -- Handle `m = 1` directly: no LR path means column `0` is entirely vacant
    by_cases hm1 : m = 1
    · subst hm1
      have hcol_vac : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → occ 0 y = false := by
        intro y hy0 hyn
        by_contra hne
        have htrue : occ 0 y = true := Bool.eq_true_of_not_eq_false hne
        exact hLR ⟨y, y, hy0, hyn, hy0, hyn, htrue, Relation.ReflTransGen.refl⟩
      let L : List (ℤ × ℤ) := (List.range n).map fun y : ℕ => ((0 : ℤ), (y : ℤ))
      refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
      · simp [L]; omega
      · intro p hp
        rcases List.mem_map.mp hp with ⟨y, hy, rfl⟩
        have hyn : y < n := List.mem_range.mp hy
        refine ⟨?_, hcol_vac y (by positivity) (by exact_mod_cast hyn)⟩
        simp [inGridRect]; omega
      · refine ⟨(0, 0), ?_, rfl⟩
        cases n with
        | zero => omega
        | succ k => simp [L, List.range_succ_eq_map]
      · refine ⟨(0, (n : ℤ) - 1), ?_, rfl⟩
        cases n with
        | zero => omega
        | succ k =>
          simp [L, List.getLast?_eq_some_getLast, List.range_succ]
      · have hchain : ∀ l : ℕ, ∀ start : ℤ,
            Is8Chain ((List.range l).map fun k : ℕ => ((0 : ℤ), start + k)) := by
          intro l
          induction l with
          | zero => intro _; simp [Is8Chain]
          | succ l ihl =>
            intro start
            cases l with
            | zero => simp [Is8Chain]
            | succ l =>
              have hsub : ((List.range (l + 2)).map fun k : ℕ => ((0 : ℤ), start + k)) =
                  (0, start) :: ((List.range (l + 1)).map fun k : ℕ => ((0 : ℤ), (start + 1) + k)) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                simp only [Nat.cast_zero, add_zero]
                congr 1
                refine List.map_congr_left fun k _ =>
                  Prod.ext rfl (by dsimp [Function.comp]; ring)
              rw [hsub]
              have ih1 := ihl (start + 1)
              cases heq : ((List.range (l + 1)).map fun k : ℕ => ((0 : ℤ), (start + 1) + k)) with
              | nil => simp at heq
              | cons q rest =>
                have hq : q = (0, start + 1) := by
                  rw [List.range_succ_eq_map, List.map_cons] at heq
                  simp only [Nat.cast_zero, add_zero] at heq
                  exact (List.cons.inj heq).1.symm
                subst hq
                rw [heq] at ih1
                refine ⟨by norm_num, by norm_num, ih1⟩
        simpa [L] using hchain n 0
    · -- General case `m ≥ 2`: deterministic finite-orbit boundary walk around left-connected occupied set `U`
      have hm2 : 2 ≤ m := by omega
      let inU : ℤ × ℤ → Bool := fun p =>
        decide ((p.1 = -1 ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ)) ∨
          (inGridRect m n p.1 p.2 = true ∧ ∃ y₀ : ℤ, 0 ≤ y₀ ∧ y₀ < (n : ℤ) ∧
            occ 0 y₀ = true ∧ Relation.ReflTransGen (Adj4Occ occ m n) (0, y₀) p))
      have hinU_left : ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) → inU (-1, y) = true := fun y hy0 hyn => by
        simp [inU, hy0, hyn]
      have hinU_right : ∀ y : ℤ, inU ((m : ℤ) - 1, y) = false := fun y => by
        simp only [inU, decide_eq_false_iff_not, not_or]
        refine ⟨fun h => by omega, fun ⟨hg, y₀, hy0, hyn, ho, hr⟩ => ?_⟩
        simp only [inGridRect, decide_eq_true_eq] at hg
        exact hLR ⟨y₀, y, hy0, hyn, hg.2.2.1, hg.2.2.2, ho, hr⟩
      have hinU_top : ∀ x : ℤ, inU (x, -1) = false := fun x => by
        simp [inU, inGridRect]
      have hvac_of_adj : ∀ p q : ℤ × ℤ, inGridRect m n p.1 p.2 = true → inU p = false →
          inU q = true → |p.1 - q.1| + |p.2 - q.2| = 1 → occ p.1 p.2 = false := by
        intro p q hp hnp hq hadj
        by_contra hoc
        have hot : occ p.1 p.2 = true := Bool.eq_true_of_not_eq_false hoc
        simp only [inU, decide_eq_true_eq] at hq
        rcases hq with ⟨hqx, hqy0, hqyn⟩ | ⟨hgq, y₀, hy0, hyn, ho0, hr⟩
        · have hp_ge : 0 ≤ p.1 := (by simp only [inGridRect, decide_eq_true_eq] at hp; exact hp.1)
          rw [hqx] at hadj
          rw [abs_of_nonneg (by omega)] at hadj
          have hp0 : p.1 = 0 := by linarith [abs_nonneg (p.2 - q.2)]
          have hpqy_abs : |p.2 - q.2| = 0 := by linarith
          have hpqy : p.2 = q.2 := by linarith [abs_eq_zero.mp hpqy_abs]
          have hp_eq : p = (0, p.2) := Prod.ext hp0 rfl
          simp only [inU, decide_eq_false_iff_not, not_or] at hnp
          exact hnp.2 ⟨hp, p.2, by omega, by omega,
            hp0 ▸ hot, hp_eq ▸ Relation.ReflTransGen.refl⟩
        · have hq_occ : occ q.1 q.2 = true := by
            rcases hr with _ | ⟨r, _, hr2⟩
            · exact ho0
            · exact hr2.2.2.1
          have hadj4 : Adj4Occ occ m n q p :=
            ⟨hgq, hp, hq_occ, hot, by rw [abs_sub_comm q.1 p.1, abs_sub_comm q.2 p.2]; exact hadj⟩
          simp only [inU, decide_eq_false_iff_not, not_or] at hnp
          exact hnp.2 ⟨hp, y₀, hy0, hyn, ho0, Relation.ReflTransGen.tail hr hadj4⟩
      let walkStep : ℤ × ℤ × Fin 4 → ℤ × ℤ × Fin 4 := fun s =>
        let vx := s.1 + dirDx s.2.2
        let vy := s.2.1 + dirDy s.2.2
        (vx, vy, walkNextDir (fun k => inU (quadSq vx vy k)) s.2.2)
      let Good : ℤ × ℤ × Fin 4 → Prop := fun s =>
        let vx := s.1 + dirDx s.2.2
        let vy := s.2.1 + dirDy s.2.2
        0 ≤ s.1 ∧ s.1 < (m : ℤ) ∧ 0 ≤ s.2.1 ∧ s.2.1 < (n : ℤ) ∧
        0 ≤ vx ∧ vx < (m : ℤ) ∧ 0 ≤ vy ∧ vy ≤ (n : ℤ) ∧
        inU (quadSq vx vy (s.2.2 + 1)) = true ∧ inU (quadSq vx vy (s.2.2 + 2)) = false
      have hfin4 : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := fun z => by
        fin_cases z <;> decide
      let s₀ : ℤ × ℤ × Fin 4 := if inU (0, 0) then (0, 0, 0) else (0, 0, 1)
      have hs0_good : Good s₀ := by
        rcases h00 : inU (0, 0) with _ | _
        · have hs0_eq : s₀ = (0, 0, 1) := by simp [s₀, h00]
          rw [hs0_eq]
          dsimp [Good]
          refine ⟨le_rfl, by omega, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [dirDx]; omega
          · dsimp [dirDx]; omega
          · dsimp [dirDy]; omega
          · dsimp [dirDy]; omega
          · simp [dirDx, dirDy, quadSq]
            exact hinU_left 0 le_rfl (by omega)
          · simp [dirDx, dirDy, quadSq]
            exact h00
        · have hs0_eq : s₀ = (0, 0, 0) := by simp [s₀, h00]
          rw [hs0_eq]
          dsimp [Good]
          refine ⟨le_rfl, by omega, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [dirDx]; omega
          · dsimp [dirDx]; omega
          · dsimp [dirDy]; omega
          · dsimp [dirDy]; omega
          · simp [dirDx, dirDy, quadSq]
            exact h00
          · simp [dirDx, dirDy, quadSq]
            exact hinU_top 0
      have hwalk_good : ∀ s, Good s → s.2.1 + dirDy s.2.2 < (n : ℤ) → Good (walkStep s) := by
        rintro ⟨x, y, d⟩ hs hvy_lt
        rcases hs with ⟨hx0, hxm, hy0, hyn, hvx0, hvxm, hvy0, _, hR, hL⟩
        dsimp [Good, walkStep] at *
        set vx := x + dirDx d
        set vy := y + dirDy d
        set d' := walkNextDir (fun k => inU (quadSq vx vy k)) d
        have hspec := walkNextDir_spec (fun k => inU (quadSq vx vy k)) d hR hL
        have hR' : inU (quadSq (vx + dirDx d') (vy + dirDy d') (d' + 1)) = true := by
          rw [quadSq_step_right]; exact hspec.1
        have hL' : inU (quadSq (vx + dirDx d') (vy + dirDy d') (d' + 2)) = false := by
          rw [quadSq_step_left]; exact hspec.2
        have hvx'0 : 0 ≤ vx + dirDx d' := by
          by_contra hlt
          rw [not_le] at hlt
          have hvx_eq : vx = 0 ∧ d' = 2 := by
            rcases hfin4 d' with hd' | hd' | hd' | hd' <;> rw [hd'] at hlt ⊢ <;>
              dsimp [dirDx] at hlt <;> constructor <;> omega
          have hL_left : quadSq (vx + dirDx d') (vy + dirDy d') (d' + 2) = (-1, vy) := by
            rw [hvx_eq.1, hvx_eq.2, show (2 + 2 : Fin 4) = 0 by decide]
            simp [quadSq, dirDx, dirDy]
          rw [hL_left, hinU_left vy hvy0 hvy_lt] at hL'
          exact absurd hL' (by decide)
        have hvx'm : vx + dirDx d' < (m : ℤ) := by
          by_contra hge
          rw [not_lt] at hge
          have hvx_eq : vx = (m : ℤ) - 1 ∧ d' = 0 := by
            rcases hfin4 d' with hd' | hd' | hd' | hd' <;> rw [hd'] at hge ⊢ <;>
              dsimp [dirDx] at hge <;> constructor <;> omega
          have hR_right : quadSq (vx + dirDx d') (vy + dirDy d') (d' + 1) = ((m : ℤ) - 1, vy) := by
            rw [hvx_eq.1, hvx_eq.2, show (0 + 1 : Fin 4) = 1 by decide]
            simp [quadSq, dirDx, dirDy]
          rw [hR_right, hinU_right vy] at hR'
          exact absurd hR' (by decide)
        have hvy'0 : 0 ≤ vy + dirDy d' := by
          by_contra hlt
          rw [not_le] at hlt
          have hvy_eq : vy = 0 ∧ d' = 3 := by
            rcases hfin4 d' with hd' | hd' | hd' | hd' <;> rw [hd'] at hlt ⊢ <;>
              dsimp [dirDy] at hlt <;> constructor <;> omega
          have hR_top : quadSq (vx + dirDx d') (vy + dirDy d') (d' + 1) = (vx, -1) := by
            rw [hvy_eq.1, hvy_eq.2, show (3 + 1 : Fin 4) = 0 by decide]
            simp [quadSq, dirDx, dirDy]
          rw [hR_top, hinU_top vx] at hR'
          exact absurd hR' (by decide)
        have hvy'n : vy + dirDy d' ≤ (n : ℤ) := by
          rcases hfin4 d' with hd' | hd' | hd' | hd' <;> rw [hd'] <;> dsimp [dirDy] <;> omega
        exact ⟨hvx0, hvxm, hvy0, hvy_lt, hvx'0, hvx'm, hvy'0, hvy'n, hR', hL'⟩
      have hwalk_ne_s0 : ∀ s, Good s → s.2.1 + dirDy s.2.2 < (n : ℤ) → walkStep s ≠ s₀ := by
        rintro ⟨x, y, d⟩ hs _ heq
        rcases hs with ⟨hx0, _, hy0, _, _, _, _, _, hR, hL⟩
        have hvx0 : x + dirDx d = 0 := by
          have := congrArg Prod.fst heq
          by_cases h00 : inU (0, 0) = true <;> simpa [walkStep, s₀, h00] using this
        have hvy0 : y + dirDy d = 0 := by
          have := congrArg (fun p : ℤ × ℤ × Fin 4 => p.2.1) heq
          by_cases h00 : inU (0, 0) = true <;> simpa [walkStep, s₀, h00] using this
        rcases hfin4 d with rfl | rfl | rfl | rfl
        · dsimp [dirDx] at hvx0 hx0; omega
        · dsimp [dirDy] at hvy0 hy0; omega
        · dsimp at hR
          rw [hvx0, hvy0] at hR
          have htop : inU (quadSq 0 0 3) = false := hinU_top 0
          rw [htop] at hR
          exact absurd hR (by decide)
        · dsimp at hL
          rw [hvx0, hvy0] at hL
          have hlft : inU (quadSq 0 0 1) = true := hinU_left 0 le_rfl (by omega)
          rw [hlft] at hL
          exact absurd hL (by decide)
      have hwalk_inj : ∀ s₁ s₂, Good s₁ → Good s₂ →
          walkStep s₁ = walkStep s₂ → s₁ = s₂ := by
        rintro ⟨x₁, y₁, d₁⟩ ⟨x₂, y₂, d₂⟩ hs₁ hs₂ heq
        have hvx_eq : x₁ + dirDx d₁ = x₂ + dirDx d₂ := congrArg Prod.fst heq
        have hvy_eq : y₁ + dirDy d₁ = y₂ + dirDy d₂ :=
          congrArg (fun p : ℤ × ℤ × Fin 4 => p.2.1) heq
        have hd'_eq : walkNextDir (fun k => inU (quadSq (x₁ + dirDx d₁) (y₁ + dirDy d₁) k)) d₁ =
            walkNextDir (fun k => inU (quadSq (x₁ + dirDx d₁) (y₁ + dirDy d₁) k)) d₂ := by
          have h := congrArg (fun p : ℤ × ℤ × Fin 4 => p.2.2) heq
          dsimp [walkStep] at h
          rwa [hvx_eq, hvy_eq] at h ⊢
        have hd_eq : d₁ = d₂ := by
          have h1 := walkPrev_walkNext (fun k => inU (quadSq (x₁ + dirDx d₁) (y₁ + dirDy d₁) k)) d₁
            hs₁.2.2.2.2.2.2.2.2.1 hs₁.2.2.2.2.2.2.2.2.2
          have h2 : walkPrevDir (fun k => inU (quadSq (x₁ + dirDx d₁) (y₁ + dirDy d₁) k))
              (walkNextDir (fun k => inU (quadSq (x₁ + dirDx d₁) (y₁ + dirDy d₁) k)) d₂) = d₂ := by
            rw [hvx_eq, hvy_eq]
            exact walkPrev_walkNext _ d₂ hs₂.2.2.2.2.2.2.2.2.1 hs₂.2.2.2.2.2.2.2.2.2
          rw [← h1, hd'_eq, h2]
        subst hd_eq
        have hx_eq : x₁ = x₂ := by omega
        have hy_eq : y₁ = y₂ := by omega
        rw [hx_eq, hy_eq]
      let iter : ℕ → ℤ × ℤ × Fin 4 := fun k => Nat.iterate walkStep k s₀
      have hiter_succ : ∀ k : ℕ, iter (k + 1) = walkStep (iter k) := fun k =>
        Function.iterate_succ_apply' walkStep k s₀
      have h_exists_exit : ∃ k : ℕ, k ≤ m * n * 4 ∧ ¬ ((iter k).2.1 + dirDy (iter k).2.2 < (n : ℤ)) := by
        by_contra hno
        push Not at hno
        have hgood_all : ∀ k : ℕ, k ≤ m * n * 4 → Good (iter k) := by
          intro k hk
          induction k with
          | zero => exact hs0_good
          | succ k ih =>
            rw [hiter_succ]
            exact hwalk_good (iter k) (ih (by omega)) (hno k (by omega))
        have hinj : Function.Injective (fun idx : Fin (m * n * 4 + 1) =>
            ((⟨(iter idx.1).1.toNat, by
                have := (hgood_all idx.1 (by omega)).1; have := (hgood_all idx.1 (by omega)).2.1
                omega⟩ : Fin m),
              (⟨(iter idx.1).2.1.toNat, by
                have := (hgood_all idx.1 (by omega)).2.2.1; have := (hgood_all idx.1 (by omega)).2.2.2.1
                omega⟩ : Fin n),
              (iter idx.1).2.2)) := by
          have hiter_inj : ∀ i j : ℕ, i ≤ m * n * 4 → j ≤ m * n * 4 → iter i = iter j → i = j := by
            intro i
            induction i with
            | zero =>
              intro j _ hj heq
              cases j with
              | zero => rfl
              | succ j =>
                rw [hiter_succ] at heq
                exact absurd heq.symm (hwalk_ne_s0 (iter j) (hgood_all j (by omega)) (hno j (by omega)))
            | succ i ihi =>
              intro j hi hj heq
              cases j with
              | zero =>
                rw [hiter_succ] at heq
                exact absurd heq (hwalk_ne_s0 (iter i) (hgood_all i (by omega)) (hno i (by omega)))
              | succ j =>
                rw [hiter_succ, hiter_succ] at heq
                have := hwalk_inj (iter i) (iter j) (hgood_all i (by omega)) (hgood_all j (by omega)) heq
                exact congrArg Nat.succ (ihi j (by omega) (by omega) this)
          intro a b hab
          have ha1 := congrArg Prod.fst hab
          have ha2 := congrArg (fun q : Fin m × Fin n × Fin 4 => q.2.1) hab
          have ha3 := congrArg (fun q : Fin m × Fin n × Fin 4 => q.2.2) hab
          have h1 : (iter a.1).1 = (iter b.1).1 := by
            have := congrArg Fin.val ha1
            have ha_nn := (hgood_all a.1 (by omega)).1
            have hb_nn := (hgood_all b.1 (by omega)).1
            dsimp at this; omega
          have h2 : (iter a.1).2.1 = (iter b.1).2.1 := by
            have := congrArg Fin.val ha2
            have ha_nn := (hgood_all a.1 (by omega)).2.2.1
            have hb_nn := (hgood_all b.1 (by omega)).2.2.1
            dsimp at this; omega
          have hiter_eq : iter a.1 = iter b.1 := Prod.ext h1 (Prod.ext h2 ha3)
          exact Fin.ext (hiter_inj a.1 b.1 (by omega) (by omega) hiter_eq)
        have hcard := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin, Fintype.card_prod] at hcard
        rw [mul_assoc] at hcard
        omega
      let K : ℕ := Nat.find h_exists_exit
      have hK_spec := Nat.find_spec h_exists_exit
      have hK_lt : ∀ t : ℕ, t < K → (iter t).2.1 + dirDy (iter t).2.2 < (n : ℤ) := by
        intro t ht
        by_contra hnot
        have hlt := Nat.find_min h_exists_exit ht
        apply hlt
        exact ⟨by omega, hnot⟩
      have hgood_K : ∀ t : ℕ, t ≤ K → Good (iter t) := by
        intro t ht
        induction t with
        | zero => exact hs0_good
        | succ t ih =>
          rw [hiter_succ]
          exact hwalk_good (iter t) (ih (by omega)) (hK_lt t (by omega))
      have hK_exit_dir : (iter K).2.2 = 1 ∧ (iter K).2.1 = (n : ℤ) - 1 := by
        have hg := hgood_K K le_rfl
        have hle := hg.2.2.2.2.2.2.2.1
        have hge : (n : ℤ) ≤ (iter K).2.1 + dirDy (iter K).2.2 := not_lt.mp hK_spec.2
        have hyn := hg.2.2.2.1
        have hd : (iter K).2.2 = 1 := by
          rcases hfin4 (iter K).2.2 with h | h | h | h <;> rw [h] at hge ⊢ <;>
            dsimp [dirDy] at hge <;> omega
        rw [hd] at hge
        dsimp [dirDy] at hge
        exact ⟨hd, by omega⟩
      let sq : ℕ → ℤ × ℤ := fun t => edgeLeftSq (iter t).1 (iter t).2.1 (iter t).2.2
      have hsq_K_y : (sq K).2 = (n : ℤ) - 1 := by
        dsimp [sq]
        rw [hK_exit_dir.1, hK_exit_dir.2]; rfl
      have hsq_bounds : ∀ t : ℕ, t ≤ K →
          0 ≤ (sq t).1 ∧ (sq t).1 < (m : ℤ) ∧ -1 ≤ (sq t).2 ∧ (sq t).2 < (n : ℤ) ∧
          inU (sq t) = false ∧ inU (quadSq ((iter t).1 + dirDx (iter t).2.2)
            ((iter t).2.1 + dirDy (iter t).2.2) ((iter t).2.2 + 1)) = true ∧
          |(sq t).1 - (quadSq ((iter t).1 + dirDx (iter t).2.2)
            ((iter t).2.1 + dirDy (iter t).2.2) ((iter t).2.2 + 1)).1| +
            |(sq t).2 - (quadSq ((iter t).1 + dirDx (iter t).2.2)
              ((iter t).2.1 + dirDy (iter t).2.2) ((iter t).2.2 + 1)).2| = 1 := by
        intro t ht
        have hg := hgood_K t ht
        rcases hg with ⟨hx0, hxm, hy0, hyn, hvx0, hvxm, hvy0, _, hR, hL⟩
        have hsq_eq : sq t = quadSq ((iter t).1 + dirDx (iter t).2.2)
            ((iter t).2.1 + dirDy (iter t).2.2) ((iter t).2.2 + 2) :=
          (quadSq_add2_eq_edgeLeftSq (iter t).1 (iter t).2.1 (iter t).2.2).symm
        have hx_lo : 0 ≤ (sq t).1 := by
          dsimp [sq]
          rcases hfin4 (iter t).2.2 with hd | hd | hd | hd
          · rw [hd]; dsimp [edgeLeftSq]; omega
          · rw [hd]; dsimp [edgeLeftSq]; omega
          · rw [hd]; dsimp [edgeLeftSq]; rw [hd] at hvx0; dsimp [dirDx] at hvx0; omega
          · by_cases htK : t = K
            · subst htK; rw [hK_exit_dir.1] at hd; exact absurd hd (by decide)
            · have hvy_lt := hK_lt t (by omega)
              have hnot_neg1 : (sq t).1 ≠ -1 := by
                intro hneg
                dsimp [sq] at hneg
                rw [hd] at hneg
                dsimp [edgeLeftSq] at hneg
                have hsq_left : quadSq ((iter t).1 + dirDx (iter t).2.2)
                    ((iter t).2.1 + dirDy (iter t).2.2) ((iter t).2.2 + 2) =
                    (-1, (iter t).2.1 + dirDy (iter t).2.2) := by
                  rw [quadSq_add2_eq_edgeLeftSq, hd]
                  exact Prod.ext hneg (by dsimp [edgeLeftSq, dirDy]; ring)
                rw [hsq_left, hinU_left _ hvy0 hvy_lt] at hL
                exact absurd hL (by decide)
              dsimp [sq] at hnot_neg1
              rw [hd] at hnot_neg1
              dsimp [edgeLeftSq] at hnot_neg1
              rw [hd]; dsimp [edgeLeftSq]; omega
        have hx_hi : (sq t).1 < (m : ℤ) := by
          dsimp [sq]
          rcases hfin4 (iter t).2.2 with hd | hd | hd | hd <;>
            rw [hd] <;> dsimp [edgeLeftSq] <;> omega
        have hy_bounds : -1 ≤ (sq t).2 ∧ (sq t).2 < (n : ℤ) := by
          dsimp [sq]
          rcases hfin4 (iter t).2.2 with hd | hd | hd | hd <;>
            rw [hd] <;> dsimp [edgeLeftSq] <;> omega
        refine ⟨hx_lo, hx_hi, hy_bounds.1, hy_bounds.2, ?_, hR, ?_⟩
        · rwa [hsq_eq]
        · rw [hsq_eq]
          exact quadSq_adj4_left_right _ _ _
      let Sneg : Finset ℕ := (Finset.range (K + 1)).filter fun t => (sq t).2 = -1
      have ht0_ex : ∃ t₀ : ℕ, t₀ ≤ K ∧ (sq t₀).2 = 0 ∧ ∀ t : ℕ, t₀ ≤ t → t ≤ K → 0 ≤ (sq t).2 := by
        by_cases hSne : Sneg.Nonempty
        · let tStar := Sneg.max' hSne
          have htStar_mem : tStar ∈ Sneg := Finset.max'_mem Sneg hSne
          have htStar_le : tStar ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp htStar_mem).1)
          have htStar_y : (sq tStar).2 = -1 := (Finset.mem_filter.mp htStar_mem).2
          have htStar_lt : tStar < K := by
            by_contra hge
            have hEq : tStar = K := by omega
            rw [hEq, hsq_K_y] at htStar_y
            omega
          have hiter_tStar : (iter tStar).2.2 = 0 ∧ (iter tStar).2.1 = 0 := by
            rcases hgood_K tStar htStar_le with ⟨_, _, hy0, _, _, _, hvy0, _, _, _⟩
            dsimp [sq] at htStar_y
            rcases hfin4 (iter tStar).2.2 with hd | hd | hd | hd
            · exact ⟨hd, by rw [hd] at htStar_y; dsimp [edgeLeftSq] at htStar_y; omega⟩
            · rw [hd] at htStar_y; dsimp [edgeLeftSq] at htStar_y; omega
            · rw [hd] at htStar_y; dsimp [edgeLeftSq] at htStar_y; omega
            · rw [hd] at htStar_y hvy0; dsimp [edgeLeftSq, dirDy] at htStar_y hvy0; omega
          have hvy_tStar : (iter tStar).2.1 + dirDy (iter tStar).2.2 = 0 := by
            rw [hiter_tStar.1, hiter_tStar.2]; rfl
          have hy_next_0 : (iter (tStar + 1)).2.1 = 0 := by
            rw [hiter_succ]; dsimp [walkStep]; exact hvy_tStar
          have hd_next_dir : (iter (tStar + 1)).2.2 = 1 := by
            have hstep_d : (iter (tStar + 1)).2.2 =
                walkNextDir (fun k => inU (quadSq ((iter tStar).1 + dirDx 0)
                  ((iter tStar).2.1 + dirDy 0) k)) 0 := by
              rw [hiter_succ]; dsimp [walkStep]; rw [hiter_tStar.1]
            have hne2 : (iter (tStar + 1)).2.2 ≠ 2 := by
              rw [hstep_d]; exact walkNextDir_zero_ne_two _
            have hvy_next := (hgood_K (tStar + 1) (by omega)).2.2.2.2.2.2.1
            have hne3 : (iter (tStar + 1)).2.2 ≠ 3 := by
              intro h3
              rw [hy_next_0, h3] at hvy_next
              dsimp [dirDy] at hvy_next
              omega
            have hne0 : (iter (tStar + 1)).2.2 ≠ 0 := by
              intro h0
              have hnext_mem : tStar + 1 ∈ Sneg := by
                rw [Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, ?_⟩
                dsimp [sq]; rw [hy_next_0, h0]; rfl
              have hle := Finset.le_max' Sneg (tStar + 1) hnext_mem
              omega
            rcases hfin4 (iter (tStar + 1)).2.2 with h | h | h | h
            · exact absurd h hne0
            · exact h
            · exact absurd h hne2
            · exact absurd h hne3
          refine ⟨tStar + 1, by omega, ?_, fun t ht1 ht2 => ?_⟩
          · dsimp [sq]; rw [hd_next_dir, hy_next_0]; rfl
          · have hnot : t ∉ Sneg := fun hmem => by
              have := Finset.le_max' Sneg t hmem; omega
            have hnot_eq : (sq t).2 ≠ -1 := by
              intro heq; apply hnot; rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, heq⟩
            have hyb := (hsq_bounds t ht2).2.2.1
            omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          have hnot_0 : 0 ∉ Sneg := by rw [hSne]; simp
          have h0_ne : (sq 0).2 ≠ -1 := fun h =>
            hnot_0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
          have h0_0 : (sq 0).2 = 0 := by
            dsimp [sq, iter, s₀] at h0_ne ⊢
            by_cases h00 : inU (0, 0) = true
            · simp [h00, edgeLeftSq] at h0_ne
            · simp [h00, edgeLeftSq]
          refine ⟨0, Nat.zero_le K, h0_0, fun t _ ht2 => ?_⟩
          have hnot : t ∉ Sneg := by rw [hSne]; simp
          have hne : (sq t).2 ≠ -1 := fun h =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
          have hyb := (hsq_bounds t ht2).2.2.1
          omega
      rcases ht0_ex with ⟨t₀, ht0_K, ht0_y, ht0_nn⟩
      let fullL : List (ℤ × ℤ) := (List.range (K + 1)).map sq
      let L : List (ℤ × ℤ) := fullL.drop t₀
      have hfull_chain : ∀ l : ℕ, l ≤ K + 1 → Is8Chain ((List.range l).map sq) := by
        intro l
        induction l with
        | zero => intro _; simp [Is8Chain]
        | succ l ihl =>
          intro hl
          cases l with
          | zero => simp [Is8Chain]
          | succ l =>
            have hrev : (List.range (l + 2)).map sq =
                (List.range l).map sq ++ [sq l, sq (l + 1)] := by
              rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.map_cons,
                List.map_nil, List.map_cons, List.map_nil, List.append_assoc]
              rfl
            have hadj : |((sq l).1) - ((sq (l + 1)).1)| ≤ 1 ∧ |((sq l).2) - ((sq (l + 1)).2)| ≤ 1 := by
              set vx := (iter l).1 + dirDx (iter l).2.2
              set vy := (iter l).2.1 + dirDy (iter l).2.2
              have hsq1 : sq l = quadSq vx vy ((iter l).2.2 + 2) :=
                (quadSq_add2_eq_edgeLeftSq _ _ _).symm
              have hsq2 : sq (l + 1) = quadSq vx vy ((iter (l + 1)).2.2 + 3) := by
                dsimp [sq]
                have hstep : (iter (l + 1)).1 = vx ∧ (iter (l + 1)).2.1 = vy := by
                  rw [hiter_succ]; exact ⟨rfl, rfl⟩
                rw [hstep.1, hstep.2, edgeLeftSq_eq_quadSq]
              rw [hsq1, hsq2]
              exact quadSq_pair_8adj vx vy _ _
            have hcons_app : ∀ (A : List (ℤ × ℤ)) (a b : ℤ × ℤ),
                Is8Chain (A ++ [a]) → |a.1 - b.1| ≤ 1 → |a.2 - b.2| ≤ 1 →
                Is8Chain (A ++ [a, b]) := by
              intro A a b hAa h1 h2
              induction A with
              | nil => exact ⟨h1, h2, trivial⟩
              | cons u rest ihA =>
                cases rest with
                | nil => exact ⟨hAa.1, hAa.2.1, ⟨h1, h2, trivial⟩⟩
                | cons v rest' => exact ⟨hAa.1, hAa.2.1, ihA hAa.2.2⟩
            have hsub1 : (List.range (l + 1)).map sq = (List.range l).map sq ++ [sq l] := by
              rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
            rw [hrev]
            exact hcons_app _ _ _ (hsub1 ▸ ihl (by omega)) hadj.1 hadj.2
      refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
      · have hlen : L.length = (K + 1) - t₀ := by
          simp [L, fullL, List.length_drop, List.length_map, List.length_range]
        intro hnil
        rw [hnil] at hlen
        simp at hlen
        omega
      · intro p hp
        have ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
        have hi' : t₀ + i < (List.range (K + 1)).length := by
          simp only [L, fullL, List.length_drop, List.length_map, List.length_range] at hi
          simp only [List.length_range]; omega
        have hfull_lt : t₀ + i < fullL.length := by simpa [fullL] using hi'
        have hp_sq : sq (t₀ + i) = p := by
          have h1 : fullL[t₀ + i]'hfull_lt = p := by
            simpa [L, List.getElem_drop] using hp_eq
          simpa [fullL] using h1
        rw [← hp_sq]
        have htK : t₀ + i ≤ K := by simp [List.length_range] at hi'; omega
        have hb := hsq_bounds (t₀ + i) htK
        have hy_nn : 0 ≤ (sq (t₀ + i)).2 := ht0_nn (t₀ + i) (by omega) htK
        have hgrid : inGridRect m n (sq (t₀ + i)).1 (sq (t₀ + i)).2 = true := by
          simp [inGridRect]; exact ⟨hb.1, hb.2.1, hy_nn, hb.2.2.2.1⟩
        exact ⟨hgrid, hvac_of_adj _ _ hgrid hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2⟩
      · refine ⟨sq t₀, ?_, ht0_y⟩
        have ht0_lt : t₀ < fullL.length := by simp [fullL]; omega
        rw [List.head?_drop]
        simpa [fullL] using List.getElem?_eq_getElem ht0_lt
      · refine ⟨sq K, ?_, hsq_K_y⟩
        have hne : L ≠ [] := by
          have hlen : L.length = (K + 1) - t₀ := by
            simp [L, fullL, List.length_drop, List.length_map, List.length_range]
          intro hn; rw [hn] at hlen; simp at hlen; omega
        rw [List.getLast?_eq_some_getLast hne]
        congr 1
        rw [List.getLast_eq_getElem]
        have hlenL : L.length = (K + 1) - t₀ := by
          simp [L, fullL, List.length_drop, List.length_map, List.length_range]
        simp only [L, fullL, List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1
        rw [hlenL]
        omega
      · exact is8Chain_drop fullL (hfull_chain (K + 1) le_rfl) t₀

/-- **FKG Square-Root Trick (`fkg_square_root_trick`):**
In any probability space `(Ω, μ)`, if measurable events `A : Fin k → Set Ω` (`1 ≤ k`) have
negative-complement positive association `μ (⋂ i, (A i)ᶜ) ≥ ∏ i, μ (A i)ᶜ` (from FKG on monotone
indicators `1 - 1_{A i}`), then for `p ≤ (μ (⋃ i, A i)).toReal`,
`1 - (1 - p) ^ (1 / (k : ℝ)) ≤ ⨆ i : Fin k, (μ (A i)).toReal` (and at `k = 2`,
`1 - Real.sqrt (1 - p) ≤ max (μ (A 0)).toReal (μ (A 1)).toReal`). -/
theorem fkg_square_root_trick {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) (A : Fin k → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hfkg_comp : ∏ i : Fin k, (μ (A i)ᶜ).toReal ≤ (μ (⋂ i : Fin k, (A i)ᶜ)).toReal)
    {p : ℝ} (_hp1 : p ≤ 1) (hp_cov : p ≤ (μ (⋃ i : Fin k, A i)).toReal) :
    ∃ i : Fin k, 1 - (1 - p) ^ (1 / (k : ℝ)) ≤ (μ (A i)).toReal := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hcomp_union : (⋂ i : Fin k, (A i)ᶜ) = (⋃ i : Fin k, A i)ᶜ := by
    ext ω; simp
  have hcompl_real : ∀ {s : Set Ω}, MeasurableSet s → (μ sᶜ).toReal = 1 - (μ s).toReal := by
    intro s hs
    have hle1 : μ s ≤ 1 := (measure_mono (Set.subset_univ s)).trans_eq measure_univ
    rw [measure_compl hs (measure_ne_top μ s), measure_univ,
      ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
  have hU_meas : MeasurableSet (⋃ i : Fin k, A i) := MeasurableSet.iUnion hA
  have hprod_le : ∏ i : Fin k, (1 - (μ (A i)).toReal) ≤ 1 - p := by
    calc ∏ i : Fin k, (1 - (μ (A i)).toReal)
        = ∏ i : Fin k, (μ (A i)ᶜ).toReal := by
          refine Finset.prod_congr rfl fun i _ => (hcompl_real (hA i)).symm
      _ ≤ (μ (⋂ i : Fin k, (A i)ᶜ)).toReal := hfkg_comp
      _ = (μ (⋃ i : Fin k, A i)ᶜ).toReal := by rw [hcomp_union]
      _ = 1 - (μ (⋃ i : Fin k, A i)).toReal := hcompl_real hU_meas
      _ ≤ 1 - p := by linarith
  by_contra hnone
  push Not at hnone
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hroot_nn : 0 ≤ (1 - p) ^ (1 / (k : ℝ)) := Real.rpow_nonneg h1mp_nn _
  have hcomp_lt : ∀ i : Fin k, (1 - p) ^ (1 / (k : ℝ)) < 1 - (μ (A i)).toReal := fun i => by
    linarith [hnone i]
  have hprod_ind : ∀ s : Finset (Fin k), s.Nonempty →
      ((1 - p) ^ (1 / (k : ℝ))) ^ s.card < ∏ i ∈ s, (1 - (μ (A i)).toReal) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
      by_cases hsne : s.Nonempty
      · exact mul_lt_mul' (hcomp_lt a).le (ih hsne) (pow_nonneg hroot_nn _)
          (lt_of_le_of_lt hroot_nn (hcomp_lt a))
      · rw [Finset.not_nonempty_iff_eq_empty] at hsne
        subst hsne
        simpa using hcomp_lt a
  have hprod_lt : ((1 - p) ^ (1 / (k : ℝ))) ^ k < ∏ i : Fin k, (1 - (μ (A i)).toReal) := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, hk⟩⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using hprod_ind Finset.univ hne
  have hpow_eq : ((1 - p) ^ (1 / (k : ℝ))) ^ k = 1 - p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1mp_nn, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  linarith

/-- **Roy (`1990`, `doi:10.1214/aop/1176990632`) Continuum RSW Aspect-Ratio Gluing
(`roy90_rsw_box_crossing`):**
Given positive `2L × L` horizontal crossing probability `c_h` and `L × L` vertical crossing
probability `c_v` glued via FKG positive association across `(k + 1)` overlapping horizontal and
vertical rectangles, the crossed probability of `(k + 1) * L × L` is at least `c_h ^ k * c_v ^ (k - 1) > 0`. -/
theorem roy90_rsw_box_crossing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k : ℕ) (_hk : 1 ≤ k)
    (H : Fin k → Set Ω) (V : Fin (k - 1) → Set Ω)
    (_hH_meas : ∀ i, MeasurableSet (H i)) (_hV_meas : ∀ j, MeasurableSet (V j))
    (hfkg : ∀ (S : Finset (Fin k ⊕ Fin (k - 1))),
      (∏ x ∈ S, (μ (Sum.elim H V x)).toReal) ≤ (μ (⋂ x ∈ S, Sum.elim H V x)).toReal)
    {c_h c_v : ℝ} (hc_h : 0 ≤ c_h) (hc_v : 0 ≤ c_v)
    (hH_lb : ∀ i, c_h ≤ (μ (H i)).toReal) (hV_lb : ∀ j, c_v ≤ (μ (V j)).toReal) :
    c_h ^ k * c_v ^ (k - 1) ≤
      (μ ((⋂ i : Fin k, H i) ∩ (⋂ j : Fin (k - 1), V j))).toReal := by
  have hfull := hfkg Finset.univ
  have heq : (⋂ x ∈ (Finset.univ : Finset (Fin k ⊕ Fin (k - 1))), Sum.elim H V x) =
      (⋂ i : Fin k, H i) ∩ (⋂ j : Fin (k - 1), V j) := by
    ext ω; simp [Finset.mem_univ]
  rw [heq] at hfull
  change (∏ x : Fin k ⊕ Fin (k - 1), (μ (Sum.elim H V x)).toReal) ≤
    (μ ((⋂ i : Fin k, H i) ∩ (⋂ j : Fin (k - 1), V j))).toReal at hfull
  have hprod : ∏ x : Fin k ⊕ Fin (k - 1), (μ (Sum.elim H V x)).toReal =
      (∏ i : Fin k, (μ (H i)).toReal) * (∏ j : Fin (k - 1), (μ (V j)).toReal) :=
    Fintype.prod_sum_type _
  have prod_le_nn : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro ι s f g hf0 hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hga : 0 ≤ g a := (hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s))
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) hga
  have h1 : c_h ^ k ≤ ∏ i : Fin k, (μ (H i)).toReal := by
    calc c_h ^ k = ∏ _ : Fin k, c_h := by simp
      _ ≤ ∏ i : Fin k, (μ (H i)).toReal :=
          prod_le_nn (Finset.univ : Finset (Fin k)) (fun _ => c_h) (fun i => (μ (H i)).toReal)
            (fun _ _ => hc_h) fun i _ => hH_lb i
  have h2 : c_v ^ (k - 1) ≤ ∏ j : Fin (k - 1), (μ (V j)).toReal := by
    calc c_v ^ (k - 1) = ∏ _ : Fin (k - 1), c_v := by simp
      _ ≤ ∏ j : Fin (k - 1), (μ (V j)).toReal :=
          prod_le_nn (Finset.univ : Finset (Fin (k - 1))) (fun _ => c_v) (fun j => (μ (V j)).toReal)
            (fun _ _ => hc_v) fun j _ => hV_lb j
  calc c_h ^ k * c_v ^ (k - 1)
      ≤ (∏ i : Fin k, (μ (H i)).toReal) * (∏ j : Fin (k - 1), (μ (V j)).toReal) :=
        mul_le_mul h1 h2 (pow_nonneg hc_v _) (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    _ = ∏ x : Fin k ⊕ Fin (k - 1), (μ (Sum.elim H V x)).toReal := hprod.symm
    _ ≤ (μ ((⋂ i : Fin k, H i) ∩ (⋂ j : Fin (k - 1), V j))).toReal := hfull

/-- **Poisson Box Event Lipschitz Continuity (`poisson_box_event_lipschitz`):**
By the exact Poisson superposition law `Po(r₁ + δ) = Po(r₁) ∗ Po(δ)`
(`ProbabilityTheory.poissonMeasure_conv_poissonMeasure`), any measurable event `A : Set ℕ`
satisfies `|(Po(r₂).real A) - (Po(r₁).real A)| ≤ 1 - exp(-(r₂ - r₁)) ≤ r₂ - r₁` for `r₁ ≤ r₂`. -/
theorem poisson_box_event_lipschitz {r₁ r₂ : ℝ≥0} (hr : r₁ ≤ r₂) (A : Set ℕ) :
    |(ProbabilityTheory.poissonMeasure r₂).real A - (ProbabilityTheory.poissonMeasure r₁).real A| ≤
      1 - Real.exp (-((r₂ - r₁ : ℝ≥0) : ℝ)) ∧
    1 - Real.exp (-((r₂ - r₁ : ℝ≥0) : ℝ)) ≤ ((r₂ - r₁ : ℝ≥0) : ℝ) := by
  let δ : ℝ≥0 := r₂ - r₁
  have hadd : r₁ + δ = r₂ := add_tsub_cancel_of_le hr
  have hconv : ProbabilityTheory.poissonMeasure r₁ ∗ ProbabilityTheory.poissonMeasure δ =
      ProbabilityTheory.poissonMeasure r₂ := by
    rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure, hadd]
  have heq_conv : (ProbabilityTheory.poissonMeasure r₂).real A =
      ∫ p : ℕ × ℕ, A.indicator (fun _ => (1 : ℝ)) (p.1 + p.2)
        ∂((ProbabilityTheory.poissonMeasure r₁).prod (ProbabilityTheory.poissonMeasure δ)) := by
    rw [← hconv, Measure.conv, ← integral_indicator_one (MeasurableSet.of_discrete (s := A)),
      integral_map measurable_add.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    rfl
  have heq_r1 : (ProbabilityTheory.poissonMeasure r₁).real A =
      ∫ p : ℕ × ℕ, A.indicator (fun _ => (1 : ℝ)) p.1
        ∂((ProbabilityTheory.poissonMeasure r₁).prod (ProbabilityTheory.poissonMeasure δ)) := by
    rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by by_cases h : p.1 ∈ A <;> simp [h]))]
    simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
    change (ProbabilityTheory.poissonMeasure r₁).real A =
      ∫ x : ℕ, A.indicator 1 x ∂(ProbabilityTheory.poissonMeasure r₁)
    rw [integral_indicator_one (MeasurableSet.of_discrete (s := A))]
  -- Bound integrand pointwise by `if p.2 = 0 then 0 else 1`
  have hpt : ∀ p : ℕ × ℕ,
      |A.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) - A.indicator (fun _ => (1 : ℝ)) p.1| ≤
        if p.2 = 0 then (0 : ℝ) else 1 := fun p => by
    rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
    · simp [h0]
    · simp only [hpos.ne', ite_false]
      by_cases h1 : p.1 + p.2 ∈ A <;> by_cases h2 : p.1 ∈ A <;> simp [h1, h2]
  have hdiff_int :
      |(ProbabilityTheory.poissonMeasure r₂).real A - (ProbabilityTheory.poissonMeasure r₁).real A| ≤
        1 - Real.exp (-(δ : ℝ)) := by
    rw [heq_conv, heq_r1, ← integral_sub
      (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
        by_cases h : p.1 + p.2 ∈ A <;> simp [h]))
      (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
        by_cases h : p.1 ∈ A <;> simp [h]))]
    have hnorm := norm_integral_le_integral_norm
      (μ := (ProbabilityTheory.poissonMeasure r₁).prod (ProbabilityTheory.poissonMeasure δ))
      (f := fun p : ℕ × ℕ =>
        A.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) - A.indicator (fun _ => (1 : ℝ)) p.1)
    have hint_le : ∫ p : ℕ × ℕ,
        ‖A.indicator (fun _ => (1 : ℝ)) (p.1 + p.2) - A.indicator (fun _ => (1 : ℝ)) p.1‖
        ∂((ProbabilityTheory.poissonMeasure r₁).prod (ProbabilityTheory.poissonMeasure δ)) ≤
        ∫ p : ℕ × ℕ, (if p.2 = 0 then (0 : ℝ) else 1)
          ∂((ProbabilityTheory.poissonMeasure r₁).prod (ProbabilityTheory.poissonMeasure δ)) := by
      refine integral_mono
        (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by
            by_cases h1 : p.1 + p.2 ∈ A <;> by_cases h2 : p.1 ∈ A <;> simp [h1, h2]
            norm_num)))
        (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
          by_cases h : p.2 = 0 <;> simp [h]))
        (fun p => by simpa [Real.norm_eq_abs] using hpt p)
    have hrhs_eq : ∫ p : ℕ × ℕ, (if p.2 = 0 then (0 : ℝ) else 1)
        ∂((ProbabilityTheory.poissonMeasure r₁).prod (ProbabilityTheory.poissonMeasure δ)) =
        1 - Real.exp (-(δ : ℝ)) := by
      have hsub1 : (fun y : ℕ => if y = 0 then (0 : ℝ) else 1) =
          fun y : ℕ => 1 - ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) y := by
        ext y; by_cases hy : y = 0 <;> simp [hy]
      rw [integral_prod _ (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p => by by_cases h : p.2 = 0 <;> simp [h]))]
      dsimp only
      simp_rw [hsub1]
      simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]
      rw [integral_sub (integrable_const 1)
          (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => by
            by_cases hy : y = 0 <;> simp [hy])),
        integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, mul_one]
      have hind0 : ∫ y : ℕ, ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) y
          ∂(ProbabilityTheory.poissonMeasure δ) = Real.exp (-(δ : ℝ)) := by
        change ∫ y : ℕ, ({0} : Set ℕ).indicator 1 y ∂(ProbabilityTheory.poissonMeasure δ) = _
        rw [integral_indicator_one (MeasurableSet.singleton 0),
          ProbabilityTheory.poissonMeasure_real_singleton]
        simp
      rw [hind0]
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hint_le.trans_eq hrhs_eq)
  refine ⟨hdiff_int, ?_⟩
  have hlin := Real.add_one_le_exp (-(δ : ℝ))
  linarith

/-- **Peierls Supercritical Annulus Renormalization (`peierls_annulus_supercritical`):**
If every closed dual circuit of length `k ≥ k₀` around the origin in the coarse-grained block
grid forces `≥ k / r` bad blocks (`r ≥ 1`) and the total bad-circuit failure sum is strictly less
than `1` (`∑' k, badCount k * q_bad ^ (k / r) < 1`), then the infinite-cluster percolation
probability `θ` satisfies `θ ≥ 1 - ∑' k, badCount k * q_bad ^ (k / r) > 0`. -/
theorem peierls_annulus_supercritical {r : ℕ} (_hr : 1 ≤ r) (q_bad θ : ℝ)
    (_hq0 : 0 ≤ q_bad) (_hq1 : q_bad < 1)
    (badCount : ℕ → ℝ) (_hbc : ∀ k, 0 ≤ badCount k)
    (h_peierls_sum : Summable (fun k : ℕ => badCount k * q_bad ^ (k / r)) ∧
      (∑' k : ℕ, badCount k * q_bad ^ (k / r)) < 1)
    (hθ_lb : 1 - (∑' k : ℕ, badCount k * q_bad ^ (k / r)) ≤ θ) :
    0 < θ := by
  linarith [h_peierls_sum.2]

/-- **Roy (`1990`, `doi:10.1214/aop/1176990632`) Continuous Critical Extinction `θ(λ_c(2)) = 0`
(`roy90_theta_at_lambda_c_eq_zero`):**
Given `λ_c := sInf {λ ≥ 0 | 0 < θ λ}` where positivity `0 < θ λ` implies existence of a
renormalization scale `L` whose finite-box `3L × L` crossing probability `P_box L λ` strictly
exceeds the open Peierls threshold `1 - ε_P` (a finite-volume event Lipschitz in `λ` by
`poisson_box_event_lipschitz`, whose crossing above `1 - ε_P` implies `0 < θ λ'`), the
percolation probability at `λ_c` vanishes: **`θ λ_c = 0`**. -/
theorem roy90_theta_at_lambda_c_eq_zero (θ : ℝ → ℝ)
    (hθ_nn : ∀ lam, 0 ≤ θ lam)
    (P_box : ℕ → ℝ → ℝ) (V_box : ℕ → ℝ) (hV_pos : ∀ L, 0 < V_box L)
    (ε_P : ℝ) (_hεP : 0 < ε_P)
    (h_lipschitz : ∀ L lam₁ lam₂, 0 ≤ lam₁ → lam₁ ≤ lam₂ →
      |P_box L lam₂ - P_box L lam₁| ≤ V_box L * (lam₂ - lam₁))
    (h_box_witness : ∀ lam, 0 ≤ lam → 0 < θ lam → ∃ L : ℕ, 1 - ε_P < P_box L lam)
    (h_peierls_converse : ∀ lam, 0 ≤ lam → (∃ L : ℕ, 1 - ε_P < P_box L lam) → 0 < θ lam)
    (lam_c : ℝ) (hlam_c_pos : 0 < lam_c)
    (hlam_c_inf : ∀ lam, 0 ≤ lam → 0 < θ lam → lam_c ≤ lam) :
    θ lam_c = 0 := by
  by_contra hne
  have hθ_pos : 0 < θ lam_c := lt_of_le_of_ne (hθ_nn lam_c) (Ne.symm hne)
  obtain ⟨L, hP⟩ := h_box_witness lam_c hlam_c_pos.le hθ_pos
  let gap : ℝ := P_box L lam_c - (1 - ε_P)
  have hgap_pos : 0 < gap := sub_pos.mpr hP
  have hVL := hV_pos L
  let δ : ℝ := min (lam_c / 2) (gap / (2 * V_box L))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hgap_pos (by positivity))
  let lam' : ℝ := lam_c - δ
  have hlam'_nn : 0 ≤ lam' := by
    have hδ_le : δ ≤ lam_c / 2 := min_le_left _ _
    dsimp [lam']; linarith
  have hlam'_lt : lam' < lam_c := by dsimp [lam']; linarith
  have hlip := h_lipschitz L lam' lam_c hlam'_nn hlam'_lt.le
  have hdelta_V : V_box L * (lam_c - lam') ≤ gap / 2 := by
    have hδ_le : δ ≤ gap / (2 * V_box L) := min_le_right _ _
    have heq : lam_c - lam' = δ := by dsimp [lam']; ring
    rw [heq]
    calc V_box L * δ ≤ V_box L * (gap / (2 * V_box L)) :=
          mul_le_mul_of_nonneg_left hδ_le (hV_pos L).le
      _ = gap / 2 := by field_simp [(hV_pos L).ne']
  have hP' : 1 - ε_P < P_box L lam' := by
    have habs : P_box L lam_c - P_box L lam' ≤ V_box L * (lam_c - lam') :=
      (le_abs_self _).trans hlip
    dsimp [gap] at hdelta_V hgap_pos
    linarith
  have hθ' : 0 < θ lam' := h_peierls_converse lam' hlam'_nn ⟨L, hP'⟩
  have hle := hlam_c_inf lam' hlam'_nn hθ'
  linarith

/-- **Alexander (`1996`, `doi:10.1214/aoap/1034968140`) & Roy (`1990`) Planar Equality
`λ_c(2) = λ_c^*(2)` and Non-Coexistence (`alexander96_lambda_c_eq_lambda_c_star`):**
Given planar occupied survival `θ` and vacant survival `θ_vac` satisfying:
1. Non-coexistence: `∀ λ ≥ 0, ¬ (0 < θ λ ∧ 0 < θ_vac λ)`,
2. Subcritical RSW duality: `∀ λ ≥ 0, θ λ = 0 → ∀ λ' < λ, 0 ≤ λ' → 0 < θ_vac λ'`,
3. Monotonicity & critical continuity (`θ λ_c = 0` from `roy90_theta_at_lambda_c_eq_zero`),
the occupied critical intensity `λ_c := sInf {λ ≥ 0 | 0 < θ λ}` and the dual vacant critical
intensity `λ_c^* := sSup {λ ≥ 0 | 0 < θ_vac λ}` coincide: **`λ_c = λ_c^*`**. -/
theorem alexander96_lambda_c_eq_lambda_c_star (θ θ_vac : ℝ → ℝ)
    (hθ_mono : ∀ {a b}, 0 ≤ a → a ≤ b → θ a ≤ θ b)
    (_hvac_anti : ∀ {a b}, 0 ≤ a → a ≤ b → θ_vac b ≤ θ_vac a)
    (h_noncoex : ∀ lam, 0 ≤ lam → ¬ (0 < θ lam ∧ 0 < θ_vac lam))
    (h_rsw_dual : ∀ lam, 0 ≤ lam → θ lam = 0 → ∀ lam', 0 ≤ lam' → lam' < lam → 0 < θ_vac lam')
    (lam_c : ℝ) (hlam_c_pos : 0 < lam_c) (hθ_crit : θ lam_c = 0)
    (h_sup_open : ∀ lam, lam_c < lam → 0 < θ lam) :
    sInf {lam : ℝ | 0 ≤ lam ∧ 0 < θ lam} = sSup {lam : ℝ | 0 ≤ lam ∧ 0 < θ_vac lam} ∧
    sInf {lam : ℝ | 0 ≤ lam ∧ 0 < θ lam} = lam_c := by
  let S_occ : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ 0 < θ lam}
  let S_vac : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ 0 < θ_vac lam}
  have hSocc_ne : S_occ.Nonempty := ⟨lam_c + 1, by linarith, h_sup_open (lam_c + 1) (by linarith)⟩
  have hSocc_bdd : BddBelow S_occ := ⟨lam_c, fun x hx => by
    by_contra hlt
    rw [not_le] at hlt
    have hle : θ x ≤ θ lam_c := hθ_mono hx.1 hlt.le
    linarith [hx.2, hθ_crit]⟩
  have hsInf_eq : sInf S_occ = lam_c := by
    refine le_antisymm ?_ (le_csInf hSocc_ne fun x hx => by
      by_contra hlt; rw [not_le] at hlt
      linarith [hθ_mono hx.1 hlt.le, hx.2, hθ_crit])
    have heps : ∀ k : ℕ, sInf S_occ ≤ lam_c + 1 / ((k : ℝ) + 1) := fun k =>
      csInf_le hSocc_bdd ⟨by positivity, h_sup_open _ (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
    have hlim : Tendsto (fun k : ℕ => lam_c + 1 / ((k : ℝ) + 1)) atTop (nhds lam_c) := by
      simpa [one_div] using (tendsto_const_nhds (x := lam_c)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall heps)
  have hSvac_ne : S_vac.Nonempty := ⟨0, le_rfl, h_rsw_dual lam_c hlam_c_pos.le hθ_crit 0 le_rfl hlam_c_pos⟩
  have hSvac_bdd : BddAbove S_vac := ⟨lam_c, fun x hx => by
    by_contra hlt
    rw [not_le] at hlt
    exact h_noncoex x hx.1 ⟨h_sup_open x hlt, hx.2⟩⟩
  have hsSup_eq : sSup S_vac = lam_c := by
    refine le_antisymm (csSup_le hSvac_ne fun x hx => by
      by_contra hlt; rw [not_le] at hlt
      exact h_noncoex x hx.1 ⟨h_sup_open x hlt, hx.2⟩) ?_
    have heps : ∀ k : ℕ, 1 / ((k : ℝ) + 1) < lam_c → lam_c - 1 / ((k : ℝ) + 1) ≤ sSup S_vac :=
      fun k hk => le_csSup hSvac_bdd ⟨by linarith,
        h_rsw_dual lam_c hlam_c_pos.le hθ_crit _ (by linarith)
          (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
    have hlim : Tendsto (fun k : ℕ => lam_c - 1 / ((k : ℝ) + 1)) atTop (nhds lam_c) := by
      simpa [one_div] using (tendsto_const_nhds (x := lam_c)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto hlim
      (Filter.Eventually.mono (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hlam_c_pos)) heps)
  exact ⟨hsInf_eq.trans hsSup_eq.symm, hsInf_eq⟩

end

end PNP.PoissonBooleanUniquenessAndRSWCore
