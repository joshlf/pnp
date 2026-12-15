/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.FMP18TwoLevelConfigAndSimplicialCore
import PNP.Pashkovich14SymExtensionStructCore
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots

/-!
# Cyclic Polytopes, Binomial Shift Isomorphism, and Constructive Gale Evenness over `ℚ`

This module formalizes Section 2 and Equation (2) of Yuri Bogomolov, Samuel Fiorini, Aleksandr
Maksimenko, and Kanstantsin Pashkovich, *"Small Extended Formulations for Cyclic Polytopes"*,
*Discrete & Computational Geometry* **53**(4):809–816 (2015), `doi:10.1007/s00454-015-9682-1`,
`arXiv:1401.8138v2`, strictly over `ℚ` / `ℤ` / `ℕ` with zero external polytope black boxes:

1. **Moment Curve, Interval Cyclic Polytopes, and `Eq. (2)` Affine Isomorphism (`Section 1`):**
   - `momentPt d t := (t, t^2, ..., t^d) ∈ ℚ^d`, `cyclicVertsIcc a b d`, `cyclicPolyIcc a b d`,
     and `cyclicPoly n d := cyclicPolyIcc 1 n d`.
   - Constructive `Eq. (2)` binomial translation equivalence `shiftMomentEquiv d δ` with unit
     lower-triangular linear part (`det = 1`), proving `eq2_cyclicPolyIcc_affEquiv`
     (`t₂ - t₁ = k₂ - k₁ → AffEquivSet (cyclicPolyIcc t₁ t₂ d) (cyclicPolyIcc k₁ k₂ d)`).
   - Constructive Vandermonde proof of `FullDim (cyclicPolyIcc a b d)` together with boundedness
     and nonemptiness whenever `d < (b - a + 1).toNat`.
2. **Polynomial Evaluation & Gale Evenness Inequalities (`Section 2`):**
   - `polyEvalVec p x` and `galeSets a b d`, `galePoly a b S` (`g_S(t) = ±∏_{j ∈ S} (t - j)`),
     proving `(galePoly a b S).eval (i : ℚ) = ∏ j ∈ S, |j - i|` for every `i ∈ [a, b]`.
   - `galePolyhedron a b d` and `galePolyhedron_isRationalPolyhedron`.
3. **Constructive Gale's Evenness Characterization (`Section 3`, zero black boxes):**
   - Proves `cyclicPolyIcc a b d = galePolyhedron a b d` constructively from
     `mem_pointedCone_hull_range_iff_double_dual` and finite polynomial root-tilting in `ℚ[X]`,
     eliminating external references to Grünbaum and Ziegler.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.BogomolovFM14GaleEvennessAndCyclicCore

open Polynomial
open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore

/-! ## Section 1: Moment Curve, Cyclic Polytopes, and Equation (2) Affine Isomorphism -/

section MomentCurveAndShift

/-- **Moment-curve point `v(t) = (t, t^2, ..., t^d) ∈ ℚ^d`.** -/
def momentPt (d : ℕ) (t : ℚ) : Fin d → ℚ :=
  fun k => t ^ (k.val + 1)

/-- **Injectivity of the moment curve for `d ≥ 1`.** -/
theorem momentPt_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (momentPt d) := by
  intro t₁ t₂ h
  have h0 := congrFun h ⟨0, hd⟩
  simpa [momentPt] using h0

/-- **Finite vertex set `{(i, i^2, ..., i^d) : i ∈ [a, b] ∩ ℤ}` of an interval cyclic polytope.** -/
def cyclicVertsIcc (a b : ℤ) (d : ℕ) : Finset (Fin d → ℚ) :=
  (Finset.Icc a b : Finset ℤ).image fun i : ℤ => momentPt d (i : ℚ)

/-- **Interval cyclic polytope `P_{[a, b]}^d = conv{(i, ..., i^d) : i ∈ [a, b] ∩ ℤ}` in `ℚ^d`.** -/
def cyclicPolyIcc (a b : ℤ) (d : ℕ) : Set (Fin d → ℚ) :=
  convexHull ℚ (cyclicVertsIcc a b d : Set (Fin d → ℚ))

/-- **Standard cyclic polytope `P_n^d := P_{[1, n]}^d` in `ℚ^d`.** -/
def cyclicPoly (n d : ℕ) : Set (Fin d → ℚ) :=
  cyclicPolyIcc 1 n d

/-- **Indexed vertex family for `[a, a + m - 1]`.** -/
def intervalVert (a : ℤ) (m d : ℕ) (i : Fin m) : Fin d → ℚ :=
  momentPt d ((a + (i.val : ℤ) : ℤ) : ℚ)

/-- **Range of `intervalVert` equals `cyclicVertsIcc a b d` when `m = (b - a + 1).toNat`.** -/
theorem range_intervalVert_eq_cyclicVertsIcc {a b : ℤ} (hab : a ≤ b) (d : ℕ) :
    Set.range (intervalVert a (b - a + 1).toNat d) = (cyclicVertsIcc a b d : Set (Fin d → ℚ)) := by
  ext v
  simp only [Set.mem_range, Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc,
    intervalVert]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨a + (i.val : ℤ), ⟨by omega, ?_⟩, rfl⟩
    have hi : (i.val : ℤ) < b - a + 1 := by
      have := i.isLt
      omega
    omega
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    refine ⟨⟨(j - a).toNat, by omega⟩, ?_⟩
    have hj_eq : a + ((j - a).toNat : ℤ) = j := by omega
    rw [hj_eq]

/-- **Indexed cyclic vertices belong to `cyclicPolyIcc a b d`.** -/
theorem intervalVert_mem_cyclicPolyIcc {a b : ℤ} (hab : a ≤ b) (d : ℕ)
    (i : Fin (b - a + 1).toNat) : intervalVert a (b - a + 1).toNat d i ∈ cyclicPolyIcc a b d := by
  apply subset_convexHull ℚ (cyclicVertsIcc a b d : Set (Fin d → ℚ))
  rw [← range_intervalVert_eq_cyclicVertsIcc hab d]
  exact ⟨i, rfl⟩

/-- **Membership of `momentPt d (i : ℚ)` in `cyclicPolyIcc a b d` for `i ∈ [a, b]`.** -/
theorem momentPt_mem_cyclicPolyIcc {a b i : ℤ} (ha : a ≤ i) (hb : i ≤ b) (d : ℕ) :
    momentPt d (i : ℚ) ∈ cyclicPolyIcc a b d := by
  apply subset_convexHull ℚ (cyclicVertsIcc a b d : Set (Fin d → ℚ))
  simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc]
  exact ⟨i, ⟨ha, hb⟩, rfl⟩

/-- **Nonemptiness of `cyclicPolyIcc a b d` whenever `a ≤ b`.** -/
theorem cyclicPolyIcc_nonempty {a b : ℤ} (hab : a ≤ b) (d : ℕ) :
    (cyclicPolyIcc a b d).Nonempty :=
  ⟨momentPt d (a : ℚ), momentPt_mem_cyclicPolyIcc le_rfl hab d⟩

/-- **Boundedness of `cyclicPolyIcc a b d`.** -/
theorem cyclicPolyIcc_bounded (a b : ℤ) (d : ℕ) :
    IsBoundedRationalSet (cyclicPolyIcc a b d) := by
  classical
  let M : ℚ := ∑ v ∈ cyclicVertsIcc a b d, ∑ k : Fin d, |v k|
  refine ⟨M, fun x hx k => ?_⟩
  rw [cyclicPolyIcc, Finset.convexHull_eq] at hx
  rcases hx with ⟨w, hw_nn, hw_sum, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hv_le : ∀ v ∈ cyclicVertsIcc a b d, |v k| ≤ M := fun v hv =>
    calc |v k| ≤ ∑ j : Fin d, |v j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ k)
      _ ≤ M :=
          Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun j _ => abs_nonneg (u j)) hv
  calc |∑ v ∈ cyclicVertsIcc a b d, w v * v k|
      ≤ ∑ v ∈ cyclicVertsIcc a b d, |w v * v k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v ∈ cyclicVertsIcc a b d, w v * |v k| :=
        Finset.sum_congr rfl fun v hv => by rw [abs_mul, abs_of_nonneg (hw_nn v hv)]
    _ ≤ ∑ v ∈ cyclicVertsIcc a b d, w v * M :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hv_le v hv) (hw_nn v hv)
    _ = (∑ v ∈ cyclicVertsIcc a b d, w v) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw_sum, one_mul]

/-- **Lower-triangular binomial matrix `L(δ)` from Equation (2) for shifting moment coordinates by `δ`.** -/
def shiftMomentMatrix (d : ℕ) (δ : ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j =>
    if j.val ≤ i.val then (Nat.choose (i.val + 1) (j.val + 1) : ℚ) * δ ^ (i.val - j.val) else 0

/-- **Matrix multiplication law `L(δ₂) * L(δ₁) = L(δ₁ + δ₂)` via binomial identity.** -/
theorem shiftMomentMatrix_mul (d : ℕ) (δ₁ δ₂ : ℚ) :
    shiftMomentMatrix d δ₂ * shiftMomentMatrix d δ₁ = shiftMomentMatrix d (δ₁ + δ₂) := by
  ext i j
  simp only [Matrix.mul_apply, shiftMomentMatrix, Matrix.of_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [hij, ↓reduceIte]
    have hsplit : (∑ m : Fin d,
        (if m.val ≤ i.val then (Nat.choose (i.val + 1) (m.val + 1) : ℚ) * δ₂ ^ (i.val - m.val)
          else 0) *
        (if j.val ≤ m.val then (Nat.choose (m.val + 1) (j.val + 1) : ℚ) * δ₁ ^ (m.val - j.val)
          else 0)) =
        ∑ m ∈ Finset.Icc j.val i.val,
          (Nat.choose (i.val + 1) (m + 1) : ℚ) * (Nat.choose (m + 1) (j.val + 1) : ℚ) *
            (δ₂ ^ (i.val - m) * δ₁ ^ (m - j.val)) := by
      have hsub : (∑ m : Fin d,
          (if m.val ≤ i.val then (Nat.choose (i.val + 1) (m.val + 1) : ℚ) * δ₂ ^ (i.val - m.val)
            else 0) *
          (if j.val ≤ m.val then (Nat.choose (m.val + 1) (j.val + 1) : ℚ) * δ₁ ^ (m.val - j.val)
            else 0)) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin d => j.val ≤ m.val ∧ m.val ≤ i.val),
            (Nat.choose (i.val + 1) (m.val + 1) : ℚ) *
              (Nat.choose (m.val + 1) (j.val + 1) : ℚ) *
              (δ₂ ^ (i.val - m.val) * δ₁ ^ (m.val - j.val)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h1 : m.val ≤ i.val <;> by_cases h2 : j.val ≤ m.val
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hsub]
      refine Finset.sum_bij (fun m _ => m.val) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Finset.mem_Icc.mpr hm
      · intro m₁ _ m₂ _ heq; exact Fin.ext heq
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hm1, hm2⟩
      · intro m _; rfl
    rw [hsplit]
    let n := i.val - j.val
    have hreidx : (∑ m ∈ Finset.Icc j.val i.val,
        (Nat.choose (i.val + 1) (m + 1) : ℚ) * (Nat.choose (m + 1) (j.val + 1) : ℚ) *
          (δ₂ ^ (i.val - m) * δ₁ ^ (m - j.val))) =
        ∑ r ∈ Finset.range (n + 1),
          (Nat.choose (i.val + 1) (j.val + 1) : ℚ) * (Nat.choose n r : ℚ) *
            (δ₁ ^ r * δ₂ ^ (n - r)) := by
      refine Finset.sum_bij (fun m _ => m - j.val) ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rcases Finset.mem_Icc.mp hm₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hm₂ with ⟨h2, _⟩
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨j.val + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have hch : Nat.choose (i.val + 1) (m + 1) * Nat.choose (m + 1) (j.val + 1) =
            Nat.choose (i.val + 1) (j.val + 1) * Nat.choose (i.val - j.val) (m - j.val) := by
          have h1 : Nat.choose (i.val + 1) (m + 1) * Nat.choose (m + 1) (j.val + 1) =
              Nat.choose (i.val + 1) (j.val + 1) *
                Nat.choose (i.val + 1 - (j.val + 1)) (m + 1 - (j.val + 1)) := by
            rw [Nat.choose_mul (by omega)]
          simpa [show i.val + 1 - (j.val + 1) = i.val - j.val by omega,
            show m + 1 - (j.val + 1) = m - j.val by omega] using h1
        have hch_q : (Nat.choose (i.val + 1) (m + 1) : ℚ) *
            (Nat.choose (m + 1) (j.val + 1) : ℚ) =
            (Nat.choose (i.val + 1) (j.val + 1) : ℚ) *
              (Nat.choose n (m - j.val) : ℚ) := by
          exact_mod_cast hch
        have hexp : i.val - m = n - (m - j.val) := by omega
        rw [hch_q, hexp]
        ring
    rw [hreidx]
    have hpow : (δ₁ + δ₂) ^ n =
        ∑ r ∈ Finset.range (n + 1), δ₁ ^ r * δ₂ ^ (n - r) * (Nat.choose n r : ℚ) :=
      add_pow δ₁ δ₂ n
    have hfactor : (∑ r ∈ Finset.range (n + 1),
        (Nat.choose (i.val + 1) (j.val + 1) : ℚ) * (Nat.choose n r : ℚ) *
          (δ₁ ^ r * δ₂ ^ (n - r))) =
        (Nat.choose (i.val + 1) (j.val + 1) : ℚ) *
          ∑ r ∈ Finset.range (n + 1), δ₁ ^ r * δ₂ ^ (n - r) * (Nat.choose n r : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hfactor, ← hpow]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : m.val ≤ i.val <;> by_cases h2 : j.val ≤ m.val
    · exfalso; exact hij (le_trans h2 h1)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

/-- **Identity law `L(0) = 1`.** -/
theorem shiftMomentMatrix_zero (d : ℕ) : shiftMomentMatrix d 0 = 1 := by
  ext i j
  simp only [shiftMomentMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases heq : i = j
  · subst heq; simp
  · have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
    by_cases hij : j.val ≤ i.val
    · have hpos : 0 < i.val - j.val := by omega
      simp [hij, zero_pow (Nat.ne_of_gt hpos), heq]
    · simp [hij, heq]

/-- **Translation vector `c(δ) = (δ, δ^2, ..., δ^d) ∈ ℚ^d` from Equation (2).** -/
def shiftMomentVec (d : ℕ) (δ : ℚ) : Fin d → ℚ :=
  momentPt d δ

/-- **Zero translation vector `c(0) = 0`.** -/
theorem shiftMomentVec_zero (d : ℕ) : shiftMomentVec d 0 = 0 := by
  ext i
  simp [shiftMomentVec, momentPt]

/-- **Cocycle law `L(δ₂) *ᵥ c(δ₁) + c(δ₂) = c(δ₁ + δ₂)` for Equation (2).** -/
theorem shiftMoment_cocycle (d : ℕ) (δ₁ δ₂ : ℚ) :
    shiftMomentMatrix d δ₂ *ᵥ shiftMomentVec d δ₁ + shiftMomentVec d δ₂ =
      shiftMomentVec d (δ₁ + δ₂) := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, shiftMomentMatrix, Matrix.of_apply,
    shiftMomentVec, momentPt]
  have hpow : (δ₁ + δ₂) ^ (i.val + 1) =
      ∑ r ∈ Finset.range (i.val + 2),
        δ₁ ^ r * δ₂ ^ (i.val + 1 - r) * (Nat.choose (i.val + 1) r : ℚ) :=
    add_pow δ₁ δ₂ (i.val + 1)
  rw [hpow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  congr 1
  have hfilter : (∑ j : Fin d,
      (if j.val ≤ i.val then (Nat.choose (i.val + 1) (j.val + 1) : ℚ) * δ₂ ^ (i.val - j.val)
        else 0) * δ₁ ^ (j.val + 1)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val ≤ i.val),
        δ₁ ^ (j.val + 1) * δ₂ ^ (i.val + 1 - (j.val + 1)) *
          (Nat.choose (i.val + 1) (j.val + 1) : ℚ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have heq : i.val + 1 - (j.val + 1) = i.val - j.val := by omega
      rw [heq]; ring
    · ring
  rw [hfilter]
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  · intro j₁ _ j₂ _ heq; exact Fin.ext heq
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨⟨r, Nat.lt_of_lt_of_le hr i.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_iff.mp hr
  · intro j _; rfl

/-- **Action of Equation (2) on moment-curve points: `L(δ) *ᵥ v(t) + c(δ) = v(t + δ)`.** -/
theorem shiftMoment_apply_momentPt (d : ℕ) (δ t : ℚ) :
    shiftMomentMatrix d δ *ᵥ momentPt d t + shiftMomentVec d δ = momentPt d (t + δ) :=
  shiftMoment_cocycle d t δ

/-- **Linear equivalence induced by `shiftMomentMatrix d δ`.** -/
def shiftMomentLinEquiv (d : ℕ) (δ : ℚ) : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ) :=
  LinearEquiv.ofLinearMap (shiftMomentMatrix d δ).mulVecLin (shiftMomentMatrix d (-δ)).mulVecLin
    (by
      apply LinearMap.ext; intro x; ext i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, shiftMomentMatrix_mul, neg_add_cancel, shiftMomentMatrix_zero,
        Matrix.one_mulVec])
    (by
      apply LinearMap.ext; intro x; ext i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, shiftMomentMatrix_mul, add_neg_cancel, shiftMomentMatrix_zero,
        Matrix.one_mulVec])

/-- **Affine equivalence `Φ(δ)(x) = L(δ) *ᵥ x + c(δ)` from Equation (2).** -/
def shiftMomentEquiv (d : ℕ) (δ : ℚ) : (Fin d → ℚ) ≃ᵃ[ℚ] (Fin d → ℚ) where
  toFun := fun x => shiftMomentMatrix d δ *ᵥ x + shiftMomentVec d δ
  invFun := fun y => shiftMomentMatrix d (-δ) *ᵥ y + shiftMomentVec d (-δ)
  left_inv := fun x => by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, shiftMomentMatrix_mul,
      add_neg_cancel, shiftMomentMatrix_zero, Matrix.one_mulVec, add_assoc]
    have hc := shiftMoment_cocycle d δ (-δ)
    rw [add_neg_cancel, shiftMomentVec_zero] at hc
    rw [hc, add_zero]
  right_inv := fun y => by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, shiftMomentMatrix_mul,
      neg_add_cancel, shiftMomentMatrix_zero, Matrix.one_mulVec, add_assoc]
    have hc := shiftMoment_cocycle d (-δ) δ
    rw [neg_add_cancel, shiftMomentVec_zero] at hc
    rw [hc, add_zero]
  linear := shiftMomentLinEquiv d δ
  map_vadd' := fun p v => by
    ext i
    simp only [vadd_eq_add, Equiv.coe_fn_mk, Pi.add_apply, Matrix.mulVec_add]
    have hlin : (shiftMomentLinEquiv d δ) v i = (shiftMomentMatrix d δ *ᵥ v) i := rfl
    rw [hlin]
    ring

/-- **Evaluation of `shiftMomentEquiv d δ` at `momentPt d t`.** -/
theorem shiftMomentEquiv_momentPt (d : ℕ) (δ t : ℚ) :
    shiftMomentEquiv d δ (momentPt d t) = momentPt d (t + δ) :=
  shiftMoment_apply_momentPt d δ t

/-- **Equation (2): Two interval cyclic polytopes `P_{[t₁, t₂]}^d` and `P_{[k₁, k₂]}^d` of equal
span (`t₂ - t₁ = k₂ - k₁`) are affinely isomorphic.** -/
theorem eq2_cyclicPolyIcc_affEquiv {t₁ t₂ k₁ k₂ : ℤ} (hspan : t₂ - t₁ = k₂ - k₁) (d : ℕ) :
    AffEquivSet (cyclicPolyIcc t₁ t₂ d) (cyclicPolyIcc k₁ k₂ d) := by
  let δ : ℚ := ((k₁ - t₁ : ℤ) : ℚ)
  refine ⟨shiftMomentEquiv d δ, ?_⟩
  have himg : (shiftMomentEquiv d δ) '' (cyclicVertsIcc t₁ t₂ d : Set (Fin d → ℚ)) =
      (cyclicVertsIcc k₁ k₂ d : Set (Fin d → ℚ)) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, ⟨i, ⟨hi1, hi2⟩, rfl⟩, rfl⟩
      refine ⟨i + (k₁ - t₁), ⟨by omega, by omega⟩, ?_⟩
      rw [shiftMomentEquiv_momentPt]
      dsimp only [δ]
      push_cast
      ring_nf
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      refine ⟨momentPt d ((j - (k₁ - t₁) : ℤ) : ℚ),
        ⟨j - (k₁ - t₁), ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      rw [shiftMomentEquiv_momentPt]
      have heq : ((j - (k₁ - t₁) : ℤ) : ℚ) + δ = (j : ℚ) := by
        dsimp only [δ]; push_cast; ring
      rw [heq]
  unfold cyclicPolyIcc
  have himg_conv : (shiftMomentEquiv d δ) '' convexHull ℚ (cyclicVertsIcc t₁ t₂ d : Set (Fin d → ℚ)) =
      convexHull ℚ ((shiftMomentEquiv d δ) '' (cyclicVertsIcc t₁ t₂ d : Set (Fin d → ℚ))) :=
    (shiftMomentEquiv d δ).toAffineMap.image_convexHull _
  rw [himg_conv, himg]

/-- **Every non-empty interval cyclic polytope is affinely equivalent to `cyclicPoly m d`
with `m = (b - a + 1).toNat`.** -/
theorem cyclicPolyIcc_affEquiv_cyclicPoly {a b : ℤ} (hab : a ≤ b) (d : ℕ) :
    AffEquivSet (cyclicPolyIcc a b d) (cyclicPoly (b - a + 1).toNat d) := by
  apply eq2_cyclicPolyIcc_affEquiv
  omega

/-- **Full-dimensionality of `cyclicPolyIcc a b d` whenever `d < (b - a + 1).toNat`, proved
constructively via Vandermonde nonsingularity.** -/
theorem cyclicPolyIcc_fullDim {a b : ℤ} (d : ℕ) (hd : d < (b - a + 1).toNat) :
    FullDim (cyclicPolyIcc a b d) := by
  unfold FullDim
  rw [eq_top_iff]
  intro y _
  let nodes : Fin (d + 1) → ℚ := fun k => ((a + (k.val : ℤ) : ℤ) : ℚ)
  have hnodes_inj : Function.Injective nodes := by
    intro i j hij
    have heq : (a + (i.val : ℤ) : ℤ) = (a + (j.val : ℤ) : ℤ) := Int.cast_injective hij
    exact Fin.ext (by omega)
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Matrix.vandermonde nodes
  have hV_det : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hnodes_inj)
  have hVT_det : IsUnit Vᵀ.det := by simpa [Matrix.det_transpose] using hV_det
  let rhs : Fin (d + 1) → ℚ := Fin.cons 1 y
  let lam : Fin (d + 1) → ℚ := Vᵀ⁻¹ *ᵥ rhs
  have hVlam : Vᵀ *ᵥ lam = rhs := by
    dsimp only [lam]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVT_det, Matrix.one_mulVec]
  have hsum1 : ∑ k : Fin (d + 1), lam k = 1 := by
    have h0 := congrFun hVlam 0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
      Fin.val_zero, pow_zero, rhs, Fin.cons_zero] at h0
    simpa [one_mul] using h0
  let pts : Fin (d + 1) → Fin d → ℚ := fun k => momentPt d (nodes k)
  have hpts_mem : Set.range pts ⊆ cyclicPolyIcc a b d := by
    rintro _ ⟨k, rfl⟩
    apply momentPt_mem_cyclicPolyIcc (by omega)
    · have hk : (k.val : ℤ) ≤ d := by
        have := k.isLt; omega
      omega
  have hy_comb : (Finset.univ : Finset (Fin (d + 1))).affineCombination ℚ pts lam = y := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    ext j
    have hj := congrFun hVlam j.succ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
      Fin.val_succ, rhs, Fin.cons_succ] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pts, momentPt]
    convert hj using 2 with k _
    ring
  rw [← hy_comb]
  exact affineSpan_mono ℚ hpts_mem (affineCombination_mem_affineSpan hsum1 pts)

end MomentCurveAndShift

/-! ## Section 2: Polynomial Evaluation & Gale Evenness Inequalities -/

section GalePolynomials

/-- **Affine evaluation of a polynomial `p : ℚ[X]` at `x : Fin d → ℚ`: `p₀ + ∑ k, p_{k+1} x_k`.** -/
def polyEvalVec {d : ℕ} (p : ℚ[X]) (x : Fin d → ℚ) : ℚ :=
  p.coeff 0 + ∑ k : Fin d, p.coeff (k.val + 1) * x k

/-- **Linearity under addition of `polyEvalVec`.** -/
theorem polyEvalVec_add {d : ℕ} (p q : ℚ[X]) (x : Fin d → ℚ) :
    polyEvalVec (p + q) x = polyEvalVec p x + polyEvalVec q x := by
  simp only [polyEvalVec, coeff_add]
  have hmul : ∀ k : Fin d, (p.coeff (k.val + 1) + q.coeff (k.val + 1)) * x k =
      p.coeff (k.val + 1) * x k + q.coeff (k.val + 1) * x k := fun k => add_mul _ _ _
  simp_rw [hmul, Finset.sum_add_distrib]
  ring

/-- **Linearity under scalar multiplication of `polyEvalVec`.** -/
theorem polyEvalVec_smul {d : ℕ} (c : ℚ) (p : ℚ[X]) (x : Fin d → ℚ) :
    polyEvalVec (C c * p) x = c * polyEvalVec p x := by
  simp only [polyEvalVec, coeff_C_mul]
  have hmul : (∑ k : Fin d, c * p.coeff (k.val + 1) * x k) =
      c * ∑ k : Fin d, p.coeff (k.val + 1) * x k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hmul]
  ring

/-- **Zero evaluation `polyEvalVec 0 x = 0`.** -/
@[simp]
theorem polyEvalVec_zero {d : ℕ} (x : Fin d → ℚ) : polyEvalVec (0 : ℚ[X]) x = 0 := by
  simp [polyEvalVec]

/-- **Negation law `polyEvalVec (-p) x = -polyEvalVec p x`.** -/
theorem polyEvalVec_neg {d : ℕ} (p : ℚ[X]) (x : Fin d → ℚ) :
    polyEvalVec (-p) x = -polyEvalVec p x := by
  have h := polyEvalVec_smul (-1) p x
  simpa using h

/-- **On moment-curve points, `polyEvalVec p (momentPt d t)` agrees with `p.eval t` whenever
`p.natDegree ≤ d`.** -/
theorem polyEvalVec_momentPt {d : ℕ} {p : ℚ[X]} (hdeg : p.natDegree ≤ d) (t : ℚ) :
    polyEvalVec p (momentPt d t) = p.eval t := by
  rw [polyEvalVec, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, momentPt]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr k.isLt
  · intro k₁ _ k₂ _ heq; exact Fin.ext heq
  · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
  · intro k _; rfl

/-- **Coefficient vector `[-p₁, ..., -p_d]` rewriting `0 ≤ polyEvalVec p x` as `a ⬝ᵥ x ≤ p₀`.** -/
def polyCoeffsVec (d : ℕ) (p : ℚ[X]) : Fin d → ℚ :=
  fun k => -p.coeff (k.val + 1)

/-- **Equivalence `0 ≤ polyEvalVec p x ↔ polyCoeffsVec d p ⬝ᵥ x ≤ p.coeff 0`.** -/
theorem zero_le_polyEvalVec_iff {d : ℕ} (p : ℚ[X]) (x : Fin d → ℚ) :
    0 ≤ polyEvalVec p x ↔ polyCoeffsVec d p ⬝ᵥ x ≤ p.coeff 0 := by
  simp only [polyEvalVec, polyCoeffsVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- **Gale's evenness predicate on `[a, b]` for `d`-element subsets `S ⊆ [a, b] ∩ ℤ`.** -/
def IsGaleEven (a b : ℤ) (d : ℕ) (S : Finset ℤ) : Prop :=
  S ⊆ Finset.Icc a b ∧ S.card = d ∧
  ∀ ℓ₁ ∈ Finset.Icc a b, ∀ ℓ₂ ∈ Finset.Icc a b,
    ℓ₁ < ℓ₂ → ℓ₁ ∉ S → ℓ₂ ∉ S → Even ((S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card)

/-- **Finite collection of all `d`-element Gale-even subsets of `[a, b]`.** -/
def galeSets (a b : ℤ) (d : ℕ) : Finset (Finset ℤ) :=
  ((Finset.Icc a b).powersetCard d).filter fun S =>
    ∀ ℓ₁ ∈ Finset.Icc a b, ∀ ℓ₂ ∈ Finset.Icc a b,
      ℓ₁ < ℓ₂ → ℓ₁ ∉ S → ℓ₂ ∉ S → Even ((S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card)

/-- **Membership equivalence for `galeSets a b d`.** -/
theorem mem_galeSets_iff {a b : ℤ} {d : ℕ} {S : Finset ℤ} :
    S ∈ galeSets a b d ↔ IsGaleEven a b d S := by
  simp only [galeSets, Finset.mem_filter, Finset.mem_powersetCard, IsGaleEven]
  tauto

/-- **Unoriented Gale polynomial `∏_{j ∈ S} (X - j)` in `ℚ[X]`.** -/
noncomputable def galeRawPoly (S : Finset ℤ) : ℚ[X] :=
  ∏ j ∈ S, (X - C (j : ℚ))

/-- **`galeRawPoly S` is monic of degree `S.card`.** -/
theorem galeRawPoly_monic (S : Finset ℤ) : (galeRawPoly S).Monic :=
  Polynomial.monic_prod_X_sub_C (fun j : ℤ => (j : ℚ)) S

/-- **`galeRawPoly S ≠ 0`.** -/
theorem galeRawPoly_ne_zero (S : Finset ℤ) : galeRawPoly S ≠ 0 :=
  (galeRawPoly_monic S).ne_zero

/-- **`(galeRawPoly S).natDegree = S.card`.** -/
theorem galeRawPoly_natDegree (S : Finset ℤ) : (galeRawPoly S).natDegree = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [galeRawPoly]
  | insert j s hj ih =>
    have hprod_ne : (∏ x ∈ s, (X - C (x : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => Polynomial.X_sub_C_ne_zero (x : ℚ)
    unfold galeRawPoly
    rw [Finset.prod_insert hj, (Polynomial.monic_X_sub_C (j : ℚ)).natDegree_mul' hprod_ne,
      Polynomial.natDegree_X_sub_C, Finset.card_insert_of_notMem hj]
    change 1 + (galeRawPoly s).natDegree = s.card + 1
    omega

/-- **Evaluation of `galeRawPoly S` at `t : ℚ` is `∏_{j ∈ S} (t - j)`.** -/
theorem galeRawPoly_eval (S : Finset ℤ) (t : ℚ) :
    (galeRawPoly S).eval t = ∏ j ∈ S, (t - (j : ℚ)) := by
  unfold galeRawPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => by simp

/-- **Sign factor `ε_S ∈ {±1}` orienting `galeRawPoly S` to be nonnegative on `[a, b]`.** -/
def galeSign (a b : ℤ) (S : Finset ℤ) : ℚ :=
  if h : ((Finset.Icc a b) \ S).Nonempty then
    let i₀ := ((Finset.Icc a b) \ S).min' h
    if Even ((S.filter fun j => i₀ < j).card) then 1 else -1
  else 1

/-- **`galeSign a b S` is nonzero (`±1`).** -/
theorem galeSign_ne_zero (a b : ℤ) (S : Finset ℤ) : galeSign a b S ≠ 0 := by
  unfold galeSign
  by_cases h : ((Finset.Icc a b) \ S).Nonempty
  · simp only [h, ↓reduceDIte]
    split_ifs <;> norm_num
  · simp [h]

/-- **Square of `galeSign` is `1`.** -/
theorem galeSign_sq (a b : ℤ) (S : Finset ℤ) : galeSign a b S * galeSign a b S = 1 := by
  unfold galeSign
  by_cases h : ((Finset.Icc a b) \ S).Nonempty
  · simp only [h, ↓reduceDIte]
    split_ifs <;> norm_num
  · simp [h]

/-- **Signed Gale polynomial `g_S(X) = ε_S * ∏_{j ∈ S} (X - j)` in `ℚ[X]`.** -/
noncomputable def galePoly (a b : ℤ) (S : Finset ℤ) : ℚ[X] :=
  C (galeSign a b S) * galeRawPoly S

/-- **`galePoly a b S` has `natDegree = S.card`.** -/
theorem galePoly_natDegree (a b : ℤ) (S : Finset ℤ) : (galePoly a b S).natDegree = S.card := by
  unfold galePoly
  rw [Polynomial.natDegree_C_mul (galeSign_ne_zero a b S), galeRawPoly_natDegree]

-- Helper: for any `S ∈ galeSets a b d` and two elements `i₀, i ∈ [a, b] \ S`, the counts of
-- `S`-elements strictly above `i₀` and strictly above `i` have the same parity.
private theorem gale_gt_count_parity_eq {a b : ℤ} {d : ℕ} {S : Finset ℤ}
    (hS : IsGaleEven a b d S) {i₀ i : ℤ}
    (hi₀_mem : i₀ ∈ Finset.Icc a b) (hi₀_nmem : i₀ ∉ S)
    (hi_mem : i ∈ Finset.Icc a b) (hi_nmem : i ∉ S) :
    Even ((S.filter fun j => i₀ < j).card) ↔ Even ((S.filter fun j => i < j).card) := by
  have hsplit : ∀ u v : ℤ, u ∈ Finset.Icc a b → u ∉ S → v ∈ Finset.Icc a b → v ∉ S → u < v →
      (Even ((S.filter fun j => u < j).card) ↔ Even ((S.filter fun j => v < j).card)) := by
    intro u v hu_m hu_n hv_m hv_n huv
    have hdisj : Disjoint (S.filter fun j => v < j) (S.filter fun j => u ≤ j ∧ j ≤ v) := by
      rw [Finset.disjoint_filter]
      intro j _ hj1 hj2; omega
    have hunion : (S.filter fun j => u < j) =
        (S.filter fun j => v < j) ∪ (S.filter fun j => u ≤ j ∧ j ≤ v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hjS, hju⟩
        by_cases hjv : v < j
        · exact Or.inl ⟨hjS, hjv⟩
        · exact Or.inr ⟨hjS, by omega, by omega⟩
      · rintro (⟨hjS, hjv⟩ | ⟨hjS, hju, hjv⟩)
        · exact ⟨hjS, by omega⟩
        · have hne : j ≠ u := fun he => hu_n (he ▸ hjS)
          exact ⟨hjS, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hev := hS.2.2 u hu_m v hv_m huv hu_n hv_n
    rw [Nat.even_add]
    tauto
  rcases lt_trichotomy i₀ i with hlt | rfl | hgt
  · exact hsplit i₀ i hi₀_mem hi₀_nmem hi_mem hi_nmem hlt
  · rfl
  · exact (hsplit i i₀ hi_mem hi_nmem hi₀_mem hi₀_nmem hgt).symm

/-- **Exact Vandermonde-product identity for Gale slacks: for `S ∈ galeSets a b d` and `i ∈ [a, b]`,
`(galePoly a b S).eval (i : ℚ) = ∏ j ∈ S, |(j : ℚ) - (i : ℚ)|`.** -/
theorem galePoly_eval_eq_prod_abs {a b : ℤ} {d : ℕ} {S : Finset ℤ}
    (hS : IsGaleEven a b d S) {i : ℤ} (hi : i ∈ Finset.Icc a b) :
    (galePoly a b S).eval (i : ℚ) = ∏ j ∈ S, |(j : ℚ) - (i : ℚ)| := by
  by_cases hiS : i ∈ S
  · have h1 : (galePoly a b S).eval (i : ℚ) = 0 := by
      simp only [galePoly, Polynomial.eval_mul, Polynomial.eval_C, galeRawPoly_eval]
      rw [Finset.prod_eq_zero hiS (by simp), mul_zero]
    have h2 : ∏ j ∈ S, |(j : ℚ) - (i : ℚ)| = 0 :=
      Finset.prod_eq_zero hiS (by simp)
    rw [h1, h2]
  · have hne : ((Finset.Icc a b) \ S).Nonempty := ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiS⟩⟩
    let i₀ := ((Finset.Icc a b) \ S).min' hne
    have hi₀_mem : i₀ ∈ (Finset.Icc a b) \ S := Finset.min'_mem _ hne
    rcases Finset.mem_sdiff.mp hi₀_mem with ⟨hi₀_icc, hi₀_nmem⟩
    have hpar : Even ((S.filter fun j => i₀ < j).card) ↔ Even ((S.filter fun j => i < j).card) :=
      gale_gt_count_parity_eq hS hi₀_icc hi₀_nmem hi hiS
    have hsign_eq : galeSign a b S =
        (-1 : ℚ) ^ (S.filter fun j => i < j).card := by
      have hsign_def : galeSign a b S = if Even ((S.filter fun j => i₀ < j).card) then 1 else -1 := by
        simp [galeSign, hne, i₀]
      rw [hsign_def]
      by_cases hev : Even ((S.filter fun j => i < j).card)
      · have hev0 : Even ((S.filter fun j => i₀ < j).card) := hpar.mpr hev
        simp [hev0, hev.neg_one_pow]
      · have hev0 : ¬ Even ((S.filter fun j => i₀ < j).card) := fun h => hev (hpar.mp h)
        have hodd : Odd ((S.filter fun j => i < j).card) := Nat.not_even_iff_odd.mp hev
        simp [hev0, hodd.neg_one_pow]
    have hprod : (∏ j ∈ S, ((i : ℚ) - (j : ℚ))) =
        (-1 : ℚ) ^ (S.filter fun j => i < j).card * ∏ j ∈ S, |(j : ℚ) - (i : ℚ)| := by
      have hfac : ∀ j ∈ S, ((i : ℚ) - (j : ℚ)) =
          (if i < j then (-1 : ℚ) else 1) * |(j : ℚ) - (i : ℚ)| := by
        intro j hjS
        have hne_ji : j ≠ i := fun h => hiS (h ▸ hjS)
        by_cases hij : i < j
        · have hij_q : (0 : ℚ) < (j : ℚ) - (i : ℚ) := by
            exact_mod_cast (by omega : (0 : ℤ) < j - i)
          simp only [hij, ↓reduceIte, abs_of_pos hij_q]
          ring
        · have hji_q : (0 : ℚ) < (i : ℚ) - (j : ℚ) := by
            exact_mod_cast (by omega : (0 : ℤ) < i - j)
          have hij'_q : (j : ℚ) - (i : ℚ) < 0 := by linarith
          simp only [hij, ↓reduceIte, abs_of_neg hij'_q]
          ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
      congr 1
      have hpow : (∏ j ∈ S, if i < j then (-1 : ℚ) else 1) =
          (-1 : ℚ) ^ (S.filter fun j => i < j).card := by
        simp [Finset.prod_ite, Finset.prod_const]
      exact hpow
    simp only [galePoly, Polynomial.eval_mul, Polynomial.eval_C, galeRawPoly_eval]
    rw [hsign_eq, hprod, ← mul_assoc, ← pow_add, ← two_mul]
    simp

/-- **Every Gale polynomial is nonnegative on `[a, b]`.** -/
theorem galePoly_eval_nonneg {a b : ℤ} {d : ℕ} {S : Finset ℤ}
    (hS : IsGaleEven a b d S) {i : ℤ} (hi : i ∈ Finset.Icc a b) :
    0 ≤ (galePoly a b S).eval (i : ℚ) := by
  rw [galePoly_eval_eq_prod_abs hS hi]
  exact Finset.prod_nonneg fun j _ => abs_nonneg _

/-- **Gale polyhedron `H_Gale(a, b, d) ⊆ ℚ^d` cut out by all `d`-element Gale-even facets.** -/
def galePolyhedron (a b : ℤ) (d : ℕ) : Set (Fin d → ℚ) :=
  {x | ∀ S ∈ galeSets a b d, 0 ≤ polyEvalVec (galePoly a b S) x}

/-- **Gale polyhedron is a rational polyhedron (`IsRationalPolyhedron`).** -/
theorem galePolyhedron_isRationalPolyhedron (a b : ℤ) (d : ℕ) :
    IsRationalPolyhedron (galePolyhedron a b d) := by
  classical
  let L : List (Finset ℤ) := (galeSets a b d).toList
  let m : ℕ := L.length
  let A : Matrix (Fin m) (Fin d) ℚ :=
    Matrix.of fun i => polyCoeffsVec d (galePoly a b L[i])
  let rhs : Fin m → ℚ := fun i => (galePoly a b L[i]).coeff 0
  refine ⟨m, A, rhs, ?_⟩
  ext x
  simp only [galePolyhedron, Set.mem_ofPred_eq]
  constructor
  · intro h i
    change A i ⬝ᵥ x ≤ rhs i
    dsimp only [A, Matrix.of_apply, rhs]
    have hmem : L[i.val] ∈ galeSets a b d :=
      Finset.mem_toList.mp (List.getElem_mem _)
    exact (zero_le_polyEvalVec_iff _ x).mp (h L[i.val] hmem)
  · intro h S hS
    have hmemL : S ∈ L := Finset.mem_toList.mpr hS
    rcases List.mem_iff_getElem.mp hmemL with ⟨i, hi, rfl⟩
    have hi_le := h ⟨i, hi⟩
    change A ⟨i, hi⟩ ⬝ᵥ x ≤ rhs ⟨i, hi⟩ at hi_le
    dsimp only [A, Matrix.of_apply, rhs] at hi_le
    exact (zero_le_polyEvalVec_iff _ x).mpr hi_le

end GalePolynomials

/-! ## Section 3: Constructive Proof of Gale's Evenness Characterization -/

section GaleEvennessProof

/-- **Forward inclusion: `cyclicPolyIcc a b d ⊆ galePolyhedron a b d`.** -/
theorem cyclicPolyIcc_subset_galePolyhedron (a b : ℤ) (d : ℕ) :
    cyclicPolyIcc a b d ⊆ galePolyhedron a b d := by
  intro x hx S hS
  have hS_even : IsGaleEven a b d S := mem_galeSets_iff.mp hS
  have hdeg : (galePoly a b S).natDegree ≤ d := by
    rw [galePoly_natDegree]
    exact hS_even.2.1.le
  rw [zero_le_polyEvalVec_iff]
  apply dot_le_of_mem_convexHull _ hx
  intro v hv
  simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hv
  rcases hv with ⟨i, hi, rfl⟩
  rw [← zero_le_polyEvalVec_iff, polyEvalVec_momentPt hdeg]
  exact galePoly_eval_nonneg hS_even (Finset.mem_Icc.mpr hi)

-- Helper: factoring a nonzero polynomial of degree at most `S.card` vanishing on `S : Finset ℤ`.
private theorem polynomial_eq_leading_mul_prod_of_roots {d : ℕ} {p : ℚ[X]} (hp0 : p ≠ 0)
    (hpdeg : p.natDegree ≤ d) {S : Finset ℤ} (hScard : S.card = d)
    (hroots : ∀ j ∈ S, p.eval (j : ℚ) = 0) :
    p = C p.leadingCoeff * galeRawPoly S := by
  let SQ : Finset ℚ := S.image (Int.cast : ℤ → ℚ)
  have hSQ_card : SQ.card = S.card :=
    Finset.card_image_of_injective S Int.cast_injective
  have hle : p.natDegree ≤ SQ.card := by omega
  have hS_roots : ∀ x ∈ SQ, p.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hjS, rfl⟩
    exact hroots j hjS
  have hproots : p.roots = SQ.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS_roots hle hp0
  have hcard_eq : Multiset.card p.roots = p.natDegree := by
    have h1 := Polynomial.card_roots' p
    have h2 : Multiset.card p.roots = SQ.card := by rw [hproots]; rfl
    omega
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_eq
  have hprod_eq : (p.roots.map fun a => X - C a).prod = galeRawPoly S := by
    rw [hproots]
    change (SQ.val.map fun a => X - C a).prod = ∏ j ∈ S, (X - C (j : ℚ))
    have hfin : (SQ.val.map fun a => X - C a).prod = ∏ x ∈ SQ, (X - C x) := rfl
    rw [hfin]
    exact Finset.prod_image (fun j₁ _ j₂ _ heq => Int.cast_injective heq)
  conv_lhs => rw [← hfac]
  rw [hprod_eq]

-- Helper: a polynomial of degree `≤ d` nonnegative on `[a, b]` with `d` integer roots `S` in
-- `[a, b]` forces `S` to satisfy Gale's evenness condition and aligns with `galePoly a b S`.
private theorem isGaleEven_and_pos_scale_of_d_roots {a b : ℤ} {d : ℕ} (hd_lt : d < (Finset.Icc a b).card)
    {p : ℚ[X]} (hp0 : p ≠ 0) (hpdeg : p.natDegree ≤ d)
    (hp_nonneg : ∀ i ∈ Finset.Icc a b, 0 ≤ p.eval (i : ℚ))
    {S : Finset ℤ} (hS_eq : S = (Finset.Icc a b : Finset ℤ).filter fun i : ℤ => p.eval (i : ℚ) = 0)
    (hScard : S.card = d) :
    IsGaleEven a b d S ∧ ∃ α : ℚ, 0 < α ∧ p = C α * galePoly a b S := by
  have hp_eq := polynomial_eq_leading_mul_prod_of_roots hp0 hpdeg hScard fun j hj => by
    rw [hS_eq] at hj
    exact (Finset.mem_filter.mp hj).2
  have hS_sub : S ⊆ Finset.Icc a b := by
    rw [hS_eq]; exact Finset.filter_subset _ _
  have hp_pos_outside : ∀ i ∈ Finset.Icc a b, i ∉ S → 0 < p.eval (i : ℚ) := by
    intro i hi hin
    have hne : p.eval (i : ℚ) ≠ 0 := fun h0 => hin (hS_eq ▸ Finset.mem_filter.mpr ⟨hi, h0⟩)
    exact lt_of_le_of_ne (hp_nonneg i hi) (Ne.symm hne)
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hGale : IsGaleEven a b d S := by
    refine ⟨hS_sub, hScard, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt hn1 hn2 => ?_⟩
    have hp1 : 0 < p.eval (ℓ₁ : ℚ) := hp_pos_outside ℓ₁ hℓ₁ hn1
    have hp2 : 0 < p.eval (ℓ₂ : ℚ) := hp_pos_outside ℓ₂ hℓ₂ hn2
    have hprod_pos : 0 < p.eval (ℓ₁ : ℚ) * p.eval (ℓ₂ : ℚ) := mul_pos hp1 hp2
    have heval_prod : p.eval (ℓ₁ : ℚ) * p.eval (ℓ₂ : ℚ) =
        (p.leadingCoeff * p.leadingCoeff) *
          ((-1 : ℚ) ^ (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card *
            ∏ j ∈ S, (|(ℓ₁ : ℚ) - (j : ℚ)| * |(ℓ₂ : ℚ) - (j : ℚ)|)) := by
      have hpe1 : p.eval (ℓ₁ : ℚ) = p.leadingCoeff * ∏ j ∈ S, ((ℓ₁ : ℚ) - (j : ℚ)) := by
        conv_lhs => rw [hp_eq]
        simp [galeRawPoly_eval]
      have hpe2 : p.eval (ℓ₂ : ℚ) = p.leadingCoeff * ∏ j ∈ S, ((ℓ₂ : ℚ) - (j : ℚ)) := by
        conv_lhs => rw [hp_eq]
        simp [galeRawPoly_eval]
      rw [hpe1, hpe2]
      have hcomb : (p.leadingCoeff * ∏ j ∈ S, ((ℓ₁ : ℚ) - (j : ℚ))) *
          (p.leadingCoeff * ∏ j ∈ S, ((ℓ₂ : ℚ) - (j : ℚ))) =
          (p.leadingCoeff * p.leadingCoeff) *
            ∏ j ∈ S, (((ℓ₁ : ℚ) - (j : ℚ)) * ((ℓ₂ : ℚ) - (j : ℚ))) := by
        calc (p.leadingCoeff * ∏ j ∈ S, ((ℓ₁ : ℚ) - (j : ℚ))) *
              (p.leadingCoeff * ∏ j ∈ S, ((ℓ₂ : ℚ) - (j : ℚ)))
            = (p.leadingCoeff * p.leadingCoeff) *
                ((∏ j ∈ S, ((ℓ₁ : ℚ) - (j : ℚ))) * (∏ j ∈ S, ((ℓ₂ : ℚ) - (j : ℚ)))) := by ring
          _ = (p.leadingCoeff * p.leadingCoeff) *
                ∏ j ∈ S, (((ℓ₁ : ℚ) - (j : ℚ)) * ((ℓ₂ : ℚ) - (j : ℚ))) := by
              rw [← Finset.prod_mul_distrib]
      rw [hcomb]
      congr 1
      have hterm : ∀ j ∈ S, ((ℓ₁ : ℚ) - (j : ℚ)) * ((ℓ₂ : ℚ) - (j : ℚ)) =
          (if ℓ₁ ≤ j ∧ j ≤ ℓ₂ then (-1 : ℚ) else 1) *
            (|(ℓ₁ : ℚ) - (j : ℚ)| * |(ℓ₂ : ℚ) - (j : ℚ)|) := by
        intro j hjS
        have hne1 : j ≠ ℓ₁ := fun h => hn1 (h ▸ hjS)
        have hne2 : j ≠ ℓ₂ := fun h => hn2 (h ▸ hjS)
        split_ifs with hmid
        · have h1 : (ℓ₁ : ℚ) - (j : ℚ) < 0 := by exact_mod_cast (by omega : ℓ₁ - j < 0)
          have h2 : (0 : ℚ) < (ℓ₂ : ℚ) - (j : ℚ) := by exact_mod_cast (by omega : 0 < ℓ₂ - j)
          rw [abs_of_neg h1, abs_of_pos h2]
          ring
        · have hcases : j < ℓ₁ ∨ ℓ₂ < j := by omega
          rcases hcases with hleft | hright
          · have h1 : (0 : ℚ) < (ℓ₁ : ℚ) - (j : ℚ) := by exact_mod_cast (by omega : 0 < ℓ₁ - j)
            have h2 : (0 : ℚ) < (ℓ₂ : ℚ) - (j : ℚ) := by exact_mod_cast (by omega : 0 < ℓ₂ - j)
            rw [abs_of_pos h1, abs_of_pos h2]
            ring
          · have h1 : (ℓ₁ : ℚ) - (j : ℚ) < 0 := by exact_mod_cast (by omega : ℓ₁ - j < 0)
            have h2 : (ℓ₂ : ℚ) - (j : ℚ) < 0 := by exact_mod_cast (by omega : ℓ₂ - j < 0)
            rw [abs_of_neg h1, abs_of_neg h2]
            ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      congr 1
      simp [Finset.prod_ite, Finset.prod_const]
    rw [heval_prod] at hprod_pos
    have hlc2_pos : 0 < p.leadingCoeff * p.leadingCoeff := mul_self_pos.mpr hlc_ne
    have habs_pos : 0 < ∏ j ∈ S, (|(ℓ₁ : ℚ) - (j : ℚ)| * |(ℓ₂ : ℚ) - (j : ℚ)|) := by
      apply Finset.prod_pos
      intro j hjS
      have hne1 : j ≠ ℓ₁ := fun h => hn1 (h ▸ hjS)
      have hne2 : j ≠ ℓ₂ := fun h => hn2 (h ▸ hjS)
      have h1 : 0 < |(ℓ₁ : ℚ) - (j : ℚ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne1.symm))
      have h2 : 0 < |(ℓ₂ : ℚ) - (j : ℚ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne2.symm))
      exact mul_pos h1 h2
    by_contra hnot
    have hodd := Nat.not_even_iff_odd.mp hnot
    have hneg1 : (-1 : ℚ) ^ (S.filter fun j => ℓ₁ ≤ j ∧ j ≤ ℓ₂).card = -1 := hodd.neg_one_pow
    rw [hneg1] at hprod_pos
    nlinarith [mul_pos hlc2_pos habs_pos]
  refine ⟨hGale, p.leadingCoeff * galeSign a b S, ?_, ?_⟩
  · have hex_out : ∃ i₀ ∈ Finset.Icc a b, i₀ ∉ S := by
      by_contra hno
      push Not at hno
      have hsub : Finset.Icc a b ⊆ S := fun i hi => hno i hi
      have hle := Finset.card_le_card hsub
      omega
    rcases hex_out with ⟨i₀, hi₀, hi₀_nmem⟩
    have hp_i₀ : 0 < p.eval (i₀ : ℚ) := hp_pos_outside i₀ hi₀ hi₀_nmem
    have hg_i₀ : 0 < (galePoly a b S).eval (i₀ : ℚ) := by
      rw [galePoly_eval_eq_prod_abs hGale hi₀]
      apply Finset.prod_pos
      intro j hjS
      have hne : j ≠ i₀ := fun h => hi₀_nmem (h ▸ hjS)
      exact abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hrel : p.eval (i₀ : ℚ) = (p.leadingCoeff * galeSign a b S) * (galePoly a b S).eval (i₀ : ℚ) := by
      conv_lhs => rw [hp_eq]
      simp only [galePoly, Polynomial.eval_mul, Polynomial.eval_C]
      have hsq := galeSign_sq a b S
      calc p.leadingCoeff * (galeRawPoly S).eval (i₀ : ℚ)
          = p.leadingCoeff * (galeSign a b S * galeSign a b S) * (galeRawPoly S).eval (i₀ : ℚ) := by
            rw [hsq, mul_one]
        _ = p.leadingCoeff * galeSign a b S * (galeSign a b S * (galeRawPoly S).eval (i₀ : ℚ)) := by
            ring
    rw [hrel] at hp_i₀
    exact pos_of_mul_pos_left hp_i₀ (le_of_lt hg_i₀)
  · conv_lhs => rw [hp_eq]
    unfold galePoly
    calc C p.leadingCoeff * galeRawPoly S
        = C (p.leadingCoeff * (galeSign a b S * galeSign a b S)) * galeRawPoly S := by
          rw [galeSign_sq, mul_one]
      _ = C (p.leadingCoeff * galeSign a b S) * (C (galeSign a b S) * galeRawPoly S) := by
          simp only [C_mul, mul_assoc]

-- Helper: constructive polynomial root-tilting down to `d` roots in `[a, b]`, yielding an
-- explicit violated Gale inequality `polyEvalVec (galePoly a b S) x < 0`.
private theorem tilt_to_violated_gale {a b : ℤ} {d : ℕ} (hd_lt : d < (Finset.Icc a b).card)
    {x : Fin d → ℚ} :
    ∀ k : ℕ, ∀ q : ℚ[X],
      q.natDegree ≤ d →
      (∀ i ∈ Finset.Icc a b, 0 ≤ q.eval (i : ℚ)) →
      polyEvalVec q x < 0 →
      d - ((Finset.Icc a b : Finset ℤ).filter fun i : ℤ => q.eval (i : ℚ) = 0).card ≤ k →
      ∃ S ∈ galeSets a b d, polyEvalVec (galePoly a b S) x < 0 := by
  intro k
  induction k with
  | zero =>
    intro q hdeg hnn hxlt hk0
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, polyEvalVec_zero] at hxlt; linarith
    let Z : Finset ℤ := (Finset.Icc a b : Finset ℤ).filter fun i : ℤ => q.eval (i : ℚ) = 0
    have hZ_card_le : Z.card ≤ d := by
      let ZQ : Finset ℚ := Z.image (Int.cast : ℤ → ℚ)
      have hZQ_sub : ZQ.val ⊆ q.roots := by
        intro r hr
        have hr' : r ∈ ZQ := hr
        rcases Finset.mem_image.mp hr' with ⟨j, hjZ, rfl⟩
        exact (Polynomial.mem_roots hq0).mpr (Finset.mem_filter.mp hjZ).2
      have hcard_r := Polynomial.card_le_degree_of_subset_roots hZQ_sub
      have hZQ_eq : ZQ.card = Z.card := Finset.card_image_of_injective Z Int.cast_injective
      omega
    have hZ_eq_d : Z.card = d := by
      change d - Z.card ≤ 0 at hk0
      omega
    obtain ⟨hGale, α, hα_pos, hq_fac⟩ :=
      isGaleEven_and_pos_scale_of_d_roots hd_lt hq0 hdeg hnn rfl hZ_eq_d
    refine ⟨Z, mem_galeSets_iff.mpr hGale, ?_⟩
    rw [hq_fac, polyEvalVec_smul] at hxlt
    nlinarith
  | succ k ih =>
    intro q hdeg hnn hxlt hk_succ
    let Z : Finset ℤ := (Finset.Icc a b : Finset ℤ).filter fun i : ℤ => q.eval (i : ℚ) = 0
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, polyEvalVec_zero] at hxlt; linarith
    have hZ_card_le : Z.card ≤ d := by
      let ZQ : Finset ℚ := Z.image (Int.cast : ℤ → ℚ)
      have hZQ_sub : ZQ.val ⊆ q.roots := by
        intro r hr
        have hr' : r ∈ ZQ := hr
        rcases Finset.mem_image.mp hr' with ⟨j, hjZ, rfl⟩
        exact (Polynomial.mem_roots hq0).mpr (Finset.mem_filter.mp hjZ).2
      have hcard_r := Polynomial.card_le_degree_of_subset_roots hZQ_sub
      have hZQ_eq : ZQ.card = Z.card := Finset.card_image_of_injective Z Int.cast_injective
      omega
    by_cases hZ_full : Z.card = d
    · have hk_rem : d - Z.card ≤ k := by omega
      exact ih q hdeg hnn hxlt hk_rem
    · have hZ_lt : Z.card < d := lt_of_le_of_ne hZ_card_le hZ_full
      have hZ_sub : Z ⊆ Finset.Icc a b := Finset.filter_subset _ _
      have hrem_card : d - Z.card ≤ ((Finset.Icc a b) \ Z).card := by
        rw [Finset.card_sdiff_of_subset hZ_sub]
        omega
      obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hrem_card
      let T : Finset ℤ := Z ∪ U
      have hU_disj : Disjoint Z U :=
        Finset.disjoint_sdiff.mono_right hU_sub
      have hT_sub : T ⊆ Finset.Icc a b := by
        apply Finset.union_subset hZ_sub (hU_sub.trans Finset.sdiff_subset)
      have hT_card : T.card = d := by
        rw [Finset.card_union_of_disjoint hU_disj, hU_card]
        omega
      have hex_out : ∃ i₀ ∈ Finset.Icc a b, i₀ ∉ T := by
        by_contra hno
        push Not at hno
        have hle := Finset.card_le_card (fun i hi => hno i hi : Finset.Icc a b ⊆ T)
        omega
      rcases hex_out with ⟨i₀, hi₀_icc, hi₀_nT⟩
      let r₀ : ℚ[X] := galeRawPoly T
      have hr₀_deg : r₀.natDegree ≤ d := by
        change (galeRawPoly T).natDegree ≤ d
        rw [galeRawPoly_natDegree, hT_card]
      have hr₀_roots : ∀ j ∈ T, r₀.eval (j : ℚ) = 0 := fun j hj => by
        simp only [r₀, galeRawPoly_eval]
        exact Finset.prod_eq_zero hj (by simp)
      have hr₀_ne : ∀ i ∉ T, r₀.eval (i : ℚ) ≠ 0 := fun i hi => by
        simp only [r₀, galeRawPoly_eval, Finset.prod_ne_zero_iff, sub_ne_zero]
        intro j hj
        exact Int.cast_injective.ne (fun heq => hi (heq ▸ hj))
      let jumpToT (p : ℚ[X]) (hp_deg : p.natDegree ≤ d)
          (hp_nn : ∀ i ∈ Finset.Icc a b, 0 ≤ p.eval (i : ℚ))
          (hp_x : polyEvalVec p x < 0)
          (hp_roots : ∀ j ∈ T, p.eval (j : ℚ) = 0) :
          ∃ S ∈ galeSets a b d, polyEvalVec (galePoly a b S) x < 0 := by
        have hT_sub_Z : T ⊆ (Finset.Icc a b).filter fun i => p.eval (i : ℚ) = 0 := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨hT_sub hj, hp_roots j hj⟩
        have hcard_le := Finset.card_le_card hT_sub_Z
        exact ih p hp_deg hp_nn hp_x (by omega)
      let pivotWith (r : ℚ[X]) (hr_deg : r.natDegree ≤ d)
          (hr_Z : ∀ j ∈ Z, r.eval (j : ℚ) = 0)
          (hr_x : polyEvalVec r x ≤ 0)
          (hr_neg : ∃ i ∈ Finset.Icc a b, r.eval (i : ℚ) < 0) :
          ∃ S ∈ galeSets a b d, polyEvalVec (galePoly a b S) x < 0 := by
        let negSet : Finset ℤ := (Finset.Icc a b).filter fun i => r.eval (i : ℚ) < 0
        have hneg_ne : negSet.Nonempty := by
          rcases hr_neg with ⟨i, hi, hlt⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
        let ratio : ℤ → ℚ := fun i => q.eval (i : ℚ) / (-r.eval (i : ℚ))
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := negSet.exists_min_image ratio hneg_ne
        let lam : ℚ := ratio iStar
        have hiStar_icc : iStar ∈ Finset.Icc a b := (Finset.mem_filter.mp hiStar_mem).1
        have hiStar_rlt : r.eval (iStar : ℚ) < 0 := (Finset.mem_filter.mp hiStar_mem).2
        have hq_pos_on_neg : ∀ i ∈ negSet, 0 < q.eval (i : ℚ) := by
          intro i hi
          have hi_icc : i ∈ Finset.Icc a b := (Finset.mem_filter.mp hi).1
          have hi_rlt : r.eval (i : ℚ) < 0 := (Finset.mem_filter.mp hi).2
          have hi_nZ : i ∉ Z := fun h => by linarith [hr_Z i h]
          have hne0 : q.eval (i : ℚ) ≠ 0 := fun h0 => hi_nZ (Finset.mem_filter.mpr ⟨hi_icc, h0⟩)
          exact lt_of_le_of_ne (hnn i hi_icc) (Ne.symm hne0)
        have hlam_pos : 0 < lam := by
          dsimp only [lam, ratio]
          exact div_pos (hq_pos_on_neg iStar hiStar_mem) (neg_pos.mpr hiStar_rlt)
        let q' : ℚ[X] := q + C lam * r
        have hq'_deg : q'.natDegree ≤ d := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hdeg ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) hr_deg
        have hq'_nn : ∀ i ∈ Finset.Icc a b, 0 ≤ q'.eval (i : ℚ) := by
          intro i hi
          simp only [q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          by_cases hir : r.eval (i : ℚ) < 0
          · have him : i ∈ negSet := Finset.mem_filter.mpr ⟨hi, hir⟩
            have hle := hiStar_min i him
            have hden : 0 < -r.eval (i : ℚ) := neg_pos.mpr hir
            have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hden)
            rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
            dsimp only [lam] at hmul ⊢
            linarith
          · have hir_nn : 0 ≤ r.eval (i : ℚ) := not_lt.mp hir
            exact add_nonneg (hnn i hi) (mul_nonneg (le_of_lt hlam_pos) hir_nn)
        have hq'_x : polyEvalVec q' x < 0 := by
          rw [polyEvalVec_add, polyEvalVec_smul]
          nlinarith
        let Z' : Finset ℤ := (Finset.Icc a b : Finset ℤ).filter fun i : ℤ => q'.eval (i : ℚ) = 0
        have hZ_sub_Z' : Z ⊆ Z' := by
          intro j hj
          have hj_icc : j ∈ Finset.Icc a b := hZ_sub hj
          have hj_q : q.eval (j : ℚ) = 0 := (Finset.mem_filter.mp hj).2
          have hj_r : r.eval (j : ℚ) = 0 := hr_Z j hj
          refine Finset.mem_filter.mpr ⟨hj_icc, ?_⟩
          simp [q', hj_q, hj_r]
        have hiStar_root : q'.eval (iStar : ℚ) = 0 := by
          simp only [q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, lam, ratio]
          have hne0' : r.eval (iStar : ℚ) ≠ 0 := ne_of_lt hiStar_rlt
          field_simp [hne0']
          ring
        have hiStar_nZ : iStar ∉ Z := fun h => by linarith [hr_Z iStar h]
        have hss : Z ⊂ Z' :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hZ_sub_Z', fun heq =>
            hiStar_nZ (heq ▸ Finset.mem_filter.mpr ⟨hiStar_icc, hiStar_root⟩)⟩
        have hcard_lt : Z.card < Z'.card := Finset.card_lt_card hss
        have hZ_rem : d - Z'.card ≤ k := by
          change d - Z.card ≤ k + 1 at hk_succ
          omega
        exact ih q' hq'_deg hq'_nn hq'_x hZ_rem
      by_cases hx_r0 : polyEvalVec r₀ x < 0
      · by_cases hall : ∀ i ∈ Finset.Icc a b, 0 ≤ r₀.eval (i : ℚ)
        · exact jumpToT r₀ hr₀_deg hall hx_r0 hr₀_roots
        · push Not at hall
          exact pivotWith r₀ hr₀_deg (fun j hj => hr₀_roots j (Finset.mem_union_left U hj))
            (le_of_lt hx_r0) hall
      · have hx_neg_r0 : polyEvalVec (-r₀) x ≤ 0 := by
          rw [polyEvalVec_neg]
          linarith
        by_cases hall_neg : ∀ i ∈ Finset.Icc a b, 0 ≤ (-r₀).eval (i : ℚ)
        · by_cases hx_pos : 0 < polyEvalVec r₀ x
          · have hx_lt : polyEvalVec (-r₀) x < 0 := by rw [polyEvalVec_neg]; linarith
            have hdeg_neg : (-r₀).natDegree ≤ d := by simpa using hr₀_deg
            exact jumpToT (-r₀) hdeg_neg hall_neg hx_lt fun j hj => by simp [hr₀_roots j hj]
          · have hx_eq0 : polyEvalVec r₀ x = 0 := le_antisymm (not_lt.mp hx_pos) (not_lt.mp hx_r0)
            have hle := hall_neg i₀ hi₀_icc
            simp only [Polynomial.eval_neg, neg_nonneg] at hle
            have h_neg_r0 : r₀.eval (i₀ : ℚ) < 0 := lt_of_le_of_ne hle (hr₀_ne i₀ hi₀_nT)
            exact pivotWith r₀ hr₀_deg (fun j hj => hr₀_roots j (Finset.mem_union_left U hj))
              (le_of_eq hx_eq0) ⟨i₀, hi₀_icc, h_neg_r0⟩
        · push Not at hall_neg
          have hdeg_neg : (-r₀).natDegree ≤ d := by simpa using hr₀_deg
          exact pivotWith (-r₀) hdeg_neg
            (fun j hj => by simp [hr₀_roots j (Finset.mem_union_left U hj)])
            hx_neg_r0 hall_neg

/-- **Constructive Gale's Evenness Theorem (eliminating external citations `[4, 7]`):**
for every integer interval `[a, b]` with `d < (b - a + 1).toNat` (and `a ≤ b`),
`cyclicPolyIcc a b d = galePolyhedron a b d`. -/
theorem cyclicPolyIcc_eq_galePolyhedron {a b : ℤ} {d : ℕ} (hab : a ≤ b)
    (hd : d < (b - a + 1).toNat) :
    cyclicPolyIcc a b d = galePolyhedron a b d := by
  classical
  apply Set.eq_of_subset_of_subset (cyclicPolyIcc_subset_galePolyhedron a b d)
  intro x hx
  by_contra hx_nmem
  let m := (b - a + 1).toNat
  let v := intervalVert a m d
  have hrange : Set.range v = (cyclicVertsIcc a b d : Set (Fin d → ℚ)) :=
    range_intervalVert_eq_cyclicVertsIcc hab d
  let w : Fin m → Fin (d + 1) → ℚ := fun i => Fin.cons 1 (v i)
  let x' : Fin (d + 1) → ℚ := Fin.cons 1 x
  have hx'_nmem : x' ∉ PointedCone.hull ℚ (Set.range w) := by
    intro hcone
    rw [PointedCone.mem_hull_set] at hcone
    rcases hcone with ⟨c, hsupp, hc_nn, hc_sum⟩
    rw [Finsupp.sum] at hc_sum
    have hsum1 : ∑ u ∈ c.support, c u = 1 := by
      have h0 := congrFun hc_sum 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x', Fin.cons_zero] at h0
      have hterm : ∑ u ∈ c.support, c u * u 0 = ∑ u ∈ c.support, c u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rcases hsupp hu with ⟨i, rfl⟩
        simp [w]
      linarith
    have htail_eq : c.support.centerMass c Fin.tail = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
      ext k
      have hk := congrFun hc_sum k.succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x', Fin.cons_succ] at hk
      simpa [Fin.tail] using hk
    have hmem_v : ∀ u ∈ c.support, Fin.tail u ∈ (cyclicVertsIcc a b d : Set (Fin d → ℚ)) := by
      intro u hu
      rcases hsupp hu with ⟨i, rfl⟩
      rw [← hrange]
      exact ⟨i, rfl⟩
    have hx_mem : x ∈ cyclicPolyIcc a b d := by
      rw [← htail_eq]
      exact Finset.centerMass_mem_convexHull _ (fun u hu => hc_nn u) (by linarith) hmem_v
    exact hx_nmem hx_mem
  have hdual := (mem_pointedCone_hull_range_iff_double_dual w x').not.mp hx'_nmem
  push Not at hdual
  rcases hdual with ⟨a', ha'_le, ha'_gt⟩
  let q : ℚ[X] := C (-a' 0) + ∑ k : Fin d, C (-a' k.succ) * X ^ (k.val + 1)
  have hq_deg : q.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    exact k.isLt
  have hq_c0 : q.coeff 0 = -a' 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    have hzero : (∑ k : Fin d, if (0 : ℕ) = k.val + 1 then -a' k.succ else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    linarith
  have hq_ck : ∀ k : Fin d, q.coeff (k.val + 1) = -a' k.succ := by
    intro k
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext (by omega)) hne
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hq_eval : ∀ z : Fin d → ℚ, polyEvalVec q z = -(a' ⬝ᵥ Fin.cons 1 z) := by
    intro z
    rw [polyEvalVec, hq_c0]
    simp_rw [hq_ck]
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hneg : (∑ k : Fin d, (-a' k.succ) * z k) = -(∑ k : Fin d, a' k.succ * z k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hneg]
    ring
  have hq_nn : ∀ i ∈ Finset.Icc a b, 0 ≤ q.eval (i : ℚ) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    let idx : Fin m := ⟨(i - a).toNat, by omega⟩
    have hv_idx : v idx = momentPt d (i : ℚ) := by
      simp only [v, intervalVert, idx]
      have heq : a + (((i - a).toNat : ℕ) : ℤ) = i := by omega
      rw [heq]
    rw [← polyEvalVec_momentPt hq_deg, ← hv_idx, hq_eval]
    have hle := ha'_le idx
    dsimp only [w] at hle
    linarith
  have hq_x : polyEvalVec q x < 0 := by
    rw [hq_eval]
    change -(a' ⬝ᵥ x') < 0
    linarith
  have hd_lt : d < (Finset.Icc a b).card := by
    rw [Int.card_Icc]
    omega
  obtain ⟨S, hS_mem, hS_lt⟩ := tilt_to_violated_gale hd_lt d q hq_deg hq_nn hq_x (Nat.sub_le d _)
  exact absurd (hx S hS_mem) (not_le.mpr hS_lt)

/-- **Gale's evenness characterization for `cyclicPoly n d` (`d < n`).** -/
theorem cyclicPoly_eq_galePolyhedron {n d : ℕ} (hn1 : 1 ≤ n) (hd : d < n) :
    cyclicPoly n d = galePolyhedron 1 n d := by
  apply cyclicPolyIcc_eq_galePolyhedron (by exact_mod_cast hn1)
  simpa using hd

/-- **`cyclicPolyIcc a b d` is a rational polyhedron (`IsRationalPolyhedron`) whenever
`a ≤ b` and `d < (b - a + 1).toNat`.** -/
theorem cyclicPolyIcc_isRationalPolyhedron {a b : ℤ} {d : ℕ} (hab : a ≤ b)
    (hd : d < (b - a + 1).toNat) :
    IsRationalPolyhedron (cyclicPolyIcc a b d) := by
  rw [cyclicPolyIcc_eq_galePolyhedron hab hd]
  exact galePolyhedron_isRationalPolyhedron a b d

/-- **`cyclicPoly n d` is a rational polyhedron (`IsRationalPolyhedron`) whenever `d < n`.** -/
theorem cyclicPoly_isRationalPolyhedron {n d : ℕ} (hd : d < n) :
    IsRationalPolyhedron (cyclicPoly n d) :=
  cyclicPolyIcc_isRationalPolyhedron (by omega) (by omega)

/-- **`cyclicPoly n d` is full-dimensional whenever `d < n`.** -/
theorem cyclicPoly_fullDim {n d : ℕ} (hd : d < n) : FullDim (cyclicPoly n d) :=
  cyclicPolyIcc_fullDim d (by omega)

/-- **`cyclicPoly n d` is nonempty whenever `1 ≤ n`.** -/
theorem cyclicPoly_nonempty {n d : ℕ} (hn : 1 ≤ n) : (cyclicPoly n d).Nonempty :=
  cyclicPolyIcc_nonempty (by exact_mod_cast hn) d

/-- **`cyclicPoly n d` is bounded for all `n, d`.** -/
theorem cyclicPoly_bounded (n d : ℕ) : IsBoundedRationalSet (cyclicPoly n d) :=
  cyclicPolyIcc_bounded 1 n d

end GaleEvennessProof

end PNP.BogomolovFM14GaleEvennessAndCyclicCore
