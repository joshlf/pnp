/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Chebyshev `d`-Admissible Measures, Zero-Residue Parseval, and Polynomial Extrapolation (BB14)

This module establishes the univariate Chebyshev approximation core for Artūrs Bačkurs and
Mohammad Bavarian, *"On the Sum of `L₁` Influences"*, *29th IEEE Conference on Computational
Complexity (CCC 2014)*, pp. 132–143 (`https://doi.org/10.1109/CCC.2014.21`; `arXiv:1302.4625v4`,
`https://arxiv.org/abs/1302.4625`, `https://doi.org/10.48550/arXiv.1302.4625`; *ECCC TR13-039*,
`https://eccc.weizmann.ac.il/report/2013/039/`).

## Main Results and Exact Paper Repairs

1. **Discrete `d`-Admissible Measures (`Definition 5.1`, `Remark 5.2`) and `Theorem A.1`:**
   - `DiscreteMeasure`, `IsAdmissible`, and `bb14_thm_A1_odd`: for every odd `d`, every
     `d`-admissible discrete measure `H` supported on `[-1, 1]` satisfies `‖H‖₁ ≥ d`, with equality
     forcing every nonzero atom onto a Chebyshev extremum `γ_t = cos (t π / d)` (`0 ≤ t ≤ d`).
   - **Even-`d` Refutation (`bb14_thm_A1_even_two_refutation`, `bb14_thm_A1_all_even_refutation`):**
     The unguarded statement `‖H‖₁ ≥ d` fails for every even `d ≥ 2`: at `d = 2`, the two-atom
     measure `(1/2) δ_1 - (1/2) δ_{-1}` is `2`-admissible with `‖H‖₁ = 1 < 2`, and in general
     `chebSymMeasure (k - 1)` is `2k`-admissible with `‖H‖₁ = 2k - 1 < 2k`.
2. **Purely Real Zero-Residue Construction of Optimal `H_sym` (`Lemma 5.3`):**
   - **Refutation of Published Eq. (14) (`bb14_eq14_moment_zero_eq_neg_one`):** Omitting `γ_0 = +1`
     causes the published measure in Eq. (14) to have `∫ 1 dH = -1 ≠ 0` for every odd `d = 2k + 1`.
   - **Odd-Symmetrized Repair (`chebSymMeasure`):** Placing mass
     `((-1)^{k + t} / d) c_t γ_t^{-2}` (`c_0 = c_d = 1/2`, `c_t = 1` otherwise) across all `d + 1`
     extrema `γ_t = cos (t π / d)` (`0 ≤ t ≤ d`) gives an exact `d`-admissible (and `(d + 1)`-
     admissible) measure with `‖H_sym‖₁ = d`, proved purely algebraically via `X * Q_d = T_d` and
     real discrete Chebyshev orthogonality and Parseval (zero complex contour or residue calculus).
   - **All-`d ≥ 1` Lemma 5.3 (`bb14_lem5_3_exists_admissible`):** Using `d_odd = d` (odd) or `d - 1`
     (even) yields a `d`-admissible measure with `‖H‖₁ ≤ d` for every `d ≥ 1`.
3. **Zero-Black-Box Rivlin Extrapolation (`Lemma 6.2`) via IVT and `p = 1 / (2 d²)`:**
   - `bb14_rivlin_poly_bound_ivt` proves `|P(x)| ≤ T_d(x) M` for every `P` of degree `≤ d` bounded
     by `M` on `[-1, 1]` and `x > 1`, via Intermediate Value Theorem sign alternation of
     `Q(t) = T_d(t) - λ P(t)` (`0 < λ < 1`, strictly `1 - λ > 0` at every extremum `γ_t`).
   - `bb14_lem6_2_poly_extrapolation` derives `|P(x)| ≤ exp (2 d √(x² - 1)) M`, and
     `bb14_eval_T_inv_one_sub_half_deg_sq` establishes the explicit parameter bound
     `T_d((1 - 1 / (2 d²))⁻¹) ≤ exp 4` for all `d ≥ 1`.
-/

set_option autoImplicit false

namespace PNP.BB14ChebyshevAdmissibleCore

open Finset Polynomial Polynomial.Chebyshev Real

/-! ## Section 1: Discrete Signed Measures on `[-1, 1]` and `d`-Admissibility -/

/-- A finite discrete signed measure `H = ∑_j w_j δ(γ - x_j)` supported on `[-1, 1]`. -/
structure DiscreteMeasure where
  -- Number of atoms in the discrete representation.
  numAtoms : ℕ
  -- Support points `x_j ∈ [-1, 1]`.
  point : Fin numAtoms → ℝ
  -- Signed atom weights `w_j ∈ ℝ`.
  weight : Fin numAtoms → ℝ
  -- Every atom lies inside the interval `[-1, 1]`.
  point_mem : ∀ j : Fin numAtoms, point j ∈ Set.Icc (-1 : ℝ) 1

namespace DiscreteMeasure

/-- Integral `∫ g(γ) dH(γ) = ∑_j w_j g(x_j)` of a function `g : ℝ → ℝ` against `H`. -/
def integral (H : DiscreteMeasure) (g : ℝ → ℝ) : ℝ :=
  ∑ j : Fin H.numAtoms, H.weight j * g (H.point j)

/-- The `m`-th moment `∫ γ^m dH(γ)` of a discrete measure `H`. -/
def moment (H : DiscreteMeasure) (m : ℕ) : ℝ :=
  H.integral (fun γ => γ ^ m)

/-- Total variation (`L₁`) norm `‖H‖₁ = ∑_j |w_j|` of a discrete measure `H`. -/
def l1Norm (H : DiscreteMeasure) : ℝ :=
  ∑ j : Fin H.numAtoms, |H.weight j|

/-- The `L₁` norm of any discrete measure is nonnegative. -/
theorem l1Norm_nonneg (H : DiscreteMeasure) : 0 ≤ H.l1Norm :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Every atom `x_j` satisfies `|x_j| ≤ 1`. -/
theorem abs_point_le_one (H : DiscreteMeasure) (j : Fin H.numAtoms) : |H.point j| ≤ 1 :=
  abs_le.mpr (Set.mem_Icc.mp (H.point_mem j))

/-- Integrating a polynomial expands linearly in terms of the moments of `H`. -/
theorem integral_eval_poly (H : DiscreteMeasure) (P : ℝ[X]) :
    H.integral (fun γ => P.eval γ) =
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * H.moment m := by
  unfold integral moment
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Triangle inequality for discrete measure integration: if `|g| ≤ B` on `[-1, 1]`,
then `|∫ g dH| ≤ B · ‖H‖₁`. -/
theorem abs_integral_le_mul_l1Norm (H : DiscreteMeasure) (g : ℝ → ℝ) (B : ℝ)
    (hg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ B) :
    |H.integral g| ≤ B * H.l1Norm := by
  unfold integral l1Norm
  calc
    |∑ j : Fin H.numAtoms, H.weight j * g (H.point j)|
        ≤ ∑ j : Fin H.numAtoms, |H.weight j * g (H.point j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin H.numAtoms, |H.weight j| * |g (H.point j)| := by
          refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    _ ≤ ∑ j : Fin H.numAtoms, |H.weight j| * B := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact mul_le_mul_of_nonneg_left (hg _ (H.point_mem j)) (abs_nonneg _)
    _ = B * ∑ j : Fin H.numAtoms, |H.weight j| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)

end DiscreteMeasure

/-- Definition 5.1 (`d`-admissibility): `H` is `d`-admissible iff `∫ γ^0 dH = 0`,
`∫ γ^1 dH = 1`, and `∫ γ^m dH = 0` for every `2 ≤ m ≤ d`. -/
def IsAdmissible (d : ℕ) (H : DiscreteMeasure) : Prop :=
  H.moment 0 = 0 ∧ H.moment 1 = 1 ∧ ∀ m : ℕ, 2 ≤ m → m ≤ d → H.moment m = 0

/-- Admissibility is downward monotone in the degree parameter `d`. -/
theorem isAdmissible_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {H : DiscreteMeasure}
    (hH : IsAdmissible d₂ H) : IsAdmissible d₁ H :=
  ⟨hH.1, hH.2.1, fun m hm1 hm2 => hH.2.2 m hm1 (le_trans hm2 hd)⟩

/-! ## Section 2: Chebyshev Extrema, Odd-Degree Coefficients, and Theorem A.1 -/

/-- The `t`-th Chebyshev extremum `γ_t = cos (t π / d)` for `0 ≤ t ≤ d`. -/
noncomputable def chebNode (d t : ℕ) : ℝ :=
  Real.cos ((t : ℝ) * Real.pi / (d : ℝ))

/-- Every Chebyshev extremum lies in `[-1, 1]`. -/
theorem chebNode_mem_Icc (d t : ℕ) : chebNode d t ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.mem_Icc.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- `chebNode d 0 = 1`. -/
@[simp] theorem chebNode_zero (d : ℕ) : chebNode d 0 = 1 := by
  simp [chebNode]

/-- `chebNode d d = -1` for every `d ≥ 1`. -/
theorem chebNode_self {d : ℕ} (hd : 1 ≤ d) : chebNode d d = -1 := by
  unfold chebNode
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_left₀ _ hd0, Real.cos_pi]

/-- Reflection symmetry of Chebyshev extrema: `γ_{d - t} = -γ_t` for `t ≤ d` and `1 ≤ d`. -/
theorem chebNode_symm {d t : ℕ} (hd : 1 ≤ d) (ht : t ≤ d) :
    chebNode d (d - t) = -chebNode d t := by
  unfold chebNode
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((d - t : ℕ) : ℝ) = (d : ℝ) - (t : ℝ) := Nat.cast_sub ht
  have hang : ((d - t : ℕ) : ℝ) * Real.pi / (d : ℝ) =
      Real.pi - (t : ℝ) * Real.pi / (d : ℝ) := by
    rw [hcast]
    field_simp [hd0]
  rw [hang, Real.cos_pi_sub]

/-- Strictly decreasing order of Chebyshev extrema `γ_0 > γ_1 > ⋯ > γ_d`. -/
theorem chebNode_strictAnti {d t₁ t₂ : ℕ} (hd : 1 ≤ d) (h12 : t₁ < t₂) (h2 : t₂ ≤ d) :
    chebNode d t₂ < chebNode d t₁ := by
  unfold chebNode
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha1 : (0 : ℝ) ≤ (t₁ : ℝ) * Real.pi / (d : ℝ) := by positivity
  have ha2 : (t₂ : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hdpos]
    have hle : (t₂ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h2
    nlinarith
  have hlt : (t₁ : ℝ) * Real.pi / (d : ℝ) < (t₂ : ℝ) * Real.pi / (d : ℝ) := by
    apply div_lt_div_of_pos_right _ hdpos
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h12) hpi
  exact Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨ha1, le_trans (le_of_lt hlt) ha2⟩)
    (Set.mem_Icc.mpr ⟨le_trans ha1 (le_of_lt hlt), ha2⟩) hlt

/-- For odd `d = 2k + 1`, none of the extrema `γ_t` (`0 ≤ t ≤ d`) vanishes. -/
theorem chebNode_ne_zero_of_odd {k t : ℕ} (_ht : t ≤ 2 * k + 1) :
    chebNode (2 * k + 1) t ≠ 0 := by
  unfold chebNode
  intro hcos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  set θ : ℝ := (t : ℝ) * Real.pi / ((2 * k + 1 : ℕ) : ℝ)
  have hsin : Real.sin (Real.pi / 2 - θ) = 0 := by
    rw [Real.sin_pi_div_two_sub]; exact hcos
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨m, hm⟩
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
  have hd0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdpos
  have hmul : (Real.pi / 2 - θ) * (2 * ((2 * k + 1 : ℕ) : ℝ)) =
      ((m : ℝ) * Real.pi) * (2 * ((2 * k + 1 : ℕ) : ℝ)) := by
    rw [hm]
  have hL : (Real.pi / 2 - θ) * (2 * ((2 * k + 1 : ℕ) : ℝ)) =
      (((2 * k + 1 : ℕ) : ℝ) - 2 * (t : ℝ)) * Real.pi := by
    dsimp only [θ]; field_simp [hd0]
  have hR : ((m : ℝ) * Real.pi) * (2 * ((2 * k + 1 : ℕ) : ℝ)) =
      (2 * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) * Real.pi := by ring
  rw [hL, hR] at hmul
  have heq : ((2 * k + 1 : ℕ) : ℝ) - 2 * (t : ℝ) = 2 * (m : ℝ) * ((2 * k + 1 : ℕ) : ℝ) :=
    mul_right_cancel₀ hpi0 hmul
  have hint : ((2 * k + 1 : ℕ) : ℤ) - 2 * (t : ℤ) = 2 * m * ((2 * k + 1 : ℕ) : ℤ) := by
    exact_mod_cast heq
  have h2 : (2 : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) :=
    ⟨m * ((2 * k + 1 : ℕ) : ℤ) + (t : ℤ), by linarith⟩
  omega

/-- Evaluation of `T_r` at the Chebyshev extremum `γ_t = cos (t π / d)`. -/
theorem eval_T_chebNode (r d t : ℕ) :
    (T ℝ (r : ℤ)).eval (chebNode d t) =
      Real.cos ((r : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) := by
  unfold chebNode
  rw [T_real_cos]
  congr 1
  push_cast
  ring

/-- At the `t`-th extremum `γ_t = cos (t π / d)`, `T_d(γ_t) = (-1)^t` for all `d ≥ 1`. -/
theorem eval_T_self_chebNode {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    (T ℝ (d : ℤ)).eval (chebNode d t) = (-1 : ℝ) ^ t := by
  rw [eval_T_chebNode]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : (d : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) = (t : ℝ) * Real.pi := by
    field_simp [hd0]
  rw [hang, Real.cos_nat_mul_pi]

/-- Simultaneous recurrence formula for the degree-`0` and degree-`1` coefficients of `T_{2k}` and
`T_{2k+1}`: in particular `T_{2k+1}` has constant term `0` and linear coefficient
`(-1)^k (2k + 1)`. -/
theorem coeff_zero_one_T_even_odd (k : ℕ) :
    (T ℝ (2 * k : ℕ)).coeff 0 = (-1 : ℝ) ^ k ∧
    (T ℝ (2 * k : ℕ)).coeff 1 = 0 ∧
    (T ℝ (2 * k + 1 : ℕ)).coeff 0 = 0 ∧
    (T ℝ (2 * k + 1 : ℕ)).coeff 1 = (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero =>
      simp [T_zero, T_one, Polynomial.coeff_one]
  | succ k ih =>
      rcases ih with ⟨he0, he1, ho0, ho1⟩
      have h2k2 : T ℝ ((2 * (k + 1) : ℕ) : ℤ) =
          2 * X * T ℝ ((2 * k + 1 : ℕ) : ℤ) - T ℝ ((2 * k : ℕ) : ℤ) := by
        have h := T_add_two ℝ ((2 * k : ℕ) : ℤ)
        have h1 : ((2 * (k + 1) : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 2 := by omega
        have h2 : ((2 * k + 1 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) + 1 := by omega
        rw [h1, h2]
        exact h
      have h2k3 : T ℝ ((2 * (k + 1) + 1 : ℕ) : ℤ) =
          2 * X * T ℝ ((2 * (k + 1) : ℕ) : ℤ) - T ℝ ((2 * k + 1 : ℕ) : ℤ) := by
        have h := T_add_two ℝ ((2 * k + 1 : ℕ) : ℤ)
        have h1 : ((2 * (k + 1) + 1 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 2 := by omega
        have h2 : ((2 * (k + 1) : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 1 := by omega
        rw [h1, h2]
        exact h
      have hmul0 : ∀ P : ℝ[X], (2 * X * P).coeff 0 = 0 := by
        intro P
        have h2C : (2 : ℝ[X]) = Polynomial.C 2 := rfl
        rw [mul_assoc, h2C, coeff_C_mul, coeff_X_mul_zero, mul_zero]
      have hmul1 : ∀ P : ℝ[X], (2 * X * P).coeff 1 = 2 * P.coeff 0 := by
        intro P
        have h2C : (2 : ℝ[X]) = Polynomial.C 2 := rfl
        rw [mul_assoc, h2C, coeff_C_mul, coeff_X_mul]
      have hne0 : (T ℝ ((2 * (k + 1) : ℕ) : ℤ)).coeff 0 = (-1 : ℝ) ^ (k + 1) := by
        rw [h2k2, coeff_sub, hmul0, he0]
        ring
      have hne1 : (T ℝ ((2 * (k + 1) : ℕ) : ℤ)).coeff 1 = 0 := by
        rw [h2k2, coeff_sub, hmul1, ho0, he1]
        ring
      have hno0 : (T ℝ ((2 * (k + 1) + 1 : ℕ) : ℤ)).coeff 0 = 0 := by
        rw [h2k3, coeff_sub, hmul0, ho0]
        ring
      have hno1 : (T ℝ ((2 * (k + 1) + 1 : ℕ) : ℤ)).coeff 1 =
          (-1 : ℝ) ^ (k + 1) * ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
        rw [h2k3, coeff_sub, hmul1, hne0, ho1]
        push_cast
        ring
      exact ⟨hne0, hne1, hno0, hno1⟩

/-- Every `x ∈ [-1, 1]` satisfies `|(T ℝ d).eval x| ≤ 1`. -/
theorem abs_eval_T_le_one (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ (d : ℤ)).eval x| ≤ 1 := by
  have hx' := Set.mem_Icc.mp hx
  rw [← Real.cos_arccos hx'.1 hx'.2, T_real_cos]
  exact Real.abs_cos_le_one _

/-- **BB14 Theorem A.1 (repaired with mandatory `Odd d` guard):** For every odd `d` and every
`d`-admissible discrete measure `H` supported on `[-1, 1]`, `‖H‖₁ ≥ d`. Moreover, if `‖H‖₁ = d`,
then every atom `j` with `H.weight j ≠ 0` lies at a Chebyshev extremum `γ_t = cos (t π / d)`
(`0 ≤ t ≤ d`). -/
theorem bb14_thm_A1_odd {d : ℕ} (hd : Odd d) {H : DiscreteMeasure} (hH : IsAdmissible d H) :
    (d : ℝ) ≤ H.l1Norm ∧
      (H.l1Norm = (d : ℝ) →
        ∀ j : Fin H.numAtoms, H.weight j ≠ 0 → ∃ t ≤ d, H.point j = chebNode d t) := by
  rcases hd with ⟨k, rfl⟩
  have hdeg : (T ℝ ((2 * k + 1 : ℕ) : ℤ)).natDegree = 2 * k + 1 := by
    rw [natDegree_T]
    exact Int.natAbs_natCast (2 * k + 1)
  have hcoeff := coeff_zero_one_T_even_odd k
  have hint : H.integral (fun γ => (T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval γ) =
      (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) := by
    rw [H.integral_eval_poly, hdeg]
    have hsplit : Finset.range (2 * k + 1 + 1) =
        insert 0 (insert 1 (Finset.Icc 2 (2 * k + 1))) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have htail : ∑ m ∈ Finset.Icc 2 (2 * k + 1),
        (T ℝ ((2 * k + 1 : ℕ) : ℤ)).coeff m * H.moment m = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hm' := Finset.mem_Icc.mp hm
      rw [hH.2.2 m hm'.1 hm'.2, mul_zero]
    rw [htail, hH.1, hH.2.1, hcoeff.2.2.2]
    ring
  have habs_int : |H.integral (fun γ => (T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval γ)| =
      ((2 * k + 1 : ℕ) : ℝ) := by
    rw [hint, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hlb : ((2 * k + 1 : ℕ) : ℝ) ≤ H.l1Norm := by
    calc
      ((2 * k + 1 : ℕ) : ℝ)
          = |H.integral (fun γ => (T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval γ)| := habs_int.symm
      _ ≤ 1 * H.l1Norm :=
          H.abs_integral_le_mul_l1Norm _ 1 (fun x hx => abs_eval_T_le_one (2 * k + 1) hx)
      _ = H.l1Norm := one_mul _
  refine ⟨hlb, fun heq j hj => ?_⟩
  have hsum_le : ∑ i : Fin H.numAtoms,
      |H.weight i| * |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)| ≤ H.l1Norm := by
    unfold DiscreteMeasure.l1Norm
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := abs_eval_T_le_one (2 * k + 1) (H.point_mem i)
    calc
      |H.weight i| * |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)|
          ≤ |H.weight i| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |H.weight i| := mul_one _
  have hsum_ge : ((2 * k + 1 : ℕ) : ℝ) ≤ ∑ i : Fin H.numAtoms,
      |H.weight i| * |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)| := by
    rw [← habs_int]
    unfold DiscreteMeasure.integral
    calc
      |∑ i : Fin H.numAtoms, H.weight i * (T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)|
          ≤ ∑ i : Fin H.numAtoms, |H.weight i * (T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin H.numAtoms,
            |H.weight i| * |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)| :=
            Finset.sum_congr rfl (fun i _ => abs_mul _ _)
  have hdiff_zero : ∑ i : Fin H.numAtoms,
      |H.weight i| * (1 - |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)|) = 0 := by
    have hrew : ∑ i : Fin H.numAtoms,
        |H.weight i| * (1 - |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)|) =
        H.l1Norm - ∑ i : Fin H.numAtoms,
          |H.weight i| * |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)| := by
      unfold DiscreteMeasure.l1Norm
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have hterm_zero : |H.weight j| * (1 - |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point j)|) = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin H.numAtoms)),
        0 ≤ |H.weight i| * (1 - |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point i)|) := by
      intro i _
      have h1 := abs_eval_T_le_one (2 * k + 1) (H.point_mem i)
      exact mul_nonneg (abs_nonneg _) (by linarith)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero j (Finset.mem_univ j)
  have habs_T_eq_one : |(T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point j)| = 1 := by
    have hwpos : |H.weight j| ≠ 0 := abs_ne_zero.mpr hj
    rcases mul_eq_zero.mp hterm_zero with h1 | h2
    · exact False.elim (hwpos h1)
    · linarith
  set θ : ℝ := Real.arccos (H.point j)
  have hjmem := Set.mem_Icc.mp (H.point_mem j)
  have hcosθ : Real.cos θ = H.point j := Real.cos_arccos hjmem.1 hjmem.2
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos_dθ : |Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ)| = 1 := by
    have hTeq : (T ℝ ((2 * k + 1 : ℕ) : ℤ)).eval (H.point j) =
        Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) := by
      rw [← hcosθ, T_real_cos]
      norm_cast
    rwa [hTeq] at habs_T_eq_one
  have hsin_zero : Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) = 0 := by
    rw [Real.sin_eq_zero_iff_cos_eq]
    exact abs_eq (by norm_num) |>.mp hcos_dθ
  rcases Real.sin_eq_zero_iff.mp hsin_zero with ⟨m, hm⟩
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hdpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    have hprod_neg : (m : ℝ) * Real.pi < 0 := by nlinarith
    have hprod_nonneg : 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * θ := mul_nonneg (le_of_lt hdpos) hθ0
    linarith
  have hm_le : m ≤ (2 * k + 1 : ℤ) := by
    by_contra hgt
    push Not at hgt
    have hmR : ((2 * k + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      have : ((2 * k + 1 : ℕ) : ℤ) + 1 ≤ m := by omega
      exact_mod_cast this
    have h1 : ((2 * k + 1 : ℕ) : ℝ) * θ ≤ ((2 * k + 1 : ℕ) : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_left hθpi (le_of_lt hdpos)
    nlinarith
  refine ⟨m.toNat, by omega, ?_⟩
  have hmcast : (m.toNat : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  unfold chebNode
  rw [← hcosθ]
  congr 1
  have hd0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdpos
  rw [hmcast, hm, mul_div_cancel_left₀ _ hd0]

/-- Explicit 2-atom counterexample `(1/2) δ_1 - (1/2) δ_{-1}` refuting BB14 Theorem A.1 at `d = 2`. -/
noncomputable def evenTwoRefutationMeasure : DiscreteMeasure where
  numAtoms := 2
  point := fun j => if j.1 = 0 then 1 else -1
  weight := fun j => if j.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  point_mem := fun j => by
    fin_cases j <;> simp

/-- **Refutation of unguarded Theorem A.1 at `d = 2`:** `evenTwoRefutationMeasure` is
`2`-admissible yet satisfies `‖H‖₁ = 1 < 2`. -/
theorem bb14_thm_A1_even_two_refutation :
    IsAdmissible 2 evenTwoRefutationMeasure ∧
      evenTwoRefutationMeasure.l1Norm = 1 ∧
      evenTwoRefutationMeasure.l1Norm < 2 := by
  have hm0 : evenTwoRefutationMeasure.moment 0 = 0 := by
    unfold DiscreteMeasure.moment DiscreteMeasure.integral evenTwoRefutationMeasure
    rw [Fin.sum_univ_two]
    norm_num
  have hm1 : evenTwoRefutationMeasure.moment 1 = 1 := by
    unfold DiscreteMeasure.moment DiscreteMeasure.integral evenTwoRefutationMeasure
    rw [Fin.sum_univ_two]
    norm_num
  have hm2 : evenTwoRefutationMeasure.moment 2 = 0 := by
    unfold DiscreteMeasure.moment DiscreteMeasure.integral evenTwoRefutationMeasure
    rw [Fin.sum_univ_two]
    norm_num
  have hl1 : evenTwoRefutationMeasure.l1Norm = 1 := by
    unfold DiscreteMeasure.l1Norm evenTwoRefutationMeasure
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨⟨hm0, hm1, fun m hm1' hm2' => ?_⟩, hl1, by linarith⟩
  have hm_eq : m = 2 := by omega
  subst hm_eq
  exact hm2

/-! ## Section 3: Purely Real Discrete Chebyshev Orthogonality, `Q_d`, and Repaired `H_sym` -/

/-- Trapezoidal Clenshaw–Curtis endpoint weights `c_0 = c_d = 1/2` and `c_t = 1` for `0 < t < d`. -/
noncomputable def trapWeight (d t : ℕ) : ℝ :=
  if t = 0 ∨ t = d then (1 / 2 : ℝ) else 1

/-- Every trapezoidal weight is strictly positive. -/
theorem trapWeight_pos (d t : ℕ) : 0 < trapWeight d t := by
  unfold trapWeight
  split_ifs <;> norm_num

/-- Reflection symmetry of trapezoidal weights: `c_{d - t} = c_t` for `t ≤ d`. -/
theorem trapWeight_symm {d t : ℕ} (ht : t ≤ d) : trapWeight d (d - t) = trapWeight d t := by
  unfold trapWeight
  by_cases h0 : t = 0
  · subst h0; simp
  · by_cases hd : t = d
    · subst hd; simp
    · have h1 : d - t ≠ 0 := by omega
      have h2 : d - t ≠ d := by omega
      simp [h0, hd, h1, h2]

/-- The sum of trapezoidal weights over `0 ≤ t ≤ d` equals `d` for every `d ≥ 1`. -/
theorem sum_trapWeight {d : ℕ} (hd : 1 ≤ d) :
    ∑ t ∈ Finset.range (d + 1), trapWeight d t = (d : ℝ) := by
  have hmid : ∑ t ∈ Finset.range (d - 1), trapWeight d (t + 1) = ((d - 1 : ℕ) : ℝ) := by
    have hcongr : ∑ t ∈ Finset.range (d - 1), trapWeight d (t + 1) =
        ∑ _t ∈ Finset.range (d - 1), (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < d - 1 := Finset.mem_range.mp ht
      have hned : t + 1 ≠ d := by omega
      simp [trapWeight, hned]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hd_sub : d - 1 + 1 = d := by omega
  have hinner : ∑ t ∈ Finset.range d, trapWeight d t =
      ∑ t ∈ Finset.range (d - 1), trapWeight d (t + 1) + trapWeight d 0 := by
    have hrg : Finset.range d = Finset.range (d - 1 + 1) := by rw [hd_sub]
    rw [hrg, Finset.sum_range_succ']
  have htw0 : trapWeight d 0 = 1 / 2 := by simp [trapWeight]
  have htwd : trapWeight d d = 1 / 2 := by simp [trapWeight]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]; norm_num
  rw [Finset.sum_range_succ, hinner, hmid, htw0, htwd, hcast]
  ring

/-- Helper: pure-real trapezoidal cosine sum
`∑_{t=0}^d c_t cos (m t π / d) = d` if `(2d : ℤ) ∣ m`, and `0` otherwise (`d ≥ 1`). -/
theorem trap_cos_sum {d : ℕ} (hd : 1 ≤ d) (m : ℤ) :
    ∑ t ∈ Finset.range (d + 1), trapWeight d t *
        Real.cos ((m : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) =
      if (2 * (d : ℤ)) ∣ m then (d : ℝ) else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hterm : ∀ t ∈ Finset.range (d + 1),
        trapWeight d t * Real.cos (((2 * (d : ℤ) * q : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) =
          trapWeight d t := by
      intro t _
      have hang : ((2 * (d : ℤ) * q : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) =
          ((q * (t : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hd0]
      rw [hang, Real.cos_int_mul_two_pi, mul_one]
    rw [Finset.sum_congr rfl hterm, sum_trapWeight hd]
  · by_cases hpar : Even m
    · rcases hpar with ⟨q, hq⟩
      have hm2q : m = 2 * q := by omega
      subst hm2q
      have hndvd : ¬ ((d : ℤ) ∣ q) := by
        intro h
        rcases h with ⟨r, rfl⟩
        exact hdvd ⟨r, by ring⟩
      set β : ℝ := (q : ℝ) * Real.pi / (d : ℝ)
      have hsin_ne : Real.sin β ≠ 0 := by
        intro hs
        rcases Real.sin_eq_zero_iff.mp hs with ⟨r, hr⟩
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have heq : (r : ℝ) * (d : ℝ) = (q : ℝ) := by
          have h1 : ((r : ℝ) * Real.pi) * (d : ℝ) = β * (d : ℝ) := by rw [hr]
          have h2 : β * (d : ℝ) = (q : ℝ) * Real.pi := by
            dsimp only [β]; field_simp [hd0]
          rw [h2] at h1
          have h3 : ((r : ℝ) * (d : ℝ)) * Real.pi = (q : ℝ) * Real.pi := by linarith
          exact mul_right_cancel₀ hpi0 h3
        have hint : r * (d : ℤ) = q := by exact_mod_cast heq
        exact hndvd ⟨r, by linarith⟩
      -- Multiply the sum by `2 * sin β` and telescope via `2 cos(2 t β) sin β = sin((2t+1)β) - sin((2t-1)β)`.
      have h2sin_ne : 2 * Real.sin β ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
      suffices hzero : (2 * Real.sin β) *
          ∑ t ∈ Finset.range (d + 1), trapWeight d t *
            Real.cos (((2 * q : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) = 0 by
        exact (mul_eq_zero.mp hzero).resolve_left h2sin_ne
      have hd_sub : d - 1 + 1 = d := by omega
      have hsplit : ∑ t ∈ Finset.range (d + 1), trapWeight d t *
            Real.cos (((2 * q : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) =
          (1 / 2 : ℝ) * Real.cos 0 +
            (∑ t ∈ Finset.range (d - 1), Real.cos ((2 * ((t + 1 : ℕ) : ℝ)) * β)) +
            (1 / 2 : ℝ) * Real.cos (2 * (q : ℝ) * Real.pi) := by
        rw [Finset.sum_range_succ]
        have hinner : ∑ t ∈ Finset.range d, trapWeight d t *
              Real.cos (((2 * q : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) =
            ∑ t ∈ Finset.range (d - 1), trapWeight d (t + 1) *
              Real.cos (((2 * q : ℤ) : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) +
            trapWeight d 0 * Real.cos (((2 * q : ℤ) : ℝ) * (0 : ℝ) * Real.pi / (d : ℝ)) := by
          have hrg : Finset.range d = Finset.range (d - 1 + 1) := by rw [hd_sub]
          rw [hrg, Finset.sum_range_succ']
          simp
        rw [hinner]
        have hmid : ∑ t ∈ Finset.range (d - 1), trapWeight d (t + 1) *
              Real.cos (((2 * q : ℤ) : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) =
            ∑ t ∈ Finset.range (d - 1), Real.cos ((2 * ((t + 1 : ℕ) : ℝ)) * β) := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have ht' : t < d - 1 := Finset.mem_range.mp ht
          have htw : trapWeight d (t + 1) = 1 := by
            have h2 : t + 1 ≠ d := by omega
            simp [trapWeight, h2]
          rw [htw, one_mul]
          congr 1
          dsimp only [β]
          push_cast
          ring
        have htw0 : trapWeight d 0 = 1 / 2 := by simp [trapWeight]
        have htwd : trapWeight d d = 1 / 2 := by simp [trapWeight]
        have hlast : ((2 * q : ℤ) : ℝ) * (d : ℝ) * Real.pi / (d : ℝ) =
            2 * (q : ℝ) * Real.pi := by
          push_cast; field_simp [hd0]
        rw [hmid, htw0, htwd, hlast]
        simp only [mul_zero, zero_mul, zero_div]
        ring
      rw [hsplit]
      have hcos0 : Real.cos 0 = 1 := Real.cos_zero
      have hcos2q : Real.cos (2 * (q : ℝ) * Real.pi) = 1 := by
        have : 2 * (q : ℝ) * Real.pi = (q : ℝ) * (2 * Real.pi) := by ring
        rw [this, Real.cos_int_mul_two_pi]
      rw [hcos0, hcos2q]
      have htele : (2 * Real.sin β) *
            ∑ t ∈ Finset.range (d - 1), Real.cos ((2 * ((t + 1 : ℕ) : ℝ)) * β) =
          Real.sin ((2 * (d : ℝ) - 1) * β) - Real.sin β := by
        rw [Finset.mul_sum]
        have hstep : ∀ t : ℕ, (2 * Real.sin β) * Real.cos ((2 * ((t + 1 : ℕ) : ℝ)) * β) =
            Real.sin ((2 * ((t + 1 : ℕ) : ℝ) + 1) * β) -
              Real.sin ((2 * (t : ℝ) + 1) * β) := by
          intro t
          have h1 : (2 * ((t + 1 : ℕ) : ℝ) + 1) * β = (2 * ((t + 1 : ℕ) : ℝ)) * β + β := by ring
          have h2 : (2 * (t : ℝ) + 1) * β = (2 * ((t + 1 : ℕ) : ℝ)) * β - β := by
            push_cast; ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]
          ring
        simp_rw [hstep]
        rw [Finset.sum_range_sub (fun t => Real.sin ((2 * (t : ℝ) + 1) * β))]
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd]; norm_num
        rw [hcast]
        congr 1
        · congr 1; ring
        · congr 1; ring
      have hsin_end : Real.sin ((2 * (d : ℝ) - 1) * β) = -Real.sin β := by
        have hang : (2 * (d : ℝ) - 1) * β = -β + (q : ℝ) * (2 * Real.pi) := by
          dsimp only [β]
          field_simp [hd0]
          ring
        rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      calc
        (2 * Real.sin β) *
            ((1 / 2 : ℝ) * 1 +
              ∑ t ∈ Finset.range (d - 1), Real.cos ((2 * ((t + 1 : ℕ) : ℝ)) * β) +
              (1 / 2 : ℝ) * 1)
            = 2 * Real.sin β + (2 * Real.sin β) *
                ∑ t ∈ Finset.range (d - 1), Real.cos ((2 * ((t + 1 : ℕ) : ℝ)) * β) := by ring
        _ = 2 * Real.sin β + (Real.sin ((2 * (d : ℝ) - 1) * β) - Real.sin β) := by rw [htele]
        _ = 2 * Real.sin β + (-Real.sin β - Real.sin β) := by rw [hsin_end]
        _ = 0 := by ring
    · -- Odd `m`: pair `t ↔ d - t`, negating `cos(m (d - t) π / d) = -cos(m t π / d)`.
      have hodd : Odd m := Int.not_even_iff_odd.mp hpar
      rcases hodd with ⟨q, rfl⟩
      set S : ℝ := ∑ t ∈ Finset.range (d + 1), trapWeight d t *
          Real.cos (((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ))
      have hneg : S = -S := by
        dsimp only [S]
        conv_lhs => rw [← Finset.sum_range_reflect]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have ht' : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsub : d + 1 - 1 - t = d - t := by omega
        rw [hsub, trapWeight_symm ht']
        have hcast : ((d - t : ℕ) : ℝ) = (d : ℝ) - (t : ℝ) := Nat.cast_sub ht'
        have hang : ((2 * q + 1 : ℤ) : ℝ) * ((d - t : ℕ) : ℝ) * Real.pi / (d : ℝ) =
            (Real.pi - ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) +
              (q : ℝ) * (2 * Real.pi) := by
          rw [hcast]
          push_cast
          field_simp [hd0]
          ring
        rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
        ring
      linarith

/-- **Discrete Chebyshev Trapezoidal Orthogonality (purely real, zero complex residues):**
For `1 ≤ d` and `r, s ≤ d`,
`∑_{t=0}^d c_t T_r(γ_t) T_s(γ_t) = d` if `r = s ∈ {0, d}`, `d / 2` if `0 < r = s < d`, else `0`. -/
theorem trap_cheb_orthog {d r s : ℕ} (hd : 1 ≤ d) (hr : r ≤ d) (hs : s ≤ d) :
    ∑ t ∈ Finset.range (d + 1), trapWeight d t *
        (T ℝ (r : ℤ)).eval (chebNode d t) * (T ℝ (s : ℤ)).eval (chebNode d t) =
      if r = s then (if r = 0 ∨ r = d then (d : ℝ) else (d : ℝ) / 2) else 0 := by
  have hprod : ∀ t ∈ Finset.range (d + 1),
      trapWeight d t * (T ℝ (r : ℤ)).eval (chebNode d t) * (T ℝ (s : ℤ)).eval (chebNode d t) =
        (1 / 2 : ℝ) * (trapWeight d t *
            Real.cos ((((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ)) +
          trapWeight d t *
            Real.cos ((((r : ℤ) + (s : ℤ) : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ))) := by
    intro t _
    rw [eval_T_chebNode r d t, eval_T_chebNode s d t]
    have h1 : (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) =
        (r : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) - (s : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) := by
      push_cast; ring
    have h2 : (((r : ℤ) + (s : ℤ) : ℤ) : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) =
        (r : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) + (s : ℝ) * (t : ℝ) * Real.pi / (d : ℝ) := by
      push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, Finset.sum_add_distrib,
    trap_cos_sum hd ((r : ℤ) - (s : ℤ)), trap_cos_sum hd ((r : ℤ) + (s : ℤ))]
  have hdiff_iff : (2 * (d : ℤ)) ∣ ((r : ℤ) - (s : ℤ)) ↔ r = s := by
    constructor
    · rintro ⟨q, hq⟩
      have hdZ : (1 : ℤ) ≤ (d : ℤ) := by omega
      have hrZ : (r : ℤ) ≤ (d : ℤ) := by omega
      have hsZ : (s : ℤ) ≤ (d : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    · rintro rfl; simp
  have hsum_iff : (2 * (d : ℤ)) ∣ ((r : ℤ) + (s : ℤ)) ↔ (r = 0 ∧ s = 0) ∨ (r = d ∧ s = d) := by
    constructor
    · rintro ⟨q, hq⟩
      have hdZ : (1 : ℤ) ≤ (d : ℤ) := by omega
      have hrZ : (r : ℤ) ≤ (d : ℤ) := by omega
      have hsZ : (s : ℤ) ≤ (d : ℤ) := by omega
      have hq0 : 0 ≤ q := by nlinarith
      have hq1 : q ≤ 1 := by nlinarith
      have hcases : q = 0 ∨ q = 1 := by omega
      rcases hcases with rfl | rfl
      · left; omega
      · right; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
  by_cases hrs : r = s
  · subst hrs
    by_cases hend : r = 0 ∨ r = d
    · have h2 : (2 * (d : ℤ)) ∣ ((r : ℤ) + (r : ℤ)) :=
        hsum_iff.mpr (by rcases hend with rfl | rfl <;> simp)
      simp [h2, hend]
      ring
    · have h2 : ¬ ((2 * (d : ℤ)) ∣ ((r : ℤ) + (r : ℤ))) := by
        rw [hsum_iff]; tauto
      simp [h2, hend]
      ring
  · have h1 : ¬ ((2 * (d : ℤ)) ∣ ((r : ℤ) - (s : ℤ))) := by
      rw [hdiff_iff]; exact hrs
    have h2 : ¬ ((2 * (d : ℤ)) ∣ ((r : ℤ) + (s : ℤ))) := by
      rw [hsum_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hrs rfl
    simp [hrs, h1, h2]

/-- Every monomial `x^m` is a real linear combination of `T_0(x), ..., T_m(x)`. -/
theorem exists_cheb_expansion_pow (m : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, x ^ m = ∑ j ∈ Finset.range (m + 1), c j * (T ℝ (j : ℤ)).eval x := by
  induction m with
  | zero =>
      refine ⟨fun _ => 1, fun x => by simp [T_zero]⟩
  | succ m ih =>
      rcases ih with ⟨c, hc⟩
      -- Use `x * T_j(x) = (T_{j+1}(x) + T_{|j-1|}(x)) / 2` for every `j`.
      let c' : ℕ → ℝ := fun r =>
        (if r = 0 then 0 else if r - 1 ≤ m then c (r - 1) / 2 else 0) +
        (if r + 1 ≤ m then c (r + 1) / 2 else 0) +
        (if r = 1 then c 0 / 2 else 0)
      refine ⟨c', fun x => ?_⟩
      have hmul_T : ∀ j : ℕ, x * (T ℝ (j : ℤ)).eval x =
          ((T ℝ ((j + 1 : ℕ) : ℤ)).eval x + (T ℝ ((j : ℤ) - 1)).eval x) / 2 := by
        intro j
        have h := congrArg (Polynomial.eval x) (T_add_one ℝ (j : ℤ))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
        push_cast
        linarith
      have hpow : x ^ (m + 1) = ∑ j ∈ Finset.range (m + 1),
          c j * (x * (T ℝ (j : ℤ)).eval x) := by
        rw [pow_succ', hc x, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hpow]
      -- Split `∑_{j=0}^m c_j * (T_{j+1} + T_{j-1}) / 2` into the three shifted sums.
      have hsplit : ∑ j ∈ Finset.range (m + 1), c j * (x * (T ℝ (j : ℤ)).eval x) =
          (∑ j ∈ Finset.range (m + 1), (c j / 2) * (T ℝ ((j + 1 : ℕ) : ℤ)).eval x) +
          (∑ j ∈ Finset.range (m + 1), (c j / 2) * (T ℝ ((j : ℤ) - 1)).eval x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hmul_T j]
        ring
      rw [hsplit]
      have hS1 : ∑ j ∈ Finset.range (m + 1), (c j / 2) * (T ℝ ((j + 1 : ℕ) : ℤ)).eval x =
          ∑ r ∈ Finset.range (m + 2),
            (if r = 0 then 0 else if r - 1 ≤ m then c (r - 1) / 2 else 0) *
              (T ℝ (r : ℤ)).eval x := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hjm]
      have hS2 : ∑ j ∈ Finset.range (m + 1), (c j / 2) * (T ℝ ((j : ℤ) - 1)).eval x =
          (∑ r ∈ Finset.range (m + 2),
            (if r + 1 ≤ m then c (r + 1) / 2 else 0) * (T ℝ (r : ℤ)).eval x) +
          (∑ r ∈ Finset.range (m + 2),
            (if r = 1 then c 0 / 2 else 0) * (T ℝ (r : ℤ)).eval x) := by
        rw [Finset.sum_range_succ']
        have h0 : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
        have hTneg1 : (T ℝ (-1 : ℤ)).eval x = (T ℝ (1 : ℤ)).eval x := by
          rw [T_neg_one, T_one]
        have hterm0 : (c 0 / 2) * (T ℝ (((0 : ℕ) : ℤ) - 1)).eval x =
            ∑ r ∈ Finset.range (m + 2),
              (if r = 1 then c 0 / 2 else 0) * (T ℝ (r : ℤ)).eval x := by
          rw [h0, hTneg1]
          have hmem : (1 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ r ∈ (Finset.range (m + 2)).erase 1,
              (if r = 1 then c 0 / 2 else 0) * (T ℝ (r : ℤ)).eval x = 0 := by
            refine Finset.sum_eq_zero (fun r hr => ?_)
            have hne : r ≠ 1 := (Finset.mem_erase.mp hr).1
            simp [hne]
          rw [hrest, add_zero]
          simp
        have htail : ∑ j ∈ Finset.range m,
              (c (j + 1) / 2) * (T ℝ (((j + 1 : ℕ) : ℤ) - 1)).eval x =
            ∑ r ∈ Finset.range (m + 2),
              (if r + 1 ≤ m then c (r + 1) / 2 else 0) * (T ℝ (r : ℤ)).eval x := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hlast1 : ¬ (m + 1 + 1 ≤ m) := by omega
          have hlast2 : ¬ (m + 1 ≤ m) := by omega
          simp only [hlast1, hlast2, ↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
          simp [hjm]
        rw [htail, hterm0]
      rw [hS1, hS2]
      simp_rw [c', add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring

/-- For every `1 ≤ d` and `m < d`, `T_d` is orthogonal to `x^m` under the trapezoidal rule on
`γ_0, ..., γ_d`. -/
theorem trap_eval_T_mul_pow_eq_zero {d m : ℕ} (hd : 1 ≤ d) (hm : m < d) :
    ∑ t ∈ Finset.range (d + 1), trapWeight d t *
        (T ℝ (d : ℤ)).eval (chebNode d t) * (chebNode d t) ^ m = 0 := by
  rcases exists_cheb_expansion_pow m with ⟨c, hc⟩
  have hrew : ∑ t ∈ Finset.range (d + 1), trapWeight d t *
        (T ℝ (d : ℤ)).eval (chebNode d t) * (chebNode d t) ^ m =
      ∑ j ∈ Finset.range (m + 1), c j *
        ∑ t ∈ Finset.range (d + 1), trapWeight d t *
          (T ℝ (d : ℤ)).eval (chebNode d t) * (T ℝ (j : ℤ)).eval (chebNode d t) := by
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hrew]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hjd : j < d := lt_of_lt_of_le (Finset.mem_range.mp hj) hm
  rw [trap_cheb_orthog hd (le_refl d) (le_of_lt hjd)]
  have hne : d ≠ j := ne_of_gt hjd
  simp [hne]

/-- The exact quotient polynomial `Q_{2k+1}(x) = T_{2k+1}(x) / x`, defined directly as
`(-1)^k T_0(x) + ∑_{j=1}^k 2 (-1)^{k - j} T_{2j}(x)`. -/
noncomputable def chebQuotPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ k) * T ℝ 0 +
    ∑ j ∈ Finset.Icc 1 k, Polynomial.C (2 * (-1 : ℝ) ^ (k - j)) * T ℝ ((2 * j : ℕ) : ℤ)

/-- Exact polynomial identity `X * Q_{2k+1}(X) = T_{2k+1}(X)`. -/
theorem X_mul_chebQuotPoly (k : ℕ) :
    X * chebQuotPoly k = T ℝ ((2 * k + 1 : ℕ) : ℤ) := by
  induction k with
  | zero =>
      simp [chebQuotPoly, T_zero, T_one]
  | succ k ih =>
      have hstep : chebQuotPoly (k + 1) =
          Polynomial.C (2 : ℝ) * T ℝ ((2 * (k + 1) : ℕ) : ℤ) - chebQuotPoly k := by
        unfold chebQuotPoly
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hsub0 : k + 1 - (k + 1) = 0 := by omega
        have hsum_neg : ∑ j ∈ Finset.Icc 1 k,
              Polynomial.C (2 * (-1 : ℝ) ^ (k + 1 - j)) * T ℝ ((2 * j : ℕ) : ℤ) =
            -(∑ j ∈ Finset.Icc 1 k,
              Polynomial.C (2 * (-1 : ℝ) ^ (k - j)) * T ℝ ((2 * j : ℕ) : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          have hexp : k + 1 - j = (k - j) + 1 := by omega
          rw [hexp, pow_succ]
          have hC : Polynomial.C (2 * ((-1 : ℝ) ^ (k - j) * -1)) =
              -Polynomial.C (2 * (-1 : ℝ) ^ (k - j)) := by
            rw [← map_neg]; congr 1; ring
          rw [hC, neg_mul]
        have hC0 : Polynomial.C ((-1 : ℝ) ^ (k + 1)) = -Polynomial.C ((-1 : ℝ) ^ k) := by
          rw [pow_succ, ← map_neg]; congr 1; ring
        rw [hsub0, pow_zero, mul_one, hsum_neg, hC0]
        ring
      rw [hstep, mul_sub, ih]
      have hT := T_add_two ℝ ((2 * k + 1 : ℕ) : ℤ)
      have h1 : ((2 * (k + 1) + 1 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 2 := by omega
      have h2 : ((2 * (k + 1) : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 1 := by omega
      rw [h1, h2, hT]
      have h2C : (2 : ℝ[X]) = Polynomial.C 2 := rfl
      rw [h2C]
      ring

/-- At every Chebyshev extremum `γ_t` (`0 ≤ t ≤ 2k + 1`), `Q_{2k+1}(γ_t) = (-1)^t / γ_t`. -/
theorem eval_chebQuotPoly_chebNode (k : ℕ) {t : ℕ} (ht : t ≤ 2 * k + 1) :
    (chebQuotPoly k).eval (chebNode (2 * k + 1) t) =
      (-1 : ℝ) ^ t / chebNode (2 * k + 1) t := by
  have hmul := congrArg (Polynomial.eval (chebNode (2 * k + 1) t)) (X_mul_chebQuotPoly k)
  simp only [eval_mul, eval_X] at hmul
  rw [eval_T_self_chebNode (by omega) t] at hmul
  have hne := chebNode_ne_zero_of_odd ht
  field_simp [hne]
  linarith

/-- Repaired odd-symmetrized Chebyshev measure `H_sym` for odd `d = 2k + 1`:
places weight `((-1)^{k + t} / d) c_t γ_t^{-2}` on every extremum `γ_t` (`0 ≤ t ≤ d`). -/
noncomputable def chebSymMeasure (k : ℕ) : DiscreteMeasure where
  numAtoms := 2 * k + 2
  point := fun t => chebNode (2 * k + 1) t.1
  weight := fun t =>
    ((-1 : ℝ) ^ (k + t.1) / ((2 * k + 1 : ℕ) : ℝ)) *
      trapWeight (2 * k + 1) t.1 / (chebNode (2 * k + 1) t.1) ^ 2
  point_mem := fun t => chebNode_mem_Icc (2 * k + 1) t.1

/-- Every even moment of `chebSymMeasure k` vanishes identically by odd symmetry (`t ↔ d - t`). -/
theorem chebSymMeasure_moment_even (k r : ℕ) :
    (chebSymMeasure k).moment (2 * r) = 0 := by
  unfold DiscreteMeasure.moment DiscreteMeasure.integral chebSymMeasure
  simp only
  set d : ℕ := 2 * k + 1
  have hsum_eq : ∑ t : Fin (2 * k + 2),
        ((-1 : ℝ) ^ (k + t.1) / (d : ℝ)) * trapWeight d t.1 / (chebNode d t.1) ^ 2 *
          (chebNode d t.1) ^ (2 * r) =
      ∑ t ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ (k + t) / (d : ℝ)) * trapWeight d t / (chebNode d t) ^ 2 *
          (chebNode d t) ^ (2 * r) := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum_eq]
  set S : ℝ := ∑ t ∈ Finset.range (d + 1),
      ((-1 : ℝ) ^ (k + t) / (d : ℝ)) * trapWeight d t / (chebNode d t) ^ 2 *
        (chebNode d t) ^ (2 * r)
  have hneg : S = -S := by
    dsimp only [S]
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub : d + 1 - 1 - t = d - t := by omega
    rw [hsub, trapWeight_symm ht', chebNode_symm (by omega) ht']
    have hpow_even : (-chebNode d t) ^ (2 * r) = (chebNode d t) ^ (2 * r) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    have hsign : (-1 : ℝ) ^ (k + (d - t)) = -((-1 : ℝ) ^ (k + t)) := by
      have hpar : (k + (d - t)) + (k + t) = 4 * k + 1 := by omega
      have hmul : (-1 : ℝ) ^ (k + (d - t)) * (-1 : ℝ) ^ (k + t) = -1 := by
        rw [← pow_add, hpar, pow_succ, pow_mul]
        norm_num
      have hsq : (-1 : ℝ) ^ (k + t) * (-1 : ℝ) ^ (k + t) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc
        (-1 : ℝ) ^ (k + (d - t))
            = (-1 : ℝ) ^ (k + (d - t)) * ((-1 : ℝ) ^ (k + t) * (-1 : ℝ) ^ (k + t)) := by
              rw [hsq, mul_one]
        _ = ((-1 : ℝ) ^ (k + (d - t)) * (-1 : ℝ) ^ (k + t)) * (-1 : ℝ) ^ (k + t) := by ring
        _ = -((-1 : ℝ) ^ (k + t)) := by rw [hmul]; ring
    rw [neg_sq, hpow_even, hsign]
    ring
  linarith

/-- The first moment of `chebSymMeasure k` equals `1` (proved purely via `Q_d` and discrete
Chebyshev orthogonality, zero complex analysis). -/
theorem chebSymMeasure_moment_one (k : ℕ) :
    (chebSymMeasure k).moment 1 = 1 := by
  unfold DiscreteMeasure.moment DiscreteMeasure.integral chebSymMeasure
  simp only [pow_one]
  set d : ℕ := 2 * k + 1
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hsum_eq : ∑ t : Fin (2 * k + 2),
        ((-1 : ℝ) ^ (k + t.1) / (d : ℝ)) * trapWeight d t.1 / (chebNode d t.1) ^ 2 *
          chebNode d t.1 =
      ((-1 : ℝ) ^ k / (d : ℝ)) *
        ∑ t ∈ Finset.range (d + 1), trapWeight d t * (chebQuotPoly k).eval (chebNode d t) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have ht : t.1 ≤ d := by omega
    have hne : chebNode d t.1 ≠ 0 := chebNode_ne_zero_of_odd ht
    rw [eval_chebQuotPoly_chebNode k ht, pow_add]
    change ((-1 : ℝ) ^ k * (-1 : ℝ) ^ t.1 / (d : ℝ)) * trapWeight d t.1 / (chebNode d t.1) ^ 2 *
        chebNode d t.1 =
      (-1 : ℝ) ^ k / (d : ℝ) * (trapWeight d t.1 * ((-1 : ℝ) ^ t.1 / chebNode d t.1))
    field_simp [hd0, hne]
  rw [hsum_eq]
  have hQeval : ∑ t ∈ Finset.range (d + 1), trapWeight d t * (chebQuotPoly k).eval (chebNode d t) =
      (-1 : ℝ) ^ k * (d : ℝ) := by
    have hexp : ∀ t ∈ Finset.range (d + 1),
        trapWeight d t * (chebQuotPoly k).eval (chebNode d t) =
          (-1 : ℝ) ^ k * (trapWeight d t * (T ℝ 0).eval (chebNode d t) *
              (T ℝ 0).eval (chebNode d t)) +
            ∑ j ∈ Finset.Icc 1 k, (2 * (-1 : ℝ) ^ (k - j)) *
              (trapWeight d t * (T ℝ ((2 * j : ℕ) : ℤ)).eval (chebNode d t) *
                (T ℝ 0).eval (chebNode d t)) := by
      intro t _
      unfold chebQuotPoly
      simp only [eval_add, eval_mul, eval_C, eval_finsetSum, T_zero, eval_one, mul_one]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∑ t ∈ Finset.range (d + 1),
        trapWeight d t * (T ℝ (0 : ℕ)).eval (chebNode d t) * (T ℝ (0 : ℕ)).eval (chebNode d t) =
        (d : ℝ) := by
      rw [trap_cheb_orthog (by omega) (Nat.zero_le d) (Nat.zero_le d)]
      simp
    have htail : ∑ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.range (d + 1),
        (2 * (-1 : ℝ) ^ (k - j)) *
          (trapWeight d t * (T ℝ ((2 * j : ℕ) : ℤ)).eval (chebNode d t) *
            (T ℝ (0 : ℕ)).eval (chebNode d t)) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [← Finset.mul_sum]
      have hj' := Finset.mem_Icc.mp hj
      rw [trap_cheb_orthog (by omega) (by omega) (Nat.zero_le d)]
      have hne : 2 * j ≠ 0 := by omega
      simp [hne]
    simp only [Nat.cast_zero] at h0 htail
    rw [h0, htail, add_zero]
  rw [hQeval]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  field_simp [hd0]
  rw [sq]
  exact hsq

/-- Every moment `m` with `2 ≤ m ≤ 2k + 1` of `chebSymMeasure k` vanishes identically. -/
theorem chebSymMeasure_moment_ge_two_le (k : ℕ) {m : ℕ} (hm2 : 2 ≤ m) (hmd : m ≤ 2 * k + 1) :
    (chebSymMeasure k).moment m = 0 := by
  unfold DiscreteMeasure.moment DiscreteMeasure.integral chebSymMeasure
  simp only
  set d : ℕ := 2 * k + 1
  have hsum_eq : ∑ t : Fin (2 * k + 2),
        ((-1 : ℝ) ^ (k + t.1) / (d : ℝ)) * trapWeight d t.1 / (chebNode d t.1) ^ 2 *
          (chebNode d t.1) ^ m =
      ((-1 : ℝ) ^ k / (d : ℝ)) *
        ∑ t ∈ Finset.range (d + 1), trapWeight d t *
          (T ℝ (d : ℤ)).eval (chebNode d t) * (chebNode d t) ^ (m - 2) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have ht : t.1 ≤ d := by omega
    have hne : chebNode d t.1 ≠ 0 := chebNode_ne_zero_of_odd ht
    have hpow : (chebNode d t.1) ^ m = (chebNode d t.1) ^ 2 * (chebNode d t.1) ^ (m - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [eval_T_self_chebNode (by omega) t.1, hpow, pow_add]
    field_simp [hne]
  rw [hsum_eq, trap_eval_T_mul_pow_eq_zero (by omega) (by omega), mul_zero]

/-- `chebSymMeasure k` is `(2k + 1)`-admissible. -/
theorem chebSymMeasure_isAdmissible_odd (k : ℕ) :
    IsAdmissible (2 * k + 1) (chebSymMeasure k) :=
  ⟨by simpa using chebSymMeasure_moment_even k 0,
   chebSymMeasure_moment_one k,
   fun _ hm2 hmd => chebSymMeasure_moment_ge_two_le k hm2 hmd⟩

/-- `chebSymMeasure k` is in fact `(2k + 2)`-admissible because its even moment `2k + 2` also
vanishes by odd symmetry. -/
theorem chebSymMeasure_isAdmissible_succ_even (k : ℕ) :
    IsAdmissible (2 * k + 2) (chebSymMeasure k) := by
  refine ⟨by simpa using chebSymMeasure_moment_even k 0,
    chebSymMeasure_moment_one k, fun m hm2 hmd => ?_⟩
  by_cases hle : m ≤ 2 * k + 1
  · exact chebSymMeasure_moment_ge_two_le k hm2 hle
  · have hm_eq : m = 2 * (k + 1) := by omega
    rw [hm_eq]
    exact chebSymMeasure_moment_even k (k + 1)

/-- Exact `L₁` norm `‖H_sym‖₁ = 2k + 1` via purely real discrete Chebyshev Parseval on `Q_{2k+1}`
(zero complex residue calculus). -/
theorem chebSymMeasure_l1Norm (k : ℕ) :
    (chebSymMeasure k).l1Norm = ((2 * k + 1 : ℕ) : ℝ) := by
  unfold DiscreteMeasure.l1Norm chebSymMeasure
  simp only
  set d : ℕ := 2 * k + 1
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hsum_eq : ∑ t : Fin (2 * k + 2),
        |((-1 : ℝ) ^ (k + t.1) / (d : ℝ)) * trapWeight d t.1 / (chebNode d t.1) ^ 2| =
      (1 / (d : ℝ)) * ∑ t ∈ Finset.range (d + 1),
        trapWeight d t * ((chebQuotPoly k).eval (chebNode d t)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have ht : t.1 ≤ d := by omega
    have htw := trapWeight_pos d t.1
    rw [eval_chebQuotPoly_chebNode k ht, div_pow]
    have hsq1 : ((-1 : ℝ) ^ t.1) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq1, abs_div, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hdpos, abs_of_pos htw, abs_of_nonneg (sq_nonneg _)]
    ring
  rw [hsum_eq]
  -- Discrete Chebyshev Parseval for `Q_{2k+1} = ∑_{j=0}^k a_j T_{2j}`:
  let a : ℕ → ℝ := fun j => if j = 0 then (-1 : ℝ) ^ k else 2 * (-1 : ℝ) ^ (k - j)
  have hQ_eq' : ∀ t : ℕ, (chebQuotPoly k).eval (chebNode d t) =
      ∑ j ∈ Finset.range (k + 1), a j * (T ℝ ((2 * j : ℕ) : ℤ)).eval (chebNode d t) := by
    intro t
    unfold chebQuotPoly
    rw [Finset.sum_range_succ']
    simp only [eval_add, eval_mul, eval_C, eval_finsetSum, a, ↓reduceIte, mul_zero, Nat.cast_zero]
    rw [add_comm]
    congr 1
    have hIcc_eq : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
    rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
    have hksub : k + 1 - 1 = k := by omega
    rw [hksub]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : 1 + j = j + 1 := by omega
    simp [h1]
  have hparseval : ∑ t ∈ Finset.range (d + 1),
        trapWeight d t * ((chebQuotPoly k).eval (chebNode d t)) ^ 2 = (d : ℝ) ^ 2 := by
    have hsq_expand : ∑ t ∈ Finset.range (d + 1),
          trapWeight d t * ((chebQuotPoly k).eval (chebNode d t)) ^ 2 =
        ∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k + 1),
          a j₁ * a j₂ *
            ∑ t ∈ Finset.range (d + 1), trapWeight d t *
              (T ℝ ((2 * j₁ : ℕ) : ℤ)).eval (chebNode d t) *
              (T ℝ ((2 * j₂ : ℕ) : ℤ)).eval (chebNode d t) := by
      simp_rw [hQ_eq', sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j₂ _ => ?_)
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [hsq_expand]
    have hdiag : ∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k + 1),
          a j₁ * a j₂ *
            ∑ t ∈ Finset.range (d + 1), trapWeight d t *
              (T ℝ ((2 * j₁ : ℕ) : ℤ)).eval (chebNode d t) *
              (T ℝ ((2 * j₂ : ℕ) : ℤ)).eval (chebNode d t) =
        ∑ j ∈ Finset.range (k + 1),
          a j * a j * (if j = 0 then (d : ℝ) else (d : ℝ) / 2) := by
      refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
      have hj₁' : j₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      have hinner : ∀ j₂ ∈ Finset.range (k + 1),
          a j₁ * a j₂ *
              ∑ t ∈ Finset.range (d + 1), trapWeight d t *
                (T ℝ ((2 * j₁ : ℕ) : ℤ)).eval (chebNode d t) *
                (T ℝ ((2 * j₂ : ℕ) : ℤ)).eval (chebNode d t) =
            if j₂ = j₁ then a j₁ * a j₁ * (if j₁ = 0 then (d : ℝ) else (d : ℝ) / 2) else 0 := by
        intro j₂ hj₂
        have hj₂' : j₂ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
        rw [trap_cheb_orthog (by omega) (by omega) (by omega)]
        by_cases heq : j₂ = j₁
        · subst heq
          have hne_d : 2 * j₂ ≠ d := by omega
          simp [hne_d]
        · have hne2 : 2 * j₁ ≠ 2 * j₂ := by omega
          simp [heq, hne2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (k + 1)) j₁]
      simp [hj₁]
    rw [hdiag, Finset.sum_range_succ']
    have ha0 : a 0 * a 0 = 1 := by
      simp only [a, ↓reduceIte, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hapos : ∀ j ∈ Finset.range k,
        a (j + 1) * a (j + 1) * (if j + 1 = 0 then (d : ℝ) else (d : ℝ) / 2) = 2 * (d : ℝ) := by
      intro j _
      have hsq1 : (-1 : ℝ) ^ (k - (j + 1)) * (-1 : ℝ) ^ (k - (j + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have : 2 * (-1 : ℝ) ^ (k - (j + 1)) * (2 * (-1 : ℝ) ^ (k - (j + 1))) * ((d : ℝ) / 2) =
          2 * (d : ℝ) * ((-1 : ℝ) ^ (k - (j + 1)) * (-1 : ℝ) ^ (k - (j + 1))) := by ring
      rw [this, hsq1, mul_one]
    rw [Finset.sum_congr rfl hapos, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [↓reduceIte, ha0, one_mul]
    have hdcast : (d : ℝ) = 2 * (k : ℝ) + 1 := by dsimp only [d]; push_cast; ring
    rw [hdcast]
    ring
  rw [hparseval]
  field_simp [hd0]
  rfl

/-- **General even-`d` refutation of unguarded Theorem A.1:** For every even `2k` (`k ≥ 1`),
`chebSymMeasure (k - 1)` is `2k`-admissible with `‖H‖₁ = 2k - 1 < 2k`. -/
theorem bb14_thm_A1_all_even_refutation {k : ℕ} (hk : 1 ≤ k) :
    IsAdmissible (2 * k) (chebSymMeasure (k - 1)) ∧
      (chebSymMeasure (k - 1)).l1Norm = ((2 * k - 1 : ℕ) : ℝ) ∧
      (chebSymMeasure (k - 1)).l1Norm < ((2 * k : ℕ) : ℝ) := by
  have heq1 : 2 * (k - 1) + 2 = 2 * k := by omega
  have heq2 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hadm := chebSymMeasure_isAdmissible_succ_even (k - 1)
  rw [heq1] at hadm
  have hl1 := chebSymMeasure_l1Norm (k - 1)
  rw [heq2] at hl1
  refine ⟨hadm, hl1, ?_⟩
  rw [hl1]
  exact Nat.cast_lt.mpr (by omega)

/-- **BB14 Lemma 5.3 (repaired for every `d ≥ 1` with `‖H‖₁ ≤ d`):** Using `d_odd = d` for odd `d`
and `d_odd = d - 1` for even `d` produces an explicit `d`-admissible discrete measure with
`‖H‖₁ ≤ d` (exact `d` when `d` is odd, `d - 1` when `d` is even). -/
theorem bb14_lem5_3_exists_admissible {d : ℕ} (hd : 1 ≤ d) :
    ∃ H : DiscreteMeasure, IsAdmissible d H ∧ H.l1Norm ≤ (d : ℝ) := by
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hd2k : d = 2 * k := by omega
    subst hd2k
    have href := bb14_thm_A1_all_even_refutation hk1
    exact ⟨chebSymMeasure (k - 1), href.1, le_of_lt href.2.2⟩
  · subst hk
    exact ⟨chebSymMeasure k, chebSymMeasure_isAdmissible_odd k,
      le_of_eq (chebSymMeasure_l1Norm k)⟩

/-- Published Eq. (14) measure from BB14 Appendix A for odd `d = 2k + 1`, supported only on
`γ_1, ..., γ_d` (omitting `γ_0 = +1`). -/
noncomputable def publishedEq14Measure (k : ℕ) : DiscreteMeasure where
  numAtoms := 2 * k + 1
  point := fun i => chebNode (2 * k + 1) (i.1 + 1)
  weight := fun i =>
    let d := 2 * k + 1
    let t := i.1 + 1
    if t = d then ((-1 : ℝ) ^ (k + d)) / (d : ℝ)
    else ((-1 : ℝ) ^ (k + t) / (d : ℝ)) *
      ((chebNode d t)⁻¹ ^ 2 - (chebNode d t)⁻¹)
  point_mem := fun i => chebNode_mem_Icc (2 * k + 1) (i.1 + 1)

/-- **Exact Refutation of Published Eq. (14) for EVERY Odd `d = 2k + 1`:**
Omitting `γ_0 = +1` makes the zeroth moment identically `-1 ≠ 0`, violating `d`-admissibility
(and leaking `-f̂(∅)` in `f * P_S` whenever `f̂(∅) ≠ 0`). -/
theorem bb14_eq14_moment_zero_eq_neg_one (k : ℕ) :
    (publishedEq14Measure k).moment 0 = -1 ∧
      ¬ IsAdmissible (2 * k + 1) (publishedEq14Measure k) := by
  set d : ℕ := 2 * k + 1
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  -- First extract `S_{-1} = ∑_{t=1}^{d-1} (-1)^t γ_t^{-1} = (-1)^k d - 1` from `chebSymMeasure_moment_one`.
  have hS_neg1 : ∑ t ∈ Finset.range (d - 1),
        (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹ = (-1 : ℝ) ^ k * (d : ℝ) - 1 := by
    have hm1 := chebSymMeasure_moment_one k
    unfold DiscreteMeasure.moment DiscreteMeasure.integral chebSymMeasure at hm1
    simp only [pow_one] at hm1
    have hsum : ∑ t ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ (k + t) / (d : ℝ)) * trapWeight d t / (chebNode d t) ^ 2 * chebNode d t = 1 := by
      rwa [← Fin.sum_univ_eq_sum_range]
    have hd_sub : d - 1 + 1 = d := by omega
    have hsplit : ∑ t ∈ Finset.range (d + 1),
          ((-1 : ℝ) ^ (k + t) / (d : ℝ)) * trapWeight d t / (chebNode d t) ^ 2 * chebNode d t =
        ((-1 : ℝ) ^ k / (d : ℝ)) *
          ((1 : ℝ) + ∑ t ∈ Finset.range (d - 1),
            (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹) := by
      rw [Finset.sum_range_succ]
      have hinner : ∑ t ∈ Finset.range d,
            ((-1 : ℝ) ^ (k + t) / (d : ℝ)) * trapWeight d t / (chebNode d t) ^ 2 * chebNode d t =
          ∑ t ∈ Finset.range (d - 1),
            ((-1 : ℝ) ^ (k + (t + 1)) / (d : ℝ)) * trapWeight d (t + 1) /
              (chebNode d (t + 1)) ^ 2 * chebNode d (t + 1) +
          ((-1 : ℝ) ^ (k + 0) / (d : ℝ)) * trapWeight d 0 / (chebNode d 0) ^ 2 * chebNode d 0 := by
        have hrg : Finset.range d = Finset.range (d - 1 + 1) := by rw [hd_sub]
        rw [hrg, Finset.sum_range_succ']
      rw [hinner]
      have hmid : ∑ t ∈ Finset.range (d - 1),
            ((-1 : ℝ) ^ (k + (t + 1)) / (d : ℝ)) * trapWeight d (t + 1) /
              (chebNode d (t + 1)) ^ 2 * chebNode d (t + 1) =
          ((-1 : ℝ) ^ k / (d : ℝ)) *
            ∑ t ∈ Finset.range (d - 1), (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have ht' : t < d - 1 := Finset.mem_range.mp ht
        have htw : trapWeight d (t + 1) = 1 := by
          have h2 : t + 1 ≠ d := by omega
          simp [trapWeight, h2]
        have hne : chebNode d (t + 1) ≠ 0 := chebNode_ne_zero_of_odd (k := k) (t := t + 1) (by omega)
        rw [htw, pow_add]
        field_simp [hd0, hne]
      have htw0 : trapWeight d 0 = 1 / 2 := by simp [trapWeight]
      have htwd : trapWeight d d = 1 / 2 := by simp [trapWeight]
      have hcd : chebNode d d = -1 := chebNode_self (by omega)
      have hsign_d : (-1 : ℝ) ^ (k + d) = -((-1 : ℝ) ^ k) := by
        rw [pow_add]
        have : (-1 : ℝ) ^ d = -1 := by
          dsimp only [d]; rw [pow_succ, pow_mul]; norm_num
        rw [this]; ring
      rw [hmid, htw0, htwd, chebNode_zero, hcd, hsign_d]
      simp only [add_zero]
      ring
    rw [hsplit] at hsum
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hmul : ((-1 : ℝ) ^ k * (d : ℝ)) *
        (((-1 : ℝ) ^ k / (d : ℝ)) *
          (1 + ∑ t ∈ Finset.range (d - 1), (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹)) =
        (-1 : ℝ) ^ k * (d : ℝ) := by
      rw [hsum, mul_one]
    have hL : ((-1 : ℝ) ^ k * (d : ℝ)) *
        (((-1 : ℝ) ^ k / (d : ℝ)) *
          (1 + ∑ t ∈ Finset.range (d - 1), (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹)) =
        1 + ∑ t ∈ Finset.range (d - 1), (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹ := by
      have h1 : ((-1 : ℝ) ^ k * (d : ℝ)) * ((-1 : ℝ) ^ k / (d : ℝ)) = 1 := by
        calc
          ((-1 : ℝ) ^ k * (d : ℝ)) * ((-1 : ℝ) ^ k / (d : ℝ))
              = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((d : ℝ) / (d : ℝ)) := by ring
          _ = 1 * 1 := by rw [hsq, div_self hd0]
          _ = 1 := one_mul 1
      rw [← mul_assoc, h1, one_mul]
    linarith
  -- Second, `S_{-2} = ∑_{t=1}^{d-1} (-1)^t γ_t^{-2} = 0` by `t ↔ d - t`.
  have hS_neg2 : ∑ t ∈ Finset.range (d - 1),
      (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹ ^ 2 = 0 := by
    set Tsum : ℝ := ∑ t ∈ Finset.range (d - 1),
        (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹ ^ 2
    have hneg : Tsum = -Tsum := by
      dsimp only [Tsum]
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < d - 1 := Finset.mem_range.mp ht
      have hidx : d - 1 - 1 - t + 1 = d - (t + 1) := by omega
      rw [hidx, chebNode_symm (by omega) (by omega), inv_neg, neg_sq]
      have hsign : (-1 : ℝ) ^ (d - (t + 1)) = -((-1 : ℝ) ^ (t + 1)) := by
        have hpar : (d - (t + 1)) + (t + 1) = 2 * k + 1 := by omega
        have hmul : (-1 : ℝ) ^ (d - (t + 1)) * (-1 : ℝ) ^ (t + 1) = -1 := by
          rw [← pow_add, hpar, pow_succ, pow_mul]; norm_num
        have hsq : (-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (t + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ (d - (t + 1))
              = (-1 : ℝ) ^ (d - (t + 1)) * ((-1 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ (t + 1)) := by
                rw [hsq, mul_one]
          _ = ((-1 : ℝ) ^ (d - (t + 1)) * (-1 : ℝ) ^ (t + 1)) * (-1 : ℝ) ^ (t + 1) := by ring
          _ = -((-1 : ℝ) ^ (t + 1)) := by rw [hmul]; ring
      rw [hsign]
      ring
    linarith
  -- Now evaluate `(publishedEq14Measure k).moment 0`.
  have hm0 : (publishedEq14Measure k).moment 0 = -1 := by
    unfold DiscreteMeasure.moment DiscreteMeasure.integral publishedEq14Measure
    simp only [pow_zero, mul_one]
    have hsum_range : ∑ i : Fin (2 * k + 1),
          (if i.1 + 1 = d then (-1 : ℝ) ^ (k + d) / (d : ℝ)
           else (-1 : ℝ) ^ (k + (i.1 + 1)) / (d : ℝ) *
             ((chebNode d (i.1 + 1))⁻¹ ^ 2 - (chebNode d (i.1 + 1))⁻¹)) =
        ∑ t ∈ Finset.range d,
          (if t + 1 = d then (-1 : ℝ) ^ (k + d) / (d : ℝ)
           else (-1 : ℝ) ^ (k + (t + 1)) / (d : ℝ) *
             ((chebNode d (t + 1))⁻¹ ^ 2 - (chebNode d (t + 1))⁻¹)) := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hsum_range]
    have hd_sub : d - 1 + 1 = d := by omega
    conv_lhs => rw [← hd_sub, Finset.sum_range_succ]
    simp only [hd_sub, ↓reduceIte]
    have hmid : ∑ t ∈ Finset.range (d - 1),
          (if t + 1 = d then (-1 : ℝ) ^ (k + d) / (d : ℝ)
           else (-1 : ℝ) ^ (k + (t + 1)) / (d : ℝ) *
             ((chebNode d (t + 1))⁻¹ ^ 2 - (chebNode d (t + 1))⁻¹)) =
        ((-1 : ℝ) ^ k / (d : ℝ)) *
          ((∑ t ∈ Finset.range (d - 1), (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹ ^ 2) -
            (∑ t ∈ Finset.range (d - 1), (-1 : ℝ) ^ (t + 1) * (chebNode d (t + 1))⁻¹)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < d - 1 := Finset.mem_range.mp ht
      have hne : t + 1 ≠ d := by omega
      simp only [hne, ↓reduceIte, pow_add]
      ring
    have hsign_d : (-1 : ℝ) ^ (k + d) = -((-1 : ℝ) ^ k) := by
      rw [pow_add]
      have : (-1 : ℝ) ^ d = -1 := by
        dsimp only [d]; rw [pow_succ, pow_mul]; norm_num
      rw [this]; ring
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hmid, hS_neg2, hS_neg1, hsign_d]
    field_simp [hd0]
    nlinarith
  exact ⟨hm0, fun hadm => by linarith [hadm.1]⟩

/-! ## Section 4: Rivlin Extrapolation (`Lemma 6.2`) via IVT and `p = 1 / (2 d²)` -/

/-- Closed-form radical identity `T_d(x) = ((x + √(x² - 1))^d + (x - √(x² - 1))^d) / 2` for `x ≥ 1`. -/
theorem eval_T_eq_half_add_sqrt_pow (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ (d : ℤ)).eval x =
      ((x + Real.sqrt (x ^ 2 - 1)) ^ d + (x - Real.sqrt (x ^ 2 - 1)) ^ d) / 2 := by
  set s : ℝ := Real.sqrt (x ^ 2 - 1)
  have hs2 : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hab : (x + s) * (x - s) = 1 := by nlinarith
  induction d using Nat.strong_induction_on with
  | h n ih =>
      match n with
      | 0 => simp [T_zero]
      | 1 => simp [T_one]
      | m + 2 =>
          have hT := congrArg (Polynomial.eval x) (T_add_two ℝ (m : ℤ))
          have h1 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
          have h2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
          rw [h1, hT]
          simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← h2]
          rw [ih (m + 1) (by omega), ih m (by omega)]
          have hstep :
              (x + s) ^ (m + 2) + (x - s) ^ (m + 2) =
                2 * x * ((x + s) ^ (m + 1) + (x - s) ^ (m + 1)) -
                  ((x + s) * (x - s)) * ((x + s) ^ m + (x - s) ^ m) := by
            ring
          rw [hab, one_mul] at hstep
          linarith

/-- For every `d ≥ 1` and `x > 1`, `T_d(x) > 1`. -/
theorem one_lt_eval_T_of_one_lt {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 < x) :
    1 < (T ℝ (d : ℤ)).eval x := by
  rw [eval_T_eq_half_add_sqrt_pow d (le_of_lt hx)]
  set s : ℝ := Real.sqrt (x ^ 2 - 1)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have ha : 1 < x + s := by linarith
  have hs2 : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hab : (x + s) * (x - s) = 1 := by nlinarith
  have had : 1 < (x + s) ^ d := one_lt_pow₀ ha (by omega)
  have hprod : (x + s) ^ d * (x - s) ^ d = 1 := by
    rw [← mul_pow, hab, one_pow]
  have hsq_pos : 0 < ((x + s) ^ d - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hapos : 0 < (x + s) ^ d := by positivity
  nlinarith

/-- Exponential upper bound `T_d(x) ≤ exp (2 d √(x² - 1))` for all `x ≥ 1`. -/
theorem eval_T_le_exp_two_mul_sqrt (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ (d : ℤ)).eval x ≤ Real.exp (2 * (d : ℝ) * Real.sqrt (x ^ 2 - 1)) := by
  rw [eval_T_eq_half_add_sqrt_pow d hx]
  set s : ℝ := Real.sqrt (x ^ 2 - 1)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hab : (x + s) * (x - s) = 1 := by nlinarith
  have hble : x - s ≤ x + s := by linarith
  have hb_nonneg : 0 ≤ x - s := by
    by_contra hlt
    push Not at hlt
    have : (x + s) * (x - s) < 0 := mul_neg_of_pos_of_neg (by linarith) hlt
    linarith
  have hpow_le : (x - s) ^ d ≤ (x + s) ^ d := pow_le_pow_left₀ hb_nonneg hble d
  have hhalf : ((x + s) ^ d + (x - s) ^ d) / 2 ≤ (x + s) ^ d := by linarith
  have hx1_le_s : x - 1 ≤ s := by
    have hsq : (x - 1) ^ 2 ≤ s ^ 2 := by nlinarith
    have := (sq_le_sq₀ (by linarith) hs_nonneg).mp hsq
    exact this
  have hbase : x + s ≤ Real.exp (2 * s) := by
    have hlin : x + s ≤ 2 * s + 1 := by linarith
    exact le_trans hlin (Real.add_one_le_exp (2 * s))
  calc
    ((x + s) ^ d + (x - s) ^ d) / 2 ≤ (x + s) ^ d := hhalf
    _ ≤ (Real.exp (2 * s)) ^ d := pow_le_pow_left₀ (by linarith) hbase d
    _ = Real.exp ((d : ℝ) * (2 * s)) := (Real.exp_nat_mul (2 * s) d).symm
    _ = Real.exp (2 * (d : ℝ) * s) := by congr 1; ring

/-- **Zero-Black-Box Rivlin Extrapolation (`Lemma 6.2` core) via Intermediate Value Theorem:**
For every real polynomial `P` of degree `≤ d` bounded by `M ≥ 0` on `[-1, 1]` and every `x > 1`,
`|P(x)| ≤ T_d(x) · M`. Proved directly by sign alternation of `Q(t) = T_d(t) - λ P(t)` across
the `d + 1` Chebyshev extrema `γ_t` (with strict `1 - λ > 0`, eliminating any double-root hazard)
plus the extra root at `x > 1`. -/
theorem bb14_rivlin_poly_bound_ivt {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d) {M : ℝ}
    (hM : 0 ≤ M) (hPbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ M) {x : ℝ} (hx : 1 < x) :
    |P.eval x| ≤ (T ℝ (d : ℤ)).eval x * M := by
  -- Handle `d = 0` directly (constant polynomial).
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hP0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
    simp only [eval_C, Nat.cast_zero, T_zero, eval_one, one_mul]
    have h0 := hPbnd 0 (by constructor <;> norm_num)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, eval_C] at h0
    exact h0
  -- Handle `M = 0` directly (`P` vanishes on `[-1, 1]`, so `P = 0`).
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hPzero : P = 0 := by
      by_contra hne
      have hroots : ∀ t ∈ Finset.range (d + 1), chebNode d t ∈ P.roots.toFinset := by
        intro t _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact abs_nonpos_iff.mp (hPbnd _ (chebNode_mem_Icc d t))
      have hinj : Set.InjOn (chebNode d) (Finset.range (d + 1) : Set ℕ) := by
        intro a ha b hb hab
        have ha' : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hb' : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact False.elim (ne_of_gt (chebNode_strictAnti hdpos hlt hb') hab)
        · rfl
        · exact False.elim (ne_of_lt (chebNode_strictAnti hdpos hgt ha') hab)
      have hcard : d + 1 ≤ P.roots.card := by
        calc
          d + 1 = (Finset.range (d + 1)).card := (Finset.card_range _).symm
          _ = ((Finset.range (d + 1)).image (chebNode d)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
              exact hroots t ht)
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
      have hle := Polynomial.card_roots' P
      omega
    simp [hPzero]
  -- Core case `d ≥ 1`, `M > 0`: argue by contradiction via IVT on `Q = T_d - λ P_signed`.
  by_contra hgt
  push Not at hgt
  have hTx_gt1 : 1 < (T ℝ (d : ℤ)).eval x := one_lt_eval_T_of_one_lt hdpos hx
  have hTx_pos : 0 < (T ℝ (d : ℤ)).eval x := by linarith
  let sgnP : ℝ := if 0 ≤ P.eval x then 1 else -1
  let R : ℝ[X] := Polynomial.C (sgnP / M) * P
  have hR_deg : R.natDegree ≤ d :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg
  have hR_bnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |R.eval t| ≤ 1 := by
    intro t ht
    simp only [R, eval_mul, eval_C, abs_mul, abs_div, abs_of_pos hMpos]
    have hsgn : |sgnP| = 1 := by
      dsimp only [sgnP]; split_ifs <;> norm_num
    rw [hsgn]
    have := hPbnd t ht
    rw [one_div, inv_mul_le_iff₀ hMpos]
    linarith
  have hRx_gt : (T ℝ (d : ℤ)).eval x < R.eval x := by
    simp only [R, eval_mul, eval_C]
    have hval : sgnP * P.eval x = |P.eval x| := by
      dsimp only [sgnP]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    have hrew : sgnP / M * P.eval x = |P.eval x| / M := by
      rw [div_mul_eq_mul_div, hval]
    rw [hrew, lt_div_iff₀ hMpos]
    exact hgt
  have hRx_pos : 0 < R.eval x := lt_trans hTx_pos hRx_gt
  set lam : ℝ := (T ℝ (d : ℤ)).eval x / R.eval x
  have hlam_pos : 0 < lam := div_pos hTx_pos hRx_pos
  have hlam_lt1 : lam < 1 := (div_lt_one hRx_pos).mpr hRx_gt
  let Q : ℝ[X] := T ℝ (d : ℤ) - Polynomial.C lam * R
  have hQ_deg : Q.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [natDegree_T]; simp
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hR_deg
  have hQ_alt : ∀ t ≤ d, 0 < (-1 : ℝ) ^ t * Q.eval (chebNode d t) := by
    intro t ht
    simp only [Q, eval_sub, eval_mul, eval_C]
    rw [eval_T_self_chebNode hdpos t]
    have hsq1 : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hRt : |(-1 : ℝ) ^ t * R.eval (chebNode d t)| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hR_bnd _ (chebNode_mem_Icc d t)
    have hRt_le : (-1 : ℝ) ^ t * R.eval (chebNode d t) ≤ 1 := (abs_le.mp hRt).2
    have hrew : (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t - lam * R.eval (chebNode d t)) =
        1 - lam * ((-1 : ℝ) ^ t * R.eval (chebNode d t)) := by
      calc
        (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t - lam * R.eval (chebNode d t))
            = (-1 : ℝ) ^ t * (-1 : ℝ) ^ t - lam * ((-1 : ℝ) ^ t * R.eval (chebNode d t)) := by ring
        _ = 1 - lam * ((-1 : ℝ) ^ t * R.eval (chebNode d t)) := by rw [hsq1]
    rw [hrew]
    nlinarith
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hpos0 := hQ_alt 0 (Nat.zero_le d)
    simp [h0] at hpos0
  have hQ_root_x : Q.eval x = 0 := by
    simp only [Q, eval_sub, eval_mul, eval_C, lam]
    field_simp [ne_of_gt hRx_pos]
    ring
  -- By IVT on `[γ_{t+1}, γ_t]`, each interval `(γ_{t+1}, γ_t)` (`0 ≤ t < d`) contains a root `r_t`.
  have hex_root : ∀ t : Fin d,
      ∃ r : ℝ, chebNode d (t.1 + 1) < r ∧ r < chebNode d t.1 ∧ Q.eval r = 0 := by
    intro t
    have ha_lt_b : chebNode d (t.1 + 1) < chebNode d t.1 :=
      chebNode_strictAnti hdpos (Nat.lt_succ_self t.1) t.2
    have hcont : ContinuousOn (fun y => Q.eval y)
        (Set.Icc (chebNode d (t.1 + 1)) (chebNode d t.1)) :=
      Q.continuous.continuousOn
    have hst : 0 < (-1 : ℝ) ^ t.1 * Q.eval (chebNode d t.1) := hQ_alt t.1 (le_of_lt t.2)
    have hst1 : 0 < (-1 : ℝ) ^ (t.1 + 1) * Q.eval (chebNode d (t.1 + 1)) := hQ_alt (t.1 + 1) t.2
    have h0_mem : ∃ r ∈ Set.Icc (chebNode d (t.1 + 1)) (chebNode d t.1), Q.eval r = 0 := by
      rcases Nat.even_or_odd t.1 with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hsign : (-1 : ℝ) ^ t.1 = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
        have hsign1 : (-1 : ℝ) ^ (t.1 + 1) = -1 := by rw [pow_succ, hsign]; norm_num
        rw [hsign, one_mul] at hst
        rw [hsign1, neg_one_mul] at hst1
        exact intermediate_value_Icc (le_of_lt ha_lt_b) hcont
          (Set.mem_Icc.mpr ⟨by linarith, le_of_lt hst⟩)
      · have hsign : (-1 : ℝ) ^ t.1 = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
        have hsign1 : (-1 : ℝ) ^ (t.1 + 1) = 1 := by rw [pow_succ, hsign]; norm_num
        rw [hsign, neg_one_mul] at hst
        rw [hsign1, one_mul] at hst1
        exact intermediate_value_Icc' (le_of_lt ha_lt_b) hcont
          (Set.mem_Icc.mpr ⟨by linarith, le_of_lt hst1⟩)
    rcases h0_mem with ⟨r, hr_mem, hr_zero⟩
    have hr_ne_lo : r ≠ chebNode d (t.1 + 1) := by
      rintro rfl
      rw [hr_zero, mul_zero] at hst1
      exact lt_irrefl 0 hst1
    have hr_ne_hi : r ≠ chebNode d t.1 := by
      rintro rfl
      rw [hr_zero, mul_zero] at hst
      exact lt_irrefl 0 hst
    exact ⟨r, lt_of_le_of_ne hr_mem.1 hr_ne_lo.symm, lt_of_le_of_ne hr_mem.2 hr_ne_hi, hr_zero⟩
  choose rvec hr_lo hr_hi hr_zero using hex_root
  let rootPts : Fin (d + 1) → ℝ := fun idx =>
    if h : idx.1 < d then rvec ⟨idx.1, h⟩ else x
  have hroot_mem : ∀ idx : Fin (d + 1), rootPts idx ∈ Q.roots.toFinset := by
    intro idx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    dsimp only [rootPts]
    split_ifs with h
    · exact hr_zero ⟨idx.1, h⟩
    · exact hQ_root_x
  have hroot_inj : Function.Injective rootPts := by
    have hlt_ne : ∀ i j : Fin (d + 1), i.1 < j.1 → rootPts i ≠ rootPts j := by
      intro i j hlt hij
      have hi : i.1 < d := by omega
      by_cases hj : j.1 < d
      · have hri : chebNode d (i.1 + 1) < rvec ⟨i.1, hi⟩ := hr_lo ⟨i.1, hi⟩
        have hrj : rvec ⟨j.1, hj⟩ < chebNode d j.1 := hr_hi ⟨j.1, hj⟩
        have hmid : chebNode d j.1 ≤ chebNode d (i.1 + 1) := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
          · rw [← heq]
          · exact le_of_lt (chebNode_strictAnti hdpos hlt' (le_of_lt hj))
        have hval : rvec ⟨i.1, hi⟩ = rvec ⟨j.1, hj⟩ := by
          simpa [rootPts, hi, hj] using hij
        linarith
      · have hri : rvec ⟨i.1, hi⟩ < chebNode d i.1 := hr_hi ⟨i.1, hi⟩
        have hle1 : chebNode d i.1 ≤ 1 := (Set.mem_Icc.mp (chebNode_mem_Icc d i.1)).2
        have hval : rvec ⟨i.1, hi⟩ = x := by
          simpa [rootPts, hi, hj] using hij
        linarith
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (hlt_ne i j hlt hij)
    · exact Fin.ext heq
    · exact False.elim (hlt_ne j i hgt hij.symm)
  have hcard : d + 1 ≤ Q.roots.card := by
    calc
      d + 1 = Fintype.card (Fin (d + 1)) := (Fintype.card_fin _).symm
      _ = (Finset.univ.image rootPts).card :=
          (Finset.card_image_of_injective Finset.univ hroot_inj).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card (fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨idx, _, rfl⟩
          exact hroot_mem idx)
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
  have hbound := Polynomial.card_roots' Q
  omega

/-- **BB14 Lemma 6.2 (zero-black-box exponential polynomial extrapolation):**
For every real polynomial `P` of degree `≤ d` with `|P(t)| ≤ M` on `[-1, 1]` (`M ≥ 0`) and
every `x > 1`, `|P(x)| ≤ exp (2 d √(x² - 1)) · M`. -/
theorem bb14_lem6_2_poly_extrapolation {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d) {M : ℝ}
    (hM : 0 ≤ M) (hPbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ M) {x : ℝ} (hx : 1 < x) :
    |P.eval x| ≤ Real.exp (2 * (d : ℝ) * Real.sqrt (x ^ 2 - 1)) * M :=
  le_trans (bb14_rivlin_poly_bound_ivt hdeg hM hPbnd hx)
    (mul_le_mul_of_nonneg_right (eval_T_le_exp_two_mul_sqrt d (le_of_lt hx)) hM)

/-- Explicit parameter estimate at `p = 1 / (2 d²)` for every `d ≥ 1` (repairing BB14 Section 6's
`p = c / d²` crash at `c = d = 1`): `0 < p ≤ 1/2`, `1 < (1 - p)⁻¹`, and
`T_d((1 - p)⁻¹) ≤ exp (2 d √((1 - p)⁻¹² - 1)) ≤ exp 4`. -/
theorem bb14_eval_T_inv_one_sub_half_deg_sq {d : ℕ} (hd : 1 ≤ d) :
    let p : ℝ := 1 / (2 * (d : ℝ) ^ 2)
    0 < p ∧ p ≤ 1 / 2 ∧ 1 < (1 - p)⁻¹ ∧
      (T ℝ (d : ℤ)).eval (1 - p)⁻¹ ≤ Real.exp 4 ∧
      Real.exp (2 * (d : ℝ) * Real.sqrt (((1 - p)⁻¹) ^ 2 - 1)) ≤ Real.exp 4 := by
  intro p
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp_lt1 : 1 - p < 1 := by linarith
  have hinv_gt1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ h1mp_pos).mpr h1mp_lt1
  have hsq_bound : ((1 - p)⁻¹) ^ 2 - 1 ≤ 4 / (d : ℝ) ^ 2 := by
    have hdenom : 1 - p = (2 * (d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2) := by
      dsimp only [p]
      field_simp [ne_of_gt hdpos]
    have h2d2_pos : 0 < 2 * (d : ℝ) ^ 2 - 1 := by nlinarith
    rw [hdenom, inv_div, div_pow]
    have hrew : (2 * (d : ℝ) ^ 2) ^ 2 / (2 * (d : ℝ) ^ 2 - 1) ^ 2 - 1 =
        (4 * (d : ℝ) ^ 2 - 1) / (2 * (d : ℝ) ^ 2 - 1) ^ 2 := by
      field_simp [ne_of_gt h2d2_pos]
      ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : (4 * (d : ℝ) ^ 2 - 1) * (d : ℝ) ^ 2 ≤ 4 * (2 * (d : ℝ) ^ 2 - 1) ^ 2 := by
      have hdiff : 4 * (2 * (d : ℝ) ^ 2 - 1) ^ 2 - (4 * (d : ℝ) ^ 2 - 1) * (d : ℝ) ^ 2 =
          ((d : ℝ) ^ 2 - 1) * (12 * (d : ℝ) ^ 2 - 3) + 1 := by ring
      have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact hpoly
  have hsqrt_le : Real.sqrt (((1 - p)⁻¹) ^ 2 - 1) ≤ 2 / (d : ℝ) := by
    have h4 : Real.sqrt (4 / (d : ℝ) ^ 2) = 2 / (d : ℝ) := by
      have : 4 / (d : ℝ) ^ 2 = (2 / (d : ℝ)) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [← h4]
    exact Real.sqrt_le_sqrt hsq_bound
  have hexp_arg : 2 * (d : ℝ) * Real.sqrt (((1 - p)⁻¹) ^ 2 - 1) ≤ 4 := by
    calc
      2 * (d : ℝ) * Real.sqrt (((1 - p)⁻¹) ^ 2 - 1)
          ≤ 2 * (d : ℝ) * (2 / (d : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 4 := by field_simp [ne_of_gt hdpos]; ring
  have hexp_le : Real.exp (2 * (d : ℝ) * Real.sqrt (((1 - p)⁻¹) ^ 2 - 1)) ≤ Real.exp 4 :=
    Real.exp_le_exp.mpr hexp_arg
  exact ⟨hp_pos, hp_le, hinv_gt1,
    le_trans (eval_T_le_exp_two_mul_sqrt d (le_of_lt hinv_gt1)) hexp_le, hexp_le⟩

end PNP.BB14ChebyshevAdmissibleCore
