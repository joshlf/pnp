/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No Monotone Polynomial Error Reduction for Approximate Nonnegative Rank (`KMSY14` Appendix A)

This module formalizes Appendix A (`Proposition 9`) of Gillat Kol, Shay Moran, Amir Shpilka, and
Amir Yehudayoff, *"Approximate Nonnegative Rank is Equivalent to the Smooth Rectangle Bound"*,
*ICALP 2014*, LNCS Vol. 8572, pp. 701–712 (`https://doi.org/10.1007/978-3-662-43948-7_58`),
*Computational Complexity* **28**(1):1–25, 2019 (`https://doi.org/10.1007/s00037-018-0176-4`),
and *ECCC TR14-046* (`https://eccc.weizmann.ac.il/report/2014/046/`).

## Main Results

1. **Bivariate Nonnegative-Coefficient Polynomials & Convexity (`Section 1`):**
   - Formalizes `BivarNonnegPoly F` as finite nonnegative linear combinations of monomials
     `c · x^a · y^b` (`0 ≤ c`) over any linearly ordered field `F`, plus the bridge from Mathlib's
     `MvPolynomial (Fin 2) ℝ`.
   - Proves the exact monomial convexity inequality
     `(3 / 4)^d ≤ (1 / 3) (1 / 4)^d + (2 / 3) 1^d` for all `d : Nat` (`pow_three_quarters_le`).
2. **`Proposition 9` Refutation (`prop9_no_nonneg_bivariate_amp_poly`, `prop9_no_nonneg_mvPoly`):**
   - Proves that no bivariate polynomial `p` of any finite degree with nonnegative coefficients can
     simultaneously satisfy `|p(x, y) - 1| ≤ 1 - x` on `[3/4, 1] × [0, 1/4]` and `p(x, y) < x`
     on `(0, 1/4] × [3/4, 1]`.
3. **Sharpness Companions: Diagonal Degree-4 Bernstein & Signed `2 x² - x⁴` (`Section 3`):**
   - Proves `bernstein_deg4_diag_valid`: along the diagonal `y = 1 - x`, the degree-4 nonnegative
     polynomial `p_diag(x, y) := x⁴ + 4 x³ y + 5 x² y²` does contract on both `[3/4, 1]` and
     `(0, 1/4]`, demonstrating why two independent inputs `(x, y) ∈ [0, 1]²` (`y = 0` vs `y = 1`)
     are essential in `Proposition 9`.
   - Proves `signed_poly_amp_valid`: the signed polynomial `h(x) := 2 x² - x⁴` satisfies both
     contraction conditions on `[0, 1]`, explaining why polynomial error reduction works for
     approximate real rank while failing for nonnegative polynomials.
-/

set_option autoImplicit false

namespace PNP.KMSY14NonnegAmplificationGapCore

open scoped BigOperators

/-! ## Section 1: Bivariate Nonnegative Polynomials & Monomial Convexity -/

/-- A bivariate polynomial `∑ (c, a, b), c · x^a · y^b` with explicitly nonnegative coefficients
over an ordered semiring `F`. -/
structure BivarNonnegPoly (F : Type*) [Zero F] [LE F] where
  -- List of `(coefficient, x_exponent, y_exponent)` monomial terms.
  terms : List (F × Nat × Nat)
  -- Every term carries a nonnegative coefficient.
  nonneg : ∀ t ∈ terms, 0 ≤ t.1

/-- Evaluate a `BivarNonnegPoly` at `(x, y) : F × F`. -/
def BivarNonnegPoly.eval {F : Type*} [CommSemiring F] [LE F]
    (p : BivarNonnegPoly F) (x y : F) : F :=
  (p.terms.map fun t => t.1 * x ^ t.2.1 * y ^ t.2.2).sum

/-- Monotonicity of `BivarNonnegPoly.eval` in `y` when `0 ≤ x` and `0 ≤ y₁ ≤ y₂`. -/
theorem BivarNonnegPoly.eval_mono_y {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : BivarNonnegPoly F) {x y₁ y₂ : F} (hx : 0 ≤ x) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    p.eval x y₁ ≤ p.eval x y₂ := by
  unfold BivarNonnegPoly.eval
  have haux : ∀ (ts : List (F × Nat × Nat)), (∀ t ∈ ts, 0 ≤ t.1) →
      (ts.map fun t => t.1 * x ^ t.2.1 * y₁ ^ t.2.2).sum ≤
      (ts.map fun t => t.1 * x ^ t.2.1 * y₂ ^ t.2.2).sum := by
    intro ts hnn
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have ht_nn : 0 ≤ t.1 := hnn t List.mem_cons_self
        have h1 : t.1 * x ^ t.2.1 * y₁ ^ t.2.2 ≤ t.1 * x ^ t.2.1 * y₂ ^ t.2.2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₁ hy t.2.2)
            (mul_nonneg ht_nn (pow_nonneg hx _))
        have h2 := ih fun s hs => hnn s (List.mem_cons_of_mem t hs)
        exact add_le_add h1 h2
  exact haux p.terms p.nonneg

/-- Exact three-point convexity inequality `(3 / 4)^d ≤ (1 / 3) (1 / 4)^d + (2 / 3) · 1^d` for
all exponents `d : Nat` in any linearly ordered field `F`. -/
theorem pow_three_quarters_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (d : Nat) :
    (3 / 4 : F) ^ d ≤ (1 / 3 : F) * (1 / 4 : F) ^ d + (2 / 3 : F) * (1 : F) ^ d := by
  cases d with
  | zero => norm_num
  | succ d =>
      cases d with
      | zero => norm_num
      | succ k =>
          have hpow : (3 / 4 : F) ^ (k + 2) ≤ (3 / 4 : F) ^ 2 := by
            rw [pow_add]
            have hle1 : (3 / 4 : F) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have h916 : (0 : F) ≤ (3 / 4 : F) ^ 2 := by positivity
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 h916
          have h916_lt : (3 / 4 : F) ^ 2 ≤ (2 / 3 : F) * (1 : F) ^ (k + 2) := by norm_num
          have hnn : (0 : F) ≤ (1 / 3 : F) * (1 / 4 : F) ^ (k + 2) := by positivity
          linarith

/-- Convexity of `x ↦ p.eval x 0` at `3 / 4 = (1 / 3) · (1 / 4) + (2 / 3) · 1`. -/
theorem BivarNonnegPoly.eval_zero_convex {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (p : BivarNonnegPoly F) :
    p.eval (3 / 4) 0 ≤ (1 / 3) * p.eval (1 / 4) 0 + (2 / 3) * p.eval 1 0 := by
  unfold BivarNonnegPoly.eval
  have haux : ∀ (ts : List (F × Nat × Nat)), (∀ t ∈ ts, 0 ≤ t.1) →
      (ts.map fun t => t.1 * (3 / 4 : F) ^ t.2.1 * (0 : F) ^ t.2.2).sum ≤
      (1 / 3 : F) * (ts.map fun t => t.1 * (1 / 4 : F) ^ t.2.1 * (0 : F) ^ t.2.2).sum +
      (2 / 3 : F) * (ts.map fun t => t.1 * (1 : F) ^ t.2.1 * (0 : F) ^ t.2.2).sum := by
    intro ts hnn
    induction ts with
    | nil => simp
    | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have ih' := ih fun s hs => hnn s (List.mem_cons_of_mem t hs)
        have hterm : t.1 * (3 / 4 : F) ^ t.2.1 * (0 : F) ^ t.2.2 ≤
            (1 / 3 : F) * (t.1 * (1 / 4 : F) ^ t.2.1 * (0 : F) ^ t.2.2) +
            (2 / 3 : F) * (t.1 * (1 : F) ^ t.2.1 * (0 : F) ^ t.2.2) := by
          cases hb : t.2.2 with
          | zero =>
              simp only [pow_zero, mul_one]
              have hc := mul_le_mul_of_nonneg_left (pow_three_quarters_le (F := F) t.2.1)
                (hnn t List.mem_cons_self)
              linarith
          | succ b =>
              simp [zero_pow (Nat.succ_ne_zero b)]
        linarith
  exact haux p.terms p.nonneg

/-! ## Section 2: `KMSY14` Appendix A `Proposition 9` -/

/-- **`Proposition 9` (`KMSY14` Appendix A, `prop9_no_nonneg_bivariate_amp_poly`):**
There is no bivariate polynomial `p` of any degree with nonnegative coefficients satisfying:
1. `|p(x, y) - 1| ≤ 1 - x` for all `(x, y) ∈ [3/4, 1] × [0, 1/4]`, and
2. `p(x, y) < x` for all `(x, y) ∈ (0, 1/4] × [3/4, 1]`. -/
theorem prop9_no_nonneg_bivariate_amp_poly {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (p : BivarNonnegPoly F) :
    ¬ ((∀ x y : F, 3 / 4 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → |p.eval x y - 1| ≤ 1 - x) ∧
       (∀ x y : F, 0 < x → x ≤ 1 / 4 → 3 / 4 ≤ y → y ≤ 1 → p.eval x y < x)) := by
  rintro ⟨hhi, hlo⟩
  have hp1 : p.eval 1 0 = 1 := by
    have h := hhi 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
    rw [sub_self] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hp34 : (3 / 4 : F) ≤ p.eval (3 / 4) 0 := by
    have h := hhi (3 / 4) 0 le_rfl (by norm_num) le_rfl (by norm_num)
    linarith [(abs_le.mp h).1]
  have hp14_1 : p.eval (1 / 4) 1 < 1 / 4 :=
    hlo (1 / 4) 1 (by norm_num) le_rfl (by norm_num) le_rfl
  have hp14_0 : p.eval (1 / 4) 0 < 1 / 4 :=
    (p.eval_mono_y (by norm_num) le_rfl zero_le_one).trans_lt hp14_1
  have hconv := p.eval_zero_convex
  rw [hp1] at hconv
  linarith

/-- Convert any `MvPolynomial (Fin 2) ℝ` with nonnegative coefficients to a `BivarNonnegPoly ℝ`
preserving evaluation identically. -/
noncomputable def mvPolyToBivarNonneg (p : MvPolynomial (Fin 2) ℝ)
    (hp : ∀ m : Fin 2 →₀ Nat, 0 ≤ p.coeff m) : BivarNonnegPoly ℝ where
  terms := p.support.toList.map fun m => (p.coeff m, m 0, m 1)
  nonneg := by
    intro t ht
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ht
    exact hp m

/-- Evaluation agreement between `mvPolyToBivarNonneg` and `MvPolynomial.eval`. -/
theorem mvPolyToBivarNonneg_eval (p : MvPolynomial (Fin 2) ℝ)
    (hp : ∀ m : Fin 2 →₀ Nat, 0 ≤ p.coeff m) (x y : ℝ) :
    (mvPolyToBivarNonneg p hp).eval x y =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) p := by
  unfold BivarNonnegPoly.eval mvPolyToBivarNonneg
  dsimp only
  rw [List.map_map]
  change (p.support.toList.map (fun m => p.coeff m * x ^ (m 0) * y ^ (m 1))).sum = _
  have hsum : (p.support.toList.map fun m => p.coeff m * x ^ (m 0) * y ^ (m 1)).sum =
      ∑ m ∈ p.support, p.coeff m * x ^ (m 0) * y ^ (m 1) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, mul_assoc]
  rfl

/-- **`Proposition 9` for Mathlib `MvPolynomial (Fin 2) ℝ` (`prop9_no_nonneg_mvPoly`):**
No `p : MvPolynomial (Fin 2) ℝ` with nonnegative coefficients satisfies both contraction conditions
of `KMSY14` Appendix A. -/
theorem prop9_no_nonneg_mvPoly (p : MvPolynomial (Fin 2) ℝ)
    (hp : ∀ m : Fin 2 →₀ Nat, 0 ≤ p.coeff m) :
    ¬ ((∀ x y : ℝ, 3 / 4 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 / 4 →
          |MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) p - 1| ≤ 1 - x) ∧
       (∀ x y : ℝ, 0 < x → x ≤ 1 / 4 → 3 / 4 ≤ y → y ≤ 1 →
          MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) p < x)) := by
  rintro ⟨hhi, hlo⟩
  apply prop9_no_nonneg_bivariate_amp_poly (mvPolyToBivarNonneg p hp)
  refine ⟨fun x y hx1 hx2 hy1 hy2 => ?_, fun x y hx1 hx2 hy1 hy2 => ?_⟩
  · rw [mvPolyToBivarNonneg_eval]; exact hhi x y hx1 hx2 hy1 hy2
  · rw [mvPolyToBivarNonneg_eval]; exact hlo x y hx1 hx2 hy1 hy2

/-! ## Section 3: Diagonal Degree-4 Bernstein & Signed `2 x² - x⁴` Companions -/

/-- Degree-4 positive-coefficient Bernstein-type polynomial `p_diag(x, y) := x⁴ + 4 x³ y + 5 x² y²`
which satisfies both contraction bounds along the coupled line `y = 1 - x`. -/
def bernsteinDiagPoly {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] :
    BivarNonnegPoly F where
  terms := [(1, 4, 0), (4, 3, 1), (5, 2, 2)]
  nonneg := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact zero_le_one
    · rcases List.mem_cons.mp ht with rfl | ht
      · norm_num
      · rcases List.mem_cons.mp ht with rfl | ht
        · norm_num
        · cases ht

/-- Closed-form evaluation `bernsteinDiagPoly.eval x y = x⁴ + 4 x³ y + 5 x² y²`. -/
theorem bernsteinDiagPoly_eval {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y : F) :
    bernsteinDiagPoly.eval x y = x ^ 4 + 4 * x ^ 3 * y + 5 * x ^ 2 * y ^ 2 := by
  unfold BivarNonnegPoly.eval bernsteinDiagPoly
  simp [List.map_cons, List.sum_cons]
  ring

/-- **Diagonal Positivity Witness (`bernstein_deg4_diag_valid`):**
Along `y = 1 - x`, the degree-4 positive-coefficient polynomial `x⁴ + 4 x³ y + 5 x² y²` contracts
on both `[3/4, 1]` (`|p(x, 1 - x) - 1| ≤ 1 - x`) and `(0, 1/4]` (`p(x, 1 - x) < x`). -/
theorem bernstein_deg4_diag_valid {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ x : F, 3 / 4 ≤ x → x ≤ 1 → |bernsteinDiagPoly.eval x (1 - x) - 1| ≤ 1 - x) ∧
    (∀ x : F, 0 < x → x ≤ 1 / 4 → bernsteinDiagPoly.eval x (1 - x) < x) := by
  constructor
  · intro x hx34 hx1
    rw [bernsteinDiagPoly_eval]
    have hid : 1 - (x ^ 4 + 4 * x ^ 3 * (1 - x) + 5 * x ^ 2 * (1 - x) ^ 2) =
        (1 - x) ^ 2 * (1 + 2 * x * (1 - x)) := by ring
    have hnn_1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hle_1mx : 1 - x ≤ 1 / 4 := by linarith
    have hx0 : 0 ≤ x := by linarith
    have hbd : 1 + 2 * x * (1 - x) ≤ 3 / 2 := by nlinarith
    have hnonneg : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x * (1 - x)) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    have hle : (1 - x) ^ 2 * (1 + 2 * x * (1 - x)) ≤ 1 - x := by
      calc (1 - x) ^ 2 * (1 + 2 * x * (1 - x))
          ≤ (1 - x) ^ 2 * (3 / 2) := mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
        _ = (1 - x) * ((1 - x) * (3 / 2)) := by ring
        _ ≤ (1 - x) * 1 := mul_le_mul_of_nonneg_left (by linarith) hnn_1mx
        _ = 1 - x := mul_one _
    rw [abs_sub_comm, abs_of_nonneg (hid ▸ hnonneg), hid]
    exact hle
  · intro x hx0 hx14
    rw [bernsteinDiagPoly_eval]
    have hfac : x ^ 4 + 4 * x ^ 3 * (1 - x) + 5 * x ^ 2 * (1 - x) ^ 2 =
        x * (5 * x - 6 * x ^ 2 + 2 * x ^ 3) := by ring
    have hgap : (29 / 32 : F) - (5 * x - 6 * x ^ 2 + 2 * x ^ 3) =
        (1 / 4 - x) * (29 / 8 - (11 / 2) * x + 2 * x ^ 2) := by ring
    have hq_nn : 0 ≤ (1 / 4 - x) * (29 / 8 - (11 / 2) * x + 2 * x ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hle29 : 5 * x - 6 * x ^ 2 + 2 * x ^ 3 ≤ 29 / 32 := by linarith
    calc x ^ 4 + 4 * x ^ 3 * (1 - x) + 5 * x ^ 2 * (1 - x) ^ 2
        = x * (5 * x - 6 * x ^ 2 + 2 * x ^ 3) := hfac
      _ ≤ x * (29 / 32) := mul_le_mul_of_nonneg_left hle29 hx0.le
      _ < x * 1 := mul_lt_mul_of_pos_left (by norm_num) hx0
      _ = x := mul_one x

/-- Signed univariate polynomial `h_signed(x) := 2 x² - x⁴` used in approximate-rank error
reduction (`[Alo03]`). -/
def signedAmpPoly {F : Type*} [Ring F] (x : F) : F :=
  2 * x ^ 2 - x ^ 4

/-- **Signed Amplification Witness (`signed_poly_amp_valid`):**
The signed polynomial `2 x² - x⁴` satisfies both `|h(x) - 1| ≤ 1 - x` on `[3/4, 1]` and
`0 ≤ h(x) < x` on `(0, 1/4]`, demonstrating why the nonnegativity restriction on coefficients is
necessary in `Proposition 9`. -/
theorem signed_poly_amp_valid {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ x : F, 3 / 4 ≤ x → x ≤ 1 → |signedAmpPoly x - 1| ≤ 1 - x) ∧
    (∀ x : F, 0 < x → x ≤ 1 / 4 → 0 ≤ signedAmpPoly x ∧ signedAmpPoly x < x) := by
  constructor
  · intro x hx34 hx1
    unfold signedAmpPoly
    have hid : 1 - (2 * x ^ 2 - x ^ 4) = (1 - x ^ 2) ^ 2 := by ring
    have hfac : (1 - x ^ 2) ^ 2 = (1 - x) * ((1 - x) * (1 + x) ^ 2) := by ring
    have hnn_1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hx0 : 0 ≤ x := by linarith
    have h1x_sq : (1 + x) ^ 2 ≤ 4 := by nlinarith
    have hbd : (1 - x) * (1 + x) ^ 2 ≤ 1 := by nlinarith
    rw [abs_sub_comm, hid, abs_of_nonneg (sq_nonneg _), hfac]
    calc (1 - x) * ((1 - x) * (1 + x) ^ 2) ≤ (1 - x) * 1 :=
          mul_le_mul_of_nonneg_left hbd hnn_1mx
      _ = 1 - x := mul_one _
  · intro x hx0 hx14
    unfold signedAmpPoly
    have hfac : 2 * x ^ 2 - x ^ 4 = x * (x * (2 - x ^ 2)) := by ring
    have hbd0 : 0 ≤ x * (2 - x ^ 2) := mul_nonneg hx0.le (by nlinarith)
    have hbd1 : x * (2 - x ^ 2) ≤ 1 / 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [hfac]
      exact mul_nonneg hx0.le hbd0
    · rw [hfac]
      calc x * (x * (2 - x ^ 2)) ≤ x * (1 / 2) := mul_le_mul_of_nonneg_left hbd1 hx0.le
        _ < x * 1 := mul_lt_mul_of_pos_left (by norm_num) hx0
        _ = x := mul_one x

end PNP.KMSY14NonnegAmplificationGapCore
