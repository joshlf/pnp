/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BT88PrimeEvaluationCore

/-!
# Kedlaya–Kopparty (CCC 2024) Zero-Gap Derivative & Formal Power Series Core

This module establishes the self-contained algebraic engine underlying Kiran S. Kedlaya and
Swastik Kopparty, *"On the Degree of Polynomials Computing Square Roots Mod p"*, *39th
Computational Complexity Conference (CCC 2024)*, LIPIcs Vol. 300, Art. 25, pp. 25:1–25:14,
`doi:10.4230/LIPIcs.CCC.2024.25`:

1. **Elementary `gcd`-Coprime Derivative Lemma (`Section 1`):**
   - Defines `SmallDegreeInField F n`, capturing simultaneously `CharZero F` and `CharP F p`
     with `n < p`.
   - Proves that over **any** field `F` (prime or non-prime finite field, or characteristic zero),
     nonzero polynomials `P, Q : F[X]` with `SmallDegreeInField F P.natDegree`,
     `SmallDegreeInField F Q.natDegree`, and `P' * Q = P * Q'` satisfy `P = C c * Q` for a
     nonzero scalar `c : F` (`exists_const_mul_eq_of_derivative_cross_eq`), using only
     `EuclideanDomain.gcd` and Bézout coprimality (avoiding fraction fields and avoiding the
     non-prime-field Frobenius fallacy `B(X)^p = B(X^p)`).
   - Constructs the explicit 25-element field `F25 ≅ F_5[√2]` of characteristic `5` and proves
     `remark1_frobenius_fails_gf25`: for `B(X) = α · X ∈ F25[X]`, `B(X)^5 ≠ B(X^5)`.

2. **Consecutive Zero-Gap Theorem for Polynomial Powers (`Section 2`, `Lemma 5`):**
   - Proves `lemma5_zero_gap`: for `t ≥ 1`, `f ^ t = A * X ^ ℓ + B` with `deg(f) ≤ d`,
     `deg(B) ≤ b`, `SmallDegreeInField F (t * d)`, `SmallDegreeInField F b`, `A ≠ 0`, and
     `B ≠ 0`, we have `ℓ ≤ d + b`, explicitly closing both the `λ = 1` and `λ ≠ 1` branches.
   - Derives `lemma5_zero_gap_charP`, `lemma5_zero_gap_charZero`, `lemma5_no_d_consecutive_zeros`,
     the tightness witness `(1 + X ^ d) ^ t`, and a sparsity bridge to
     `PNP.BT88PrimeEvaluationCore.IsSparse`.

3. **Characteristic-Zero Formal Power Series Zero-Gap Theorems (`Section 3`, `Lemmas 7 & 8`):**
   - Proves `lemma7_ode_zero_gap` and `lemma7_rational_power_zero_gap` via the unified signed
     rational-power differential equation `s · f · g' = r · f' · g` (`r : ℤ`, `s ≥ 1`), showing
     that for `g = A * X ^ ℓ + B` with `A ≠ 0` and `B ≠ 0` (automatic from `g(0) ≠ 0` and
     `ℓ ≥ 1`), `ℓ ≤ d + b`, together with both positive- and negative-exponent algebraic
     derivations (`g ^ s = f ^ m` and `g ^ s * f ^ m = 1`).
   - Proves `lemma8_exp_zero_gap`: for `f : F[X]` with `f ≠ 0`, `f(0) = 0`, and `deg(f) ≤ d`,
     `exp(f(X))` is never a polynomial and has no `d` consecutive zero coefficients anywhere.
   - Certifies sharpness and boundary counterexamples: `f(X) = (1 + X)^2, g(X) = 1 + X` (showing
     `A ≠ 0` is essential in `Lemma 7`), `f(X) = 0` (`exp(0) = 1`, showing `f ≠ 0` is essential
     in `Lemma 8`), and `exp(X^d)` (showing `d - 1` consecutive zeros are achievable).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KedlayaK24ZeroGapDerivativeCore

open Polynomial
open scoped BigOperators

/-! ## Section 1: Small-Degree Characteristic Guard & `gcd`-Coprime Derivative Lemma -/

section DerivativeCore

/-- Characteristic-uniform guard stating that every positive integer `k ≤ n` is nonzero in `F`.
This holds unconditionally in characteristic `0` and whenever `n < p` in characteristic `p`. -/
def SmallDegreeInField (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : F) ≠ 0

/-- Every degree bound satisfies `SmallDegreeInField` in a field of characteristic zero. -/
theorem smallDegreeInField_of_charZero (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    SmallDegreeInField F n := fun _ hk1 _ =>
  Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk1)

/-- In a field of characteristic `p`, any degree bound `n < p` satisfies `SmallDegreeInField`. -/
theorem smallDegreeInField_of_charP (F : Type*) [Field F] (p : ℕ) [CharP F p]
    {n : ℕ} (hn : n < p) : SmallDegreeInField F n := by
  intro k hk1 hkn hzero
  have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).mp hzero
  have hle : p ≤ k := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1) hdvd
  omega

/-- Monotonicity of `SmallDegreeInField` under decreasing degree bounds. -/
theorem smallDegreeInField_mono {F : Type*} [Field F] {m n : ℕ}
    (h : SmallDegreeInField F n) (hmn : m ≤ n) : SmallDegreeInField F m :=
  fun k hk1 hkm => h k hk1 (le_trans hkm hmn)

/-- A polynomial with `SmallDegreeInField F u.natDegree` and zero formal derivative is constant. -/
theorem eq_C_of_derivative_eq_zero {F : Type*} [Field F] {u : F[X]}
    (hchar : SmallDegreeInField F u.natDegree) (hderiv : derivative u = 0) :
    u = C (u.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    rw [coeff_C_succ]
    by_cases hle : m + 1 ≤ u.natDegree
    · have h0 : (derivative u).coeff m = 0 := by rw [hderiv]; simp
      rw [coeff_derivative] at h0
      have hcast : ((m + 1 : ℕ) : F) ≠ 0 := hchar (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hle
      have hcast' : ((m : F) + 1) ≠ 0 := by simpa [Nat.cast_add, Nat.cast_one] using hcast
      exact (mul_eq_zero.mp h0).resolve_right hcast'
    · exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hle)

/-- A polynomial with zero formal derivative and degree below the characteristic has degree `0`. -/
theorem natDegree_eq_zero_of_derivative_eq_zero {F : Type*} [Field F] {u : F[X]}
    (hchar : SmallDegreeInField F u.natDegree) (hderiv : derivative u = 0) :
    u.natDegree = 0 := by
  rw [eq_C_of_derivative_eq_zero hchar hderiv, natDegree_C]

/-- If `u' ≠ 0`, then `natDegree (derivative u) < natDegree u`. -/
theorem natDegree_derivative_lt_of_ne_zero {F : Type*} [Field F] {u : F[X]}
    (hdu : derivative u ≠ 0) : (derivative u).natDegree < u.natDegree := by
  have hu0 : u.natDegree ≠ 0 := by
    intro h0
    apply hdu
    rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
  exact lt_of_le_of_lt (natDegree_derivative_le u)
    (Nat.sub_lt (Nat.pos_of_ne_zero hu0) Nat.zero_lt_one)

/-- Elementary `gcd`-coprime derivative lemma over any field `F`: if nonzero `P, Q : F[X]`
both satisfy `SmallDegreeInField` and `P' * Q = P * Q'`, then `P = C c * Q` for some `c ≠ 0`.

This proof works uniformly in characteristic `0` and over every prime or non-prime finite
field of characteristic `p > max (deg P) (deg Q)`, without fraction fields or Frobenius lifts. -/
theorem exists_const_mul_eq_of_derivative_cross_eq {F : Type*} [Field F] {P Q : F[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcharP : SmallDegreeInField F P.natDegree)
    (hcharQ : SmallDegreeInField F Q.natDegree)
    (hcross : derivative P * Q = P * derivative Q) :
    ∃ c : F, c ≠ 0 ∧ P = C c * Q := by
  classical
  let G : F[X] := EuclideanDomain.gcd P Q
  have hGP : G ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hGQ : G ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  rcases hGP with ⟨u, hu⟩
  rcases hGQ with ⟨v, hv⟩
  have hG0 : G ≠ 0 := fun h0 => hP (by rw [hu, h0, zero_mul])
  have hu0 : u ≠ 0 := fun h0 => hP (by rw [hu, h0, mul_zero])
  have hv0 : v ≠ 0 := fun h0 => hQ (by rw [hv, h0, mul_zero])
  have hcop : IsCoprime u v := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    have hbez : G = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    have hmul : G * (EuclideanDomain.gcdA P Q * u + EuclideanDomain.gcdB P Q * v) = G * 1 := by
      calc
        G * (EuclideanDomain.gcdA P Q * u + EuclideanDomain.gcdB P Q * v)
            = (G * u) * EuclideanDomain.gcdA P Q + (G * v) * EuclideanDomain.gcdB P Q := by ring
        _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by rw [← hu, ← hv]
        _ = G * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hG0 hmul
  have huv : derivative u * v = u * derivative v := by
    have h1 : derivative P = derivative G * u + G * derivative u := by rw [hu, derivative_mul]
    have h2 : derivative Q = derivative G * v + G * derivative v := by rw [hv, derivative_mul]
    have hG2 : G * G * (derivative u * v - u * derivative v) = 0 := by
      calc
        G * G * (derivative u * v - u * derivative v)
            = (derivative G * u + G * derivative u) * (G * v) -
              (G * u) * (derivative G * v + G * derivative v) := by ring
        _ = derivative P * Q - P * derivative Q := by rw [← h1, ← h2, ← hu, ← hv]
        _ = 0 := sub_eq_zero.mpr hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hG2).resolve_left (mul_ne_zero hG0 hG0))
  have hdu0 : derivative u = 0 := by
    by_contra hdu
    have hdvd : u ∣ derivative u := hcop.dvd_of_dvd_mul_right ⟨derivative v, huv⟩
    have hle : u.natDegree ≤ (derivative u).natDegree := natDegree_le_of_dvd hdvd hdu
    have hlt : (derivative u).natDegree < u.natDegree := natDegree_derivative_lt_of_ne_zero hdu
    omega
  have hdv0 : derivative v = 0 := by
    by_contra hdv
    have hdvd : v ∣ derivative v :=
      hcop.symm.dvd_of_dvd_mul_right ⟨derivative u, by rw [mul_comm, ← huv, mul_comm]⟩
    have hle : v.natDegree ≤ (derivative v).natDegree := natDegree_le_of_dvd hdvd hdv
    have hlt : (derivative v).natDegree < v.natDegree := natDegree_derivative_lt_of_ne_zero hdv
    omega
  have hu_deg : u.natDegree ≤ P.natDegree := by
    rw [hu, natDegree_mul hG0 hu0]; exact Nat.le_add_left _ _
  have hv_deg : v.natDegree ≤ Q.natDegree := by
    rw [hv, natDegree_mul hG0 hv0]; exact Nat.le_add_left _ _
  have huC : u = C (u.coeff 0) :=
    eq_C_of_derivative_eq_zero (smallDegreeInField_mono hcharP hu_deg) hdu0
  have hvC : v = C (v.coeff 0) :=
    eq_C_of_derivative_eq_zero (smallDegreeInField_mono hcharQ hv_deg) hdv0
  have hu_c0 : u.coeff 0 ≠ 0 := fun h0 => hu0 (by rw [huC, h0, map_zero])
  have hv_c0 : v.coeff 0 ≠ 0 := fun h0 => hv0 (by rw [hvC, h0, map_zero])
  refine ⟨u.coeff 0 * (v.coeff 0)⁻¹, mul_ne_zero hu_c0 (inv_ne_zero hv_c0), ?_⟩
  calc
    P = G * u := hu
    _ = G * C (u.coeff 0) := congrArg (G * ·) huC
    _ = G * C (u.coeff 0 * (v.coeff 0)⁻¹ * v.coeff 0) := by
      congr 2; rw [mul_assoc, inv_mul_cancel₀ hv_c0, mul_one]
    _ = C (u.coeff 0 * (v.coeff 0)⁻¹) * (G * C (v.coeff 0)) := by rw [map_mul]; ring
    _ = C (u.coeff 0 * (v.coeff 0)⁻¹) * (G * v) := by rw [← hvC]
    _ = C (u.coeff 0 * (v.coeff 0)⁻¹) * Q := by rw [← hv]

/-! ### Explicit `GF(5^2)` Counterexample to the Non-Prime-Field Frobenius Identity `B(X)^p = B(X^p)` -/

/-- Explicit quadratic extension `F_5[√2]` of cardinality `25` and characteristic `5`,
represented by pairs `(re, im) : ZMod 5 × ZMod 5` with `√2^2 = 2`. -/
@[ext]
structure F25 where
  -- Rational (`F_5`) coordinate.
  re : ZMod 5
  -- Coefficient of `√2`.
  im : ZMod 5
  deriving DecidableEq

/-- Norm form `a^2 - 2 b^2` in `ZMod 5` is nonzero for every nonzero pair `(a, b)`. -/
theorem f25_norm_ne_zero (a b : ZMod 5) (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  have hdec : ∀ x y : ZMod 5, x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  intro h0
  rcases hdec a b h0 with ⟨ha, hb⟩
  exact h.elim (fun hne => hne ha) (fun hne => hne hb)

/-- Zero element of `F25`. -/
instance : Zero F25 := ⟨⟨0, 0⟩⟩
/-- Multiplicative identity of `F25`. -/
instance : One F25 := ⟨⟨1, 0⟩⟩
/-- Addition in `F25`. -/
instance : Add F25 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
/-- Negation in `F25`. -/
instance : Neg F25 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
/-- Subtraction in `F25`. -/
instance : Sub F25 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
/-- Multiplication in `F25` with `(0, 1)^2 = (2, 0)`. -/
instance : Mul F25 := ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

/-- `F25` forms a commutative ring with `(0, 1)^2 = (2, 0)`. -/
instance : CommRing F25 where
  add_assoc a b c := by
    ext <;> [change (a.re + b.re) + c.re = a.re + (b.re + c.re);
      change (a.im + b.im) + c.im = a.im + (b.im + c.im)] <;> ring
  zero_add a := by ext <;> [change 0 + a.re = a.re; change 0 + a.im = a.im] <;> ring
  add_zero a := by ext <;> [change a.re + 0 = a.re; change a.im + 0 = a.im] <;> ring
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := by ext <;> [change a.re + b.re = b.re + a.re; change a.im + b.im = b.im + a.im] <;> ring
  left_distrib a b c := by
    ext
    · change a.re * (b.re + c.re) + 2 * a.im * (b.im + c.im) =
        (a.re * b.re + 2 * a.im * b.im) + (a.re * c.re + 2 * a.im * c.im); ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
        (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring
  right_distrib a b c := by
    ext
    · change (a.re + b.re) * c.re + 2 * (a.im + b.im) * c.im =
        (a.re * c.re + 2 * a.im * c.im) + (b.re * c.re + 2 * b.im * c.im); ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
        (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring
  zero_mul a := by
    ext <;> [change 0 * a.re + 2 * 0 * a.im = 0; change 0 * a.im + 0 * a.re = 0] <;> ring
  mul_zero a := by
    ext <;> [change a.re * 0 + 2 * a.im * 0 = 0; change a.re * 0 + a.im * 0 = 0] <;> ring
  mul_assoc a b c := by
    ext
    · change (a.re * b.re + 2 * a.im * b.im) * c.re + 2 * (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re + 2 * b.im * c.im) + 2 * a.im * (b.re * c.im + b.im * c.re); ring
    · change (a.re * b.re + 2 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + 2 * b.im * c.im); ring
  one_mul a := by
    ext <;> [change 1 * a.re + 2 * 0 * a.im = a.re; change 1 * a.im + 0 * a.re = a.im] <;> ring
  mul_one a := by
    ext <;> [change a.re * 1 + 2 * a.im * 0 = a.re; change a.re * 0 + a.im * 1 = a.im] <;> ring
  mul_comm a b := by
    ext
    · change a.re * b.re + 2 * a.im * b.im = b.re * a.re + 2 * b.im * a.im; ring
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring
  sub_eq_add_neg a b := by
    ext <;> [change a.re - b.re = a.re + -b.re; change a.im - b.im = a.im + -b.im] <;> ring
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    ext <;> [change -a.re + a.re = 0; change -a.im + a.im = 0] <;> ring

/-- Real coordinate of a natural-number cast into `F25`. -/
theorem f25_natCast_re (n : ℕ) : ((n : F25)).re = (n : ZMod 5) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    change ((k : F25)).re + 1 = (k : ZMod 5) + 1
    rw [ih]

/-- Imaginary coordinate of a natural-number cast into `F25` is `0`. -/
theorem f25_natCast_im (n : ℕ) : ((n : F25)).im = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ]
    change ((k : F25)).im + 0 = 0
    rw [ih, add_zero]

-- `F25` is a field of order `25`.
noncomputable instance : Field F25 where
  inv x :=
    let d := (x.re ^ 2 - 2 * x.im ^ 2)⁻¹
    ⟨x.re * d, -x.im * d⟩
  exists_pair_ne :=
    ⟨0, 1, by intro h; have hre : (0 : ZMod 5) = 1 := congrArg F25.re h; revert hre; decide⟩
  mul_inv_cancel x hx := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hor : x.re ≠ 0 ∨ x.im ≠ 0 := by
      by_contra h
      apply hx
      ext
      · by_contra hre; exact h (Or.inl hre)
      · by_contra him; exact h (Or.inr him)
    have hnorm : x.re ^ 2 - 2 * x.im ^ 2 ≠ 0 := f25_norm_ne_zero x.re x.im hor
    ext
    · change x.re * (x.re * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹) +
          2 * x.im * (-x.im * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹) = 1
      calc
        x.re * (x.re * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹) +
            2 * x.im * (-x.im * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹)
            = (x.re ^ 2 - 2 * x.im ^ 2) * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hnorm
    · change x.re * (-x.im * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹) +
          x.im * (x.re * (x.re ^ 2 - 2 * x.im ^ 2)⁻¹) = 0
      ring
  inv_zero := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext
    · change (0 : ZMod 5) * ((0 : ZMod 5) ^ 2 - 2 * (0 : ZMod 5) ^ 2)⁻¹ = 0; simp
    · change -(0 : ZMod 5) * ((0 : ZMod 5) ^ 2 - 2 * (0 : ZMod 5) ^ 2)⁻¹ = 0; simp
  nnqsmul := _
  qsmul := _

/-- `F25` has characteristic `5`. -/
instance : CharP F25 5 where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod 5) = 0 := by rw [← f25_natCast_re n, h]; rfl
      exact (ZMod.natCast_eq_zero_iff n 5).mp hre
    · intro hdvd
      ext
      · rw [f25_natCast_re n]; exact (ZMod.natCast_eq_zero_iff n 5).mpr hdvd
      · exact f25_natCast_im n

/-- Generator `α = √2 ∈ F25`. -/
def f25Alpha : F25 := ⟨0, 1⟩

/-- In `F25`, `α^5 = -α ≠ α`. -/
theorem f25Alpha_pow_five : f25Alpha ^ 5 = -f25Alpha ∧ f25Alpha ^ 5 ≠ f25Alpha := by
  have h1 : f25Alpha ^ 5 = -f25Alpha := by
    have hsq : f25Alpha * f25Alpha = ⟨2, 0⟩ := by
      ext
      · change (0 : ZMod 5) * 0 + 2 * 1 * 1 = 2; decide
      · change (0 : ZMod 5) * 1 + 1 * 0 = 0; decide
    have h4 : (f25Alpha * f25Alpha) * (f25Alpha * f25Alpha) = ⟨4, 0⟩ := by
      rw [hsq]
      ext
      · change (2 : ZMod 5) * 2 + 2 * 0 * 0 = 4; decide
      · change (2 : ZMod 5) * 0 + 0 * 2 = 0; decide
    have h5 : f25Alpha ^ 5 = ((f25Alpha * f25Alpha) * (f25Alpha * f25Alpha)) * f25Alpha := by ring
    rw [h5, h4]
    ext
    · change (4 : ZMod 5) * 0 + 2 * 0 * 1 = -(0 : ZMod 5); decide
    · change (4 : ZMod 5) * 1 + 0 * 0 = -(1 : ZMod 5); decide
  refine ⟨h1, ?_⟩
  intro heq
  rw [h1] at heq
  have him : -(1 : ZMod 5) = 1 := congrArg F25.im heq
  revert him; decide

/-- Counterexample over `GF(5^2)` refuting the identity `B(X)^p = B(X^p)` for non-prime fields
of characteristic `p`: taking `B(X) = α · X ∈ F25[X]`, we have `B(X)^5 ≠ B(X^5)`. -/
theorem remark1_frobenius_fails_gf25 :
    let B : Polynomial F25 := C f25Alpha * X
    B ^ 5 ≠ B.comp (X ^ 5) := by
  intro B heq
  have hcoeff := congrArg (fun P : Polynomial F25 => P.coeff 5) heq
  have hlhs : (B ^ 5).coeff 5 = f25Alpha ^ 5 := by
    have hB5 : B ^ 5 = C (f25Alpha ^ 5) * X ^ 5 := by
      dsimp only [B]; rw [mul_pow, ← map_pow]
    rw [hB5, coeff_C_mul_X_pow]; simp
  have hrhs : (B.comp (X ^ 5)).coeff 5 = f25Alpha := by
    have hBc : B.comp (X ^ 5) = C f25Alpha * X ^ 5 := by
      dsimp only [B]; simp [mul_comp, C_comp, X_comp]
    rw [hBc, coeff_C_mul_X_pow]; simp
  rw [hlhs, hrhs] at hcoeff
  exact f25Alpha_pow_five.2 hcoeff

end DerivativeCore

/-! ## Section 2: Consecutive Zero-Gap Theorem for Polynomial Powers (`Lemma 5`) -/

section Lemma5

/-- **Kedlaya–Kopparty Lemma 5 (General Field Version):**
Let `F` be any field, `t ≥ 1`, and suppose `f ^ t = A * X ^ ℓ + B` in `F[X]` with
`f.natDegree ≤ d`, `B.natDegree ≤ b`, `SmallDegreeInField F (t * d)`,
`SmallDegreeInField F b`, `A ≠ 0`, and `B ≠ 0`. Then `ℓ ≤ d + b`.

Handles both `λ = 1` and `λ ≠ 1` after deriving `f ^ t = C λ * B` from the `gcd`-coprime
derivative lemma. -/
theorem lemma5_zero_gap {F : Type*} [Field F] {t d b ℓ : ℕ} {f A B : F[X]}
    (ht : 1 ≤ t)
    (heq : f ^ t = A * X ^ ℓ + B)
    (hd : f.natDegree ≤ d)
    (hb : B.natDegree ≤ b)
    (hchar_f : SmallDegreeInField F (t * d))
    (hchar_B : SmallDegreeInField F b)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ℓ ≤ d + b := by
  by_contra hlt_not
  have hlt : d + b < ℓ := Nat.lt_of_not_ge hlt_not
  have hℓpos : 1 ≤ ℓ := Nat.one_le_of_lt hlt
  have hX : (X : F[X]) ^ ℓ = X * X ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓpos, pow_succ, mul_comm]
  have hf0 : f ≠ 0 := by
    intro hf
    have hft : f ^ t = 0 := by rw [hf, zero_pow (Nat.one_le_iff_ne_zero.mp ht)]
    have hdeg_AX : (A * X ^ ℓ).natDegree = A.natDegree + ℓ := by
      rw [natDegree_mul hA (pow_ne_zero ℓ X_ne_zero), natDegree_X_pow]
    have hsum_ne : A * X ^ ℓ + B ≠ 0 := by
      intro h0
      have hAB := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left h0)
      rw [natDegree_neg] at hAB; omega
    exact hsum_ne (heq.symm.trans hft)
  have hderiv : (t : F[X]) * f ^ (t - 1) * derivative f =
      (derivative A * X + (ℓ : F[X]) * A) * X ^ (ℓ - 1) + derivative B := by
    have h1 := congrArg Polynomial.derivative heq
    rw [derivative_pow, derivative_add, derivative_mul, derivative_X_pow] at h1
    calc
      (t : F[X]) * f ^ (t - 1) * derivative f
          = derivative A * X ^ ℓ + A * ((ℓ : F[X]) * X ^ (ℓ - 1)) + derivative B := by
        simpa [mul_assoc, C_eq_natCast] using h1
      _ = derivative A * (X * X ^ (ℓ - 1)) + A * ((ℓ : F[X]) * X ^ (ℓ - 1)) + derivative B := by
        rw [hX]
      _ = (derivative A * X + (ℓ : F[X]) * A) * X ^ (ℓ - 1) + derivative B := by ring
  have hdiv : X ^ (ℓ - 1) ∣ ((t : F[X]) * B * derivative f - f * derivative B) := by
    refine ⟨f * (derivative A * X + (ℓ : F[X]) * A) - (t : F[X]) * A * derivative f * X, ?_⟩
    have hft_split : f * f ^ (t - 1) = f ^ t := by
      conv_rhs => rw [← Nat.sub_add_cancel ht, pow_succ, mul_comm]
    have hmul := congrArg (fun P => f * P) hderiv
    have hlhs : f * ((t : F[X]) * f ^ (t - 1) * derivative f) =
        (t : F[X]) * (A * X ^ ℓ + B) * derivative f := by
      calc
        f * ((t : F[X]) * f ^ (t - 1) * derivative f)
            = (t : F[X]) * (f * f ^ (t - 1)) * derivative f := by ring
        _ = (t : F[X]) * (A * X ^ ℓ + B) * derivative f := by rw [hft_split, heq]
    rw [hlhs] at hmul
    calc
      (t : F[X]) * B * derivative f - f * derivative B
          = (t : F[X]) * (A * X ^ ℓ + B) * derivative f -
            (t : F[X]) * A * derivative f * X ^ ℓ - f * derivative B := by ring
      _ = f * ((derivative A * X + (ℓ : F[X]) * A) * X ^ (ℓ - 1) + derivative B) -
            (t : F[X]) * A * derivative f * (X * X ^ (ℓ - 1)) - f * derivative B := by
        rw [hmul, hX]
      _ = X ^ (ℓ - 1) *
            (f * (derivative A * X + (ℓ : F[X]) * A) - (t : F[X]) * A * derivative f * X) := by
        ring
  have hcross_f : (t : F[X]) * B * derivative f - f * derivative B = 0 := by
    by_contra hne
    have hle_div : ℓ - 1 ≤ ((t : F[X]) * B * derivative f - f * derivative B).natDegree := by
      have h := natDegree_le_of_dvd hdiv hne; rwa [natDegree_X_pow] at h
    have hdeg1 : ((t : F[X]) * B * derivative f).natDegree < ℓ - 1 ∨
        (t : F[X]) * B * derivative f = 0 := by
      by_cases h1 : derivative f = 0
      · exact Or.inr (by simp [h1])
      · left
        have hlt_f := natDegree_derivative_lt_of_ne_zero h1
        have hnat : ((t : F[X]) * B * derivative f).natDegree ≤
            B.natDegree + (derivative f).natDegree :=
          le_trans natDegree_mul_le (Nat.add_le_add_right
            (le_trans natDegree_mul_le (by rw [← C_eq_natCast, natDegree_C, zero_add])) _)
        omega
    have hdeg2 : (f * derivative B).natDegree < ℓ - 1 ∨ f * derivative B = 0 := by
      by_cases h2 : derivative B = 0
      · exact Or.inr (by simp [h2])
      · left
        have hlt_B := natDegree_derivative_lt_of_ne_zero h2
        have hnat : (f * derivative B).natDegree ≤ f.natDegree + (derivative B).natDegree :=
          natDegree_mul_le
        omega
    have hdeg_sub : ((t : F[X]) * B * derivative f - f * derivative B).natDegree < ℓ - 1 := by
      rcases hdeg1 with h1 | h1 <;> rcases hdeg2 with h2 | h2
      · exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt h1 h2)
      · rw [h2, sub_zero]; exact h1
      · rw [h1, zero_sub, natDegree_neg]; exact h2
      · exfalso; exact hne (by rw [h1, h2, sub_self])
    omega
  have hcross_ft : derivative (f ^ t) * B = f ^ t * derivative B := by
    have hft_split : f ^ (t - 1) * f = f ^ t := by
      conv_rhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    have hsub0 : (t : F[X]) * B * derivative f = f * derivative B := sub_eq_zero.mp hcross_f
    calc
      derivative (f ^ t) * B
          = f ^ (t - 1) * ((t : F[X]) * B * derivative f) := by
        rw [derivative_pow]; simp only [C_eq_natCast]; ring
      _ = (f ^ (t - 1) * f) * derivative B := by rw [hsub0]; ring
      _ = f ^ t * derivative B := by rw [hft_split]
  have hft_ne : f ^ t ≠ 0 := pow_ne_zero t hf0
  have hft_deg : (f ^ t).natDegree ≤ t * d := by rw [natDegree_pow]; exact Nat.mul_le_mul_left t hd
  rcases exists_const_mul_eq_of_derivative_cross_eq hft_ne hB
      (smallDegreeInField_mono hchar_f hft_deg)
      (smallDegreeInField_mono hchar_B hb) hcross_ft with ⟨c, _, hft_eq⟩
  have hAX : A * X ^ ℓ = C (c - 1) * B := by
    calc
      A * X ^ ℓ = f ^ t - B := eq_sub_of_add_eq heq.symm
      _ = C c * B - C 1 * B := by rw [hft_eq, map_one, one_mul]
      _ = C (c - 1) * B := by rw [map_sub]; ring
  by_cases hc1 : c = 1
  · rw [hc1, sub_self, map_zero, zero_mul] at hAX
    exact mul_ne_zero hA (pow_ne_zero ℓ X_ne_zero) hAX
  · have hcsub : C (c - 1) ≠ 0 := by rw [Ne, map_eq_zero]; exact sub_ne_zero.mpr hc1
    have hdeg_eq := congrArg Polynomial.natDegree hAX
    rw [natDegree_mul hA (pow_ne_zero ℓ X_ne_zero), natDegree_X_pow,
      natDegree_mul hcsub hB, natDegree_C, zero_add] at hdeg_eq
    omega

/-- Specialization of `Lemma 5` to any field of prime characteristic `p` with `t * d < p` and
`b < p`. -/
theorem lemma5_zero_gap_charP {F : Type*} [Field F] {p t d b ℓ : ℕ} [CharP F p] {f A B : F[X]}
    (ht : 1 ≤ t) (heq : f ^ t = A * X ^ ℓ + B)
    (hd : f.natDegree ≤ d) (hb : B.natDegree ≤ b)
    (htd : t * d < p) (hbp : b < p) (hA : A ≠ 0) (hB : B ≠ 0) :
    ℓ ≤ d + b :=
  lemma5_zero_gap ht heq hd hb
    (smallDegreeInField_of_charP F p htd) (smallDegreeInField_of_charP F p hbp) hA hB

/-- Specialization of `Lemma 5` to any field of characteristic `0`. -/
theorem lemma5_zero_gap_charZero {F : Type*} [Field F] [CharZero F] {t d b ℓ : ℕ} {f A B : F[X]}
    (ht : 1 ≤ t) (heq : f ^ t = A * X ^ ℓ + B)
    (hd : f.natDegree ≤ d) (hb : B.natDegree ≤ b) (hA : A ≠ 0) (hB : B ≠ 0) :
    ℓ ≤ d + b :=
  lemma5_zero_gap ht heq hd hb
    (smallDegreeInField_of_charZero F (t * d)) (smallDegreeInField_of_charZero F b) hA hB

/-- Split any polynomial `P` at cutoff `ℓ` into `A * X ^ ℓ + B` with `B.coeff k = P.coeff k` for
`k < ℓ`, `B.coeff k = 0` for `k ≥ ℓ`, and `A.coeff k = P.coeff (k + ℓ)`. -/
theorem exists_split_pow_X {F : Type*} [Field F] (P : F[X]) (ℓ : ℕ) :
    ∃ A B : F[X], P = A * X ^ ℓ + B ∧
      (∀ k, k < ℓ → B.coeff k = P.coeff k) ∧
      (∀ k, ℓ ≤ k → B.coeff k = 0) ∧
      (∀ k, A.coeff k = P.coeff (k + ℓ)) := by
  let A : F[X] := P /ₘ X ^ ℓ
  let B : F[X] := P %ₘ X ^ ℓ
  have hmon : (X ^ ℓ : F[X]).Monic := monic_X_pow ℓ
  have hdiv : P = A * X ^ ℓ + B := by
    have h := modByMonic_add_div P (X ^ ℓ)
    calc
      P = B + X ^ ℓ * A := h.symm
      _ = A * X ^ ℓ + B := by ring
  have hB_ge : ∀ k, ℓ ≤ k → B.coeff k = 0 := by
    intro k hk
    by_cases hB0 : B = 0
    · simp [hB0]
    · apply coeff_eq_zero_of_natDegree_lt
      have hdeg := degree_modByMonic_lt P hmon
      rw [degree_eq_natDegree hB0, degree_X_pow] at hdeg
      have hnat : B.natDegree < ℓ := Nat.cast_lt.mp hdeg
      omega
  have hB_lt : ∀ k, k < ℓ → B.coeff k = P.coeff k := by
    intro k hk
    have hcoeff := congrArg (fun Q : F[X] => Q.coeff k) hdiv
    rw [coeff_add, mul_comm, coeff_X_pow_mul'] at hcoeff
    simp [Nat.not_le.mpr hk] at hcoeff
    exact hcoeff.symm
  have hA_coeff : ∀ k, A.coeff k = P.coeff (k + ℓ) := by
    intro k
    have hcoeff := congrArg (fun Q : F[X] => Q.coeff (k + ℓ)) hdiv
    rw [coeff_add, mul_comm, coeff_X_pow_mul', hB_ge (k + ℓ) (Nat.le_add_left ℓ k), add_zero]
      at hcoeff
    have hle : ℓ ≤ k + ℓ := Nat.le_add_left ℓ k
    simp [hle] at hcoeff
    exact hcoeff.symm
  exact ⟨A, B, hdiv, hB_lt, hB_ge, hA_coeff⟩

/-- Consecutive-zeros reformulation of `Lemma 5`: if `f ^ t` has nonzero coefficients at `b` and
`ℓ` (`b < ℓ`) and vanishes at every index strictly between `b` and `ℓ`, then `ℓ ≤ d + b` (so
there are at most `d - 1` consecutive zero coefficients between nonzero terms). -/
theorem lemma5_no_d_consecutive_zeros {F : Type*} [Field F] {t d b ℓ : ℕ} {f : F[X]}
    (ht : 1 ≤ t) (hd : f.natDegree ≤ d)
    (hchar_f : SmallDegreeInField F (t * d)) (hchar_B : SmallDegreeInField F b)
    (hbl : b < ℓ) (hb_ne : (f ^ t).coeff b ≠ 0) (hℓ_ne : (f ^ t).coeff ℓ ≠ 0)
    (hgap : ∀ k, b < k → k < ℓ → (f ^ t).coeff k = 0) :
    ℓ ≤ d + b := by
  rcases exists_split_pow_X (f ^ t) ℓ with ⟨A, B, hsplit, hB_lt, hB_ge, hA_coeff⟩
  have hA : A ≠ 0 := fun h0 => hℓ_ne (by simpa [h0] using (hA_coeff 0).symm)
  have hB : B ≠ 0 := fun h0 => hb_ne (by simpa [h0] using (hB_lt b hbl).symm)
  have hBdeg : B.natDegree ≤ b := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    by_cases hkl : k < ℓ
    · rw [hB_lt k hkl]; exact hgap k hk hkl
    · exact hB_ge k (Nat.le_of_not_lt hkl)
  exact lemma5_zero_gap ht hsplit hd hBdeg hchar_f hchar_B hA hB

/-- Tightness witness for `Lemma 5`: for any `d ≥ 1` and `t ≥ 1` with `(t : F) ≠ 0`,
`f(X) = 1 + X ^ d` has `(f ^ t).coeff 0 = 1`, `(f ^ t).coeff d = t ≠ 0`, and `d - 1`
consecutive zero coefficients at `1, …, d - 1`. -/
theorem lemma5_tight_witness {F : Type*} [Field F] {d t : ℕ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) :
    let f : F[X] := 1 + X ^ d
    f.natDegree = d ∧ (f ^ t).coeff 0 = 1 ∧ (f ^ t).coeff d = (t : F) ∧
    (∀ k, 0 < k → k < d → (f ^ t).coeff k = 0) := by
  intro f
  have hdeg : f.natDegree = d := by
    dsimp only [f]
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow d
    · rw [natDegree_one, natDegree_X_pow]; omega
  have hbinom : f ^ t =
      ∑ j ∈ Finset.range (t + 1), C ((Nat.choose t j : ℕ) : F) * X ^ (j * d) := by
    dsimp only [f]
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm d j, mul_comm, C_eq_natCast]
  have hcoeff : ∀ m : ℕ, (f ^ t).coeff m =
      ∑ j ∈ Finset.range (t + 1), if m = j * d then ((Nat.choose t j : ℕ) : F) else 0 := by
    intro m
    rw [hbinom, finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul_X_pow]
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [hcoeff 0, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hpos : 0 < j * d := Nat.mul_pos (Nat.pos_of_ne_zero hj0) hd
      exact ite_eq_right (by omega)
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h0
  · rw [hcoeff d, Finset.sum_eq_single 1]
    · simp [Nat.choose_one_right]
    · intro j _ hj1
      have hne : d ≠ j * d := by
        rcases j with _ | _ | j'
        · simp; omega
        · exact absurd rfl hj1
        · have h2 : 2 * d ≤ (j' + 1 + 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
      exact ite_eq_right hne
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  · intro k hk0 hkd
    rw [hcoeff k]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ j * d := by
      rcases j with _ | j'
      · simp; omega
      · have h1 : d ≤ (j' + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos j')
        omega
    exact ite_eq_right hne

/-- Embed a univariate polynomial `P : F[X]` into `1`-variable `MvPolynomial (Fin 1) F` to
interface directly with `PNP.BT88PrimeEvaluationCore.IsSparse`. -/
noncomputable def toMvPoly1 {F : Type*} [CommSemiring F] (P : F[X]) : MvPolynomial (Fin 1) F :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) P

/-- Every univariate monomial `C c * X ^ n` embeds as a `1`-sparse `MvPolynomial` under
`PNP.BT88PrimeEvaluationCore.IsSparse`. -/
theorem toMvPoly1_monomial_isSparse {F : Type*} [CommSemiring F] (c : F) (n : ℕ) :
    PNP.BT88PrimeEvaluationCore.IsSparse (toMvPoly1 (C c * X ^ n)) 1 := by
  have h : toMvPoly1 (C c * X ^ n) = MvPolynomial.monomial (Finsupp.single (0 : Fin 1) n) c := by
    unfold toMvPoly1
    rw [map_mul, map_pow, aeval_C, aeval_X]
    simp [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [h]
  exact PNP.BT88PrimeEvaluationCore.isSparse_monomial _ _

/-- Sparsity-gap bridge linking `Lemma 5` to `PNP.BT88PrimeEvaluationCore.IsSparse`: if a
binomial `C c₂ * X ^ ℓ + C c₁ * X ^ b` (`c₁, c₂ ≠ 0`) equals `f ^ t` with `t ≥ 1`,
`deg(f) ≤ d`, and small characteristic, then `ℓ ≤ d + b` while `toMvPoly1 (f ^ t)` is
`2`-sparse. -/
theorem lemma5_binomial_sparsity_bridge {F : Type*} [Field F] {t d b ℓ : ℕ} {f : F[X]}
    {c₁ c₂ : F} (ht : 1 ≤ t) (hd : f.natDegree ≤ d)
    (hchar_f : SmallDegreeInField F (t * d)) (hchar_B : SmallDegreeInField F b)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heq : f ^ t = C c₂ * X ^ ℓ + C c₁ * X ^ b) :
    ℓ ≤ d + b ∧ PNP.BT88PrimeEvaluationCore.IsSparse (toMvPoly1 (f ^ t)) 2 := by
  have hA : C c₂ ≠ 0 := by rwa [Ne, map_eq_zero]
  have hB : C c₁ * X ^ b ≠ 0 := mul_ne_zero (by rwa [Ne, map_eq_zero]) (pow_ne_zero b X_ne_zero)
  have hBdeg : (C c₁ * X ^ b).natDegree ≤ b := by rw [natDegree_C_mul_X_pow b c₁ hc₁]
  refine ⟨lemma5_zero_gap ht heq hd hBdeg hchar_f hchar_B hA hB, ?_⟩
  rw [heq]
  have hadd : toMvPoly1 (C c₂ * X ^ ℓ + C c₁ * X ^ b) =
      toMvPoly1 (C c₂ * X ^ ℓ) + toMvPoly1 (C c₁ * X ^ b) := by
    unfold toMvPoly1; exact map_add _ _ _
  rw [hadd]
  exact PNP.BT88PrimeEvaluationCore.isSparse_add
    (toMvPoly1_monomial_isSparse c₂ ℓ) (toMvPoly1_monomial_isSparse c₁ b)

end Lemma5

/-! ## Section 3: Characteristic-Zero Formal Power Series Zero-Gap Theorems (`Lemmas 7 & 8`) -/

section PowerSeriesZeroGap

/-- Unified logarithmic-derivative ODE for rational powers `g = f ^ (r / s)` in `F[[X]]`
(`r : ℤ`, `s : ℕ`): `s · f · g' = r · f' · g`. Covers positive, zero, and negative `r` uniformly. -/
def SatisfiesRationalPowerODE {F : Type*} [CommRing F]
    (f : F[X]) (g : PowerSeries F) (r : ℤ) (s : ℕ) : Prop :=
  (s : PowerSeries F) * (f : PowerSeries F) * PowerSeries.derivative g =
  (r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * g

/-- Helper: formal derivative of `A * X ^ ℓ + (B : PowerSeries F)` when `ℓ ≥ 1`. -/
theorem derivative_mul_X_pow_add_coe {F : Type*} [CommRing F] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (A : PowerSeries F) (B : F[X]) :
    PowerSeries.derivative (A * PowerSeries.X ^ ℓ + (B : PowerSeries F)) =
      (PowerSeries.derivative A * PowerSeries.X + (ℓ : PowerSeries F) * A) *
        PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F) := by
  have hX : (PowerSeries.X : PowerSeries F) ^ ℓ = PowerSeries.X * PowerSeries.X ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ, mul_comm]
  rw [Derivation.map_add, Derivation.leibniz, PowerSeries.derivative_pow,
    PowerSeries.derivative_X, PowerSeries.derivative_coe]
  simp only [smul_eq_mul, mul_one]
  calc
    A * ((ℓ : PowerSeries F) * PowerSeries.X ^ (ℓ - 1)) +
        PowerSeries.X ^ ℓ * PowerSeries.derivative A + (Polynomial.derivative B : PowerSeries F)
        = A * ((ℓ : PowerSeries F) * PowerSeries.X ^ (ℓ - 1)) +
          (PowerSeries.X * PowerSeries.X ^ (ℓ - 1)) * PowerSeries.derivative A +
          (Polynomial.derivative B : PowerSeries F) := by rw [hX]
    _ = (PowerSeries.derivative A * PowerSeries.X + (ℓ : PowerSeries F) * A) *
          PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F) := by ring

/-- Helper: coefficient of `C c * P * derivative Q` vanishes at all `k ≥ deg P + deg Q`. -/
theorem coeff_C_mul_mul_derivative_eq_zero {F : Type*} [Field F] (c : F) (P Q : F[X])
    {d b k : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ b) (hk : d + b ≤ k) :
    (C c * P * derivative Q).coeff k = 0 := by
  by_cases hdQ : derivative Q = 0
  · simp [hdQ]
  · apply coeff_eq_zero_of_natDegree_lt
    have hltQ := natDegree_derivative_lt_of_ne_zero hdQ
    have hnat : (C c * P * derivative Q).natDegree ≤ P.natDegree + (derivative Q).natDegree :=
      le_trans natDegree_mul_le (Nat.add_le_add_right
        (le_trans natDegree_mul_le (by rw [natDegree_C, zero_add])) _)
    omega

/-- Any positive rational power `g ^ s = f ^ m` (`s ≥ 1`, `g(0) ≠ 0`) satisfies
`SatisfiesRationalPowerODE f g (m : ℤ) s`. -/
theorem satisfiesRationalPowerODE_of_pos_pow {F : Type*} [Field F] {f : F[X]}
    {g : PowerSeries F} {m s : ℕ} (hs : 1 ≤ s) (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (heq : g ^ s = (f : PowerSeries F) ^ m) :
    SatisfiesRationalPowerODE f g (m : ℤ) s := by
  unfold SatisfiesRationalPowerODE
  have hgn : g ≠ 0 := fun h0 => hg0 (by rw [h0, map_zero])
  have hderiv := congrArg PowerSeries.derivative heq
  rw [PowerSeries.derivative_pow, PowerSeries.derivative_pow, PowerSeries.derivative_coe] at hderiv
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Int.cast_zero] at hderiv ⊢
    have hmul : g ^ (s - 1) * ((s : PowerSeries F) * (f : PowerSeries F) *
        PowerSeries.derivative g) = 0 := by
      calc
        g ^ (s - 1) * ((s : PowerSeries F) * (f : PowerSeries F) * PowerSeries.derivative g)
            = (f : PowerSeries F) * ((s : PowerSeries F) * g ^ (s - 1) *
                PowerSeries.derivative g) := by ring
        _ = 0 := by rw [hderiv, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero (s - 1) hgn)
  | succ m' =>
    let fp : PowerSeries F := (f : PowerSeries F)
    let dfp : PowerSeries F := (Polynomial.derivative f : PowerSeries F)
    have hgs : g * g ^ (s - 1) = g ^ s := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
    have hfm : fp * fp ^ m' = fp ^ (m' + 1) := by rw [pow_succ, mul_comm]
    have hmul : g ^ s * ((s : PowerSeries F) * fp * PowerSeries.derivative g -
        ((m' + 1 : ℕ) : PowerSeries F) * dfp * g) = 0 := by
      have h1 : g ^ s * ((s : PowerSeries F) * fp * PowerSeries.derivative g) =
          fp * g * (((m' + 1 : ℕ) : PowerSeries F) * fp ^ m' * dfp) := by
        calc
          g ^ s * ((s : PowerSeries F) * fp * PowerSeries.derivative g)
              = fp * g * ((s : PowerSeries F) * g ^ (s - 1) * PowerSeries.derivative g) := by
            rw [← hgs]; ring
          _ = fp * g * (((m' + 1 : ℕ) : PowerSeries F) * fp ^ m' * dfp) := by
            rw [hderiv]; simp [fp, dfp]
      calc
        g ^ s * ((s : PowerSeries F) * fp * PowerSeries.derivative g -
            ((m' + 1 : ℕ) : PowerSeries F) * dfp * g)
            = g ^ s * ((s : PowerSeries F) * fp * PowerSeries.derivative g) -
              g ^ s * (((m' + 1 : ℕ) : PowerSeries F) * dfp * g) := by ring
        _ = fp * g * (((m' + 1 : ℕ) : PowerSeries F) * fp ^ m' * dfp) -
              fp ^ (m' + 1) * (((m' + 1 : ℕ) : PowerSeries F) * dfp * g) := by rw [h1, heq]
        _ = (fp * fp ^ m' - fp ^ (m' + 1)) * (((m' + 1 : ℕ) : PowerSeries F) * dfp * g) := by ring
        _ = 0 := by rw [hfm, sub_self, zero_mul]
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero s hgn))
    simpa [Int.cast_natCast, fp, dfp] using hsub

/-- Any negative rational power `g ^ s * f ^ m = 1` (`s ≥ 1`, `m ≥ 1`) satisfies
`SatisfiesRationalPowerODE f g (-(m : ℤ)) s`. -/
theorem satisfiesRationalPowerODE_of_neg_pow {F : Type*} [Field F] {f : F[X]}
    {g : PowerSeries F} {m s : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (heq : g ^ s * (f : PowerSeries F) ^ m = 1) :
    SatisfiesRationalPowerODE f g (-(m : ℤ)) s := by
  unfold SatisfiesRationalPowerODE
  let fp : PowerSeries F := (f : PowerSeries F)
  let dfp : PowerSeries F := (Polynomial.derivative f : PowerSeries F)
  have hderiv := congrArg PowerSeries.derivative heq
  rw [Derivation.leibniz, PowerSeries.derivative_one, PowerSeries.derivative_pow,
    PowerSeries.derivative_pow, PowerSeries.derivative_coe] at hderiv
  simp only [smul_eq_mul] at hderiv
  have hgs : g * g ^ (s - 1) = g ^ s := by
    conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ, mul_comm]
  have hfm : fp * fp ^ (m - 1) = fp ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have hlin : (s : PowerSeries F) * fp * PowerSeries.derivative g +
      (m : PowerSeries F) * dfp * g = 0 := by
    calc
      (s : PowerSeries F) * fp * PowerSeries.derivative g + (m : PowerSeries F) * dfp * g
          = (g ^ s * fp ^ m) * ((s : PowerSeries F) * fp * PowerSeries.derivative g +
              (m : PowerSeries F) * dfp * g) := by rw [heq, one_mul]
      _ = (g * g ^ (s - 1)) * fp ^ m * ((s : PowerSeries F) * fp * PowerSeries.derivative g) +
          g ^ s * (fp * fp ^ (m - 1)) * ((m : PowerSeries F) * dfp * g) := by rw [hgs, hfm]; ring
      _ = fp * g * (g ^ s * ((m : PowerSeries F) * fp ^ (m - 1) * dfp) +
            fp ^ m * ((s : PowerSeries F) * g ^ (s - 1) * PowerSeries.derivative g)) := by ring
      _ = 0 := by rw [hderiv, mul_zero]
  rw [Int.cast_neg, Int.cast_natCast]
  calc
    (s : PowerSeries F) * fp * PowerSeries.derivative g
        = -((m : PowerSeries F) * dfp * g) := eq_neg_of_add_eq_zero_left hlin
    _ = -(m : PowerSeries F) * dfp * g := by ring

/-- Helper: leading `(m + n - 1)`-th coefficient of `(derivative h) * B` when `h` has minimum
nonzero index `m`, `B` has minimum nonzero index `n`, and `m ≠ n`. -/
private theorem coeff_derivative_mul_min {F : Type*} [Field F] {h B : PowerSeries F} {m n : ℕ}
    (hmn : m ≠ n) (hm_min : ∀ k < m, PowerSeries.coeff k h = 0)
    (hn_min : ∀ k < n, PowerSeries.coeff k B = 0) :
    PowerSeries.coeff (m + n - 1) (PowerSeries.derivative h * B) =
      (m : F) * PowerSeries.coeff m h * PowerSeries.coeff n B := by
  rw [PowerSeries.coeff_mul]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = 0 + n - 1 := Finset.mem_antidiagonal.mp hp
    rw [hn_min p.2 (by omega), mul_zero]
  | succ m' =>
    have hmem : (m', n) ∈ Finset.antidiagonal (m' + 1 + n - 1) := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (m', n)]
    · rw [PowerSeries.coeff_derivative]; push_cast; ring
    · intro p hp hne
      have hsum : p.1 + p.2 = m' + 1 + n - 1 := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 < n
      · rw [hn_min p.2 hp2, mul_zero]
      · have hp1 : p.1 + 1 < m' + 1 := by
          have : p.1 ≠ m' := fun h1 => hne (Prod.ext h1 (by omega))
          omega
        rw [PowerSeries.coeff_derivative, hm_min (p.1 + 1) hp1, zero_mul, zero_mul]
    · intro hnot; exact absurd hmem hnot

/-- Order-comparison lemma in `F[[X]]` (`CharZero F`): if `h' * B = h * B'` where `h` has
minimum nonzero term at index `m` and `B` has minimum nonzero term at index `n`, then `m = n`. -/
theorem order_eq_of_powerSeries_derivative_cross_eq {F : Type*} [Field F] [CharZero F]
    {h B : PowerSeries F} {m n : ℕ}
    (hm : PowerSeries.coeff m h ≠ 0) (hm_min : ∀ k < m, PowerSeries.coeff k h = 0)
    (hn : PowerSeries.coeff n B ≠ 0) (hn_min : ∀ k < n, PowerSeries.coeff k B = 0)
    (hcross : PowerSeries.derivative h * B = h * PowerSeries.derivative B) :
    m = n := by
  by_cases hmn : m = n
  · exact hmn
  · exfalso
    have hcoeff := congrArg (PowerSeries.coeff (m + n - 1)) hcross
    rw [coeff_derivative_mul_min hmn hm_min hn_min, mul_comm h, add_comm m n,
      coeff_derivative_mul_min (Ne.symm hmn) hn_min hm_min] at hcoeff
    have hdiff : ((m : F) - (n : F)) * (PowerSeries.coeff m h * PowerSeries.coeff n B) = 0 := by
      calc
        ((m : F) - (n : F)) * (PowerSeries.coeff m h * PowerSeries.coeff n B)
            = (m : F) * PowerSeries.coeff m h * PowerSeries.coeff n B -
              (n : F) * PowerSeries.coeff n B * PowerSeries.coeff m h := by ring
        _ = 0 := sub_eq_zero.mpr hcoeff
    have hmnF : (m : F) = (n : F) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hm hn))
    exact hmn (Nat.cast_injective hmnF)

/-- **Kedlaya–Kopparty Lemma 7 (Unified Rational-Power ODE Version):**
Let `F` be a field of characteristic `0`, `f : F[X]` with `f.natDegree ≤ d` and `f ≠ 0`,
`s ≥ 1`, `r : ℤ`, and suppose `g : PowerSeries F` satisfies `s · f · g' = r · f' · g` and splits
as `g = A * X ^ ℓ + (B : PowerSeries F)` with `B.natDegree ≤ b`, `A ≠ 0`, and `B ≠ 0`.
Then `ℓ ≤ d + b`. -/
theorem lemma7_ode_zero_gap {F : Type*} [Field F] [CharZero F] {d b ℓ s : ℕ} {r : ℤ}
    {f B : F[X]} {g A : PowerSeries F}
    (hs : 1 ≤ s) (hf : f ≠ 0) (hd : f.natDegree ≤ d) (hb : B.natDegree ≤ b)
    (hode : SatisfiesRationalPowerODE f g r s)
    (hsplit : g = A * PowerSeries.X ^ ℓ + (B : PowerSeries F))
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ℓ ≤ d + b := by
  classical
  by_contra hlt_not
  have hlt : d + b < ℓ := Nat.lt_of_not_ge hlt_not
  have hℓpos : 1 ≤ ℓ := Nat.one_le_of_lt hlt
  have hX : (PowerSeries.X : PowerSeries F) ^ ℓ = PowerSeries.X * PowerSeries.X ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓpos, pow_succ, mul_comm]
  let D : PowerSeries F := PowerSeries.derivative A * PowerSeries.X + (ℓ : PowerSeries F) * A
  have hgderiv : PowerSeries.derivative g =
      D * PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F) := by
    rw [hsplit]; exact derivative_mul_X_pow_add_coe hℓpos A B
  let P : F[X] := C (s : F) * f * Polynomial.derivative B -
    C (r : F) * Polynomial.derivative f * B
  have hPcoe : (P : PowerSeries F) =
      (s : PowerSeries F) * (f : PowerSeries F) * (Polynomial.derivative B : PowerSeries F) -
      (r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F) := by
    dsimp only [P]
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, map_natCast, map_intCast]
  have hP_div : (P : PowerSeries F) =
      ((r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * A * PowerSeries.X -
       (s : PowerSeries F) * (f : PowerSeries F) * D) * PowerSeries.X ^ (ℓ - 1) := by
    have hode' : (s : PowerSeries F) * (f : PowerSeries F) *
        (D * PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F)) =
        (r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) *
          (A * (PowerSeries.X * PowerSeries.X ^ (ℓ - 1)) + (B : PowerSeries F)) := by
      rw [← hX, ← hgderiv, ← hsplit]; exact hode
    rw [hPcoe]
    calc
      (s : PowerSeries F) * (f : PowerSeries F) * (Polynomial.derivative B : PowerSeries F) -
          (r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F)
          = (s : PowerSeries F) * (f : PowerSeries F) *
              (D * PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F)) -
            (s : PowerSeries F) * (f : PowerSeries F) * D * PowerSeries.X ^ (ℓ - 1) -
            (r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F) := by
        ring
      _ = ((r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * A * PowerSeries.X -
           (s : PowerSeries F) * (f : PowerSeries F) * D) * PowerSeries.X ^ (ℓ - 1) := by
        rw [hode']; ring
  have hP0 : P = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < ℓ - 1
    · have hck := congrArg (PowerSeries.coeff k) hP_div
      rw [Polynomial.coeff_coe, mul_comm, PowerSeries.coeff_X_pow_mul'] at hck
      simp [Nat.not_le.mpr hk] at hck
      exact hck
    · dsimp only [P]
      rw [coeff_sub]
      have h1 := coeff_C_mul_mul_derivative_eq_zero (d := d) (b := b) (k := k)
        (s : F) f B hd hb (by omega)
      have h2 : (C (r : F) * derivative f * B).coeff k = 0 := by
        have hcomm : C (r : F) * derivative f * B = C (r : F) * B * derivative f := by ring
        rw [hcomm]
        exact coeff_C_mul_mul_derivative_eq_zero (d := b) (b := d) (k := k)
          (r : F) B f hb hd (by omega)
      rw [h1, h2, sub_self]
  have hBode : (s : PowerSeries F) * (f : PowerSeries F) *
      PowerSeries.derivative (B : PowerSeries F) =
      (r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F) := by
    have hP0' : (P : PowerSeries F) = 0 := by rw [hP0, Polynomial.coe_zero]
    rw [PowerSeries.derivative_coe]
    rw [hPcoe] at hP0'
    exact sub_eq_zero.mp hP0'
  let h : PowerSeries F := A * PowerSeries.X ^ ℓ
  have hcross : PowerSeries.derivative h * (B : PowerSeries F) =
      h * PowerSeries.derivative (B : PowerSeries F) := by
    have hfcoe : (f : PowerSeries F) ≠ 0 := by
      intro h0
      apply hf; ext k
      have hk := congrArg (PowerSeries.coeff k) h0
      simpa using hk
    have hsne : (s : PowerSeries F) ≠ 0 := by
      intro hs0
      have hc := congrArg PowerSeries.constantCoeff hs0
      have hs0F : (s : F) = 0 := by simpa using hc
      exact (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hs)) hs0F
    have hmul : (s : PowerSeries F) * (f : PowerSeries F) *
        (PowerSeries.derivative h * (B : PowerSeries F) -
         h * PowerSeries.derivative (B : PowerSeries F)) = 0 := by
      have hg' : PowerSeries.derivative g =
          PowerSeries.derivative h + PowerSeries.derivative (B : PowerSeries F) := by
        rw [hsplit, Derivation.map_add]
      calc
        (s : PowerSeries F) * (f : PowerSeries F) *
            (PowerSeries.derivative h * (B : PowerSeries F) -
             h * PowerSeries.derivative (B : PowerSeries F))
            = ((s : PowerSeries F) * (f : PowerSeries F) * PowerSeries.derivative g) *
                (B : PowerSeries F) -
              g * ((s : PowerSeries F) * (f : PowerSeries F) *
                PowerSeries.derivative (B : PowerSeries F)) := by
          rw [hg', hsplit]; ring
        _ = ((r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) * g) *
              (B : PowerSeries F) -
            g * ((r : PowerSeries F) * (Polynomial.derivative f : PowerSeries F) *
              (B : PowerSeries F)) := by rw [hode, hBode]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hsne hfcoe))
  have hh_ne : h ≠ 0 := mul_ne_zero hA (pow_ne_zero ℓ PowerSeries.X_ne_zero)
  have hex_h : ∃ k, PowerSeries.coeff k h ≠ 0 := by
    by_contra hall
    apply hh_ne; ext k; rw [map_zero]
    by_contra hk; exact hall ⟨k, hk⟩
  have hex_B : ∃ k, PowerSeries.coeff k (B : PowerSeries F) ≠ 0 := by
    by_contra hall
    apply hB; ext k; rw [coeff_zero]
    by_contra hk; exact hall ⟨k, by rwa [Polynomial.coeff_coe]⟩
  let m := Nat.find hex_h
  let n := Nat.find hex_B
  have hm : PowerSeries.coeff m h ≠ 0 := Nat.find_spec hex_h
  have hm_min : ∀ k < m, PowerSeries.coeff k h = 0 := fun k hk =>
    by_contra fun hne => Nat.find_min hex_h hk hne
  have hn : PowerSeries.coeff n (B : PowerSeries F) ≠ 0 := Nat.find_spec hex_B
  have hn_min : ∀ k < n, PowerSeries.coeff k (B : PowerSeries F) = 0 := fun k hk =>
    by_contra fun hne => Nat.find_min hex_B hk hne
  have hmn : m = n := order_eq_of_powerSeries_derivative_cross_eq hm hm_min hn hn_min hcross
  have hm_ge : ℓ ≤ m := by
    by_contra hmlt
    have h0 : PowerSeries.coeff m h = 0 := by
      dsimp only [h]
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      simp [Nat.not_le.mpr (Nat.lt_of_not_ge hmlt)]
    exact hm h0
  have hn_le : n ≤ b := by
    by_contra hngt
    have h0 : PowerSeries.coeff n (B : PowerSeries F) = 0 := by
      rw [Polynomial.coeff_coe]
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb (Nat.lt_of_not_ge hngt))
    exact hn h0
  omega

/-- Automatic `B ≠ 0` corollary of `Lemma 7`: when `constantCoeff g ≠ 0` and `ℓ ≥ 1`, `B ≠ 0`
follows automatically from `g = A * X ^ ℓ + B`. -/
theorem lemma7_ode_zero_gap_of_const_ne_zero {F : Type*} [Field F] [CharZero F] {d b ℓ s : ℕ}
    {r : ℤ} {f B : F[X]} {g A : PowerSeries F}
    (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ) (hf : f ≠ 0) (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (hd : f.natDegree ≤ d) (hb : B.natDegree ≤ b)
    (hode : SatisfiesRationalPowerODE f g r s)
    (hsplit : g = A * PowerSeries.X ^ ℓ + (B : PowerSeries F))
    (hA : A ≠ 0) :
    ℓ ≤ d + b := by
  have hB : B ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff hsplit
    rw [h0, Polynomial.coe_zero, add_zero, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.one_le_iff_ne_zero.mp hℓ), mul_zero] at hc
    exact hg0 hc
  exact lemma7_ode_zero_gap hs hf hd hb hode hsplit hA hB

/-- **Kedlaya–Kopparty Lemma 7 (Algebraic Rational Powers, Positive & Negative Exponents):**
For any field `F` of characteristic `0`, `f : F[X]` with `deg(f) ≤ d` and `f(0) ≠ 0`, `s ≥ 1`,
and `g : PowerSeries F` with `g(0) ≠ 0` satisfying either `g ^ s = f ^ m` (`r = m ≥ 0`) or
`g ^ s * f ^ m = 1` (`r = -m < 0`, `m ≥ 1`), any nontrivial split `g = A * X ^ ℓ + B` with
`A ≠ 0` and `deg(B) ≤ b` satisfies `ℓ ≤ d + b`. -/
theorem lemma7_rational_power_zero_gap {F : Type*} [Field F] [CharZero F] {d b ℓ m s : ℕ}
    {f B : F[X]} {g A : PowerSeries F}
    (hs : 1 ≤ s) (hf0 : f.coeff 0 ≠ 0) (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (hd : f.natDegree ≤ d) (hb : B.natDegree ≤ b)
    (hpow : g ^ s = (f : PowerSeries F) ^ m ∨ (1 ≤ m ∧ g ^ s * (f : PowerSeries F) ^ m = 1))
    (hsplit : g = A * PowerSeries.X ^ ℓ + (B : PowerSeries F))
    (hA : A ≠ 0) :
    ℓ ≤ d + b := by
  cases ℓ with
  | zero => exact Nat.zero_le _
  | succ ℓ' =>
    have hf : f ≠ 0 := fun h0 => hf0 (by rw [h0, coeff_zero])
    rcases hpow with hpos | ⟨hm, hneg⟩
    · exact lemma7_ode_zero_gap_of_const_ne_zero hs (Nat.succ_pos ℓ') hf hg0 hd hb
        (satisfiesRationalPowerODE_of_pos_pow hs hg0 hpos) hsplit hA
    · exact lemma7_ode_zero_gap_of_const_ne_zero hs (Nat.succ_pos ℓ') hf hg0 hd hb
        (satisfiesRationalPowerODE_of_neg_pow hs hm hneg) hsplit hA

/-- Formal exponential `exp(f(X)) = (PowerSeries.exp F).subst (f : PowerSeries F)` for a
polynomial `f : F[X]` over a characteristic-zero field `F`. -/
noncomputable def expPoly {F : Type*} [Field F] [CharZero F] (f : F[X]) : PowerSeries F :=
  (PowerSeries.exp F).subst (f : PowerSeries F)

/-- `HasSubst (f : PowerSeries F)` holds whenever `f.coeff 0 = 0`. -/
theorem hasSubst_coe_of_coeff_zero {F : Type*} [CommRing F] {f : F[X]} (h0 : f.coeff 0 = 0) :
    PowerSeries.HasSubst (f : PowerSeries F) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by rwa [Polynomial.constantCoeff_coe])

/-- Constant term of `expPoly f` is `1` whenever `f.coeff 0 = 0`. -/
theorem constantCoeff_expPoly {F : Type*} [Field F] [CharZero F] {f : F[X]}
    (h0 : f.coeff 0 = 0) : PowerSeries.constantCoeff (expPoly f) = 1 := by
  unfold expPoly
  have hc0 : MvPowerSeries.constantCoeff (f : PowerSeries F) = 0 := by
    change PowerSeries.constantCoeff (f : PowerSeries F) = 0
    rwa [Polynomial.constantCoeff_coe]
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc0 (PowerSeries.exp F)
  change MvPowerSeries.constantCoeff ((PowerSeries.exp F).subst (f : PowerSeries F)) = 1
  rw [h]
  exact PowerSeries.constantCoeff_exp

/-- Formal derivative ODE `d/dX (expPoly f) = f' * expPoly f` when `f.coeff 0 = 0`. -/
theorem derivative_expPoly {F : Type*} [Field F] [CharZero F] {f : F[X]}
    (h0 : f.coeff 0 = 0) :
    PowerSeries.derivative (expPoly f) =
      (Polynomial.derivative f : PowerSeries F) * expPoly f := by
  unfold expPoly
  rw [PowerSeries.derivative_subst (hasSubst_coe_of_coeff_zero h0), PowerSeries.derivative_exp,
    PowerSeries.derivative_coe, mul_comm]

/-- **Kedlaya–Kopparty Lemma 8 (Repaired `f ≠ 0` Sufficiency):**
Let `F` be a field of characteristic `0` and `f : F[X]` with `f ≠ 0`, `f.coeff 0 = 0`, and
`f.natDegree ≤ d`. Then `expPoly f` cannot be written as `A * X ^ ℓ + B` with `B.natDegree ≤ b`
and `d + b < ℓ` (without requiring `A ≠ 0` or `B ≠ 0`). -/
theorem lemma8_exp_zero_gap {F : Type*} [Field F] [CharZero F] {d b ℓ : ℕ}
    {f B : F[X]} {A : PowerSeries F}
    (hf : f ≠ 0) (hf0 : f.coeff 0 = 0) (hd : f.natDegree ≤ d) (hb : B.natDegree ≤ b)
    (hsplit : expPoly f = A * PowerSeries.X ^ ℓ + (B : PowerSeries F)) :
    ℓ ≤ d + b := by
  by_contra hlt_not
  have hlt : d + b < ℓ := Nat.lt_of_not_ge hlt_not
  have hℓpos : 1 ≤ ℓ := Nat.one_le_of_lt hlt
  have hX : (PowerSeries.X : PowerSeries F) ^ ℓ = PowerSeries.X * PowerSeries.X ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓpos, pow_succ, mul_comm]
  have hconst := constantCoeff_expPoly hf0
  have hB : B ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff hsplit
    rw [hconst, h0, Polynomial.coe_zero, add_zero, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.one_le_iff_ne_zero.mp hℓpos), mul_zero] at hc
    exact one_ne_zero hc
  have hdf : Polynomial.derivative f ≠ 0 := by
    intro h0
    have hfC := eq_C_of_derivative_eq_zero (smallDegreeInField_of_charZero F f.natDegree) h0
    exact hf (by rw [hfC, hf0, map_zero])
  have hode := derivative_expPoly hf0
  let D : PowerSeries F := PowerSeries.derivative A * PowerSeries.X + (ℓ : PowerSeries F) * A
  have hgderiv : PowerSeries.derivative (expPoly f) =
      D * PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F) := by
    rw [hsplit]; exact derivative_mul_X_pow_add_coe hℓpos A B
  let P : F[X] := Polynomial.derivative B - Polynomial.derivative f * B
  have hP_div : (P : PowerSeries F) =
      ((Polynomial.derivative f : PowerSeries F) * A * PowerSeries.X - D) *
        PowerSeries.X ^ (ℓ - 1) := by
    have hPcoe : (P : PowerSeries F) =
        (Polynomial.derivative B : PowerSeries F) -
        (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F) := by
      dsimp only [P]; simp [Polynomial.coe_sub, Polynomial.coe_mul]
    have hode' : D * PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F) =
        (Polynomial.derivative f : PowerSeries F) *
          (A * (PowerSeries.X * PowerSeries.X ^ (ℓ - 1)) + (B : PowerSeries F)) := by
      rw [← hX, ← hgderiv, ← hsplit]; exact hode
    rw [hPcoe]
    calc
      (Polynomial.derivative B : PowerSeries F) -
          (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F)
          = (D * PowerSeries.X ^ (ℓ - 1) + (Polynomial.derivative B : PowerSeries F)) -
            D * PowerSeries.X ^ (ℓ - 1) -
            (Polynomial.derivative f : PowerSeries F) * (B : PowerSeries F) := by ring
      _ = ((Polynomial.derivative f : PowerSeries F) * A * PowerSeries.X - D) *
            PowerSeries.X ^ (ℓ - 1) := by rw [hode']; ring
  have hP0 : P = 0 := by
    ext k
    rw [coeff_zero]
    by_cases hk : k < ℓ - 1
    · have hck := congrArg (PowerSeries.coeff k) hP_div
      rw [Polynomial.coeff_coe, mul_comm, PowerSeries.coeff_X_pow_mul'] at hck
      simp [Nat.not_le.mpr hk] at hck
      exact hck
    · dsimp only [P]
      rw [coeff_sub]
      have h1 : (derivative B).coeff k = 0 := by
        have h := coeff_C_mul_mul_derivative_eq_zero (d := d) (b := b) (k := k) (1 : F) 1 B
          (by rw [natDegree_one]; exact Nat.zero_le d) hb (by omega)
        simpa using h
      have h2 : (derivative f * B).coeff k = 0 := by
        have h := coeff_C_mul_mul_derivative_eq_zero (d := b) (b := d) (k := k)
          (1 : F) B f hb hd (by omega)
        simpa [mul_comm] using h
      rw [h1, h2, sub_self]
  have hBeq : Polynomial.derivative B = Polynomial.derivative f * B := sub_eq_zero.mp hP0
  have hdB : Polynomial.derivative B ≠ 0 := by rw [hBeq]; exact mul_ne_zero hdf hB
  have hltB := natDegree_derivative_lt_of_ne_zero hdB
  rw [hBeq, natDegree_mul hdf hB] at hltB
  omega

/-- No-consecutive-zeros corollary of `Lemma 8`: for any `f : F[X]` (`CharZero F`) with `f ≠ 0`,
`f.coeff 0 = 0`, and `f.natDegree ≤ d`, `expPoly f` has no window of `d` consecutive zero
coefficients anywhere. -/
theorem lemma8_exp_no_d_consecutive_zeros {F : Type*} [Field F] [CharZero F] {d : ℕ}
    {f : F[X]} (hf : f ≠ 0) (hf0 : f.coeff 0 = 0) (hd : f.natDegree ≤ d) (k : ℕ) :
    ∃ j, k ≤ j ∧ j < k + d ∧ PowerSeries.coeff j (expPoly f) ≠ 0 := by
  by_contra hall
  have hzero : ∀ j, k ≤ j → j < k + d → PowerSeries.coeff j (expPoly f) = 0 := by
    intro j hkj hjd; by_contra hne; exact hall ⟨j, hkj, hjd, hne⟩
  cases k with
  | zero =>
    have hd1 : 1 ≤ d := by
      have hfdeg : 1 ≤ f.natDegree := by
        by_contra h0
        exact hf (by rw [eq_C_of_natDegree_eq_zero (p := f) (by omega), hf0, map_zero])
      omega
    have h0 := hzero 0 (le_refl 0) (by omega)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expPoly hf0] at h0
    exact one_ne_zero h0
  | succ k' =>
    let B : F[X] := PowerSeries.trunc (k' + 1) (expPoly f)
    let A : PowerSeries F :=
      PowerSeries.mk fun n => PowerSeries.coeff (n + (k' + 1 + d)) (expPoly f)
    have hsplit : expPoly f = A * PowerSeries.X ^ (k' + 1 + d) + (B : PowerSeries F) := by
      ext m
      rw [map_add, Polynomial.coeff_coe, mul_comm, PowerSeries.coeff_X_pow_mul']
      dsimp only [A, B]; rw [PowerSeries.coeff_trunc]
      by_cases hm1 : m < k' + 1
      · have hnot : ¬ k' + 1 + d ≤ m := by omega
        simp [hm1, hnot]
      · by_cases hm2 : k' + 1 + d ≤ m
        · simp only [hm2, ↓reduceIte, hm1, PowerSeries.coeff_mk, add_zero]
          rw [Nat.sub_add_cancel hm2]
        · simp only [hm2, ↓reduceIte, hm1, add_zero]
          exact hzero m (by omega) (by omega)
    have hBdeg : B.natDegree ≤ k' := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      dsimp only [B]; rw [PowerSeries.coeff_trunc]; simp [Nat.not_lt.mpr (by omega : k' + 1 ≤ m)]
    have hle := lemma8_exp_zero_gap hf hf0 hd hBdeg hsplit
    omega

/-- Boundary counterexample for `Lemma 7` without the `A ≠ 0` hypothesis: for `f(X) = (1 + X)^2`
and `g(X) = 1 + X` over `ℚ`, `g ^ 2 = f`, `deg(f) = 2`, `f(0) = 1 ≠ 0`, yet `coeff k g = 0` for
all `k ≥ 2`. -/
theorem lemma7_counterexample_poly_collapse :
    let f : Polynomial ℚ := (1 + X) ^ 2
    let g : PowerSeries ℚ := ((1 + X : Polynomial ℚ) : PowerSeries ℚ)
    f.natDegree = 2 ∧ f.coeff 0 = 1 ∧ g ^ 2 = (f : PowerSeries ℚ) ∧
    (∀ k ≥ 2, PowerSeries.coeff k g = 0) := by
  intro f g
  have h1X : (1 + X : Polynomial ℚ).natDegree = 1 := by
    rw [add_comm, ← map_one C, natDegree_X_add_C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [f]; rw [natDegree_pow, h1X]
  · dsimp only [f]
    rw [sq, mul_coeff_zero]; simp
  · dsimp only [f, g]; rw [Polynomial.coe_pow]
  · intro k hk
    dsimp only [g]; rw [Polynomial.coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (by rw [h1X]; omega)

/-- Boundary counterexample for `Lemma 8` without `f ≠ 0`: for `f = 0` over `ℚ`,
`expPoly 0 = 1`, which vanishes at every index `k ≥ 1`. -/
theorem lemma8_counterexample_zero_poly :
    expPoly (0 : Polynomial ℚ) = 1 ∧
    (∀ k ≥ 1, PowerSeries.coeff k (expPoly (0 : Polynomial ℚ)) = 0) := by
  have h1 : expPoly (0 : Polynomial ℚ) = 1 := by
    unfold expPoly
    ext k
    rw [Polynomial.coe_zero]
    have hsub : PowerSeries.HasSubst (0 : PowerSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (map_zero _)
    rw [PowerSeries.coeff_subst' hsub]
    cases k with
    | zero =>
      rw [finsum_eq_single _ 0]
      · simp
      · intro d hd; simp [zero_pow hd]
    | succ k' =>
      rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k')]
      refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
      cases d with
      | zero => simp [PowerSeries.coeff_one]
      | succ d' => simp [zero_pow (Nat.succ_ne_zero d')]
  refine ⟨h1, ?_⟩
  intro k hk
  rw [h1, PowerSeries.coeff_one, ite_eq_right (Nat.one_le_iff_ne_zero.mp hk)]

/-- Tightness witness for `Lemma 8`: for `d ≥ 1` and `f(X) = X ^ d` over `ℚ`, `expPoly (X ^ d)`
has `coeff 0 = 1`, `coeff d = 1`, and `d - 1` consecutive zero coefficients at `1, …, d - 1`. -/
theorem lemma8_tight_witness_exp_X_pow {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff 0 (expPoly (X ^ d : Polynomial ℚ)) = 1 ∧
    PowerSeries.coeff d (expPoly (X ^ d : Polynomial ℚ)) = 1 ∧
    (∀ k, 0 < k → k < d → PowerSeries.coeff k (expPoly (X ^ d : Polynomial ℚ)) = 0) := by
  have hf0 : (X ^ d : Polynomial ℚ).coeff 0 = 0 := by
    rw [coeff_X_pow, ite_eq_right (Nat.one_le_iff_ne_zero.mp hd).symm]
  have hsub := hasSubst_coe_of_coeff_zero hf0
  have hcoe : ((X ^ d : Polynomial ℚ) : PowerSeries ℚ) = PowerSeries.X ^ d := by
    simp [Polynomial.coe_pow, Polynomial.coe_X]
  have hcoeff : ∀ m : ℕ, PowerSeries.coeff m (expPoly (X ^ d : Polynomial ℚ)) =
      ∑ᶠ j : ℕ, PowerSeries.coeff j (PowerSeries.exp ℚ) *
        PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℚ) ^ (j * d)) := by
    intro m
    unfold expPoly
    rw [PowerSeries.coeff_subst' hsub, hcoe]
    refine finsum_congr fun j => ?_
    rw [← pow_mul, mul_comm d j, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_expPoly hf0]
  · rw [hcoeff d, finsum_eq_single _ 1]
    · simp [PowerSeries.coeff_exp]
    · intro j hj1
      have hne : d ≠ j * d := by
        rcases j with _ | _ | j'
        · simp; omega
        · exact absurd rfl hj1
        · have h2 : 2 * d ≤ (j' + 1 + 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
      rw [PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]
  · intro k hk0 hkd
    rw [hcoeff k]
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    have hne : k ≠ j * d := by
      rcases j with _ | j'
      · simp; omega
      · have h1 : d ≤ (j' + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos j')
        omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]

end PowerSeriesZeroGap

end PNP.KedlayaK24ZeroGapDerivativeCore
