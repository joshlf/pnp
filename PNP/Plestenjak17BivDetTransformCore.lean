/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PNP.AlgebraicNaturalProofsCore
import PNP.CaiChenLiCharNe2HessianCore

/-!
# Plestenjak (2017) Bivariate Homogenization, `GL₃` Action, Theorem 1, and Preliminary Shear

This module develops the projective and algebraic foundations for Bor Plestenjak,
*"Minimal determinantal representations of bivariate polynomials"*, *Linear Algebra and its
Applications* **533** (2017), pp. 338–357 (`doi:10.1016/j.laa.2017.07.013`,
`arXiv:1607.03969`):

1. **Bivariate Conventions & Anchor Bridges (`Section 1`):**
   - Represents bivariate polynomials in `MvPolynomial (Fin 2) R` (`x = X 0`, `y = X 1`) and
     ternary homogeneous forms in `MvPolynomial (Fin 3) R` (`x = X 0`, `y = X 1`, `z = X 2`).
   - Connects bivariate determinantal pencils `det (A + x B + y C) = p(x, y)` directly to
     `PNP.CaiChenLiCharNe2HessianCore.AffineDetRep` / `HasDetRep` and connects the triangular
     coefficient count `(n + 1)(n + 2) / 2` to `PNP.AlgebraicNaturalProofsCore.monomialDim 2 n`.
2. **Homogenization, Dehomogenization & `GL₃` Projective Action (`Section 2`, Paper Section 3):**
   - Defines degree-`n` homogenization `homogenize n p` and dehomogenization `dehomogenize R P`,
     proving exact round-trip, homogeneity, coefficient, and multiplicativity laws.
   - Proves bidirectional equivalence between `AffineDetRep R p n` and homogeneous determinantal
     representations `det (z A + x B + y C) = p_h(x, y, z)`.
   - Defines `homLinSubst T P` for `T : Matrix (Fin 3) (Fin 3) R`, proves functoriality, and
     proves that invertible `T ∈ GL₃(R)` preserves `HasDetRep R · n`.
3. **Inline Elementary Proof of Theorem 1 (`Section 3`, Generic Separable Line Theorem):**
   - Proves Theorem 1 completely from first principles without Bertini's or Bézout's theorem:
     over any field `K` of characteristic `0`, a bivariate polynomial `p` of degree `n ≥ 1` is
     square-free if and only if a generic projective line `α x + β y + γ z = 0` (parameterized
     by `t ↦ (β t, -α t - γ, β)` off the vanishing locus of a nonzero ternary polynomial `Ψ`)
     restricts `p_h` to a separable univariate polynomial of degree `n` (intersecting `p_h = 0`
     in `n` distinct simple points over an algebraically closed field).
   - Uses Gauss's lemma on the UFD `K[y, z]` (and `K[α, β, γ]`), separability in characteristic
     `0`, and Bézout's identity with cleared denominators.
4. **Preliminary Shear Transformation (`Section 4`, Paper Section 3):**
   - Given `p_{n,0} ≠ 0` and a simple root `s` of `h(ξ) = p_h(ξ, 1, 0)`, applies the unimodular
     shear `x = x̃ + s ỹ + t z̃` with `t = -(∂_z p_h)(s, 1, 0) / h'(s)` to achieve
     `pT_{0,n} = pT_{0,n-1} = 0` while preserving `pT_{n,0} ≠ 0` and producing `n - 1` distinct
     nonzero simple roots `ξ₁, ..., ξ_{n-1}` of `v(ξ) = pT_{n,0} ξ^{n-1} + ... + pT_{1,n-1}`.
-/

set_option autoImplicit false

namespace PNP.Plestenjak17BivDetTransformCore

open scoped BigOperators Matrix Polynomial
open MvPolynomial
open PNP.CaiChenLiCharNe2HessianCore (AffineDetRep HasDetRep)
open PNP.AlgebraicNaturalProofsCore (expSum monomialDim allBoundedExps)

/-! ## Section 1: Bivariate & Ternary Polynomial Conventions and Anchor Bridges -/

/-- The first bivariate indeterminate `x` in `MvPolynomial (Fin 2) R`. -/
noncomputable abbrev bivX {R : Type*} [CommSemiring R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0

/-- The second bivariate indeterminate `y` in `MvPolynomial (Fin 2) R`. -/
noncomputable abbrev bivY {R : Type*} [CommSemiring R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1

/-- The first ternary indeterminate `x` in `MvPolynomial (Fin 3) R`. -/
noncomputable abbrev ternX {R : Type*} [CommSemiring R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0

/-- The second ternary indeterminate `y` in `MvPolynomial (Fin 3) R`. -/
noncomputable abbrev ternY {R : Type*} [CommSemiring R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 1

/-- The third ternary indeterminate `z` in `MvPolynomial (Fin 3) R`. -/
noncomputable abbrev ternZ {R : Type*} [CommSemiring R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 2

/-- The bivariate monomial exponent `x^i y^j` as a finitely supported function `Fin 2 →₀ ℕ`. -/
noncomputable def bivExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- The ternary monomial exponent `x^i y^j z^k` as a finitely supported function `Fin 3 →₀ ℕ`. -/
noncomputable def ternExp (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

/-- Evaluation of `bivExp i j` at index `0` equals `i`. -/
@[simp] theorem bivExp_zero (i j : ℕ) : bivExp i j 0 = i := by
  simp [bivExp]

/-- Evaluation of `bivExp i j` at index `1` equals `j`. -/
@[simp] theorem bivExp_one (i j : ℕ) : bivExp i j 1 = j := by
  simp [bivExp]

/-- Every `m : Fin 2 →₀ ℕ` equals `bivExp (m 0) (m 1)`. -/
theorem eq_bivExp (m : Fin 2 →₀ ℕ) : m = bivExp (m 0) (m 1) := by
  ext a
  fin_cases a <;> simp [bivExp]

/-- The degree (exponent sum) of `bivExp i j` is `i + j`. -/
@[simp] theorem bivExp_degree (i j : ℕ) : (bivExp i j).degree = i + j := by
  rw [bivExp, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- `Finsupp.sum` of `bivExp i j` equals `i + j`. -/
@[simp] theorem bivExp_sum (i j : ℕ) : ((bivExp i j).sum fun _ e => e) = i + j := by
  change (bivExp i j).degree = i + j
  exact bivExp_degree i j

/-- Evaluation of `ternExp i j k` at index `0` equals `i`. -/
@[simp] theorem ternExp_zero (i j k : ℕ) : ternExp i j k 0 = i := by
  simp [ternExp]

/-- Evaluation of `ternExp i j k` at index `1` equals `j`. -/
@[simp] theorem ternExp_one (i j k : ℕ) : ternExp i j k 1 = j := by
  simp [ternExp]

/-- Evaluation of `ternExp i j k` at index `2` equals `k`. -/
@[simp] theorem ternExp_two (i j k : ℕ) : ternExp i j k 2 = k := by
  simp [ternExp]

/-- Every `m : Fin 3 →₀ ℕ` equals `ternExp (m 0) (m 1) (m 2)`. -/
theorem eq_ternExp (m : Fin 3 →₀ ℕ) : m = ternExp (m 0) (m 1) (m 2) := by
  ext a
  fin_cases a <;> simp [ternExp]

/-- The degree (exponent sum) of `ternExp i j k` is `i + j + k`. -/
@[simp] theorem ternExp_degree (i j k : ℕ) : (ternExp i j k).degree = i + j + k := by
  rw [ternExp, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single]

/-- `Finsupp.sum` of `ternExp i j k` equals `i + j + k`. -/
@[simp] theorem ternExp_sum (i j k : ℕ) : ((ternExp i j k).sum fun _ e => e) = i + j + k := by
  change (ternExp i j k).degree = i + j + k
  exact ternExp_degree i j k

private theorem weight_one_eq_degree {σ : Type*} (m : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) m = m.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

private theorem isHom_mem_degree {R : Type*} [CommSemiring R] {σ : Type*} {n : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous n) {m : σ →₀ ℕ} (hm : m ∈ P.support) :
    m.degree = n := by
  have h := hP (MvPolynomial.mem_support_iff.mp hm)
  rwa [weight_one_eq_degree] at h

/-- The coefficient `p_{i,j}` of `x^i y^j` in a bivariate polynomial `p`. -/
noncomputable def bivCoeff {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 2) R) (i j : ℕ) : R :=
  p.coeff (bivExp i j)

/-- The coefficient of `x^i y^j z^k` in a ternary polynomial `P`. -/
noncomputable def ternCoeff {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 3) R)
    (i j k : ℕ) : R :=
  P.coeff (ternExp i j k)

/-- `bivCoeff` is additive in the polynomial argument. -/
@[simp] theorem bivCoeff_add {R : Type*} [CommSemiring R] (p q : MvPolynomial (Fin 2) R)
    (i j : ℕ) : bivCoeff (p + q) i j = bivCoeff p i j + bivCoeff q i j := by
  simp [bivCoeff, AddMonoidAlgebra.coeff_add]

/-- `bivCoeff` respects subtraction. -/
@[simp] theorem bivCoeff_sub {R : Type*} [CommRing R] (p q : MvPolynomial (Fin 2) R)
    (i j : ℕ) : bivCoeff (p - q) i j = bivCoeff p i j - bivCoeff q i j := by
  simp [bivCoeff]

/-- `bivCoeff` of `0` is `0`. -/
@[simp] theorem bivCoeff_zero {R : Type*} [CommSemiring R] (i j : ℕ) :
    bivCoeff (0 : MvPolynomial (Fin 2) R) i j = 0 := by
  simp [bivCoeff]

/-- `bivCoeff` respects left multiplication by a constant `C c`. -/
@[simp] theorem bivCoeff_C_mul {R : Type*} [CommSemiring R] (c : R) (p : MvPolynomial (Fin 2) R)
    (i j : ℕ) : bivCoeff (MvPolynomial.C c * p) i j = c * bivCoeff p i j := by
  simp [bivCoeff, MvPolynomial.coeff_C_mul]

/-- Two bivariate polynomials are equal if and only if all their `bivCoeff` coefficients agree. -/
theorem bivPoly_ext {R : Type*} [CommSemiring R] {p q : MvPolynomial (Fin 2) R}
    (h : ∀ i j, bivCoeff p i j = bivCoeff q i j) : p = q := by
  ext m
  rw [eq_bivExp m]
  exact h (m 0) (m 1)

/-- If `i + j > p.totalDegree`, then `bivCoeff p i j = 0`. -/
theorem bivCoeff_eq_zero_of_totalDegree_lt {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} {i j : ℕ} (h : p.totalDegree < i + j) :
    bivCoeff p i j = 0 := by
  by_contra hne
  have hmem : bivExp i j ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (bivExp i j).sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  rw [bivExp_sum] at hle
  omega

/-- The `monomial (bivExp i j) c` equals `C c * bivX ^ i * bivY ^ j`. -/
theorem monomial_bivExp {R : Type*} [CommSemiring R] (i j : ℕ) (c : R) :
    MvPolynomial.monomial (bivExp i j) c = MvPolynomial.C c * bivX ^ i * bivY ^ j := by
  rw [bivExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial]
  simp

/-- The `monomial (ternExp i j k) c` equals `C c * ternX ^ i * ternY ^ j * ternZ ^ k`. -/
theorem monomial_ternExp {R : Type*} [CommSemiring R] (i j k : ℕ) (c : R) :
    MvPolynomial.monomial (ternExp i j k) c =
      MvPolynomial.C c * ternX ^ i * ternY ^ j * ternZ ^ k := by
  rw [ternExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  simp

/-- Anchor bridge to `PNP.AlgebraicNaturalProofsCore.expSum`: on `bivExp i j`, `expSum` is `i + j`. -/
theorem expSum_bivExp (i j : ℕ) : expSum (fun a : Fin 2 => bivExp i j a) = i + j := by
  simp [expSum, Fin.tail]

/-- Anchor bridge to `PNP.AlgebraicNaturalProofsCore.monomialDim`: the space of bivariate
polynomials of total degree `≤ n` has dimension `(n + 1)(n + 2) / 2`, matching Plestenjak's
triangular coefficient array. -/
theorem two_mul_monomialDim_biv (n : ℕ) : 2 * monomialDim 2 n = (n + 1) * (n + 2) := by
  have hlen : ∀ m : ℕ, monomialDim 2 m =
      ((List.range (m + 1)).map fun e0 => m - e0 + 1).sum := by
    intro m
    simp [monomialDim, allBoundedExps, List.length_flatMap]
  induction n with
  | zero =>
      simp [monomialDim, allBoundedExps]
  | succ k ih =>
      rw [hlen (k + 1), List.range_succ, List.map_append, List.sum_append]
      have hsum_add : ∀ (xs : List ℕ) (f : ℕ → ℕ),
          (xs.map fun x => f x + 1).sum = (xs.map f).sum + xs.length := by
        intro xs f
        induction xs with
        | nil => simp
        | cons a t iht => simp [iht]; omega
      have hshift : ((List.range (k + 1)).map fun e0 => k + 1 - e0 + 1).sum =
          ((List.range (k + 1)).map fun e0 => k - e0 + 1).sum + (k + 1) := by
        have hmap : ((List.range (k + 1)).map fun e0 => k + 1 - e0 + 1) =
            ((List.range (k + 1)).map fun e0 => (k - e0 + 1) + 1) := by
          refine List.map_congr_left fun e0 he0 => ?_
          have hk : e0 ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp he0)
          omega
        rw [hmap, hsum_add, List.length_range]
      rw [hshift]
      simp only [List.map_singleton, List.sum_singleton, Nat.sub_self, zero_add]
      rw [← hlen k]
      nlinarith

/-- Explicit bivariate expansion `p = ∑_{i=0}^n ∑_{j=0}^{n-i} p_{i,j} x^i y^j` (Paper Eq. `(1)`). -/
theorem bivPoly_eq_double_sum {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) :
    p = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      MvPolynomial.C (bivCoeff p i j) * bivX ^ i * bivY ^ j := by
  apply bivPoly_ext
  intro a b
  change p.coeff (bivExp a b) =
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      MvPolynomial.C (bivCoeff p i j) * bivX ^ i * bivY ^ j).coeff (bivExp a b)
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i j,
      (MvPolynomial.C (bivCoeff p i j) * bivX ^ i * bivY ^ j).coeff (bivExp a b) =
        if i = a ∧ j = b then bivCoeff p a b else 0 := by
    intro i j
    rw [← monomial_bivExp, MvPolynomial.coeff_monomial]
    by_cases h : bivExp i j = bivExp a b
    · have hi : i = a := by simpa using congrArg (fun f => f 0) h
      have hj : j = b := by simpa using congrArg (fun f => f 1) h
      subst hi; subst hj; simp
    · have hne : ¬ (i = a ∧ j = b) := by
        rintro ⟨rfl, rfl⟩; exact h rfl
      simp [h, hne]
  simp_rw [hterm]
  by_cases hab : a + b ≤ n
  · have ha : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hb : b ∈ Finset.range (n + 1 - a) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [and_self, ↓reduceIte]; rfl
      · intro j _ hjb; simp [hjb]
      · intro hbn; exact absurd hb hbn
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [hia]
    · intro han; exact absurd ha han
  · have hzero : p.coeff (bivExp a b) = 0 :=
      bivCoeff_eq_zero_of_totalDegree_lt (by omega)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have hj' : j < n + 1 - i := Finset.mem_range.mp hj
    have hne : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; omega
    simp [hne]

/-- Helper constructing a `PNP.CaiChenLiCharNe2HessianCore.AffineDetRep` for a bivariate
polynomial `p` from matrices `A, B, C : Matrix (Fin m) (Fin m) R` satisfying
`det (A + x B + y C) = p` (Paper Eq. `(2)`). -/
def mkBivAffineDetRep {R : Type*} [CommRing R] {m : ℕ} {p : MvPolynomial (Fin 2) R}
    (A B C : Matrix (Fin m) (Fin m) R)
    (hdet : Matrix.det (Matrix.of fun i j =>
      MvPolynomial.C (A i j) + MvPolynomial.C (B i j) * bivX + MvPolynomial.C (C i j) * bivY) = p) :
    AffineDetRep R p m where
  constPart := A
  linPart := fun idx s => if s = 0 then B idx.1 idx.2 else C idx.1 idx.2
  det_eq := by
    convert hdet using 2
    ext i j
    simp [Fin.sum_univ_two, add_assoc]

/-- Converting an `AffineDetRep R p m` on bivariate polynomials into explicit matrices `(A, B, C)`
satisfying `det (A + x B + y C) = p`. -/
theorem exists_biv_pencil_of_affineDetRep {R : Type*} [CommRing R] {m : ℕ}
    {p : MvPolynomial (Fin 2) R} (rep : AffineDetRep R p m) :
    ∃ A B C : Matrix (Fin m) (Fin m) R,
      Matrix.det (Matrix.of fun i j =>
        MvPolynomial.C (A i j) + MvPolynomial.C (B i j) * bivX +
          MvPolynomial.C (C i j) * bivY) = p := by
  refine ⟨rep.constPart, Matrix.of fun i j => rep.linPart (i, j) 0,
    Matrix.of fun i j => rep.linPart (i, j) 1, ?_⟩
  convert rep.det_eq using 2
  ext i j
  simp [Fin.sum_univ_two, add_assoc]

/-! ## Section 2: Homogenization, Dehomogenization, and `GL₃` Projective Action -/

/-- Degree-`n` homogenization `p_h(x, y, z) = ∑ p_{i,j} x^i y^j z^{n - i - j}` (Paper Eq. `(5)`). -/
noncomputable def homogenize {R : Type*} [CommSemiring R] (n : ℕ)
    (p : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  ∑ m ∈ p.support,
    MvPolynomial.monomial (ternExp (m 0) (m 1) (n - m 0 - m 1)) (p.coeff m)

/-- Dehomogenization `P(x, y, 1)` as an `R`-algebra homomorphism sending `z ↦ 1`. -/
noncomputable def dehomogenize {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => bivX
    | ⟨1, _⟩ => bivY
    | ⟨2, _⟩ => (1 : MvPolynomial (Fin 2) R))

/-- `dehomogenize` maps `ternX` to `bivX`. -/
@[simp] theorem dehomogenize_X_zero {R : Type*} [CommSemiring R] :
    dehomogenize (ternX : MvPolynomial (Fin 3) R) = bivX := by
  simp [dehomogenize]

/-- `dehomogenize` maps `ternY` to `bivY`. -/
@[simp] theorem dehomogenize_X_one {R : Type*} [CommSemiring R] :
    dehomogenize (ternY : MvPolynomial (Fin 3) R) = bivY := by
  simp [dehomogenize]

/-- `dehomogenize` maps `ternZ` to `1`. -/
@[simp] theorem dehomogenize_X_two {R : Type*} [CommSemiring R] :
    dehomogenize (ternZ : MvPolynomial (Fin 3) R) = 1 := by
  simp [dehomogenize]

/-- `dehomogenize` preserves constants. -/
@[simp] theorem dehomogenize_C {R : Type*} [CommSemiring R] (c : R) :
    dehomogenize (MvPolynomial.C c : MvPolynomial (Fin 3) R) = MvPolynomial.C c := by
  simp [dehomogenize]

/-- `dehomogenize` on a monomial drops the `z`-exponent. -/
theorem dehomogenize_monomial {R : Type*} [CommSemiring R] (i j k : ℕ) (c : R) :
    dehomogenize (MvPolynomial.monomial (ternExp i j k) c) =
      MvPolynomial.monomial (bivExp i j) c := by
  rw [monomial_ternExp, monomial_bivExp]
  simp [dehomogenize]

/-- For `p` of `totalDegree ≤ n`, `homogenize n p` is homogeneous of degree `n`. -/
theorem homogenize_isHomogeneous {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) :
    (homogenize n p).IsHomogeneous n := by
  unfold homogenize
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hle : m 0 + m 1 ≤ n := by
    have h1 : m.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    rw [eq_bivExp m, bivExp_sum] at h1
    omega
  refine MvPolynomial.isHomogeneous_monomial (p.coeff m) ?_
  rw [ternExp_degree]
  omega

/-- Dehomogenizing `homogenize n p` recovers `p`. -/
theorem dehomogenize_homogenize {R : Type*} [CommSemiring R] (n : ℕ)
    (p : MvPolynomial (Fin 2) R) :
    dehomogenize (homogenize n p) = p := by
  unfold homogenize
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dehomogenize_monomial, ← eq_bivExp m]

/-- Dehomogenizing a degree-`n` homogeneous ternary polynomial gives total degree `≤ n`. -/
theorem totalDegree_dehomogenize_le {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous n) :
    (dehomogenize P).totalDegree ≤ n := by
  rw [MvPolynomial.as_sum P, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [eq_ternExp m, dehomogenize_monomial]
  have hmdeg : m 0 + m 1 + m 2 = n := by
    have := isHom_mem_degree hP hm
    rw [eq_ternExp m, ternExp_degree] at this
    exact this
  refine (MvPolynomial.totalDegree_monomial_le (bivExp (m 0) (m 1)) _).trans ?_
  have hsum : ((bivExp (m 0) (m 1)).sum fun _ => id) = m 0 + m 1 := by
    simp [Function.id_def]
  rw [hsum]
  omega

/-- Coefficient formula for `homogenize n p`: if `i + j + k = n`, `ternCoeff (homogenize n p) i j k`
equals `bivCoeff p i j`, and `0` when `i + j + k ≠ n` (for `p.totalDegree ≤ n`). -/
theorem ternCoeff_homogenize {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) (i j k : ℕ) :
    ternCoeff (homogenize n p) i j k = if i + j + k = n then bivCoeff p i j else 0 := by
  unfold ternCoeff homogenize
  rw [MvPolynomial.coeff_sum]
  by_cases hsum : i + j + k = n
  · rw [ite_eq_left hsum]
    by_cases hmem : bivExp i j ∈ p.support
    · rw [Finset.sum_eq_single (bivExp i j)]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left]
        · rfl
        · simp only [bivExp_zero, bivExp_one]
          have hk : n - i - j = k := by omega
          rw [hk]
      · intro m _ hmne
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hmne
        rw [eq_bivExp m]
        have h0 : m 0 = i := by simpa using congrArg (fun f => f 0) heq
        have h1 : m 1 = j := by simpa using congrArg (fun f => f 1) heq
        rw [h0, h1]
      · intro hnot; exact absurd hmem hnot
    · have hzero : bivCoeff p i j = 0 := by
        simpa [bivCoeff] using MvPolynomial.notMem_support_iff.mp hmem
      rw [hzero]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hmem
      have h0 : m 0 = i := by simpa using congrArg (fun f => f 0) heq
      have h1 : m 1 = j := by simpa using congrArg (fun f => f 1) heq
      rw [eq_bivExp m, h0, h1] at hm
      exact hm
  · rw [ite_eq_right hsum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hle : m 0 + m 1 ≤ n := by
      have h1 : m.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
      rw [eq_bivExp m, bivExp_sum] at h1
      omega
    have hdeg_eq : (ternExp (m 0) (m 1) (n - m 0 - m 1)).degree = (ternExp i j k).degree :=
      congrArg Finsupp.degree heq
    rw [ternExp_degree, ternExp_degree] at hdeg_eq
    omega

/-- Any homogeneous ternary polynomial `P` of degree `n` equals `homogenize n (dehomogenize P)`. -/
theorem homogenize_dehomogenize {R : Type*} [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous n) :
    homogenize n (dehomogenize P) = P := by
  have hdeg : (dehomogenize P).totalDegree ≤ n := totalDegree_dehomogenize_le hP
  ext d
  rw [eq_ternExp d]
  have hgoal : (homogenize n (dehomogenize P)).coeff (ternExp (d 0) (d 1) (d 2)) =
      ternCoeff (homogenize n (dehomogenize P)) (d 0) (d 1) (d 2) := rfl
  rw [hgoal, ternCoeff_homogenize hdeg]
  by_cases hsum : d 0 + d 1 + d 2 = n
  · rw [ite_eq_left hsum]
    unfold bivCoeff
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
    by_cases hmem : ternExp (d 0) (d 1) (d 2) ∈ P.support
    · rw [Finset.sum_eq_single (ternExp (d 0) (d 1) (d 2))]
      · rw [dehomogenize_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro m hm hmne
        rw [eq_ternExp m, dehomogenize_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hmne
        have h0 : m 0 = d 0 := by simpa using congrArg (fun f => f 0) heq
        have h1 : m 1 = d 1 := by simpa using congrArg (fun f => f 1) heq
        have hmdeg : m 0 + m 1 + m 2 = n := by
          have := isHom_mem_degree hP hm
          rw [eq_ternExp m, ternExp_degree] at this
          exact this
        have h2 : m 2 = d 2 := by omega
        rw [eq_ternExp m, h0, h1, h2]
      · intro hnot; exact absurd hmem hnot
    · have hcz : P.coeff (ternExp (d 0) (d 1) (d 2)) = 0 :=
        MvPolynomial.notMem_support_iff.mp hmem
      rw [hcz]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [eq_ternExp m, dehomogenize_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hmem
      have h0 : m 0 = d 0 := by simpa using congrArg (fun f => f 0) heq
      have h1 : m 1 = d 1 := by simpa using congrArg (fun f => f 1) heq
      have hmdeg : m 0 + m 1 + m 2 = n := by
        have := isHom_mem_degree hP hm
        rw [eq_ternExp m, ternExp_degree] at this
        exact this
      have h2 : m 2 = d 2 := by omega
      rw [eq_ternExp m, h0, h1, h2] at hm
      exact hm
  · rw [ite_eq_right hsum]
    symm
    exact hP.coeff_eq_zero (by rw [ternExp_degree]; exact hsum)

/-- Homogenization is multiplicative on degrees. -/
theorem homogenize_mul {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    {p₁ p₂ : MvPolynomial (Fin 2) R}
    (h₁ : p₁.totalDegree ≤ d₁) (h₂ : p₂.totalDegree ≤ d₂) :
    homogenize (d₁ + d₂) (p₁ * p₂) = homogenize d₁ p₁ * homogenize d₂ p₂ := by
  have hhom : (homogenize d₁ p₁ * homogenize d₂ p₂).IsHomogeneous (d₁ + d₂) :=
    (homogenize_isHomogeneous h₁).mul (homogenize_isHomogeneous h₂)
  rw [← homogenize_dehomogenize hhom, map_mul, dehomogenize_homogenize, dehomogenize_homogenize]

/-- Explicit double-sum expansion of `homogenize n p` when `p.totalDegree ≤ n`. -/
theorem homogenize_eq_double_sum {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) :
    homogenize n p = ∑ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n + 1 - i),
        MvPolynomial.C (bivCoeff p i j) * ternX ^ i * ternY ^ j * ternZ ^ (n - i - j) := by
  have hH : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      MvPolynomial.C (bivCoeff p i j) * ternX ^ i * ternY ^ j *
        ternZ ^ (n - i - j)).IsHomogeneous n := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ n - i := by
      have hlt : j < n + 1 - i := Finset.mem_range.mp hj
      omega
    rw [← monomial_ternExp]
    refine MvPolynomial.isHomogeneous_monomial (bivCoeff p i j) ?_
    rw [ternExp_degree]; omega
  rw [← homogenize_dehomogenize hH]
  congr 1
  rw [map_sum]
  conv_lhs => rw [bivPoly_eq_double_sum hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dehomogenize]

/-- Evaluating `homogenize n p` at `(a, b, 0)` extracts the homogeneous degree-`n` part. -/
theorem eval_homogenize_z_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) (a b : R) :
    MvPolynomial.eval ![a, b, 0] (homogenize n p) =
      ∑ i ∈ Finset.range (n + 1), bivCoeff p i (n - i) * a ^ i * b ^ (n - i) := by
  rw [homogenize_eq_double_sum hdeg, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_sum, Finset.sum_eq_single (n - i)]
  · have h0 : n - i - (n - i) = 0 := Nat.sub_self _
    rw [h0, pow_zero, mul_one]
    simp
  · intro j hj hjne
    have hj' : j < n + 1 - i := Finset.mem_range.mp hj
    have hpos : 0 < n - i - j := by omega
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hpos)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Evaluating `homogenize n p` at `(1, 0, 0)` extracts `bivCoeff p n 0`. -/
theorem eval_homogenize_one_zero_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) :
    MvPolynomial.eval ![1, 0, 0] (homogenize n p) = bivCoeff p n 0 := by
  rw [eval_homogenize_z_zero hdeg 1 0, Finset.sum_eq_single n]
  · simp
  · intro i hi hine
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have hpos : 0 < n - i := by omega
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hpos)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- Evaluating `homogenize n p` at `(0, 1, 0)` extracts `bivCoeff p 0 n`. -/
theorem eval_homogenize_zero_one_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) :
    MvPolynomial.eval ![0, 1, 0] (homogenize n p) = bivCoeff p 0 n := by
  rw [eval_homogenize_z_zero hdeg 0 1, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [zero_pow hi0]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

/-- A homogeneous determinantal representation of order `n` for a ternary polynomial `P`:
`det (z A + x B + y C) = P(x, y, z)` (Paper Eq. `(6)`). -/
structure HomDetRep (R : Type*) [CommRing R] (P : MvPolynomial (Fin 3) R) (n : ℕ) where
  -- Matrix `A` multiplying `z`.
  matA : Matrix (Fin n) (Fin n) R
  -- Matrix `B` multiplying `x`.
  matB : Matrix (Fin n) (Fin n) R
  -- Matrix `C` multiplying `y`.
  matC : Matrix (Fin n) (Fin n) R
  -- Determinant identity `det (z A + x B + y C) = P`.
  det_eq :
    Matrix.det (Matrix.of fun i j =>
      MvPolynomial.C (matA i j) * ternZ + MvPolynomial.C (matB i j) * ternX +
        MvPolynomial.C (matC i j) * ternY) = P

/-- Predicate asserting that `P` admits a homogeneous determinantal representation of order `n`. -/
def HasHomDetRep (R : Type*) [CommRing R] (P : MvPolynomial (Fin 3) R) (n : ℕ) : Prop :=
  Nonempty (HomDetRep R P n)

/-- Every homogeneous determinantal pencil of size `n` has a homogeneous determinant of degree `n`. -/
theorem det_homPencil_isHomogeneous {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) R) :
    (Matrix.det (Matrix.of fun i j =>
      MvPolynomial.C (A i j) * ternZ + MvPolynomial.C (B i j) * ternX +
        MvPolynomial.C (C i j) * ternY)).IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 : ((σ.sign : ℤ) : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
    have hcast : ((σ.sign : ℤ) : MvPolynomial (Fin 3) R) = MvPolynomial.C ((σ.sign : ℤ) : R) := by
      simp
    rw [hcast]
    exact MvPolynomial.isHomogeneous_C (Fin 3) _
  have h2 : (∏ i : Fin n,
      (MvPolynomial.C (A (σ i) i) * ternZ + MvPolynomial.C (B (σ i) i) * ternX +
        MvPolynomial.C (C (σ i) i) * ternY)).IsHomogeneous n := by
    have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
      (fun i : Fin n =>
        MvPolynomial.C (A (σ i) i) * ternZ + MvPolynomial.C (B (σ i) i) * ternX +
          MvPolynomial.C (C (σ i) i) * ternY)
      (fun _ => 1) fun i _ =>
        ((MvPolynomial.isHomogeneous_C_mul_X (A (σ i) i) 2).add
          (MvPolynomial.isHomogeneous_C_mul_X (B (σ i) i) 0)).add
          (MvPolynomial.isHomogeneous_C_mul_X (C (σ i) i) 1)
    simpa using hprod
  simpa using h1.mul h2

/-- Bidirectional equivalence between `HasDetRep R p n` and `HasHomDetRep R (homogenize n p) n`
when `p.totalDegree ≤ n` (Paper Eq. `(6)`). -/
theorem hasDetRep_iff_hasHomDetRep {R : Type*} [CommRing R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (_hdeg : p.totalDegree ≤ n) :
    HasDetRep R p n ↔ HasHomDetRep R (homogenize n p) n := by
  constructor
  · rintro ⟨rep⟩
    obtain ⟨A, B, C, hdet⟩ := exists_biv_pencil_of_affineDetRep rep
    refine ⟨⟨A, B, C, ?_⟩⟩
    have hhom := det_homPencil_isHomogeneous A B C
    rw [← homogenize_dehomogenize hhom]
    congr 1
    change (dehomogenize (R := R)).toRingHom (Matrix.det _) = p
    rw [RingHom.map_det]
    convert hdet using 2
    ext i j
    simp [dehomogenize]
  · rintro ⟨hrep⟩
    refine ⟨mkBivAffineDetRep hrep.matA hrep.matB hrep.matC ?_⟩
    have h := congrArg (dehomogenize (R := R)).toRingHom hrep.det_eq
    rw [RingHom.map_det] at h
    have h2 : (dehomogenize (R := R)).toRingHom (homogenize n p) = p :=
      dehomogenize_homogenize n p
    rw [h2] at h
    convert h using 2
    ext i j
    simp [dehomogenize]

/-- Linear change of homogeneous variables `(x, y, z)ᵀ = T (x̃, ỹ, z̃)ᵀ` (Paper Eq. `(7)`). -/
noncomputable def homLinSubst {R : Type*} [CommSemiring R]
    (T : Matrix (Fin 3) (Fin 3) R) : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i : Fin 3 =>
    ∑ j : Fin 3, MvPolynomial.C (T i j) * MvPolynomial.X j

/-- `homLinSubst` preserves degree-`n` homogeneity. -/
theorem homLinSubst_isHomogeneous {R : Type*} [CommSemiring R] {n : ℕ}
    (T : Matrix (Fin 3) (Fin 3) R) {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous n) :
    (homLinSubst T P).IsHomogeneous n := by
  unfold homLinSubst
  have hg : ∀ i : Fin 3, (∑ j : Fin 3, MvPolynomial.C (T i j) * MvPolynomial.X j).IsHomogeneous 1 :=
    fun i => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X (T i j) j
  simpa using hP.aeval _ hg

/-- Evaluating `homLinSubst T P` at a vector `v` equals evaluating `P` at `T *ᵥ v`. -/
theorem eval_homLinSubst {R : Type*} [CommSemiring R]
    (T : Matrix (Fin 3) (Fin 3) R) (P : MvPolynomial (Fin 3) R) (v : Fin 3 → R) :
    MvPolynomial.eval v (homLinSubst T P) = MvPolynomial.eval (T *ᵥ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [homLinSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      simp [homLinSubst, Matrix.mulVec, dotProduct]

/-- `homLinSubst` of the identity matrix is the identity map. -/
theorem homLinSubst_one {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 3) R) :
    homLinSubst (1 : Matrix (Fin 3) (Fin 3) R) P = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [homLinSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, hp]
      congr 1
      simp [homLinSubst, Matrix.one_apply]

/-- Functoriality of `homLinSubst`: `homLinSubst T₂ (homLinSubst T₁ P) = homLinSubst (T₁ * T₂) P`. -/
theorem homLinSubst_comp {R : Type*} [CommSemiring R]
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) R) (P : MvPolynomial (Fin 3) R) :
    homLinSubst T₂ (homLinSubst T₁ P) = homLinSubst (T₁ * T₂) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [homLinSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      refine congrArg (homLinSubst (T₁ * T₂) p * ·) ?_
      have hX1 : homLinSubst T₁ (MvPolynomial.X i) =
          ∑ j : Fin 3, MvPolynomial.C (T₁ i j) * MvPolynomial.X j := by
        simp [homLinSubst]
      have hX2 : homLinSubst (T₁ * T₂) (MvPolynomial.X i) =
          ∑ k : Fin 3, MvPolynomial.C ((T₁ * T₂) i k) * MvPolynomial.X k := by
        simp [homLinSubst]
      rw [hX1, hX2, map_sum]
      have hterm : ∀ j : Fin 3,
          homLinSubst T₂ (MvPolynomial.C (T₁ i j) * MvPolynomial.X j) =
            ∑ k : Fin 3, MvPolynomial.C (T₁ i j) * (MvPolynomial.C (T₂ j k) * MvPolynomial.X k) := by
        intro j
        have hC : homLinSubst T₂ (MvPolynomial.C (T₁ i j)) = MvPolynomial.C (T₁ i j) := by
          simp [homLinSubst]
        have hXj : homLinSubst T₂ (MvPolynomial.X j) =
            ∑ k : Fin 3, MvPolynomial.C (T₂ j k) * MvPolynomial.X k := by
          simp [homLinSubst]
        rw [map_mul, hC, hXj, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mul_assoc]

/-- Any linear change of variables `T` transforms a `HomDetRep R P n` into a
`HomDetRep R (homLinSubst T P) n`. -/
def HomDetRep.linSubst {R : Type*} [CommRing R] {P : MvPolynomial (Fin 3) R} {n : ℕ}
    (hrep : HomDetRep R P n) (T : Matrix (Fin 3) (Fin 3) R) :
    HomDetRep R (homLinSubst T P) n where
  matA := T 2 2 • hrep.matA + T 0 2 • hrep.matB + T 1 2 • hrep.matC
  matB := T 2 0 • hrep.matA + T 0 0 • hrep.matB + T 1 0 • hrep.matC
  matC := T 2 1 • hrep.matA + T 0 1 • hrep.matB + T 1 1 • hrep.matC
  det_eq := by
    have h := congrArg (homLinSubst T).toRingHom hrep.det_eq
    rw [RingHom.map_det] at h
    convert h using 2
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_add, map_mul]
    have hC : ∀ r : R, homLinSubst T (MvPolynomial.C r) = MvPolynomial.C r := fun r => by
      simp [homLinSubst]
    have hX : ∀ a : Fin 3, homLinSubst T (MvPolynomial.X a) =
        ∑ k : Fin 3, MvPolynomial.C (T a k) * MvPolynomial.X k := fun a => by
      simp [homLinSubst]
    simp only [ternX, ternY, ternZ]
    rw [hC, hC, hC, hX 2, hX 0, hX 1]
    simp only [Fin.sum_univ_three]
    ring_nf

/-- An invertible `T ∈ GL₃(R)` transports a determinantal representation of
`pT = dehomogenize (homLinSubst T (homogenize n p))` back to `p` (Paper Section 3). -/
theorem hasDetRep_of_homLinSubst {R : Type*} [CommRing R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n)
    (T : Matrix (Fin 3) (Fin 3) R) (hT : IsUnit T.det)
    (hrep : HasDetRep R (dehomogenize (homLinSubst T (homogenize n p))) n) :
    HasDetRep R p n := by
  have hhomT : (homLinSubst T (homogenize n p)).IsHomogeneous n :=
    homLinSubst_isHomogeneous T (homogenize_isHomogeneous hdeg)
  have hdegT : (dehomogenize (homLinSubst T (homogenize n p))).totalDegree ≤ n :=
    totalDegree_dehomogenize_le hhomT
  obtain ⟨hr⟩ := (hasDetRep_iff_hasHomDetRep hdegT).mp hrep
  rw [homogenize_dehomogenize hhomT] at hr
  have hr' : HomDetRep R (homLinSubst T⁻¹ (homLinSubst T (homogenize n p))) n :=
    hr.linSubst T⁻¹
  rw [homLinSubst_comp, Matrix.mul_nonsing_inv T hT, homLinSubst_one] at hr'
  exact (hasDetRep_iff_hasHomDetRep hdeg).mpr ⟨hr'⟩

/-! ## Section 3: Inline Elementary Proof of Theorem 1 (Generic Separable Line Theorem) -/

/-- The `R`-algebra homomorphism sending `P(x, y, z)` to `P(X, 1, 0) : R[X]` (Paper Eq. `(8)`). -/
noncomputable def lineAtInfPoly {R : Type*} [CommSemiring R] :
    MvPolynomial (Fin 3) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => Polynomial.X
    | ⟨1, _⟩ => (1 : Polynomial R)
    | ⟨2, _⟩ => (0 : Polynomial R))

/-- Evaluating `lineAtInfPoly P` at `ξ` equals `MvPolynomial.eval ![ξ, 1, 0] P`. -/
theorem eval_lineAtInfPoly {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin 3) R) (ξ : R) :
    (lineAtInfPoly P).eval ξ = MvPolynomial.eval ![ξ, 1, 0] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [lineAtInfPoly]
  | add p q hp hq =>
      rw [map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      congr 1
      fin_cases i <;> simp [lineAtInfPoly]

/-- Explicit coefficient formula for `lineAtInfPoly (homogenize n p)`. -/
theorem lineAtInfPoly_homogenize {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) :
    lineAtInfPoly (homogenize n p) =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (bivCoeff p i (n - i)) * Polynomial.X ^ i := by
  rw [homogenize_eq_double_sum hdeg, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_sum, Finset.sum_eq_single (n - i)]
  · have h0 : n - i - (n - i) = 0 := Nat.sub_self _
    rw [h0, pow_zero, mul_one]
    simp [lineAtInfPoly]
  · intro j hj hjne
    have hj' : j < n + 1 - i := Finset.mem_range.mp hj
    have hpos : 0 < n - i - j := by omega
    simp [lineAtInfPoly, zero_pow (Nat.pos_iff_ne_zero.mp hpos)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- The `i`-th coefficient of `lineAtInfPoly (homogenize n p)` is `bivCoeff p i (n - i)` for
`i ≤ n` and `0` for `i > n`. -/
theorem coeff_lineAtInfPoly_homogenize {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) (i : ℕ) :
    (lineAtInfPoly (homogenize n p)).coeff i = if i ≤ n then bivCoeff p i (n - i) else 0 := by
  rw [lineAtInfPoly_homogenize hdeg, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    rw [ite_eq_right (by omega)]

/-- If `p.totalDegree ≤ n` and `bivCoeff p n 0 ≠ 0`, then `lineAtInfPoly (homogenize n p)` has
`natDegree = n`. -/
theorem natDegree_lineAtInfPoly_homogenize {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hdeg : p.totalDegree ≤ n) (hlead : bivCoeff p n 0 ≠ 0) :
    (lineAtInfPoly (homogenize n p)).natDegree = n := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_lineAtInfPoly_homogenize hdeg, ite_eq_right (by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_lineAtInfPoly_homogenize hdeg, ite_eq_left le_rfl, Nat.sub_self]
    exact hlead

/-- Over an integral domain, every factor of a nonzero homogeneous polynomial is homogeneous. -/
theorem isHomogeneous_of_mul_isHomogeneous {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} {A B : MvPolynomial σ R} {n : ℕ}
    (hAB : (A * B).IsHomogeneous n) (hA : A ≠ 0) (hB : B ≠ 0) :
    A.IsHomogeneous A.totalDegree := by
  classical
  have hAn : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA
  have hBn : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB
  let degFun : (σ →₀ ℕ) → ℕ := fun m => m.sum fun _ e => e
  let amin := A.support.inf' hAn degFun
  let bmin := B.support.inf' hBn degFun
  let amax := A.totalDegree
  let bmax := B.totalDegree
  have hA_min_le : ∀ s ∈ A.support, amin ≤ s.degree := fun s hs => Finset.inf'_le degFun hs
  have hB_min_le : ∀ s ∈ B.support, bmin ≤ s.degree := fun s hs => Finset.inf'_le degFun hs
  have hA_le_max : ∀ s ∈ A.support, s.degree ≤ amax := fun s hs => Finset.le_sup (f := degFun) hs
  have hB_le_max : ∀ s ∈ B.support, s.degree ≤ bmax := fun s hs => Finset.le_sup (f := degFun) hs
  have hcomp_min : MvPolynomial.homogeneousComponent (amin + bmin) (A * B) =
      MvPolynomial.homogeneousComponent amin A * MvPolynomial.homogeneousComponent bmin B := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : d.degree = amin + bmin
    · rw [ite_eq_left hd, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [Finset.mem_antidiagonal] at hxy
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : xy.1 ∈ A.support
      · by_cases h2 : xy.2 ∈ B.support
        · have ha := hA_min_le xy.1 h1
          have hb := hB_min_le xy.2 h2
          have hsum : xy.1.degree + xy.2.degree = amin + bmin := by
            rw [← map_add, hxy, hd]
          have ha' : xy.1.degree = amin := by omega
          have hb' : xy.2.degree = bmin := by omega
          simp [ha', hb']
        · have hb0 := MvPolynomial.notMem_support_iff.mp h2
          simp [hb0]
      · have ha0 := MvPolynomial.notMem_support_iff.mp h1
        simp [ha0]
    · rw [ite_eq_right hd]
      symm
      exact ((MvPolynomial.homogeneousComponent_isHomogeneous amin A).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous bmin B)).coeff_eq_zero hd
  have hcomp_max : MvPolynomial.homogeneousComponent (amax + bmax) (A * B) =
      MvPolynomial.homogeneousComponent amax A * MvPolynomial.homogeneousComponent bmax B := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : d.degree = amax + bmax
    · rw [ite_eq_left hd, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [Finset.mem_antidiagonal] at hxy
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : xy.1 ∈ A.support
      · by_cases h2 : xy.2 ∈ B.support
        · have ha := hA_le_max xy.1 h1
          have hb := hB_le_max xy.2 h2
          have hsum : xy.1.degree + xy.2.degree = amax + bmax := by
            rw [← map_add, hxy, hd]
          have ha' : xy.1.degree = amax := by omega
          have hb' : xy.2.degree = bmax := by omega
          simp [ha', hb']
        · have hb0 := MvPolynomial.notMem_support_iff.mp h2
          simp [hb0]
      · have ha0 := MvPolynomial.notMem_support_iff.mp h1
        simp [ha0]
    · rw [ite_eq_right hd]
      symm
      exact ((MvPolynomial.homogeneousComponent_isHomogeneous amax A).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous bmax B)).coeff_eq_zero hd
  have hne_comp : ∀ (P : MvPolynomial σ R) (k : ℕ),
      (∃ s ∈ P.support, s.degree = k) → MvPolynomial.homogeneousComponent k P ≠ 0 := by
    rintro P k ⟨s, hs, hsk⟩ h0
    have hc : (MvPolynomial.homogeneousComponent k P).coeff s = (0 : MvPolynomial σ R).coeff s :=
      congrArg (fun f => f.coeff s) h0
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsk] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hAmin_ne : MvPolynomial.homogeneousComponent amin A ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_inf' hAn degFun
    exact hne_comp A amin ⟨s, hs, hsm.symm⟩
  have hBmin_ne : MvPolynomial.homogeneousComponent bmin B ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_inf' hBn degFun
    exact hne_comp B bmin ⟨s, hs, hsm.symm⟩
  have hAmax_ne : MvPolynomial.homogeneousComponent amax A ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup' hAn degFun
    have hsup : amax = A.support.sup' hAn degFun := by
      simp [amax, MvPolynomial.totalDegree, Finset.sup'_eq_sup, degFun]
    exact hne_comp A amax ⟨s, hs, hsm.symm.trans hsup.symm⟩
  have hBmax_ne : MvPolynomial.homogeneousComponent bmax B ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup' hBn degFun
    have hsup : bmax = B.support.sup' hBn degFun := by
      simp [bmax, MvPolynomial.totalDegree, Finset.sup'_eq_sup, degFun]
    exact hne_comp B bmax ⟨s, hs, hsm.symm.trans hsup.symm⟩
  have hmin_eq : amin + bmin = n := by
    by_contra hne
    have h0 : MvPolynomial.homogeneousComponent (amin + bmin) (A * B) = 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hd
      · exact hAB.coeff_eq_zero (by omega)
      · rfl
    rw [hcomp_min] at h0
    exact mul_ne_zero hAmin_ne hBmin_ne h0
  have hmax_eq : amax + bmax = n := by
    by_contra hne
    have h0 : MvPolynomial.homogeneousComponent (amax + bmax) (A * B) = 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hd
      · exact hAB.coeff_eq_zero (by omega)
      · rfl
    rw [hcomp_max] at h0
    exact mul_ne_zero hAmax_ne hBmax_ne h0
  have hamin_le : amin ≤ amax := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_inf' hAn degFun
    exact hsm.trans_le (hA_le_max s hs)
  have hbmin_le : bmin ≤ bmax := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_inf' hBn degFun
    exact hsm.trans_le (hB_le_max s hs)
  have haeq : amin = amax := by omega
  intro s hs
  have h1 := hA_min_le s (MvPolynomial.mem_support_iff.mpr hs)
  have h2 := hA_le_max s (MvPolynomial.mem_support_iff.mpr hs)
  have hdeg_eq : s.degree = amax := le_antisymm h2 (haeq ▸ h1)
  rw [weight_one_eq_degree]
  exact hdeg_eq

/-- Over an integral domain, the total degree of a product of nonzero multivariate polynomials
equals the sum of their total degrees. -/
theorem totalDegree_mul_eq_add {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    {A B : MvPolynomial σ R} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul A B)
  have hAn : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA
  have hBn : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB
  let degFun : (σ →₀ ℕ) → ℕ := fun m => m.sum fun _ e => e
  let amax := A.totalDegree
  let bmax := B.totalDegree
  have hA_le : ∀ s ∈ A.support, s.degree ≤ amax := fun s hs => Finset.le_sup (f := degFun) hs
  have hB_le : ∀ s ∈ B.support, s.degree ≤ bmax := fun s hs => Finset.le_sup (f := degFun) hs
  have hcomp : MvPolynomial.homogeneousComponent (amax + bmax) (A * B) =
      MvPolynomial.homogeneousComponent amax A * MvPolynomial.homogeneousComponent bmax B := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : d.degree = amax + bmax
    · rw [ite_eq_left hd, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [Finset.mem_antidiagonal] at hxy
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases h1 : xy.1 ∈ A.support
      · by_cases h2 : xy.2 ∈ B.support
        · have ha := hA_le xy.1 h1
          have hb := hB_le xy.2 h2
          have hsum : xy.1.degree + xy.2.degree = amax + bmax := by
            rw [← map_add, hxy, hd]
          have ha' : xy.1.degree = amax := by omega
          have hb' : xy.2.degree = bmax := by omega
          simp [ha', hb']
        · simp [MvPolynomial.notMem_support_iff.mp h2]
      · simp [MvPolynomial.notMem_support_iff.mp h1]
    · rw [ite_eq_right hd]
      symm
      exact ((MvPolynomial.homogeneousComponent_isHomogeneous amax A).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous bmax B)).coeff_eq_zero hd
  have hAmax_ne : MvPolynomial.homogeneousComponent amax A ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup' hAn degFun
    intro h0
    have hc : (MvPolynomial.homogeneousComponent amax A).coeff s =
        (0 : MvPolynomial σ R).coeff s := congrArg (fun f => f.coeff s) h0
    have hsd : s.degree = amax := by
      have hsup : amax = A.support.sup' hAn degFun := by
        simp [amax, MvPolynomial.totalDegree, Finset.sup'_eq_sup, degFun]
      exact hsm.symm.trans hsup.symm
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsd] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hBmax_ne : MvPolynomial.homogeneousComponent bmax B ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup' hBn degFun
    intro h0
    have hc : (MvPolynomial.homogeneousComponent bmax B).coeff s =
        (0 : MvPolynomial σ R).coeff s := congrArg (fun f => f.coeff s) h0
    have hsd : s.degree = bmax := by
      have hsup : bmax = B.support.sup' hBn degFun := by
        simp [bmax, MvPolynomial.totalDegree, Finset.sup'_eq_sup, degFun]
      exact hsm.symm.trans hsup.symm
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hsd] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hAB_ne : MvPolynomial.homogeneousComponent (amax + bmax) (A * B) ≠ 0 := by
    rw [hcomp]; exact mul_ne_zero hAmax_ne hBmax_ne
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hAB_ne
  have hcd := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_homogeneousComponent] at hcd
  split_ifs at hcd with hdd
  · have hmem : d ∈ (A * B).support := MvPolynomial.mem_support_iff.mpr hcd
    have hle : d.degree ≤ (A * B).totalDegree := Finset.le_sup (f := degFun) hmem
    rwa [hdd] at hle
  · exact absurd rfl hcd

/-- Over a field `K`, a multivariate polynomial is a unit iff it is a nonzero constant. -/
theorem isUnit_mvPoly_iff {K : Type*} [Field K] {σ : Type*} (p : MvPolynomial σ K) :
    IsUnit p ↔ p ≠ 0 ∧ p.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hqne : q ≠ 0 := by
      rintro rfl; simp at hq
    have hsum := totalDegree_mul_eq_add hu.ne_zero hqne
    rw [hq, MvPolynomial.totalDegree_one] at hsum
    omega
  · rintro ⟨hp0, hdeg0⟩
    have hC : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hz; apply hp0; rw [hC, hz, map_zero]
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- Over a field `K`, if `p : MvPolynomial (Fin 2) K` is square-free with
`p.totalDegree ≤ n` and `bivCoeff p n 0 ≠ 0`, then `homogenize n p` is square-free. -/
theorem squarefree_homogenize_of_squarefree {K : Type*} [Field K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hdeg : p.totalDegree ≤ n) (hlead : bivCoeff p n 0 ≠ 0)
    (hsq : Squarefree p) : Squarefree (homogenize n p) := by
  intro Q ⟨S, hQS⟩
  have hPne : homogenize n p ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
    rw [eval_homogenize_one_zero_zero hdeg, map_zero] at this
    exact hlead this
  have hQne : Q ≠ 0 := by
    rintro rfl; simp at hQS; exact hPne hQS
  have hQSne : Q * S ≠ 0 := by
    intro h0; rw [mul_assoc, h0, mul_zero] at hQS; exact hPne hQS
  have hQhom : Q.IsHomogeneous Q.totalDegree := by
    have hP := homogenize_isHomogeneous hdeg
    rw [hQS, mul_assoc] at hP
    exact isHomogeneous_of_mul_isHomogeneous hP hQne hQSne
  have hdehom : p = dehomogenize Q * dehomogenize Q * dehomogenize S := by
    have := congrArg (dehomogenize (R := K)) hQS
    rw [dehomogenize_homogenize, map_mul, map_mul] at this
    exact this
  have hunit : IsUnit (dehomogenize Q) := hsq (dehomogenize Q) ⟨dehomogenize S, hdehom⟩
  have ⟨hdehom_ne, hdehom_deg⟩ := (isUnit_mvPoly_iff _).mp hunit
  set c : K := (dehomogenize Q).coeff 0
  have hc : dehomogenize Q = MvPolynomial.C c :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdehom_deg
  have hc0 : c ≠ 0 := by
    intro hz; apply hdehom_ne; rw [hc, hz, map_zero]
  have hQeq : Q = MvPolynomial.C c * ternZ ^ Q.totalDegree := by
    have hZhom : (MvPolynomial.C c * ternZ ^ Q.totalDegree).IsHomogeneous Q.totalDegree :=
      MvPolynomial.isHomogeneous_C_mul_X_pow c 2 Q.totalDegree
    conv_lhs => rw [← homogenize_dehomogenize hQhom]
    conv_rhs => rw [← homogenize_dehomogenize hZhom]
    congr 1
    rw [hc]
    simp [dehomogenize]
  have hQeval : MvPolynomial.eval ![1, 0, 0] Q ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval ![1, 0, 0]) hQS
    rw [eval_homogenize_one_zero_zero hdeg, map_mul, map_mul, h0, zero_mul, zero_mul] at this
    exact hlead this
  have hd0 : Q.totalDegree = 0 := by
    by_contra hdne
    rw [hQeq, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_pow hdne, mul_zero] at hQeval
    exact hQeval rfl
  rw [hQeq, hd0, pow_zero, mul_one]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- Clearing denominators for a polynomial over `FractionRing R`. -/
theorem clear_denom_poly {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (d : R) (q : Polynomial R), d ≠ 0 ∧
      Polynomial.C (algebraMap R (FractionRing R) d) * p =
        q.map (algebraMap R (FractionRing R)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d₁, q₁, hd₁, h₁⟩ := ih₁
      obtain ⟨d₂, q₂, hd₂, h₂⟩ := ih₂
      refine ⟨d₁ * d₂, Polynomial.C d₂ * q₁ + Polynomial.C d₁ * q₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [map_mul, Polynomial.C_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_C, mul_add]
      calc Polynomial.C (algebraMap R (FractionRing R) d₁) *
              Polynomial.C (algebraMap R (FractionRing R) d₂) * p₁ +
            Polynomial.C (algebraMap R (FractionRing R) d₁) *
              Polynomial.C (algebraMap R (FractionRing R) d₂) * p₂
          = Polynomial.C (algebraMap R (FractionRing R) d₂) *
              (Polynomial.C (algebraMap R (FractionRing R) d₁) * p₁) +
            Polynomial.C (algebraMap R (FractionRing R) d₁) *
              (Polynomial.C (algebraMap R (FractionRing R) d₂) * p₂) := by ring
        _ = Polynomial.C (algebraMap R (FractionRing R) d₂) *
              q₁.map (algebraMap R (FractionRing R)) +
            Polynomial.C (algebraMap R (FractionRing R) d₁) *
              q₂.map (algebraMap R (FractionRing R)) := by rw [h₁, h₂]
  | monomial n x =>
      obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) x
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      refine ⟨d, Polynomial.monomial n a, hd0, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      have hdinj : algebraMap R (FractionRing R) d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hd0
      exact mul_div_cancel₀ _ hdinj

/-- Over a UFD `R`, every nonzero polynomial `g` over `FractionRing R` is a nonzero scalar
multiple of a primitive polynomial over `R`. -/
theorem exists_primitive_of_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {g : Polynomial (FractionRing R)} (hg : g ≠ 0) :
    ∃ (c : FractionRing R) (g₀ : Polynomial R), c ≠ 0 ∧ g₀.IsPrimitive ∧
      g = Polynomial.C c * g₀.map (algebraMap R (FractionRing R)) := by
  classical
  let _ : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  obtain ⟨d, q, hd0, hq⟩ := clear_denom_poly g
  have hdi : algebraMap R (FractionRing R) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hd0
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq
    have hcg : Polynomial.C (algebraMap R (FractionRing R) d) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hdi
    exact mul_ne_zero hcg hg hq
  have hprim : q.primPart.IsPrimitive := Polynomial.isPrimitive_primPart q
  have hcont0 : q.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hq0
  have hci : algebraMap R (FractionRing R) q.content ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hcont0
  refine ⟨algebraMap R (FractionRing R) q.content / algebraMap R (FractionRing R) d,
    q.primPart, div_ne_zero hci hdi, hprim, ?_⟩
  have hqeq : q = Polynomial.C q.content * q.primPart :=
    Polynomial.eq_C_content_mul_primPart q
  have hmap : q.map (algebraMap R (FractionRing R)) =
      Polynomial.C (algebraMap R (FractionRing R) q.content) *
        q.primPart.map (algebraMap R (FractionRing R)) := by
    conv_lhs => rw [hqeq]
    simp
  rw [hmap] at hq
  have hinv := congrArg (fun x => Polynomial.C (algebraMap R (FractionRing R) d)⁻¹ * x) hq
  simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hdi, map_one, one_mul] at hinv
  rw [hinv, div_eq_inv_mul, Polynomial.C_mul, mul_assoc]

/-- Gauss's lemma transfer of square-freeness: over a UFD `R`, if `f : R[X]` is square-free, then
`f.map (algebraMap R (FractionRing R))` is square-free over `FractionRing R`. -/
theorem squarefree_map_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f : Polynomial R} (hf : Squarefree f) :
    Squarefree (f.map (algebraMap R (FractionRing R))) := by
  let _ : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  intro g ⟨s, hgs⟩
  have hne : g ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hgs
    have hf0 : f = 0 :=
      (Polynomial.map_eq_zero_iff (IsFractionRing.injective R (FractionRing R))).mp hgs
    exact hf.ne_zero hf0
  obtain ⟨c, g₀, hc0, hprim, rfl⟩ := exists_primitive_of_fractionRing hne
  have hdvd : (g₀ * g₀).map (algebraMap R (FractionRing R)) ∣
      f.map (algebraMap R (FractionRing R)) := by
    refine ⟨Polynomial.C (c * c) * s, ?_⟩
    rw [hgs, Polynomial.map_mul]
    simp only [Polynomial.C_mul]
    ring
  have hprim2 : (g₀ * g₀).IsPrimitive := hprim.mul hprim
  have hdvdR : g₀ * g₀ ∣ f :=
    hprim2.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing R) hdvd
  have hu : IsUnit g₀ := hf g₀ hdvdR
  exact (isUnit_iff_ne_zero.mpr hc0 |>.map Polynomial.C).mul
    (hu.map (Polynomial.mapRingHom (algebraMap R (FractionRing R))))

/-- Specialization-to-generic separability lift: over a UFD `S`, if a specialization `G.map ev`
to a field `K` preserves the leading coefficient and is separable, then `G.map ι` is separable
over `FractionRing S`. -/
theorem separable_map_fractionRing_of_eval {S K : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] [Field K]
    (G : Polynomial S) (ev : S →+* K)
    (hlead : ev G.leadingCoeff ≠ 0) (hsep : (G.map ev).Separable) :
    (G.map (algebraMap S (FractionRing S))).Separable := by
  classical
  let _ : NormalizedGCDMonoid S := Classical.arbitrary (NormalizedGCDMonoid S)
  let ι := algebraMap S (FractionRing S)
  let G_F := G.map ι
  have hGne : G ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero, map_zero] at hlead; exact hlead rfl
  have hGFne : G_F ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective S (FractionRing S))).mpr hGne
  rw [Polynomial.separable_def]
  by_contra hnc
  let D := EuclideanDomain.gcd G_F (Polynomial.derivative G_F)
  have hD1 : D ∣ G_F := EuclideanDomain.gcd_dvd_left _ _
  have hD2 : D ∣ Polynomial.derivative G_F := EuclideanDomain.gcd_dvd_right _ _
  have hDne : D ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hD1; exact hGFne hD1
  have hDnu : ¬ IsUnit D := by
    intro hu
    apply hnc
    obtain ⟨u, huD⟩ := hu
    refine ⟨((u⁻¹ : (Polynomial (FractionRing S))ˣ) : Polynomial (FractionRing S)) *
        EuclideanDomain.gcdA G_F (Polynomial.derivative G_F),
      ((u⁻¹ : (Polynomial (FractionRing S))ˣ) : Polynomial (FractionRing S)) *
        EuclideanDomain.gcdB G_F (Polynomial.derivative G_F), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab G_F (Polynomial.derivative G_F)
    calc ((u⁻¹ : (Polynomial (FractionRing S))ˣ) : Polynomial (FractionRing S)) *
            EuclideanDomain.gcdA G_F (Polynomial.derivative G_F) * G_F +
          ((u⁻¹ : (Polynomial (FractionRing S))ˣ) : Polynomial (FractionRing S)) *
            EuclideanDomain.gcdB G_F (Polynomial.derivative G_F) * Polynomial.derivative G_F
        = ((u⁻¹ : (Polynomial (FractionRing S))ˣ) : Polynomial (FractionRing S)) *
            (G_F * EuclideanDomain.gcdA G_F (Polynomial.derivative G_F) +
              Polynomial.derivative G_F *
                EuclideanDomain.gcdB G_F (Polynomial.derivative G_F)) := by ring
      _ = ((u⁻¹ : (Polynomial (FractionRing S))ˣ) : Polynomial (FractionRing S)) * D := by
            rw [← hbez]
      _ = 1 := by rw [← huD]; simp
  obtain ⟨c, D₀, hc0, hprim, hDeq⟩ := exists_primitive_of_fractionRing hDne
  have hD0_deg : 1 ≤ D₀.natDegree := by
    by_contra hlt
    have h0 : D₀.natDegree = 0 := by omega
    have hD0ne : D₀ ≠ 0 := hprim.ne_zero
    have hD0eq : D₀ = Polynomial.C (D₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hcoeff0 : D₀.coeff 0 ≠ 0 := by
      intro hz; apply hD0ne; rw [hD0eq, hz, map_zero]
    have hmapu : IsUnit (D₀.map ι) := by
      rw [hD0eq, Polynomial.map_C]
      exact (isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff ι (IsFractionRing.injective S (FractionRing S))).mpr hcoeff0)).map
        Polynomial.C
    exact hDnu (hDeq ▸ ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C).mul hmapu)
  have hD0_dvd_G : D₀ ∣ G := by
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing S)
    obtain ⟨q, hq⟩ := hD1
    refine ⟨Polynomial.C c * q, ?_⟩
    change G_F = D₀.map ι * (Polynomial.C c * q)
    rw [hq, hDeq]; ring
  have hD0_dvd_Gp : D₀ ∣ Polynomial.derivative G := by
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing S)
    obtain ⟨q, hq⟩ := hD2
    refine ⟨Polynomial.C c * q, ?_⟩
    have hdm : (Polynomial.derivative G).map ι = Polynomial.derivative G_F :=
      (Polynomial.derivative_map (p := G) (f := ι)).symm
    change (Polynomial.derivative G).map ι = D₀.map ι * (Polynomial.C c * q)
    rw [hdm, hq, hDeq]; ring
  obtain ⟨Q, hQ⟩ := hD0_dvd_G
  have hlc : ev D₀.leadingCoeff ≠ 0 := by
    intro hz
    apply hlead
    rw [hQ, Polynomial.leadingCoeff_mul, map_mul, hz, zero_mul]
  have hdvd1 : D₀.map ev ∣ G.map ev := Polynomial.map_dvd ev ⟨Q, hQ⟩
  have hdvd2 : D₀.map ev ∣ Polynomial.derivative (G.map ev) := by
    rw [Polynomial.derivative_map]
    exact Polynomial.map_dvd ev hD0_dvd_Gp
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' (G.map ev)).mp hsep
  have hdvd_one : D₀.map ev ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hdvd1 a) (dvd_mul_of_dvd_right hdvd2 b)
  have hu : IsUnit (D₀.map ev) := isUnit_of_dvd_one hdvd_one
  have hdeg0 : (D₀.map ev).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hdeg_pos : 1 ≤ (D₀.map ev).natDegree := by
    have hcoeff : (D₀.map ev).coeff D₀.natDegree ≠ 0 := by
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
      exact hlc
    have hle := Polynomial.le_natDegree_of_ne_zero hcoeff
    omega
  omega

/-- Over an infinite integral domain `K`, any nonzero multivariate polynomial has a non-root. -/
theorem exists_eval_ne_zero {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {σ : Type*} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ v : σ → K, MvPolynomial.eval v p ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hp
  exact MvPolynomial.funext fun v => by rw [hall v, map_zero]

/-- An invertible affine substitution `t ↦ c₁ t + c₀` (`c₁ ≠ 0`) preserves separability. -/
theorem separable_comp_linear {K : Type*} [Field K] {f : Polynomial K} (hf : f.Separable)
    {c₁ c₀ : K} (hc₁ : c₁ ≠ 0) :
    (f.comp (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)).Separable := by
  rw [Polynomial.separable_def'] at hf ⊢
  obtain ⟨a, b, hab⟩ := hf
  let L : Polynomial K := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hderivL : Polynomial.derivative L = Polynomial.C c₁ := by
    simp [L, Polynomial.derivative_add, Polynomial.derivative_mul]
  have hcomp_deriv : Polynomial.derivative (f.comp L) =
      (Polynomial.derivative f).comp L * Polynomial.C c₁ := by
    rw [Polynomial.derivative_comp, hderivL, mul_comm]
  refine ⟨a.comp L, Polynomial.C c₁⁻¹ * b.comp L, ?_⟩
  rw [hcomp_deriv]
  calc a.comp L * f.comp L + Polynomial.C c₁⁻¹ * b.comp L *
          ((Polynomial.derivative f).comp L * Polynomial.C c₁)
      = a.comp L * f.comp L +
          (Polynomial.C c₁⁻¹ * Polynomial.C c₁) * (b.comp L * (Polynomial.derivative f).comp L) := by
          ring
    _ = a.comp L * f.comp L + b.comp L * (Polynomial.derivative f).comp L := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]
    _ = (a * f + b * Polynomial.derivative f).comp L := by
          simp [Polynomial.add_comp, Polynomial.mul_comp]
    _ = 1 := by rw [hab, Polynomial.one_comp]

/-- An invertible affine substitution `t ↦ c₁ t + c₀` (`c₁ ≠ 0`) preserves `natDegree`. -/
theorem natDegree_comp_linear {K : Type*} [Field K] (f : Polynomial K)
    {c₁ c₀ : K} (hc₁ : c₁ ≠ 0) :
    (f.comp (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)).natDegree = f.natDegree := by
  rw [Polynomial.natDegree_comp]
  have hdegL : (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀).natDegree = 1 := by
    have h1 : (Polynomial.C c₁ * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hc₁, Polynomial.natDegree_X]
    have h2 : (Polynomial.C c₀).natDegree < (Polynomial.C c₁ * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  rw [hdegL, mul_one]

/-- Step 1 of Theorem 1: over an infinite field `K`, for any square-free bivariate polynomial `p`
of degree `n ≥ 1`, there exists `T₀ ∈ GL₃(K)` (either `1` or `!![a, 1, 0; 1, 0, 0; 0, 0, 1]` with
`a ≠ 0`) such that `p₀ = dehomogenize (homLinSubst T₀ (homogenize n p))` is square-free of degree
`n` and satisfies `bivCoeff p₀ n 0 ≠ 0`. -/
theorem exists_gl3_leading_x_ne_zero {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hn : 1 ≤ n) (hdeg : p.totalDegree = n) (hsq : Squarefree p) :
    ∃ (T₀ : Matrix (Fin 3) (Fin 3) K), IsUnit T₀.det ∧
      (T₀ = 1 ∨ ∃ a : K, a ≠ 0 ∧ T₀ = !![a, 1, 0; 1, 0, 0; 0, 0, 1]) ∧
      let p₀ := dehomogenize (homLinSubst T₀ (homogenize n p))
      p₀.totalDegree = n ∧ Squarefree p₀ ∧ bivCoeff p₀ n 0 ≠ 0 := by
  classical
  by_cases hlead : bivCoeff p n 0 ≠ 0
  · refine ⟨1, by simp, Or.inl rfl, ?_⟩
    simp only [homLinSubst_one, dehomogenize_homogenize]
    exact ⟨hdeg, hsq, hlead⟩
  · push Not at hlead
    have hline_ne : lineAtInfPoly (homogenize n p) ≠ 0 := by
      intro h0
      have hall : ∀ i ≤ n, bivCoeff p i (n - i) = 0 := by
        intro i hi
        have := congrArg (fun f : Polynomial K => f.coeff i) h0
        rw [coeff_lineAtInfPoly_homogenize hdeg.le, ite_eq_left hi, Polynomial.coeff_zero] at this
        exact this
      have hle : p.totalDegree ≤ n - 1 := by
        refine Finset.sup_le fun m hm => ?_
        have hmne : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        have hle_n : m 0 + m 1 ≤ n := by
          have h1 : m.sum (fun _ e => e) ≤ p.totalDegree :=
            Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
          rw [eq_bivExp m, bivExp_sum] at h1
          omega
        have hne_n : m 0 + m 1 ≠ n := by
          intro heq
          apply hmne
          have h1 : m 1 = n - m 0 := by omega
          rw [eq_bivExp m, h1]
          exact hall (m 0) (by omega)
        rw [eq_bivExp m, bivExp_sum]
        omega
      omega
    have hXline_ne : Polynomial.X * lineAtInfPoly (homogenize n p) ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero hline_ne
    obtain ⟨a, haX⟩ : ∃ a : K, (Polynomial.X * lineAtInfPoly (homogenize n p)).eval a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinf : Set.Infinite {a : K |
          (Polynomial.X * lineAtInfPoly (homogenize n p)).eval a = 0} := by
        rw [Set.eq_univ_iff_forall.mpr hall]
        exact Set.infinite_univ
      have hfin : {a : K |
          (Polynomial.X * lineAtInfPoly (homogenize n p)).eval a = 0}.Finite :=
        (Polynomial.X * lineAtInfPoly (homogenize n p)).roots.toFinset.finite_toSet.subset
          fun x hx => by simpa [Polynomial.mem_roots hXline_ne] using hx
      exact hinf hfin
    rw [Polynomial.eval_mul, Polynomial.eval_X] at haX
    have ha0 : a ≠ 0 := left_ne_zero_of_mul haX
    have ha : (lineAtInfPoly (homogenize n p)).eval a ≠ 0 := right_ne_zero_of_mul haX
    let T₀ : Matrix (Fin 3) (Fin 3) K := !![a, 1, 0; 1, 0, 0; 0, 0, 1]
    have hdet : T₀.det = -1 := by simp [T₀, Matrix.det_fin_three]
    have hunit : IsUnit T₀.det := by rw [hdet]; exact isUnit_one.neg
    refine ⟨T₀, hunit, Or.inr ⟨a, ha0, rfl⟩, ?_⟩
    set p₀ := dehomogenize (homLinSubst T₀ (homogenize n p))
    let φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![MvPolynomial.C a * bivX + bivY, bivX]
    let ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![bivY, bivX - MvPolynomial.C a * bivY]
    have hp₀_eq : p₀ = φ p := by
      have h_on_hom : ∀ P : MvPolynomial (Fin 3) K,
          dehomogenize (homLinSubst T₀ P) = φ (dehomogenize P) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C c => simp [homLinSubst, φ]
        | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X P₁ i ih =>
            rw [map_mul, map_mul, map_mul, map_mul, ih]
            congr 1
            fin_cases i <;>
              simp [T₀, homLinSubst, dehomogenize, φ, Fin.sum_univ_three]
      rw [show p₀ = dehomogenize (homLinSubst T₀ (homogenize n p)) from rfl,
        h_on_hom, dehomogenize_homogenize]
    have hψφ : ∀ q : MvPolynomial (Fin 2) K, ψ (φ q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [φ, ψ]
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X q₁ i ih =>
          rw [map_mul, map_mul, ih]; congr 1
          fin_cases i <;> simp [φ, ψ]
    have hφψ : ∀ q : MvPolynomial (Fin 2) K, φ (ψ q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [φ, ψ]
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X q₁ i ih =>
          rw [map_mul, map_mul, ih]; congr 1
          fin_cases i <;> simp [φ, ψ]
    let e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
      AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hφψ) (AlgHom.ext hψφ)
    have hsq₀ : Squarefree p₀ := by
      rw [hp₀_eq]
      intro r ⟨s, hrs⟩
      have hinv := congrArg e.symm hrs
      simp only [map_mul] at hinv
      have hp_eq : e.symm (φ p) = p := hψφ p
      rw [hp_eq] at hinv
      have hu := hsq (e.symm r) ⟨e.symm s, hinv⟩
      have hr_eq : r = e (e.symm r) := (e.apply_symm_apply r).symm
      rw [hr_eq]
      exact hu.map e.toRingHom
    have hhom₀ : (homLinSubst T₀ (homogenize n p)).IsHomogeneous n :=
      homLinSubst_isHomogeneous T₀ (homogenize_isHomogeneous hdeg.le)
    have hdeg_le : p₀.totalDegree ≤ n := totalDegree_dehomogenize_le hhom₀
    have hlead₀ : bivCoeff p₀ n 0 ≠ 0 := by
      rw [← eval_homogenize_one_zero_zero hdeg_le, homogenize_dehomogenize hhom₀,
        eval_homLinSubst]
      have hvec : T₀ *ᵥ ![1, 0, 0] = ![a, 1, 0] := by
        ext i; fin_cases i <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec, ← eval_lineAtInfPoly]
      exact ha
    have hdeg_eq : p₀.totalDegree = n := by
      apply le_antisymm hdeg_le
      by_contra hlt
      exact hlead₀ (bivCoeff_eq_zero_of_totalDegree_lt (by omega))
    exact ⟨hdeg_eq, hsq₀, hlead₀⟩

/-- `R`-algebra homomorphism restricting a ternary homogeneous polynomial `P` to the projective
line `α x + β y + γ z = 0` via `t ↦ (β t, -α t - γ, β)`. Note `α (β t) + β (-α t - γ) + γ β = 0`
identically, and the `t^n` coefficient is `P(β, -α, 0)`. -/
noncomputable def restrictToProjLine {R : Type*} [CommRing R] (α β γ : R) :
    MvPolynomial (Fin 3) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => Polynomial.C β * Polynomial.X
    | ⟨1, _⟩ => -(Polynomial.C α * Polynomial.X + Polynomial.C γ)
    | ⟨2, _⟩ => Polynomial.C β)

/-- Key Gauss-Lemma + Bézout step of Theorem 1: over any field `K` of characteristic `0`, if
`p : MvPolynomial (Fin 2) K` is square-free with `p.totalDegree = n ≥ 1`, then there exists
`T = T₀ * T₁ ∈ GL₃(K)` (with `T₀` and `T₁` in explicit normal form) such that
`pT = dehomogenize (homLinSubst T (homogenize n p))` satisfies `pT.totalDegree = n`,
`bivCoeff pT n 0 ≠ 0`, and `lineAtInfPoly (homogenize n pT)` is separable of degree `n`. -/
theorem exists_gl3_separable_line_normal_form {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {p : MvPolynomial (Fin 2) K} (hn : 1 ≤ n) (hdeg : p.totalDegree = n)
    (hsq : Squarefree p) :
    ∃ (T₀ : Matrix (Fin 3) (Fin 3) K) (y₀ z₀ : K),
      IsUnit T₀.det ∧ y₀ ≠ 0 ∧ z₀ ≠ 0 ∧
      (T₀ = 1 ∨ ∃ a : K, a ≠ 0 ∧ T₀ = !![a, 1, 0; 1, 0, 0; 0, 0, 1]) ∧
      let T₁ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, y₀, 0; 0, z₀, 1]
      let pT := dehomogenize (homLinSubst (T₀ * T₁) (homogenize n p))
      pT.totalDegree = n ∧ bivCoeff pT n 0 ≠ 0 ∧
        (lineAtInfPoly (homogenize n pT)).natDegree = n ∧
        (lineAtInfPoly (homogenize n pT)).Separable := by
  obtain ⟨T₀, hT₀, hT₀shape, hdeg₀, hsq₀, hlead₀⟩ := exists_gl3_leading_x_ne_zero hn hdeg hsq
  set p₀ := dehomogenize (homLinSubst T₀ (homogenize n p))
  set P₀ := homogenize n p₀
  have hP₀_eq : P₀ = homLinSubst T₀ (homogenize n p) :=
    homogenize_dehomogenize (homLinSubst_isHomogeneous T₀ (homogenize_isHomogeneous hdeg.le))
  have hsqP₀ : Squarefree P₀ := squarefree_homogenize_of_squarefree hdeg₀.le hlead₀ hsq₀
  let R := MvPolynomial (Fin 2) K
  let F := FractionRing R
  let ι := algebraMap R F
  let f : Polynomial R := MvPolynomial.finSuccEquiv K 2 P₀
  have hsq_f : Squarefree f := by
    intro q ⟨s, hqs⟩
    have hinv := congrArg (MvPolynomial.finSuccEquiv K 2).symm hqs
    have hinv' : P₀ = (MvPolynomial.finSuccEquiv K 2).symm q *
        (MvPolynomial.finSuccEquiv K 2).symm q * (MvPolynomial.finSuccEquiv K 2).symm s := by
      simpa [f, map_mul] using hinv
    have hu := hsqP₀ _ ⟨_, hinv'⟩
    simpa using hu.map (MvPolynomial.finSuccEquiv K 2).toRingHom
  have hsq_fF : Squarefree (f.map ι) := squarefree_map_fractionRing hsq_f
  have : CharZero R := MvPolynomial.instCharZero (Fin 2) K
  have : CharZero F :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  have hsep_fF : (f.map ι).Separable :=
    (PerfectField.separable_iff_squarefree (K := F)).mpr hsq_fF
  obtain ⟨U_F, V_F, hbezF⟩ := (Polynomial.separable_def' (f.map ι)).mp hsep_fF
  obtain ⟨d₁, U, hd₁, hU⟩ := clear_denom_poly U_F
  obtain ⟨d₂, V, hd₂, hV⟩ := clear_denom_poly V_F
  set Δ : R := d₁ * d₂
  have hΔ0 : Δ ≠ 0 := mul_ne_zero hd₁ hd₂
  have hbezR : (Polynomial.C d₂ * U) * f + (Polynomial.C d₁ * V) * Polynomial.derivative f =
      Polynomial.C Δ := by
    apply Polynomial.map_injective ι (IsFractionRing.injective R F)
    have hU' : U.map ι = Polynomial.C (ι d₁) * U_F := hU.symm
    have hV' : V.map ι = Polynomial.C (ι d₂) * V_F := hV.symm
    have hdm : (Polynomial.derivative f).map ι = Polynomial.derivative (f.map ι) :=
      (Polynomial.derivative_map (p := f) (f := ι)).symm
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      hdm, hU', hV']
    calc Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * U_F) * f.map ι +
          Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * V_F) * Polynomial.derivative (f.map ι)
        = Polynomial.C (ι d₁ * ι d₂) * (U_F * f.map ι + V_F * Polynomial.derivative (f.map ι)) := by
            simp only [Polynomial.C_mul]; ring
      _ = Polynomial.C (ι Δ) := by rw [hbezF, mul_one, ← map_mul]
  have hYZΔ : bivX * bivY * Δ ≠ (0 : R) :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hΔ0
  obtain ⟨yz, hyz⟩ := exists_eval_ne_zero hYZΔ
  rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X] at hyz
  have hyz_xy : yz 0 * yz 1 ≠ 0 := left_ne_zero_of_mul hyz
  have hy0 : yz 0 ≠ 0 := left_ne_zero_of_mul hyz_xy
  have hz0 : yz 1 ≠ 0 := right_ne_zero_of_mul hyz_xy
  have hΔyz : MvPolynomial.eval yz Δ ≠ 0 := right_ne_zero_of_mul hyz
  let T₁ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, yz 0, 0; 0, yz 1, 1]
  set pT := dehomogenize (homLinSubst (T₀ * T₁) (homogenize n p))
  have hPT_hom : (homLinSubst (T₀ * T₁) (homogenize n p)).IsHomogeneous n :=
    homLinSubst_isHomogeneous _ (homogenize_isHomogeneous hdeg.le)
  have hpT_le : pT.totalDegree ≤ n := totalDegree_dehomogenize_le hPT_hom
  have hhom_pT : homogenize n pT = homLinSubst T₁ P₀ := by
    rw [homogenize_dehomogenize hPT_hom, ← homLinSubst_comp, ← hP₀_eq]
  have hlead_pT : bivCoeff pT n 0 ≠ 0 := by
    rw [← eval_homogenize_one_zero_zero hpT_le, hhom_pT, eval_homLinSubst]
    have hvec : T₁ *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hvec, eval_homogenize_one_zero_zero hdeg₀.le]
    exact hlead₀
  have hpT_deg : pT.totalDegree = n := by
    apply le_antisymm hpT_le
    by_contra hlt
    exact hlead_pT (bivCoeff_eq_zero_of_totalDegree_lt (by omega))
  let ev : R →+* K := MvPolynomial.eval yz
  have hline_eq : lineAtInfPoly (homogenize n pT) = f.map ev := by
    rw [hhom_pT]
    have hgen : ∀ Q : MvPolynomial (Fin 3) K,
        lineAtInfPoly (homLinSubst T₁ Q) = (MvPolynomial.finSuccEquiv K 2 Q).map ev := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
          have h1 : (MvPolynomial.finSuccEquiv K 2) (MvPolynomial.C c) =
              Polynomial.C (MvPolynomial.C c) := by
            apply (MvPolynomial.finSuccEquiv K 2).symm.injective
            simpa using (RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := K) 2) c).symm
          simp [lineAtInfPoly, homLinSubst, h1, ev]
          exact (MvPolynomial.eval_C (a := c)).symm
      | add Q₁ Q₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, Polynomial.map_add, h₁, h₂]
      | mul_X Q₁ i ih =>
          rw [map_mul, map_mul, map_mul, Polynomial.map_mul, ih]
          refine congrArg (_ * ·) ?_
          fin_cases i
          · change lineAtInfPoly (homLinSubst T₁ (MvPolynomial.X 0)) =
              (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X 0)).map ev
            rw [MvPolynomial.finSuccEquiv_X_zero]
            simp [T₁, homLinSubst, lineAtInfPoly, Fin.sum_univ_three]
          · change lineAtInfPoly (homLinSubst T₁ (MvPolynomial.X (0 : Fin 2).succ)) =
              (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (0 : Fin 2).succ)).map ev
            rw [MvPolynomial.finSuccEquiv_X_succ]
            simp [T₁, homLinSubst, lineAtInfPoly, Fin.sum_univ_three, ev]
            exact (MvPolynomial.eval_X (0 : Fin 2)).symm
          · change lineAtInfPoly (homLinSubst T₁ (MvPolynomial.X (1 : Fin 2).succ)) =
              (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (1 : Fin 2).succ)).map ev
            rw [MvPolynomial.finSuccEquiv_X_succ]
            simp [T₁, homLinSubst, lineAtInfPoly, Fin.sum_univ_three, ev]
            exact (MvPolynomial.eval_X (1 : Fin 2)).symm
    exact hgen P₀
  have hsep_pT : (lineAtInfPoly (homogenize n pT)).Separable := by
    rw [hline_eq, Polynomial.separable_def']
    have hspec := congrArg (Polynomial.map ev) hbezR
    have hdm : (Polynomial.derivative f).map ev = Polynomial.derivative (f.map ev) :=
      (Polynomial.derivative_map (p := f) (f := ev)).symm
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hdm] at hspec
    refine ⟨Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₂) * U.map ev),
      Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₁) * V.map ev), ?_⟩
    calc Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₂) * U.map ev) * f.map ev +
          Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₁) * V.map ev) *
            Polynomial.derivative (f.map ev)
        = Polynomial.C (ev Δ)⁻¹ *
            (Polynomial.C (ev d₂) * U.map ev * f.map ev +
              Polynomial.C (ev d₁) * V.map ev * Polynomial.derivative (f.map ev)) := by ring
      _ = Polynomial.C (ev Δ)⁻¹ * Polynomial.C (ev Δ) := by rw [hspec]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hΔyz, map_one]
  have hndeg_pT : (lineAtInfPoly (homogenize n pT)).natDegree = n :=
    natDegree_lineAtInfPoly_homogenize hpT_le hlead_pT
  exact ⟨T₀, yz 0, yz 1, hT₀, hy0, hz0, hT₀shape, hpT_deg, hlead_pT, hndeg_pT, hsep_pT⟩

/-- Existence of a `GL₃(K)` transform making `pT_{n,0} ≠ 0` and `lineAtInfPoly (homogenize n pT)`
separable of degree `n` for any square-free bivariate polynomial over a char-`0` field. -/
theorem exists_gl3_separable_line_at_inf {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hn : 1 ≤ n) (hdeg : p.totalDegree = n) (hsq : Squarefree p) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, IsUnit T.det ∧
      let pT := dehomogenize (homLinSubst T (homogenize n p))
      pT.totalDegree = n ∧ bivCoeff pT n 0 ≠ 0 ∧
        (lineAtInfPoly (homogenize n pT)).natDegree = n ∧
        (lineAtInfPoly (homogenize n pT)).Separable := by
  obtain ⟨T₀, y₀, z₀, hT₀, hy₀, _, _, hpT_deg, hlead_pT, hndeg_pT, hsep_pT⟩ :=
    exists_gl3_separable_line_normal_form hn hdeg hsq
  let T₁ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, y₀, 0; 0, z₀, 1]
  have hT₁ : IsUnit T₁.det := by
    have : T₁.det = y₀ := by simp [T₁, Matrix.det_fin_three]
    rw [this]; exact isUnit_iff_ne_zero.mpr hy₀
  exact ⟨T₀ * T₁, by rw [Matrix.det_mul]; exact hT₀.mul hT₁, hpT_deg, hlead_pT, hndeg_pT, hsep_pT⟩

private theorem exists_proj_line_witness_of_squarefree {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {p : MvPolynomial (Fin 2) K} (hn : 1 ≤ n) (hdeg : p.totalDegree = n)
    (hsq : Squarefree p) :
    ∃ α₀ β₀ γ₀ : K, β₀ ≠ 0 ∧
      (restrictToProjLine α₀ β₀ γ₀ (homogenize n p)).natDegree = n ∧
      (restrictToProjLine α₀ β₀ γ₀ (homogenize n p)).Separable := by
  obtain ⟨T₀, y₀, z₀, _, _, hz₀, hT₀shape, _, _, hndeg_pT, hsep_pT⟩ :=
    exists_gl3_separable_line_normal_form hn hdeg hsq
  let T₁ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, y₀, 0; 0, z₀, 1]
  set pT := dehomogenize (homLinSubst (T₀ * T₁) (homogenize n p))
  have hPT_hom : (homLinSubst (T₀ * T₁) (homogenize n p)).IsHomogeneous n :=
    homLinSubst_isHomogeneous _ (homogenize_isHomogeneous hdeg.le)
  have hhom_pT : homogenize n pT = homLinSubst T₁ (homLinSubst T₀ (homogenize n p)) := by
    rw [homogenize_dehomogenize hPT_hom, ← homLinSubst_comp]
  rcases hT₀shape with rfl | ⟨a, ha0, rfl⟩
  · refine ⟨0, z₀, -y₀, hz₀, ?_⟩
    have hcomp : restrictToProjLine 0 z₀ (-y₀) (homogenize n p) =
        (lineAtInfPoly (homogenize n pT)).comp (Polynomial.C z₀ * Polynomial.X + Polynomial.C 0) := by
      rw [hhom_pT, homLinSubst_one]
      have hgen : ∀ Q : MvPolynomial (Fin 3) K,
          restrictToProjLine 0 z₀ (-y₀) Q =
            (lineAtInfPoly (homLinSubst T₁ Q)).comp
              (Polynomial.C z₀ * Polynomial.X + Polynomial.C 0) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp [restrictToProjLine, lineAtInfPoly, homLinSubst]
        | add Q₁ Q₂ h₁ h₂ =>
            rw [map_add, map_add, map_add, Polynomial.add_comp, h₁, h₂]
        | mul_X Q₁ i ih =>
            rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, ih]
            refine congrArg (((lineAtInfPoly (homLinSubst T₁ Q₁)).comp
              (Polynomial.C z₀ * Polynomial.X + Polynomial.C 0)) * ·) ?_
            fin_cases i <;>
              simp [T₁, restrictToProjLine, lineAtInfPoly, homLinSubst, Fin.sum_univ_three]
      exact hgen (homogenize n p)
    rw [hcomp]
    exact ⟨by rw [natDegree_comp_linear _ hz₀, hndeg_pT], separable_comp_linear hsep_pT hz₀⟩
  · have hβ0 : -(a * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha0 hz₀)
    refine ⟨z₀, -(a * z₀), -y₀, hβ0, ?_⟩
    let L : Polynomial K := Polynomial.C (z₀ / a) * Polynomial.X + Polynomial.C (-(y₀ / a))
    set P₀ := homLinSubst !![a, 1, 0; 1, 0, 0; 0, 0, 1] (homogenize n p)
    have hP₀_hom : P₀.IsHomogeneous n :=
      homLinSubst_isHomogeneous _ (homogenize_isHomogeneous hdeg.le)
    have hT₀inv : (!![a, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K) *
        !![0, 1, 0; 1, -a, 0; 0, 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    have hP_from_P₀ : homogenize n p = homLinSubst !![0, 1, 0; 1, -a, 0; 0, 0, 1] P₀ := by
      rw [show P₀ = homLinSubst !![a, 1, 0; 1, 0, 0; 0, 0, 1] (homogenize n p) from rfl,
        homLinSubst_comp, hT₀inv, homLinSubst_one]
    have hX0 : restrictToProjLine z₀ (-(a * z₀)) (-y₀)
        (homLinSubst !![0, 1, 0; 1, -a, 0; 0, 0, 1] (ternX : MvPolynomial (Fin 3) K)) =
        Polynomial.C (-a) * L := by
      ext k
      rcases k with _ | _ | k
      · simp [restrictToProjLine, homLinSubst, Fin.sum_univ_three, L]
        field_simp [ha0]
      · simp [restrictToProjLine, homLinSubst, Fin.sum_univ_three, L]
        field_simp [ha0]
      · simp [restrictToProjLine, homLinSubst, Fin.sum_univ_three, L]
    have hX1 : restrictToProjLine z₀ (-(a * z₀)) (-y₀)
        (homLinSubst !![0, 1, 0; 1, -a, 0; 0, 0, 1] (ternY : MvPolynomial (Fin 3) K)) =
        Polynomial.C (-a) * Polynomial.C y₀ := by
      ext k
      rcases k with _ | _ | k <;>
        simp [restrictToProjLine, homLinSubst, Fin.sum_univ_three]
    have hX2 : restrictToProjLine z₀ (-(a * z₀)) (-y₀)
        (homLinSubst !![0, 1, 0; 1, -a, 0; 0, 0, 1] (ternZ : MvPolynomial (Fin 3) K)) =
        Polynomial.C (-a) * Polynomial.C z₀ := by
      ext k
      simp [restrictToProjLine, homLinSubst, Fin.sum_univ_three]
    have hT0 : (lineAtInfPoly (homLinSubst T₁ (ternX : MvPolynomial (Fin 3) K))).comp L = L := by
      simp [T₁, lineAtInfPoly, homLinSubst, Fin.sum_univ_three]
    have hT1 : (lineAtInfPoly (homLinSubst T₁ (ternY : MvPolynomial (Fin 3) K))).comp L =
        Polynomial.C y₀ := by
      simp [T₁, lineAtInfPoly, homLinSubst, Fin.sum_univ_three]
    have hT2 : (lineAtInfPoly (homLinSubst T₁ (ternZ : MvPolynomial (Fin 3) K))).comp L =
        Polynomial.C z₀ := by
      simp [T₁, lineAtInfPoly, homLinSubst, Fin.sum_univ_three]
    have hscale : restrictToProjLine z₀ (-(a * z₀)) (-y₀) (homogenize n p) =
        Polynomial.C ((-a) ^ n) * (lineAtInfPoly (homogenize n pT)).comp L := by
      rw [hP_from_P₀, hhom_pT]
      conv_lhs => rw [MvPolynomial.as_sum P₀]
      conv_rhs => rw [MvPolynomial.as_sum P₀]
      rw [map_sum, map_sum, map_sum, map_sum, Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmdeg : m 0 + m 1 + m 2 = n := by
        have := isHom_mem_degree hP₀_hom hm
        rw [eq_ternExp m, ternExp_degree] at this
        exact this
      rw [eq_ternExp m, monomial_ternExp]
      simp only [map_mul, map_pow, Polynomial.mul_comp, Polynomial.pow_comp]
      have hC1 : restrictToProjLine z₀ (-(a * z₀)) (-y₀)
          (homLinSubst !![0, 1, 0; 1, -a, 0; 0, 0, 1]
            (MvPolynomial.C (P₀.coeff (ternExp (m 0) (m 1) (m 2))))) =
          Polynomial.C (P₀.coeff (ternExp (m 0) (m 1) (m 2))) := by
        simp [restrictToProjLine, homLinSubst]
      have hC2 : (lineAtInfPoly (homLinSubst T₁
          (MvPolynomial.C (P₀.coeff (ternExp (m 0) (m 1) (m 2)))))).comp L =
          Polynomial.C (P₀.coeff (ternExp (m 0) (m 1) (m 2))) := by
        simp [lineAtInfPoly, homLinSubst]
      rw [hC1, hC2, hX0, hX1, hX2, hT0, hT1, hT2, mul_pow, mul_pow, mul_pow, ← hmdeg,
        pow_add, pow_add]
      ring
    rw [hscale]
    have hna : (-a) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr ha0)
    have hza : z₀ / a ≠ 0 := div_ne_zero hz₀ ha0
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_C_mul hna, natDegree_comp_linear _ hza, hndeg_pT]
    · exact (separable_comp_linear hsep_pT hza).unit_mul
        ((isUnit_iff_ne_zero.mpr hna).map Polynomial.C)

/-- Converse of Theorem 1 (non-square-free obstruction on `lineAtInfPoly`): if `p` is NOT
square-free of degree `n`, then for every `T : Matrix (Fin 3) (Fin 3) K`, the restricted
polynomial `lineAtInfPoly (homLinSubst T (homogenize n p))` cannot be separable of degree `n`. -/
theorem not_separable_line_of_not_squarefree {K : Type*} [Field K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hdeg : p.totalDegree = n) (hnsq : ¬ Squarefree p)
    (T : Matrix (Fin 3) (Fin 3) K) :
    ¬ ((lineAtInfPoly (homLinSubst T (homogenize n p))).natDegree = n ∧
        (lineAtInfPoly (homLinSubst T (homogenize n p))).Separable) := by
  rintro ⟨hndeg, hsep⟩
  have hfactor : ∃ q r : MvPolynomial (Fin 2) K, p = q * q * r ∧ 1 ≤ q.totalDegree := by
    rw [Squarefree] at hnsq
    push Not at hnsq
    obtain ⟨q, ⟨r, hqr⟩, hnu⟩ := hnsq
    refine ⟨q, r, hqr, ?_⟩
    by_contra hlt
    have hq0 : q.totalDegree = 0 := by omega
    have hqne : q ≠ 0 := by
      rintro rfl
      have hp0 : p = 0 := by simpa using hqr
      have : lineAtInfPoly (homLinSubst T (homogenize n p)) = 0 := by
        rw [hp0]; simp [homogenize]
      exact Polynomial.not_separable_zero (this ▸ hsep)
    exact hnu ((isUnit_mvPoly_iff q).mpr ⟨hqne, hq0⟩)
  obtain ⟨q, r, hqr, hqdeg⟩ := hfactor
  have hpne : p ≠ 0 := by
    intro hp0
    have : lineAtInfPoly (homLinSubst T (homogenize n p)) = 0 := by
      rw [hp0]; simp [homogenize]
    exact Polynomial.not_separable_zero (this ▸ hsep)
  have hqne : q ≠ 0 := by rintro rfl; simp at hqr; exact hpne hqr
  have hrne : r ≠ 0 := by rintro rfl; simp at hqr; exact hpne hqr
  have hsum_deg : q.totalDegree + q.totalDegree + r.totalDegree = n := by
    rw [← hdeg, hqr, totalDegree_mul_eq_add (mul_ne_zero hqne hqne) hrne,
      totalDegree_mul_eq_add hqne hqne]
  have hhom_eq : homogenize n p =
      homogenize q.totalDegree q * homogenize q.totalDegree q * homogenize r.totalDegree r := by
    rw [← hsum_deg, hqr, homogenize_mul (by rw [totalDegree_mul_eq_add hqne hqne]) le_rfl,
      homogenize_mul le_rfl le_rfl]
  let g := lineAtInfPoly (homLinSubst T (homogenize q.totalDegree q))
  let s := lineAtInfPoly (homLinSubst T (homogenize r.totalDegree r))
  have hline : lineAtInfPoly (homLinSubst T (homogenize n p)) = g * g * s := by
    rw [hhom_eq, map_mul, map_mul, map_mul, map_mul]
  have hdeg_line : ∀ {d : ℕ} (P : MvPolynomial (Fin 3) K), P.IsHomogeneous d →
      (lineAtInfPoly P).natDegree ≤ d := by
    intro d P hP
    rw [MvPolynomial.as_sum P, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [eq_ternExp m, monomial_ternExp]
    have hmdeg : m 0 + m 1 + m 2 = d := by
      have := isHom_mem_degree hP hm
      rw [eq_ternExp m, ternExp_degree] at this
      exact this
    by_cases hm2 : m 2 = 0
    · simp only [lineAtInfPoly, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Polynomial.algebraMap_eq, hm2, pow_zero, one_pow, mul_one]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp [lineAtInfPoly, zero_pow hm2]
  have hg_le : g.natDegree ≤ q.totalDegree :=
    hdeg_line _ (homLinSubst_isHomogeneous T (homogenize_isHomogeneous le_rfl))
  have hs_le : s.natDegree ≤ r.totalDegree :=
    hdeg_line _ (homLinSubst_isHomogeneous T (homogenize_isHomogeneous le_rfl))
  have hsq_line : Squarefree (g * g * s) := hline ▸ hsep.squarefree
  have hu_g : IsUnit g := hsq_line g ⟨s, rfl⟩
  have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_g
  have htot : (g * g * s).natDegree ≤ g.natDegree + g.natDegree + s.natDegree :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
  rw [← hline, hndeg, hg0] at htot
  omega

/-- Degree bound for `restrictToProjLine`: restricting a degree-`d` homogeneous ternary polynomial
to any projective line has univariate degree `≤ d`. -/
theorem natDegree_restrictToProjLine_le {R : Type*} [CommRing R] {d : ℕ}
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous d) (α β γ : R) :
    (restrictToProjLine α β γ P).natDegree ≤ d := by
  nontriviality R
  rw [MvPolynomial.as_sum P, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [eq_ternExp m, monomial_ternExp]
  have hmdeg : m 0 + m 1 + m 2 = d := by
    have := isHom_mem_degree hP hm
    rw [eq_ternExp m, ternExp_degree] at this
    exact this
  simp only [restrictToProjLine, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Polynomial.algebraMap_eq]
  have h0 : (Polynomial.C β * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h1 : (-(Polynomial.C α * Polynomial.X + Polynomial.C γ)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have h2 : (Polynomial.C β ^ m 2).natDegree = 0 := by
    rw [← map_pow]; exact Polynomial.natDegree_C _
  calc (Polynomial.C (P.coeff (ternExp (m 0) (m 1) (m 2))) *
          (Polynomial.C β * Polynomial.X) ^ m 0 *
          (-(Polynomial.C α * Polynomial.X + Polynomial.C γ)) ^ m 1 *
          Polynomial.C β ^ m 2).natDegree
      ≤ (Polynomial.C (P.coeff (ternExp (m 0) (m 1) (m 2))) *
          (Polynomial.C β * Polynomial.X) ^ m 0 *
          (-(Polynomial.C α * Polynomial.X + Polynomial.C γ)) ^ m 1).natDegree +
          (Polynomial.C β ^ m 2).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (Polynomial.C (P.coeff (ternExp (m 0) (m 1) (m 2))) *
          (Polynomial.C β * Polynomial.X) ^ m 0).natDegree +
          ((-(Polynomial.C α * Polynomial.X + Polynomial.C γ)) ^ m 1).natDegree + 0 := by
          rw [h2]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le 0
    _ ≤ (Polynomial.C (P.coeff (ternExp (m 0) (m 1) (m 2)))).natDegree +
          ((Polynomial.C β * Polynomial.X) ^ m 0).natDegree +
          m 1 * (-(Polynomial.C α * Polynomial.X + Polynomial.C γ)).natDegree := by
          rw [add_zero]
          exact Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ 0 + m 0 * 1 + m 1 * 1 := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add
            (Nat.add_le_add_left (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h0)) 0)
            (Nat.mul_le_mul_left _ h1)
    _ ≤ d := by omega

/-- **Theorem 1** (Plestenjak 2017, Theorem 1 — inline elementary proof without Bertini/Bézout):
Over any field `K` of characteristic `0`, a bivariate polynomial `p` of degree `n ≥ 1` is
square-free if and only if there exists a nonzero ternary polynomial `Ψ(α, β, γ)` such that for
every projective line `α x + β y + γ z = 0` with `Ψ(α, β, γ) ≠ 0`, the restriction
`restrictToProjLine α β γ (homogenize n p)` is separable of degree `n` (hence, over an
algebraically closed field, the line intersects `p_h = 0` in `n` distinct simple points). -/
theorem plestenjak_theorem1_generic_line {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hn : 1 ≤ n) (hdeg : p.totalDegree = n) :
    Squarefree p ↔
      ∃ Ψ : MvPolynomial (Fin 3) K, Ψ ≠ 0 ∧
        ∀ α β γ : K, MvPolynomial.eval ![α, β, γ] Ψ ≠ 0 →
          (restrictToProjLine α β γ (homogenize n p)).natDegree = n ∧
          (restrictToProjLine α β γ (homogenize n p)).Separable := by
  constructor
  · intro hsq
    obtain ⟨α₀, β₀, γ₀, _, hndeg₀, hsep₀⟩ :=
      exists_proj_line_witness_of_squarefree hn hdeg hsq
    let S := MvPolynomial (Fin 3) K
    let P_S : MvPolynomial (Fin 3) S := MvPolynomial.map MvPolynomial.C (homogenize n p)
    let G : Polynomial S :=
      restrictToProjLine (MvPolynomial.X 0 : S) (MvPolynomial.X 1 : S) (MvPolynomial.X 2 : S) P_S
    have hG_map : ∀ α β γ : K,
        G.map (MvPolynomial.eval ![α, β, γ]) = restrictToProjLine α β γ (homogenize n p) := by
      intro α β γ
      have hgen : ∀ Q : MvPolynomial (Fin 3) K,
          (restrictToProjLine (MvPolynomial.X 0 : S) (MvPolynomial.X 1 : S) (MvPolynomial.X 2 : S)
            (MvPolynomial.map MvPolynomial.C Q)).map (MvPolynomial.eval ![α, β, γ]) =
          restrictToProjLine α β γ Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp [restrictToProjLine]
        | add Q₁ Q₂ h₁ h₂ =>
            rw [map_add, map_add, Polynomial.map_add, map_add, h₁, h₂]
        | mul_X Q₁ i ih =>
            rw [map_mul, map_mul, Polynomial.map_mul, map_mul, ih]
            refine congrArg (_ * ·) ?_
            fin_cases i <;> simp [restrictToProjLine]
      exact hgen (homogenize n p)
    have hPS_hom : P_S.IsHomogeneous n := (homogenize_isHomogeneous hdeg.le).map _
    have hG_deg_le : G.natDegree ≤ n :=
      natDegree_restrictToProjLine_le hPS_hom _ _ _
    let ev₀ : S →+* K := MvPolynomial.eval ![α₀, β₀, γ₀]
    have hG_deg : G.natDegree = n := by
      apply le_antisymm hG_deg_le
      rw [← hndeg₀, ← hG_map α₀ β₀ γ₀]
      exact Polynomial.natDegree_map_le
    have hlead₀ : ev₀ G.leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff, hG_deg, ← Polynomial.coeff_map, hG_map α₀ β₀ γ₀]
      have hne0 : (restrictToProjLine α₀ β₀ γ₀ (homogenize n p)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hsep₀.ne_zero
      rwa [Polynomial.leadingCoeff, hndeg₀] at hne0
    have hsep_gen : (G.map (algebraMap S (FractionRing S))).Separable :=
      separable_map_fractionRing_of_eval G ev₀ hlead₀ (by rw [hG_map]; exact hsep₀)
    obtain ⟨U_F, V_F, hbezF⟩ := (Polynomial.separable_def' _).mp hsep_gen
    obtain ⟨d₁, U, hd₁, hU⟩ := clear_denom_poly U_F
    obtain ⟨d₂, V, hd₂, hV⟩ := clear_denom_poly V_F
    let ι := algebraMap S (FractionRing S)
    set Δ : S := d₁ * d₂
    have hΔ0 : Δ ≠ 0 := mul_ne_zero hd₁ hd₂
    have hbezS : (Polynomial.C d₂ * U) * G + (Polynomial.C d₁ * V) * Polynomial.derivative G =
        Polynomial.C Δ := by
      apply Polynomial.map_injective ι (IsFractionRing.injective S (FractionRing S))
      have hU' : U.map ι = Polynomial.C (ι d₁) * U_F := hU.symm
      have hV' : V.map ι = Polynomial.C (ι d₂) * V_F := hV.symm
      have hdm : (Polynomial.derivative G).map ι = Polynomial.derivative (G.map ι) :=
        (Polynomial.derivative_map (p := G) (f := ι)).symm
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
        hdm, hU', hV']
      calc Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * U_F) * G.map ι +
            Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * V_F) * Polynomial.derivative (G.map ι)
          = Polynomial.C (ι d₁ * ι d₂) *
              (U_F * G.map ι + V_F * Polynomial.derivative (G.map ι)) := by
              simp only [Polynomial.C_mul]; ring
        _ = Polynomial.C (ι Δ) := by rw [hbezF, mul_one, ← map_mul]
    have hlc_ne : G.leadingCoeff ≠ 0 := by
      intro hz; rw [hz, map_zero] at hlead₀; exact hlead₀ rfl
    refine ⟨G.leadingCoeff * Δ, mul_ne_zero hlc_ne hΔ0, fun α β γ hΨ => ?_⟩
    rw [map_mul] at hΨ
    have hlc_ev : MvPolynomial.eval ![α, β, γ] G.leadingCoeff ≠ 0 := left_ne_zero_of_mul hΨ
    have hΔ_ev : MvPolynomial.eval ![α, β, γ] Δ ≠ 0 := right_ne_zero_of_mul hΨ
    let ev : S →+* K := MvPolynomial.eval ![α, β, γ]
    rw [← hG_map α β γ]
    refine ⟨?_, ?_⟩
    · apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans hG_deg.le
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, ← hG_deg, ← Polynomial.leadingCoeff]
        exact hlc_ev
    · rw [Polynomial.separable_def']
      have hspec := congrArg (Polynomial.map ev) hbezS
      have hdm : (Polynomial.derivative G).map ev = Polynomial.derivative (G.map ev) :=
        (Polynomial.derivative_map (p := G) (f := ev)).symm
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hdm] at hspec
      refine ⟨Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₂) * U.map ev),
        Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₁) * V.map ev), ?_⟩
      calc Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₂) * U.map ev) * G.map ev +
            Polynomial.C (ev Δ)⁻¹ * (Polynomial.C (ev d₁) * V.map ev) *
              Polynomial.derivative (G.map ev)
          = Polynomial.C (ev Δ)⁻¹ *
              (Polynomial.C (ev d₂) * U.map ev * G.map ev +
                Polynomial.C (ev d₁) * V.map ev * Polynomial.derivative (G.map ev)) := by ring
        _ = Polynomial.C (ev Δ)⁻¹ * Polynomial.C (ev Δ) := by rw [hspec]
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hΔ_ev, map_one]
  · rintro ⟨Ψ, hΨ0, hgen⟩
    by_contra hnsq
    obtain ⟨v, hv⟩ := exists_eval_ne_zero hΨ0
    have hv' : MvPolynomial.eval ![v 0, v 1, v 2] Ψ ≠ 0 := by
      have heq : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
      rw [heq]; exact hv
    obtain ⟨hndeg, hsep⟩ := hgen (v 0) (v 1) (v 2) hv'
    have hfactor : ∃ q r : MvPolynomial (Fin 2) K, p = q * q * r ∧ 1 ≤ q.totalDegree := by
      rw [Squarefree] at hnsq
      push Not at hnsq
      obtain ⟨q, ⟨r, hqr⟩, hnu⟩ := hnsq
      refine ⟨q, r, hqr, ?_⟩
      by_contra hlt
      have hq0 : q.totalDegree = 0 := by omega
      have hqne : q ≠ 0 := by
        rintro rfl
        have hp0 : p = 0 := by simpa using hqr
        have : restrictToProjLine (v 0) (v 1) (v 2) (homogenize n p) = 0 := by
          rw [hp0]; simp [homogenize]
        exact Polynomial.not_separable_zero (this ▸ hsep)
      exact hnu ((isUnit_mvPoly_iff q).mpr ⟨hqne, hq0⟩)
    obtain ⟨q, r, hqr, hqdeg⟩ := hfactor
    have hpne : p ≠ 0 := by
      intro hp0
      have : restrictToProjLine (v 0) (v 1) (v 2) (homogenize n p) = 0 := by
        rw [hp0]; simp [homogenize]
      exact Polynomial.not_separable_zero (this ▸ hsep)
    have hqne : q ≠ 0 := by rintro rfl; simp at hqr; exact hpne hqr
    have hrne : r ≠ 0 := by rintro rfl; simp at hqr; exact hpne hqr
    have hsum_deg : q.totalDegree + q.totalDegree + r.totalDegree = n := by
      rw [← hdeg, hqr, totalDegree_mul_eq_add (mul_ne_zero hqne hqne) hrne,
        totalDegree_mul_eq_add hqne hqne]
    have hhom_eq : homogenize n p =
        homogenize q.totalDegree q * homogenize q.totalDegree q * homogenize r.totalDegree r := by
      rw [← hsum_deg, hqr, homogenize_mul (by rw [totalDegree_mul_eq_add hqne hqne]) le_rfl,
        homogenize_mul le_rfl le_rfl]
    let g := restrictToProjLine (v 0) (v 1) (v 2) (homogenize q.totalDegree q)
    let s := restrictToProjLine (v 0) (v 1) (v 2) (homogenize r.totalDegree r)
    have hline : restrictToProjLine (v 0) (v 1) (v 2) (homogenize n p) = g * g * s := by
      rw [hhom_eq, map_mul, map_mul]
    have hg_le : g.natDegree ≤ q.totalDegree :=
      natDegree_restrictToProjLine_le (homogenize_isHomogeneous le_rfl) _ _ _
    have hs_le : s.natDegree ≤ r.totalDegree :=
      natDegree_restrictToProjLine_le (homogenize_isHomogeneous le_rfl) _ _ _
    have hsq_line : Squarefree (g * g * s) := hline ▸ hsep.squarefree
    have hu_g : IsUnit g := hsq_line g ⟨s, rfl⟩
    have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_g
    have htot : (g * g * s).natDegree ≤ g.natDegree + g.natDegree + s.natDegree :=
      (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
    rw [← hline, hndeg, hg0] at htot
    omega

/-! ## Section 4: Preliminary Shear Transformation (`pT_{0,n} = pT_{0,n-1} = 0`) -/

/-- The unimodular shear matrix `x = x̃ + s ỹ + t z̃, y = ỹ, z = z̃` from Paper Section 3. -/
def shearMat {R : Type*} [CommRing R] (s t : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, s, t; 0, 1, 0; 0, 0, 1]

/-- The shear matrix `shearMat s t` has determinant `1`. -/
theorem det_shearMat {R : Type*} [CommRing R] (s t : R) : (shearMat s t).det = 1 := by
  simp [shearMat, Matrix.det_fin_three]

/-- `lineAtInfPoly` intertwines `pderiv 0` with univariate `Polynomial.derivative`. -/
theorem lineAtInfPoly_pderiv_zero {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    lineAtInfPoly (MvPolynomial.pderiv 0 P) = Polynomial.derivative (lineAtInfPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [lineAtInfPoly]
  | add P₁ P₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X P₁ i ih =>
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul,
        ih]
      fin_cases i <;> simp [lineAtInfPoly]

/-- For any homogeneous ternary polynomial `Q` of degree `n ≥ 1`, evaluating `∂Q/∂z` at `(0, 1, 0)`
extracts `ternCoeff Q 0 (n - 1) 1`. -/
theorem eval_pderiv_two_zero_one_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {Q : MvPolynomial (Fin 3) R} (hQ : Q.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 2 Q) = ternCoeff Q 0 (n - 1) 1 := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum, map_sum]
  unfold ternCoeff
  by_cases hmem : ternExp 0 (n - 1) 1 ∈ Q.support
  · rw [Finset.sum_eq_single (ternExp 0 (n - 1) 1)]
    · rw [monomial_ternExp]
      simp only [pow_zero, mul_one, pow_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        mul_zero, zero_add, MvPolynomial.pderiv_X_self, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_one, add_zero]
      simp
    · intro m hm hmne
      have hmdeg : m 0 + m 1 + m 2 = n := by
        have := isHom_mem_degree hQ hm
        rw [eq_ternExp m, ternExp_degree] at this
        exact this
      rw [eq_ternExp m, monomial_ternExp]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), MvPolynomial.pderiv_X_self,
        mul_zero, mul_one, add_zero, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, one_pow]
      by_cases hm0 : m 0 = 0
      · by_cases hm2 : m 2 = 1
        · exfalso
          apply hmne
          have hm1 : m 1 = n - 1 := by omega
          rw [eq_ternExp m, hm0, hm1, hm2]
        · by_cases hm20 : m 2 = 0
          · simp [hm20]
          · have hpos : m 2 - 1 ≠ 0 := by omega
            simp [zero_pow hpos]
      · simp [zero_pow hm0]
    · intro hnot; exact absurd hmem hnot
  · have hzero : Q.coeff (ternExp 0 (n - 1) 1) = 0 :=
      MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmdeg : m 0 + m 1 + m 2 = n := by
      have := isHom_mem_degree hQ hm
      rw [eq_ternExp m, ternExp_degree] at this
      exact this
    rw [eq_ternExp m, monomial_ternExp]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), MvPolynomial.pderiv_X_self,
      mul_zero, mul_one, add_zero, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_pow]
    by_cases hm0 : m 0 = 0
    · by_cases hm2 : m 2 = 1
      · exfalso
        apply hmem
        have hm1 : m 1 = n - 1 := by omega
        rw [eq_ternExp m, hm0, hm1, hm2] at hm
        exact hm
      · by_cases hm20 : m 2 = 0
        · simp [hm20]
        · have hpos : m 2 - 1 ≠ 0 := by omega
          simp [zero_pow hpos]
    · simp [zero_pow hm0]

/-- Chain rule for `pderiv 2` of `homLinSubst (shearMat s t) P`, anchored on
`PNP.CaiChenLiCharNe2HessianCore.pderiv_aeval_affine`. -/
theorem pderiv_two_shear {R : Type*} [CommRing R] (s t : R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.pderiv 2 (homLinSubst (shearMat s t) P) =
      MvPolynomial.C t * homLinSubst (shearMat s t) (MvPolynomial.pderiv 0 P) +
        homLinSubst (shearMat s t) (MvPolynomial.pderiv 2 P) := by
  have hchain := PNP.CaiChenLiCharNe2HessianCore.pderiv_aeval_affine
    (R := R) (σ := Fin 3) (τ := Fin 3) (fun _ => 0) (fun k j => shearMat s t k j) P 2
  have hfun : (fun k : Fin 3 =>
      MvPolynomial.C (0 : R) + ∑ j : Fin 3, MvPolynomial.C (shearMat s t k j) * MvPolynomial.X j) =
      fun k : Fin 3 => ∑ j : Fin 3, MvPolynomial.C (shearMat s t k j) * MvPolynomial.X j := by
    ext k; simp
  rw [hfun] at hchain
  change MvPolynomial.pderiv 2 (MvPolynomial.aeval
    (fun k : Fin 3 => ∑ j : Fin 3, MvPolynomial.C (shearMat s t k j) * MvPolynomial.X j) P) = _
  rw [hchain, Fin.sum_univ_three]
  simp [shearMat, homLinSubst]

/-- `lineAtInfPoly` under `shearMat s t` shifts the variable by `s`: `h̃(ξ) = h(ξ + s)`. -/
theorem lineAtInfPoly_shear {R : Type*} [CommRing R] (s t : R) (P : MvPolynomial (Fin 3) R) :
    lineAtInfPoly (homLinSubst (shearMat s t) P) =
      (lineAtInfPoly P).comp (Polynomial.X + Polynomial.C s) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [homLinSubst]
  | add P₁ P₂ h₁ h₂ => simp [map_add, Polynomial.add_comp, h₁, h₂]
  | mul_X P₁ i ih =>
      rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, ih]
      congr 1
      fin_cases i <;> simp [shearMat, lineAtInfPoly, homLinSubst, Fin.sum_univ_three]

/-- Preliminary shear transformation (Paper Section 3, pp. 342–343):
Given `p` of degree `n ≥ 1` with `p_{n,0} ≠ 0` and `h(ξ) = p_h(ξ, 1, 0)` splitting into `n`
distinct linear factors `C p_{n,0} * ∏ i : Fin n, (X - C (ξ i))`, applying `shearMat s t` with
`s = ξ 0` and `t = -(∂_z p_h)(s, 1, 0) / h'(s)` yields `pT` with `pT.totalDegree = n`,
`pT_{n,0} = p_{n,0} ≠ 0`, `pT_{0,n} = pT_{0,n-1} = 0`, and `n - 1` distinct nonzero simple roots
`ξ' i = ξ ⟨i + 1, _⟩ - ξ 0` whose product determines the degree-`n` homogeneous part of `pT`. -/
theorem preliminary_shear_transform {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {p : MvPolynomial (Fin 2) K} (hdeg : p.totalDegree = n) (hlead : bivCoeff p n 0 ≠ 0)
    (ξ : Fin n → K) (hinj : Function.Injective ξ)
    (hsplit : lineAtInfPoly (homogenize n p) =
      Polynomial.C (bivCoeff p n 0) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i))) :
    let s : K := ξ ⟨0, hn⟩
    let h' : K := (Polynomial.derivative (lineAtInfPoly (homogenize n p))).eval s
    let t : K := -(MvPolynomial.eval ![s, 1, 0] (MvPolynomial.pderiv 2 (homogenize n p))) / h'
    let pT : MvPolynomial (Fin 2) K := dehomogenize (homLinSubst (shearMat s t) (homogenize n p))
    let ξ' : Fin (n - 1) → K := fun i => ξ ⟨i.val + 1, by omega⟩ - s
    h' ≠ 0 ∧ pT.totalDegree = n ∧ bivCoeff pT n 0 = bivCoeff p n 0 ∧
      bivCoeff pT 0 n = 0 ∧ bivCoeff pT 0 (n - 1) = 0 ∧
      Function.Injective ξ' ∧ (∀ i : Fin (n - 1), ξ' i ≠ 0) ∧
      MvPolynomial.homogeneousComponent n pT =
        MvPolynomial.C (bivCoeff pT n 0) * bivX *
          ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY) := by
  intro s h' t pT ξ'
  have hsep : (lineAtInfPoly (homogenize n p)).Separable := by
    rw [hsplit]
    have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i))).Separable := by
      refine Polynomial.separable_prod ?_ fun i => Polynomial.separable_X_sub_C
      intro i j hij
      have hne : ξ i ≠ ξ j := fun h => hij (hinj h)
      refine ⟨Polynomial.C (ξ j - ξ i)⁻¹, Polynomial.C (ξ i - ξ j)⁻¹, ?_⟩
      have hji : ξ j - ξ i ≠ 0 := sub_ne_zero.mpr hne.symm
      have hij' : ξ i - ξ j ≠ 0 := sub_ne_zero.mpr hne
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one]
      split_ifs <;> field_simp [hji, hij'] <;> ring
    exact hprod.unit_mul ((isUnit_iff_ne_zero.mpr hlead).map Polynomial.C)
  have hs_root : (lineAtInfPoly (homogenize n p)).eval s = 0 := by
    rw [hsplit, Polynomial.eval_mul, Polynomial.eval_prod]
    have hzero : ∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i)).eval s = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp [s])
    rw [hzero, mul_zero]
  have hh'_ne : h' ≠ 0 := by
    have hne := hsep.eval₂_derivative_ne_zero (RingHom.id K) (x := s) hs_root
    exact hne
  have hPT_hom : (homLinSubst (shearMat s t) (homogenize n p)).IsHomogeneous n :=
    homLinSubst_isHomogeneous _ (homogenize_isHomogeneous hdeg.le)
  have hpT_le : pT.totalDegree ≤ n := totalDegree_dehomogenize_le hPT_hom
  have hhom_pT : homogenize n pT = homLinSubst (shearMat s t) (homogenize n p) :=
    homogenize_dehomogenize hPT_hom
  have hlead_eq : bivCoeff pT n 0 = bivCoeff p n 0 := by
    rw [← eval_homogenize_one_zero_zero hpT_le, hhom_pT, eval_homLinSubst]
    have hvec : shearMat s t *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hvec, eval_homogenize_one_zero_zero hdeg.le]
  have hpT_deg : pT.totalDegree = n := by
    apply le_antisymm hpT_le
    by_contra hlt
    exact hlead (hlead_eq ▸ bivCoeff_eq_zero_of_totalDegree_lt (by omega))
  have hpT_0n : bivCoeff pT 0 n = 0 := by
    rw [← eval_homogenize_zero_one_zero hpT_le, hhom_pT, eval_homLinSubst]
    have hvec : shearMat s t *ᵥ ![0, 1, 0] = ![s, 1, 0] := by
      ext i; fin_cases i <;> simp [shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hvec, ← eval_lineAtInfPoly]
    exact hs_root
  have hpT_0n1 : bivCoeff pT 0 (n - 1) = 0 := by
    have hcoeff : bivCoeff pT 0 (n - 1) = ternCoeff (homogenize n pT) 0 (n - 1) 1 := by
      rw [ternCoeff_homogenize hpT_le, ite_eq_left (by omega)]
    rw [hcoeff, ← eval_pderiv_two_zero_one_zero hn (homogenize_isHomogeneous hpT_le), hhom_pT,
      pderiv_two_shear, map_add, map_mul, MvPolynomial.eval_C, eval_homLinSubst, eval_homLinSubst]
    have hvec : shearMat s t *ᵥ ![0, 1, 0] = ![s, 1, 0] := by
      ext i; fin_cases i <;> simp [shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hvec, ← eval_lineAtInfPoly, lineAtInfPoly_pderiv_zero]
    change t * h' + MvPolynomial.eval ![s, 1, 0] (MvPolynomial.pderiv 2 (homogenize n p)) = 0
    simp only [t]
    rw [div_mul_cancel₀ _ hh'_ne, neg_add_cancel]
  have hξ'_inj : Function.Injective ξ' := by
    intro i j hij
    have heq : ξ ⟨i.val + 1, by omega⟩ = ξ ⟨j.val + 1, by omega⟩ := sub_left_inj.mp hij
    have hfin := hinj heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    exact Fin.ext (by omega)
  have hξ'_ne : ∀ i : Fin (n - 1), ξ' i ≠ 0 := by
    intro i h0
    have heq : ξ ⟨i.val + 1, by omega⟩ = ξ ⟨0, hn⟩ := sub_eq_zero.mp h0
    have hfin := hinj heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega
  have hline_pT : lineAtInfPoly (homogenize n pT) =
      Polynomial.C (bivCoeff pT n 0) * Polynomial.X *
        ∏ i : Fin (n - 1), (Polynomial.X - Polynomial.C (ξ' i)) := by
    rw [hhom_pT, lineAtInfPoly_shear, hsplit, hlead_eq, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.prod_comp]
    have hsplit_prod :
        ∏ i : Fin n, ((Polynomial.X - Polynomial.C (ξ i)).comp (Polynomial.X + Polynomial.C s)) =
        Polynomial.X * ∏ i : Fin (n - 1), (Polynomial.X - Polynomial.C (ξ' i)) := by
      cases n with
      | zero => omega
      | succ m =>
          rw [Fin.prod_univ_succ]
          congr 1
          · simp only [s, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
            exact add_sub_cancel_right _ _
          · refine Finset.prod_congr rfl fun i _ => ?_
            simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ξ', map_sub]
            change Polynomial.X + Polynomial.C s - Polynomial.C (ξ i.succ) =
              Polynomial.X - (Polynomial.C (ξ i.succ) - Polynomial.C s)
            ring
    rw [hsplit_prod, mul_assoc]
  have hhom_comp : MvPolynomial.homogeneousComponent n pT =
      MvPolynomial.C (bivCoeff pT n 0) * bivX *
        ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY) := by
    let toUni : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval ![Polynomial.X, 1]
    have hhom_lhs : (MvPolynomial.homogeneousComponent n pT).IsHomogeneous n :=
      MvPolynomial.homogeneousComponent_isHomogeneous n pT
    have hhom_rhs : (MvPolynomial.C (bivCoeff pT n 0) * bivX *
        ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY)).IsHomogeneous n := by
      have h1 : (MvPolynomial.C (bivCoeff pT n 0) * bivX).IsHomogeneous 1 :=
        MvPolynomial.isHomogeneous_C_mul_X _ 0
      have h2 : (∏ i : Fin (n - 1),
          (bivX - MvPolynomial.C (ξ' i) * bivY)).IsHomogeneous (n - 1) := by
        have hp := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin (n - 1)))
          (fun i : Fin (n - 1) => bivX - MvPolynomial.C (ξ' i) * bivY)
          (fun _ => 1) fun i _ =>
            (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X _ 1)
        simpa using hp
      have hm := h1.mul h2
      rwa [show 1 + (n - 1) = n by omega] at hm
    have htoUni_coeff : ∀ (H : MvPolynomial (Fin 2) K), H.IsHomogeneous n →
        ∀ i ≤ n, (toUni H).coeff i = bivCoeff H i (n - i) := by
      intro H hH i hi
      conv_lhs => rw [MvPolynomial.as_sum H]
      rw [map_sum, Polynomial.finsetSum_coeff]
      unfold bivCoeff
      by_cases hmem : bivExp i (n - i) ∈ H.support
      · rw [Finset.sum_eq_single (bivExp i (n - i))]
        · rw [monomial_bivExp]
          simp [toUni]
        · intro m hm hmne
          have hmdeg : m 0 + m 1 = n := by
            have := isHom_mem_degree hH hm
            rw [eq_bivExp m, bivExp_degree] at this
            exact this
          rw [eq_bivExp m, monomial_bivExp]
          simp only [toUni, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
            one_pow, mul_one, Polynomial.coeff_C_mul_X_pow]
          rw [ite_eq_right]
          intro h0
          apply hmne
          have h1 : m 1 = n - i := by omega
          rw [eq_bivExp m, ← h0, h1]
        · intro hnot; exact absurd hmem hnot
      · have hzero : H.coeff (bivExp i (n - i)) = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [hzero]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmdeg : m 0 + m 1 = n := by
          have := isHom_mem_degree hH hm
          rw [eq_bivExp m, bivExp_degree] at this
          exact this
        rw [eq_bivExp m, monomial_bivExp]
        simp only [toUni, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_pow, mul_one, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right]
        intro h0
        apply hmem
        have h1 : m 1 = n - i := by omega
        rw [eq_bivExp m, ← h0, h1] at hm
        exact hm
    have heq_uni : toUni (MvPolynomial.homogeneousComponent n pT) =
        toUni (MvPolynomial.C (bivCoeff pT n 0) * bivX *
          ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY)) := by
      have hlhs : toUni (MvPolynomial.homogeneousComponent n pT) =
          lineAtInfPoly (homogenize n pT) := by
        ext i
        rw [coeff_lineAtInfPoly_homogenize hpT_le]
        by_cases hi : i ≤ n
        · rw [ite_eq_left hi, htoUni_coeff _ hhom_lhs i hi]
          unfold bivCoeff
          rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by rw [bivExp_degree]; omega)]
        · rw [ite_eq_right hi]
          have hle : (toUni (MvPolynomial.homogeneousComponent n pT)).natDegree ≤ n := by
            rw [MvPolynomial.as_sum (MvPolynomial.homogeneousComponent n pT), map_sum]
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
            have hmdeg : m 0 + m 1 = n := by
              have := isHom_mem_degree hhom_lhs hm
              rw [eq_bivExp m, bivExp_degree] at this
              exact this
            rw [eq_bivExp m, monomial_bivExp]
            simp only [toUni, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
              one_pow, mul_one]
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hlhs, hline_pT]
      simp [toUni]
    apply bivPoly_ext
    intro i j
    by_cases hij : i + j = n
    · have hj : j = n - i := by omega
      rw [hj, ← htoUni_coeff _ hhom_lhs i (by omega), ← htoUni_coeff _ hhom_rhs i (by omega),
        heq_uni]
    · change (MvPolynomial.homogeneousComponent n pT).coeff (bivExp i j) =
        (MvPolynomial.C (bivCoeff pT n 0) * bivX *
          ∏ k : Fin (n - 1), (bivX - MvPolynomial.C (ξ' k) * bivY)).coeff (bivExp i j)
      rw [hhom_lhs.coeff_eq_zero (by rw [bivExp_degree]; exact hij),
        hhom_rhs.coeff_eq_zero (by rw [bivExp_degree]; exact hij)]
  exact ⟨hh'_ne, hpT_deg, hlead_eq, hpT_0n, hpT_0n1, hξ'_inj, hξ'_ne, hhom_comp⟩

/-- Full Section 3 preprocessing pipeline: over any algebraically closed field `K` of
characteristic `0`, for every square-free bivariate polynomial `p` of degree `n ≥ 1`, there exists
an invertible `T ∈ GL₃(K)` such that `pT = dehomogenize (homLinSubst T (homogenize n p))` satisfies
all preconditions of Plestenjak's Section 4 algorithm (`pT.totalDegree = n`, `bivCoeff pT n 0 ≠ 0`,
`bivCoeff pT 0 n = bivCoeff pT 0 (n - 1) = 0`, and `n - 1` distinct nonzero simple roots `ξ'`),
and any `HasDetRep K pT n` transports back to `HasDetRep K p n`. -/
theorem plestenjak_sec3_preprocess {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hn : 1 ≤ n) (hdeg : p.totalDegree = n) (hsq : Squarefree p) :
    ∃ (T : Matrix (Fin 3) (Fin 3) K) (ξ' : Fin (n - 1) → K),
      IsUnit T.det ∧
      let pT := dehomogenize (homLinSubst T (homogenize n p))
      pT.totalDegree = n ∧ bivCoeff pT n 0 ≠ 0 ∧
      bivCoeff pT 0 n = 0 ∧ bivCoeff pT 0 (n - 1) = 0 ∧
      Function.Injective ξ' ∧ (∀ i : Fin (n - 1), ξ' i ≠ 0) ∧
      MvPolynomial.homogeneousComponent n pT =
        MvPolynomial.C (bivCoeff pT n 0) * bivX *
          ∏ i : Fin (n - 1), (bivX - MvPolynomial.C (ξ' i) * bivY) ∧
      (HasDetRep K pT n → HasDetRep K p n) := by
  obtain ⟨T₁, hT₁, hdeg₁, hlead₁, hndeg₁, hsep₁⟩ := exists_gl3_separable_line_at_inf hn hdeg hsq
  set p₁ := dehomogenize (homLinSubst T₁ (homogenize n p))
  set h₁ := lineAtInfPoly (homogenize n p₁)
  have hsplits : h₁.Splits := IsAlgClosed.splits h₁
  have hcard : h₁.roots.card = n := by
    rw [← hndeg₁]
    exact hsplits.natDegree_eq_card_roots.symm
  have hnodup : h₁.roots.Nodup := Polynomial.nodup_roots hsep₁
  obtain ⟨L, hL⟩ := Quotient.exists_rep h₁.roots
  have hL_len : L.length = n := by
    simpa [← hL] using hcard
  have hL_nodup : L.Nodup := by
    simpa [← hL] using hnodup
  let ξ : Fin n → K := fun i => L[i.val]'(hL_len ▸ i.isLt)
  have hξ_inj : Function.Injective ξ := fun i j hij =>
    Fin.ext (hL_nodup.getElem_inj_iff.mp hij)
  have hlc : h₁.leadingCoeff = bivCoeff p₁ n 0 := by
    rw [Polynomial.leadingCoeff, hndeg₁, coeff_lineAtInfPoly_homogenize hdeg₁.le, ite_eq_left le_rfl,
      Nat.sub_self]
  have hsplit_eq : h₁ = Polynomial.C (bivCoeff p₁ n 0) *
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (ξ i)) := by
    have hprod := hsplits.eq_prod_roots
    rw [hlc] at hprod
    rw [hprod]
    congr 1
    have hmult : (h₁.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
        (L.map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [← hL]; rfl
    rw [hmult]
    have hfin : (L.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin L.length, (Polynomial.X - Polynomial.C (L[i.val]'i.isLt)) := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp
    subst hL_len
    exact hfin
  have hshear := preliminary_shear_transform hn hdeg₁ hlead₁ ξ hξ_inj hsplit_eq
  set s := ξ ⟨0, hn⟩
  set h' := (Polynomial.derivative h₁).eval s
  set t := -(MvPolynomial.eval ![s, 1, 0] (MvPolynomial.pderiv 2 (homogenize n p₁))) / h'
  have hP₁_eq : homogenize n p₁ = homLinSubst T₁ (homogenize n p) :=
    homogenize_dehomogenize (homLinSubst_isHomogeneous T₁ (homogenize_isHomogeneous hdeg.le))
  let T := T₁ * shearMat s t
  have hT : IsUnit T.det := by
    rw [Matrix.det_mul, det_shearMat, mul_one]; exact hT₁
  have hcomb : homLinSubst T (homogenize n p) = homLinSubst (shearMat s t) (homogenize n p₁) := by
    rw [← homLinSubst_comp, ← hP₁_eq]
  refine ⟨T, fun i => ξ ⟨i.val + 1, by omega⟩ - s, hT, ?_⟩
  simp only [hcomb]
  refine ⟨hshear.2.1, by rw [hshear.2.2.1]; exact hlead₁, hshear.2.2.2.1, hshear.2.2.2.2.1,
    hshear.2.2.2.2.2.1, hshear.2.2.2.2.2.2.1, hshear.2.2.2.2.2.2.2, ?_⟩
  intro hrep
  rw [← hcomb] at hrep
  exact hasDetRep_of_homLinSubst hdeg.le T hT hrep

end PNP.Plestenjak17BivDetTransformCore
