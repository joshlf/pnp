/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Permanent and Low-Degree Polynomial Random Self-Reducibility Core (Lipton 1991)

This module formalizes the algebraic and combinatorial foundation of Richard J. Lipton,
*New directions in testing*, DIMACS Series in Discrete Mathematics and Theoretical Computer
Science, Vol. 2, pp. 191–202 (1991), `doi:10.1090/dimacs/002/13`.

## Contents

1. **Matrix Permanent (`permMat`) and Curve Restrictions (`permCurvePoly`, `permLinePoly`,
   `permQuadPoly`):**
   - Defines `permMat M = ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i)` over any commutative semiring.
   - Proves that restricting `permMat` to an affine line `t ↦ A + t • R` yields an explicit
     univariate polynomial `permLinePoly A R` of degree `≤ n` with `0`-evaluation `permMat A`,
     and restricting to a quadratic curve `t ↦ A + t • R₁ + t² • R₂` yields `permQuadPoly A R₁ R₂`
     of degree `≤ 2 * n` with `0`-evaluation `permMat A`.
   - Proves the characteristic-`2` collapse `permMat_eq_det_zmod2`: over `ZMod 2`, `permMat M`
     equals `M.det` for every `n × n` matrix `M`.
2. **General Multivariate Polynomial Curve Restrictions (`mvPolyRestrictCurve`, `mvPolyLinePoly`,
   `mvPolyQuadPoly`):**
   - Proves that restricting any `P : MvPolynomial (Fin m) F` of total degree `≤ d` to a degree-`k`
     univariate polynomial curve produces a univariate polynomial of degree `≤ k * d`, specializing
     to degree `≤ d` on affine lines (`natDegree_mvPolyLinePoly_le`) and degree `≤ 2 * d` on
     quadratic curves (`natDegree_mvPolyQuadPoly_le`).
3. **Exact Marginal Uniformity and Pairwise Independence (`affineLine_marginal_uniform`,
   `quadCurve_marginal_uniform`, `quadCurve_pairwise_uniform`):**
   - Over any finite field `F` and finite `F`-vector space `V` (instantiated for both
     `Matrix (Fin n) (Fin n) F` and `Fin m → F`), proves via explicit bijections that for any fixed
     target `x` and nonzero scalar `t ≠ 0`, `r ↦ x + t • r` is exact uniform on `V`, and for
     distinct nonzero `t₁ ≠ t₂`, `(r₁, r₂) ↦ (x + t₁ • r₁ + t₁² • r₂, x + t₂ • r₁ + t₂² • r₂)` is
     exact pairwise-independent on `V × V`.
4. **Exact Lagrange Interpolation at `0` (`lagrangePoly`, `lagrangeEvalZero`):**
   - Formalizes both the Lagrange interpolating polynomial and its direct computable `0`-evaluator
     `lagrangeEvalZero`, proves uniqueness of degree-`≤ d` polynomials agreeing on `d + 1` distinct
     points, and establishes exact recovery `lagrangeEvalZero α (fun j => f.eval (α j)) = f.eval 0`
     whenever `f.natDegree ≤ d`.
   - Constructs `k` distinct nonzero evaluation points in any finite field `F` with
     `k < Fintype.card F` (`exists_distinct_nonzero_points`).
-/

namespace PNP.Lipton91PermRandomSelfRedCore

open scoped BigOperators

/-! ## Section 1: Matrix Permanent and Univariate Line / Curve Restrictions -/

/-- The `n × n` matrix permanent `∑_{σ ∈ S_n} ∏_{i < n} M i (σ i)` over any commutative semiring. -/
def permMat {n : ℕ} {F : Type*} [CommSemiring F] (M : Matrix (Fin n) (Fin n) F) : F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)

/-- Ring-homomorphism compatibility of `permMat`. -/
theorem map_permMat {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    φ (permMat M) = permMat (M.map φ) := by
  unfold permMat
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  rfl

/-- Explicit `2 × 2` permanent formula `M 0 0 * M 1 1 + M 0 1 * M 1 0`. -/
theorem permMat_fin_two {F : Type*} [CommSemiring F] (M : Matrix (Fin 2) (Fin 2) F) :
    permMat M = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  unfold permMat
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ 0 := fun h => by
          have := σ.injective (h.trans h0.symm)
          exact absurd this (by decide)
        have hlt : (σ 1).val < 2 := (σ 1).isLt
        have hne : (σ 1).val ≠ 0 := fun hv => h1 (Fin.ext hv)
        have h1eq : σ 1 = 1 := Fin.ext (by omega)
        exact h1eq
    · right
      have h0eq : σ 0 = 1 := by
        have hlt : (σ 0).val < 2 := (σ 0).isLt
        have hne : (σ 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
        exact Fin.ext (by omega)
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa [Equiv.swap_apply_left] using h0eq
      · have h1 : σ 1 ≠ 1 := fun h => by
          have := σ.injective (h.trans h0eq.symm)
          exact absurd this (by decide)
        have hlt : (σ 1).val < 2 := (σ 1).isLt
        have hne : (σ 1).val ≠ 1 := fun hv => h1 (Fin.ext hv)
        have h1eq : σ 1 = 0 := Fin.ext (by omega)
        simpa [Equiv.swap_apply_right] using h1eq
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun τ : Equiv.Perm (Fin 2) => τ 0) h
    exact absurd h0 (by decide)
  rw [huniv, Finset.sum_pair hne]
  simp [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Over `ZMod 2`, every permutation sign casts to `1`, so `permMat` coincides with `Matrix.det`. -/
theorem permMat_eq_det_zmod2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    permMat M = M.det := by
  unfold permMat
  rw [Matrix.det_apply]
  have hinv : ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp
  rw [hinv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsign : (Equiv.Perm.sign σ : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  simp [Units.smul_def, zsmul_eq_mul, hsign]

/-- Restrict the `n × n` permanent to a matrix of univariate polynomials `C i j : Polynomial F`. -/
noncomputable def permCurvePoly {n : ℕ} {F : Type*} [CommSemiring F]
    (C : Matrix (Fin n) (Fin n) (Polynomial F)) : Polynomial F :=
  permMat C

/-- Evaluating `permCurvePoly C` at `t` computes `permMat` of the point-evaluated matrix. -/
theorem eval_permCurvePoly {n : ℕ} {F : Type*} [CommSemiring F]
    (C : Matrix (Fin n) (Fin n) (Polynomial F)) (t : F) :
    (permCurvePoly C).eval t = permMat (Matrix.of fun i j => (C i j).eval t) := by
  unfold permCurvePoly
  exact map_permMat (Polynomial.evalRingHom t) C

/-- If every matrix entry of `C` has polynomial degree `≤ k`, then `permCurvePoly C` has
degree `≤ k * n`. -/
theorem natDegree_permCurvePoly_le {n k : ℕ} {F : Type*} [CommSemiring F]
    (C : Matrix (Fin n) (Fin n) (Polynomial F))
    (hdeg : ∀ i j : Fin n, (C i j).natDegree ≤ k) :
    (permCurvePoly C).natDegree ≤ k * n := by
  unfold permCurvePoly permMat
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i : Fin n, (C i (σ i)).natDegree ≤ ∑ _i : Fin n, k :=
      Finset.sum_le_sum fun i _ => hdeg i (σ i)
    _ = n * k := by simp
    _ = k * n := Nat.mul_comm n k

/-- Univariate affine-line restriction `t ↦ permMat (A + t • R)` of the `n × n` permanent. -/
noncomputable def permLinePoly {n : ℕ} {F : Type*} [CommSemiring F]
    (A R : Matrix (Fin n) (Fin n) F) : Polynomial F :=
  permCurvePoly (Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.C (R i j) * Polynomial.X)

/-- Evaluating `permLinePoly A R` at `t` equals `permMat (A + t • R)`. -/
theorem eval_permLinePoly {n : ℕ} {F : Type*} [CommSemiring F]
    (A R : Matrix (Fin n) (Fin n) F) (t : F) :
    (permLinePoly A R).eval t = permMat (A + t • R) := by
  unfold permLinePoly
  rw [eval_permCurvePoly]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm]

/-- Evaluating `permLinePoly A R` at `0` recovers `permMat A`. -/
theorem eval_zero_permLinePoly {n : ℕ} {F : Type*} [CommSemiring F]
    (A R : Matrix (Fin n) (Fin n) F) :
    (permLinePoly A R).eval 0 = permMat A := by
  rw [eval_permLinePoly, zero_smul, add_zero]

/-- Degree bound for a linear univariate polynomial `C a + C b * X`. -/
theorem natDegree_linear_poly_le {F : Type*} [CommSemiring F] (a b : F) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  rw [Polynomial.natDegree_C]
  refine max_le (Nat.zero_le 1) ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_X_le

/-- **Univariate Line-Restriction Degree Lemma for Permanent:**
`permLinePoly A R` has degree at most `n`. -/
theorem natDegree_permLinePoly_le {n : ℕ} {F : Type*} [CommSemiring F]
    (A R : Matrix (Fin n) (Fin n) F) :
    (permLinePoly A R).natDegree ≤ n := by
  have h := natDegree_permCurvePoly_le (k := 1)
    (Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.C (R i j) * Polynomial.X)
    (fun i j => by simpa only [Matrix.of_apply] using natDegree_linear_poly_le (A i j) (R i j))
  rw [one_mul] at h
  exact h

/-- Univariate quadratic-curve restriction `t ↦ permMat (A + t • R₁ + t² • R₂)` of the
`n × n` permanent. -/
noncomputable def permQuadPoly {n : ℕ} {F : Type*} [CommSemiring F]
    (A R₁ R₂ : Matrix (Fin n) (Fin n) F) : Polynomial F :=
  permCurvePoly (Matrix.of fun i j =>
    Polynomial.C (A i j) + Polynomial.C (R₁ i j) * Polynomial.X +
      Polynomial.C (R₂ i j) * Polynomial.X ^ 2)

/-- Evaluating `permQuadPoly A R₁ R₂` at `t` equals `permMat (A + t • R₁ + (t ^ 2) • R₂)`. -/
theorem eval_permQuadPoly {n : ℕ} {F : Type*} [CommSemiring F]
    (A R₁ R₂ : Matrix (Fin n) (Fin n) F) (t : F) :
    (permQuadPoly A R₁ R₂).eval t = permMat (A + t • R₁ + (t ^ 2) • R₂) := by
  unfold permQuadPoly
  rw [eval_permCurvePoly]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [mul_comm (R₁ i j) t, mul_comm (R₂ i j) (t ^ 2)]

/-- Evaluating `permQuadPoly A R₁ R₂` at `0` recovers `permMat A`. -/
theorem eval_zero_permQuadPoly {n : ℕ} {F : Type*} [CommSemiring F]
    (A R₁ R₂ : Matrix (Fin n) (Fin n) F) :
    (permQuadPoly A R₁ R₂).eval 0 = permMat A := by
  rw [eval_permQuadPoly]
  simp

/-- Degree bound for a quadratic univariate polynomial `C a + C b * X + C c * X ^ 2`. -/
theorem natDegree_quad_poly_le {F : Type*} [CommSemiring F] (a b c : F) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).natDegree ≤
      2 := by
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  refine max_le ((natDegree_linear_poly_le a b).trans (by omega)) ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left 2 Polynomial.natDegree_X_le)

/-- **Univariate Quadratic-Curve Degree Lemma for Permanent:**
`permQuadPoly A R₁ R₂` has degree at most `2 * n`. -/
theorem natDegree_permQuadPoly_le {n : ℕ} {F : Type*} [CommSemiring F]
    (A R₁ R₂ : Matrix (Fin n) (Fin n) F) :
    (permQuadPoly A R₁ R₂).natDegree ≤ 2 * n := by
  exact natDegree_permCurvePoly_le _ (fun i j => natDegree_quad_poly_le (A i j) (R₁ i j) (R₂ i j))

/-! ## Section 2: General Multivariate Polynomial Curve & Line Restrictions -/

/-- Restrict a multivariate polynomial `P : MvPolynomial (Fin m) F` along a tuple of univariate
polynomials `C : Fin m → Polynomial F`. -/
noncomputable def mvPolyRestrictCurve {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (C : Fin m → Polynomial F) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C C P

/-- Evaluating `mvPolyRestrictCurve P C` at `t` evaluates `P` at the point `i ↦ (C i).eval t`. -/
theorem eval_mvPolyRestrictCurve {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (C : Fin m → Polynomial F) (t : F) :
    (mvPolyRestrictCurve P C).eval t = MvPolynomial.eval (fun i => (C i).eval t) P := by
  unfold mvPolyRestrictCurve
  change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C C P) = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
    ext a
    simp
  rw [hC]
  rfl

/-- **General Multivariate Curve-Restriction Degree Lemma:**
If every coordinate curve `C i` has degree `≤ k`, then `mvPolyRestrictCurve P C` has degree at most
`k * P.totalDegree`. -/
theorem natDegree_mvPolyRestrictCurve_le {m k : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (C : Fin m → Polynomial F)
    (hdeg : ∀ i : Fin m, (C i).natDegree ≤ k) :
    (mvPolyRestrictCurve P C).natDegree ≤ k * P.totalDegree := by
  unfold mvPolyRestrictCurve
  rw [MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum : ∑ i : Fin m, ((C i) ^ d i).natDegree ≤ k * d.sum (fun _ e => e) := by
    calc
      ∑ i : Fin m, ((C i) ^ d i).natDegree
          ≤ ∑ i : Fin m, d i * (C i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ i : Fin m, d i * k :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (d i) (hdeg i)
      _ = (∑ i : Fin m, d i) * k := (Finset.sum_mul _ _ _).symm
      _ = k * d.sum (fun _ e => e) := by
            rw [Nat.mul_comm, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hsum.trans (Nat.mul_le_mul_left k (MvPolynomial.le_totalDegree hd))

/-- Univariate affine-line restriction `t ↦ P(x + t • r)` of a multivariate polynomial `P`. -/
noncomputable def mvPolyLinePoly {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r : Fin m → F) : Polynomial F :=
  mvPolyRestrictCurve P (fun i => Polynomial.C (x i) + Polynomial.C (r i) * Polynomial.X)

/-- Evaluating `mvPolyLinePoly P x r` at `t` equals `MvPolynomial.eval (x + t • r) P`. -/
theorem eval_mvPolyLinePoly {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r : Fin m → F) (t : F) :
    (mvPolyLinePoly P x r).eval t = MvPolynomial.eval (x + t • r) P := by
  unfold mvPolyLinePoly
  rw [eval_mvPolyRestrictCurve]
  refine congrArg (fun v => MvPolynomial.eval v P) ?_
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm]

/-- Evaluating `mvPolyLinePoly P x r` at `0` recovers `MvPolynomial.eval x P`. -/
theorem eval_zero_mvPolyLinePoly {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r : Fin m → F) :
    (mvPolyLinePoly P x r).eval 0 = MvPolynomial.eval x P := by
  rw [eval_mvPolyLinePoly, zero_smul, add_zero]

/-- **Univariate Line-Restriction Degree Lemma for Multivariate Polynomials:**
`mvPolyLinePoly P x r` has degree at most `P.totalDegree`. -/
theorem natDegree_mvPolyLinePoly_le {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r : Fin m → F) :
    (mvPolyLinePoly P x r).natDegree ≤ P.totalDegree := by
  have h := natDegree_mvPolyRestrictCurve_le P
    (fun i => Polynomial.C (x i) + Polynomial.C (r i) * Polynomial.X)
    (fun i => natDegree_linear_poly_le (x i) (r i))
  rw [one_mul] at h
  exact h

/-- Univariate quadratic-curve restriction `t ↦ P(x + t • r₁ + t² • r₂)` of `P`. -/
noncomputable def mvPolyQuadPoly {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r₁ r₂ : Fin m → F) : Polynomial F :=
  mvPolyRestrictCurve P (fun i =>
    Polynomial.C (x i) + Polynomial.C (r₁ i) * Polynomial.X +
      Polynomial.C (r₂ i) * Polynomial.X ^ 2)

/-- Evaluating `mvPolyQuadPoly P x r₁ r₂` at `t` equals `MvPolynomial.eval (x + t • r₁ + t² • r₂) P`. -/
theorem eval_mvPolyQuadPoly {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r₁ r₂ : Fin m → F) (t : F) :
    (mvPolyQuadPoly P x r₁ r₂).eval t = MvPolynomial.eval (x + t • r₁ + (t ^ 2) • r₂) P := by
  unfold mvPolyQuadPoly
  rw [eval_mvPolyRestrictCurve]
  refine congrArg (fun v => MvPolynomial.eval v P) ?_
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  rw [mul_comm (r₁ i) t, mul_comm (r₂ i) (t ^ 2)]

/-- Evaluating `mvPolyQuadPoly P x r₁ r₂` at `0` recovers `MvPolynomial.eval x P`. -/
theorem eval_zero_mvPolyQuadPoly {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r₁ r₂ : Fin m → F) :
    (mvPolyQuadPoly P x r₁ r₂).eval 0 = MvPolynomial.eval x P := by
  rw [eval_mvPolyQuadPoly]
  simp

/-- **Univariate Quadratic-Curve Degree Lemma for Multivariate Polynomials:**
`mvPolyQuadPoly P x r₁ r₂` has degree at most `2 * P.totalDegree`. -/
theorem natDegree_mvPolyQuadPoly_le {m : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin m) F) (x r₁ r₂ : Fin m → F) :
    (mvPolyQuadPoly P x r₁ r₂).natDegree ≤ 2 * P.totalDegree := by
  exact natDegree_mvPolyRestrictCurve_le P _
    (fun i => natDegree_quad_poly_le (x i) (r₁ i) (r₂ i))

/-- Degree-`n` multivariate polynomial whose evaluation on flattened matrix coordinates equals
`permMat`. -/
noncomputable def permMvPoly (n : ℕ) (F : Type*) [CommRing F] :
    MvPolynomial (Fin n × Fin n) F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (i, σ i)

/-- Evaluating `permMvPoly n F` at `(i, j) ↦ M i j` computes `permMat M`. -/
theorem eval_permMvPoly {n : ℕ} {F : Type*} [CommRing F] (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial.eval (fun p : Fin n × Fin n => M p.1 p.2) (permMvPoly n F) = permMat M := by
  unfold permMvPoly permMat
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  simp

/-- The multivariate permanent polynomial `permMvPoly n F` has total degree at most `n`. -/
theorem totalDegree_permMvPoly_le (n : ℕ) (F : Type*) [CommRing F] :
    (permMvPoly n F).totalDegree ≤ n := by
  unfold permMvPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : Fin n, (MvPolynomial.X (R := F) (i, σ i)).totalDegree
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
          by_cases hnt : Nontrivial F
          · rw [MvPolynomial.totalDegree_X]
          · rw [not_nontrivial_iff_subsingleton] at hnt
            have h0 : (MvPolynomial.X (R := F) (i, σ i)) = 0 := Subsingleton.elim _ _
            rw [h0, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le 1
    _ = n := by simp

/-! ## Section 3: Exact Marginal Uniformity and Pairwise Independence on Lines and Curves -/

/-- Explicit bijection `r ↦ x + t • r` on an `F`-vector space `V` for any nonzero scalar `t`. -/
def affineLineEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x : V) {t : F} (ht : t ≠ 0) : V ≃ V where
  toFun r := x + t • r
  invFun y := t⁻¹ • (y - x)
  left_inv r := by
    dsimp only
    rw [add_sub_cancel_left, inv_smul_smul₀ ht]
  right_inv y := by
    dsimp only
    rw [smul_inv_smul₀ ht, add_sub_cancel]

/-- **Exact Marginal Uniformity on Affine Lines (`affineLine_marginal_uniform`):**
For any fixed base point `x : V` and nonzero scalar `t ≠ 0`, the number of directions `r : V`
satisfying `P (x + t • r)` equals the exact cardinality of `{y : V | P y}`. -/
theorem affineLine_marginal_uniform {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] (x : V) {t : F} (ht : t ≠ 0) (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter fun r : V => P (x + t • r)).card =
      (Finset.univ.filter fun y : V => P y).card := by
  refine Finset.card_bij (fun r _ => x + t • r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    exact (affineLineEquiv x ht).injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(affineLineEquiv x ht).symm y, ?_, (affineLineEquiv x ht).apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change P ((affineLineEquiv x ht) ((affineLineEquiv x ht).symm y))
    rw [(affineLineEquiv x ht).apply_symm_apply]
    exact hy

/-- Matrix specialization of `affineLine_marginal_uniform`. -/
theorem affineLine_marginal_uniform_mat {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) {t : F} (ht : t ≠ 0)
    (P : Matrix (Fin n) (Fin n) F → Prop) [DecidablePred P] :
    (Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F => P (A + t • R)).card =
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F => P M).card :=
  affineLine_marginal_uniform A ht P

/-- Explicit bijection `(a, r) ↦ (a + t₁ • r, a + t₂ • r)` on `V × V` for any two distinct
scalars `t₁ ≠ t₂` (pairwise independence of random affine lines with random base point). -/
def randomAffineLinePairEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {t₁ t₂ : F} (hne : t₁ ≠ t₂) : (V × V) ≃ (V × V) where
  toFun p := (p.1 + t₁ • p.2, p.1 + t₂ • p.2)
  invFun q :=
    let r := (t₂ - t₁)⁻¹ • (q.2 - q.1)
    (q.1 - t₁ • r, r)
  left_inv p := by
    have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hr : (t₂ - t₁)⁻¹ • ((p.1 + t₂ • p.2) - (p.1 + t₁ • p.2)) = p.2 := by
      have hsub : (p.1 + t₂ • p.2) - (p.1 + t₁ • p.2) = (t₂ - t₁) • p.2 := by
        rw [sub_smul]
        abel
      rw [hsub, inv_smul_smul₀ hdiff]
    ext <;> dsimp only
    · rw [hr, add_sub_cancel_right]
    · exact hr
  right_inv q := by
    have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp only
    ext
    · rw [sub_add_cancel]
    · have hcomb :
          q.1 - t₁ • ((t₂ - t₁)⁻¹ • (q.2 - q.1)) + t₂ • ((t₂ - t₁)⁻¹ • (q.2 - q.1)) =
            q.1 + (t₂ - t₁) • ((t₂ - t₁)⁻¹ • (q.2 - q.1)) := by
        rw [sub_smul]
        abel
      rw [hcomb, smul_inv_smul₀ hdiff, add_sub_cancel]

/-- Quadratic curve evaluation `x + t • r₁ + t² • r₂` in an `F`-vector space `V`. -/
def quadCurvePoint {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x r₁ r₂ : V) (t : F) : V :=
  x + t • r₁ + (t ^ 2) • r₂

/-- Explicit bijection `(r₁, r₂) ↦ (quadCurvePoint x r₁ r₂ t₁, quadCurvePoint x r₁ r₂ t₂)` on
`V × V` for any fixed target `x` and distinct nonzero scalars `t₁ ≠ t₂`. -/
def quadCurvePairEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (x : V) {t₁ t₂ : F} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hne : t₁ ≠ t₂) :
    (V × V) ≃ (V × V) where
  toFun p := (quadCurvePoint x p.1 p.2 t₁, quadCurvePoint x p.1 p.2 t₂)
  invFun q :=
    let u₁ := q.1 - x
    let u₂ := q.2 - x
    let r₂ := (t₂ - t₁)⁻¹ • (t₂⁻¹ • u₂ - t₁⁻¹ • u₁)
    let r₁ := t₁⁻¹ • u₁ - t₁ • r₂
    (r₁, r₂)
  left_inv p := by
    have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp only [quadCurvePoint]
    have hu₁ : t₁⁻¹ • ((x + t₁ • p.1 + t₁ ^ 2 • p.2) - x) = p.1 + t₁ • p.2 := by
      have h1 : (x + t₁ • p.1 + t₁ ^ 2 • p.2) - x = t₁ • (p.1 + t₁ • p.2) := by
        rw [smul_add, smul_smul, ← sq]
        abel
      rw [h1, inv_smul_smul₀ ht₁]
    have hu₂ : t₂⁻¹ • ((x + t₂ • p.1 + t₂ ^ 2 • p.2) - x) = p.1 + t₂ • p.2 := by
      have h2 : (x + t₂ • p.1 + t₂ ^ 2 • p.2) - x = t₂ • (p.1 + t₂ • p.2) := by
        rw [smul_add, smul_smul, ← sq]
        abel
      rw [h2, inv_smul_smul₀ ht₂]
    have hr₂ :
        (t₂ - t₁)⁻¹ •
          (t₂⁻¹ • ((x + t₂ • p.1 + t₂ ^ 2 • p.2) - x) -
            t₁⁻¹ • ((x + t₁ • p.1 + t₁ ^ 2 • p.2) - x)) = p.2 := by
      rw [hu₁, hu₂]
      have hsub : (p.1 + t₂ • p.2) - (p.1 + t₁ • p.2) = (t₂ - t₁) • p.2 := by
        rw [sub_smul]
        abel
      rw [hsub, inv_smul_smul₀ hdiff]
    ext
    · dsimp only
      rw [hr₂, hu₁, add_sub_cancel_right]
    · exact hr₂
  right_inv q := by
    have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    dsimp only [quadCurvePoint]
    set u₁ := q.1 - x
    set u₂ := q.2 - x
    set r₂ := (t₂ - t₁)⁻¹ • (t₂⁻¹ • u₂ - t₁⁻¹ • u₁)
    set r₁ := t₁⁻¹ • u₁ - t₁ • r₂
    ext
    · have h1 : x + t₁ • r₁ + t₁ ^ 2 • r₂ = x + t₁ • (t₁⁻¹ • u₁) := by
        have hr1_def : r₁ = t₁⁻¹ • u₁ - t₁ • r₂ := rfl
        have hsq : t₁ • (t₁ • r₂) = t₁ ^ 2 • r₂ := by
          rw [smul_smul, sq]
        rw [hr1_def, smul_sub, hsq]
        abel
      rw [h1, smul_inv_smul₀ ht₁, add_sub_cancel]
    · have hdiff_r₂ : (t₂ - t₁) • r₂ = t₂⁻¹ • u₂ - t₁⁻¹ • u₁ := by
        exact smul_inv_smul₀ hdiff _
      have hr₁_t₂ : r₁ + t₂ • r₂ = t₂⁻¹ • u₂ := by
        have hstep : r₁ + t₂ • r₂ = t₁⁻¹ • u₁ + (t₂ - t₁) • r₂ := by
          have hr1_def : r₁ = t₁⁻¹ • u₁ - t₁ • r₂ := rfl
          rw [hr1_def, sub_smul]
          abel
        rw [hstep, hdiff_r₂]
        abel
      have h2 : x + t₂ • r₁ + t₂ ^ 2 • r₂ = x + t₂ • (r₁ + t₂ • r₂) := by
        have hsq : t₂ • (t₂ • r₂) = t₂ ^ 2 • r₂ := by
          rw [smul_smul, sq]
        rw [smul_add, hsq]
        abel
      rw [h2, hr₁_t₂, smul_inv_smul₀ ht₂, add_sub_cancel]

/-- **Exact Single-Point Marginal Uniformity on Quadratic Curves (`quadCurve_marginal_uniform`):**
For any fixed base point `x : V` and nonzero scalar `t ≠ 0`, as `(r₁, r₂)` ranges uniformly over
`V × V`, `quadCurvePoint x r₁ r₂ t` hits any predicate `P` exactly `|V| · #{y | P y}` times. -/
theorem quadCurve_marginal_uniform {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] (x : V) {t : F} (ht : t ≠ 0) (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : V × V => P (quadCurvePoint x p.1 p.2 t)).card =
      Fintype.card V * (Finset.univ.filter fun y : V => P y).card := by
  have hprod :
      (Finset.univ.filter fun p : V × V => P (quadCurvePoint x p.1 p.2 t)).card =
        ∑ r₂ : V, (Finset.univ.filter fun r₁ : V => P (quadCurvePoint x r₁ r₂ t)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.card_filter]
  rw [hprod]
  have hrow : ∀ r₂ : V,
      (Finset.univ.filter fun r₁ : V => P (quadCurvePoint x r₁ r₂ t)).card =
        (Finset.univ.filter fun y : V => P y).card := by
    intro r₂
    have hshift :
        (Finset.univ.filter fun r₁ : V => P (quadCurvePoint x r₁ r₂ t)) =
          (Finset.univ.filter fun r₁ : V => P ((x + t ^ 2 • r₂) + t • r₁)) := by
      congr 1
      funext r₁
      simp only [quadCurvePoint, add_right_comm]
    rw [hshift]
    exact affineLine_marginal_uniform (x + t ^ 2 • r₂) ht P
  simp_rw [hrow]
  simp

/-- **Exact Pairwise Independence on Quadratic Curves (`quadCurve_pairwise_uniform`):**
For any fixed target `x : V` and distinct nonzero scalars `t₁ ≠ t₂`, the pair
`(quadCurvePoint x r₁ r₂ t₁, quadCurvePoint x r₁ r₂ t₂)` is exact uniform on `V × V`, so joint
events factor into the exact product of marginals. -/
theorem quadCurve_pairwise_uniform {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] (x : V) {t₁ t₂ : F} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hne : t₁ ≠ t₂)
    (P₁ P₂ : V → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    (Finset.univ.filter fun p : V × V =>
      P₁ (quadCurvePoint x p.1 p.2 t₁) ∧ P₂ (quadCurvePoint x p.1 p.2 t₂)).card =
      (Finset.univ.filter fun y : V => P₁ y).card *
        (Finset.univ.filter fun y : V => P₂ y).card := by
  let e := quadCurvePairEquiv x ht₁ ht₂ hne
  have hbij :
      (Finset.univ.filter fun p : V × V =>
        P₁ (quadCurvePoint x p.1 p.2 t₁) ∧ P₂ (quadCurvePoint x p.1 p.2 t₂)).card =
        ((Finset.univ.filter fun y : V => P₁ y) ×ˢ
          (Finset.univ.filter fun y : V => P₂ y)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hEq : e (e.symm q) = q := e.apply_symm_apply q
      have h1 : quadCurvePoint x (e.symm q).1 (e.symm q).2 t₁ = q.1 := congrArg Prod.fst hEq
      have h2 : quadCurvePoint x (e.symm q).1 (e.symm q).2 t₂ = q.2 := congrArg Prod.snd hEq
      rw [h1, h2]
      exact hq
  rw [hbij, Finset.card_product]

/-- Matrix specialization of `quadCurve_pairwise_uniform`. -/
theorem quadCurve_pairwise_uniform_mat {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (A : Matrix (Fin n) (Fin n) F) {t₁ t₂ : F} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (hne : t₁ ≠ t₂)
    (P₁ P₂ : Matrix (Fin n) (Fin n) F → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    (Finset.univ.filter fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F =>
      P₁ (quadCurvePoint A p.1 p.2 t₁) ∧ P₂ (quadCurvePoint A p.1 p.2 t₂)).card =
      (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F => P₁ M).card *
        (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F => P₂ M).card :=
  quadCurve_pairwise_uniform A ht₁ ht₂ hne P₁ P₂

/-! ## Section 4: Exact Lagrange Interpolation at `0` and Distinct Nonzero Point Selection -/

/-- A nonzero univariate polynomial of degree `≤ d` vanishes on at most `d` elements of any
finset `S` over a field `F`. -/
theorem card_filter_eval_zero_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    {f : Polynomial F} (hf : f ≠ 0) (S : Finset F) :
    (S.filter fun a => f.eval a = 0).card ≤ f.natDegree := by
  have hsub : S.filter (fun a => f.eval a = 0) ⊆ f.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact ha.2
  calc
    (S.filter fun a => f.eval a = 0).card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f

/-- **Polynomial Uniqueness on `d + 1` Distinct Points (`poly_eq_of_eval_eq_on_fin`):**
Two polynomials of degree `≤ d` over a field `F` that agree on `d + 1` distinct points are
identically equal. -/
theorem poly_eq_of_eval_eq_on_fin {d : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {f g : Polynomial F} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    (hagree : ∀ j : Fin (d + 1), f.eval (α j) = g.eval (α j)) :
    f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset F := Finset.univ.image α
  have hS_card : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
  have hfilt : S.filter (fun a => (f - g).eval a = 0) = S := by
    rw [Finset.filter_eq_self]
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    rw [Polynomial.eval_sub, hagree j, sub_self]
  have hle := card_filter_eval_zero_le_natDegree hsub_ne S
  rw [hfilt, hS_card] at hle
  have hdeg : (f - g).natDegree ≤ d := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  omega

/-- The `j`-th Lagrange basis polynomial for evaluation nodes `α : Fin k → F`. -/
noncomputable def lagrangeBasis {k : ℕ} {F : Type*} [Field F]
    (α : Fin k → F) (j : Fin k) : Polynomial F :=
  ∏ i ∈ Finset.univ.erase j,
    Polynomial.C ((α j - α i)⁻¹) * (Polynomial.X - Polynomial.C (α i))

/-- Degree of each Lagrange basis polynomial over `d + 1` nodes is at most `d`. -/
theorem natDegree_lagrangeBasis_le {d : ℕ} {F : Type*} [Field F]
    (α : Fin (d + 1) → F) (j : Fin (d + 1)) :
    (lagrangeBasis α j).natDegree ≤ d := by
  unfold lagrangeBasis
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.univ.erase j,
        (Polynomial.C ((α j - α i)⁻¹) * (Polynomial.X - Polynomial.C (α i))).natDegree
        ≤ ∑ _i ∈ Finset.univ.erase j, 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le Polynomial.natDegree_X_le (by simp))
    _ = (Finset.univ.erase j).card := by simp
    _ = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega

/-- Evaluating `lagrangeBasis α j` at `α j` gives `1` when `α` is injective. -/
theorem eval_lagrangeBasis_self {k : ℕ} {F : Type*} [Field F]
    {α : Fin k → F} (hα : Function.Injective α) (j : Fin k) :
    (lagrangeBasis α j).eval (α j) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  have hne : α j - α i ≠ 0 := sub_ne_zero.mpr fun heq => (Finset.ne_of_mem_erase hi) (hα heq.symm)
  simp [inv_mul_cancel₀ hne]

/-- Evaluating `lagrangeBasis α j` at `α l` (`l ≠ j`) gives `0`. -/
theorem eval_lagrangeBasis_ne {k : ℕ} {F : Type*} [Field F]
    (α : Fin k → F) {j l : Fin k} (hlj : l ≠ j) :
    (lagrangeBasis α j).eval (α l) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩) ?_
  simp

/-- Full Lagrange interpolating polynomial through `(α j, y j)` for `j : Fin k`. -/
noncomputable def lagrangePoly {k : ℕ} {F : Type*} [Field F]
    (α y : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (y j) * lagrangeBasis α j

/-- Degree of `lagrangePoly α y` over `d + 1` nodes is at most `d`. -/
theorem natDegree_lagrangePoly_le {d : ℕ} {F : Type*} [Field F]
    (α y : Fin (d + 1) → F) :
    (lagrangePoly α y).natDegree ≤ d := by
  unfold lagrangePoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun j _ => ?_⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact natDegree_lagrangeBasis_le α j

/-- `lagrangePoly α y` interpolates every sample `(α l, y l)` when `α` is injective. -/
theorem eval_lagrangePoly {k : ℕ} {F : Type*} [Field F]
    {α : Fin k → F} (hα : Function.Injective α) (y : Fin k → F) (l : Fin k) :
    (lagrangePoly α y).eval (α l) = y l := by
  unfold lagrangePoly
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single l]
  · simp [eval_lagrangeBasis_self hα l]
  · intro j _ hjl
    simp [eval_lagrangeBasis_ne α hjl.symm]
  · intro hl
    exact False.elim (hl (Finset.mem_univ l))

/-- Direct computable Lagrange weight for evaluating at `0` from node set `α`. -/
def lagrangeZeroWeight {k : ℕ} {F : Type*} [Field F]
    (α : Fin k → F) (j : Fin k) : F :=
  ∏ i ∈ Finset.univ.erase j, (α j - α i)⁻¹ * (-α i)

/-- Direct computable Lagrange interpolation at `0` from node values `(α j, y j)`. -/
def lagrangeEvalZero {k : ℕ} {F : Type*} [Field F]
    (α y : Fin k → F) : F :=
  ∑ j : Fin k, y j * lagrangeZeroWeight α j

/-- Evaluating `lagrangePoly α y` at `0` equals the direct computable formula `lagrangeEvalZero α y`. -/
theorem eval_zero_lagrangePoly_eq {k : ℕ} {F : Type*} [Field F]
    (α y : Fin k → F) :
    (lagrangePoly α y).eval 0 = lagrangeEvalZero α y := by
  unfold lagrangePoly lagrangeEvalZero lagrangeBasis lagrangeZeroWeight
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- **Exact Lagrange Polynomial Recovery (`lagrangePoly_eq_of_natDegree_le`):**
For any polynomial `f` of degree `≤ d` and `d + 1` distinct nodes `α`, `lagrangePoly` reconstructs
`f` identically. -/
theorem lagrangePoly_eq_of_natDegree_le {d : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    {f : Polynomial F} (hf : f.natDegree ≤ d) :
    lagrangePoly α (fun j => f.eval (α j)) = f := by
  refine poly_eq_of_eval_eq_on_fin (natDegree_lagrangePoly_le α _) hf hα ?_
  intro j
  exact eval_lagrangePoly hα (fun i => f.eval (α i)) j

/-- **Exact Lagrange Recovery at `0` (`lagrangeEvalZero_eq_eval_zero`):**
Given `d + 1` distinct nodes `α` and any polynomial `f` of degree `≤ d`, `lagrangeEvalZero`
recovers `f.eval 0` exactly. -/
theorem lagrangeEvalZero_eq_eval_zero {d : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {α : Fin (d + 1) → F} (hα : Function.Injective α)
    {f : Polynomial F} (hf : f.natDegree ≤ d) :
    lagrangeEvalZero α (fun j => f.eval (α j)) = f.eval 0 := by
  rw [← eval_zero_lagrangePoly_eq, lagrangePoly_eq_of_natDegree_le hα hf]

/-- **Distinct Nonzero Evaluation Points in Finite Fields (`exists_distinct_nonzero_points`):**
Any finite field `F` with `k < Fintype.card F` contains `k` distinct nonzero scalars. -/
theorem exists_distinct_nonzero_points {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : k < Fintype.card F) :
    ∃ α : Fin k → F, Function.Injective α ∧ ∀ j : Fin k, α j ≠ 0 := by
  let U : Finset F := Finset.univ.erase 0
  have hU_card : U.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  have hk_le : k ≤ U.card := by omega
  let e : U ≃ Fin U.card := U.equivFin
  refine ⟨fun j => (e.symm ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩).val, ?_, ?_⟩
  · intro j₁ j₂ h
    have hsub : e.symm ⟨j₁.val, lt_of_lt_of_le j₁.isLt hk_le⟩ =
        e.symm ⟨j₂.val, lt_of_lt_of_le j₂.isLt hk_le⟩ := Subtype.ext h
    have hfin := e.symm.injective hsub
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro j
    have hmem : (e.symm ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩).val ∈ U :=
      (e.symm ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩).property
    exact (Finset.mem_erase.mp hmem).1

end PNP.Lipton91PermRandomSelfRedCore
