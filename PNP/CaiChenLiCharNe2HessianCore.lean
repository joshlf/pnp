/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic

/-!
# Cai–Chen–Li (2010) Characteristic `≠ 2` Hessian Core, Euler Rank Cap & Bordered-Identity Gram Matrix

This module establishes the foundational polynomial, differential, and linear-algebraic machinery
underlying Cai, Chen, and Li's (*Comput. Complex.* **19**(1):37–56, 2010,
`doi:10.1007/s00037-009-0284-2`) quadratic lower bound on the determinantal complexity of the
permanent over fields of characteristic `≠ 2`, together with the characteristic-`p` Euler-identity
Hessian rank obstruction:

1. **Formal Permanent, Determinant, Affine Determinantal Representations & Hessian Chain Rule
   (`Section 1`):**
   - Defines `permPoly R n`, `detPoly R m`, affine determinantal representations `AffineDetRep R f m`,
     formal gradients `formalGrad`, and formal Hessians `formalHessian` over any commutative ring `R`.
   - Proves symmetry (`formalHessian_transpose`) and the exact affine chain rule
     (`formalHessian_aeval_affine`), yielding the Hessian rank monotonicity bound
     `formalHessian_rank_le_of_affineDetRep` over every field `F`.
2. **Determinant Hessian Rank Bound (`Section 2`):**
   - Proves via two-sided invertible reduction to canonical rank-`s` diagonal form `diagZeroPrefix m s`
     that for **every** field `F` (arbitrary characteristic), every `m : ℕ`, and every singular matrix
     `Y₀ : Matrix (Fin m) (Fin m) F` (`Y₀.det = 0`),
     `(formalHessian (detPoly F m) Y₀).rank ≤ 2 * m` (`detPoly_hessian_rank_le_two_mul`).
   - Deduces the fundamental Hessian lower bound `two_mul_ge_hessian_rank_of_affineDetRep`:
     any size-`m` affine determinantal representation of `f` satisfies `(formalHessian f x₀).rank ≤ 2 * m`
     at every zero `x₀` of `f`.
3. **Euler's Identity & Characteristic-`p` Hessian Rank Cap (`Section 3`):**
   - Proves Euler's identity for homogeneous degree-`d` polynomials (`euler_identity_hessian`) and
     specializes to `permPoly`: `formalHessian (permPoly R n) A *ᵥ A = (n - 1) • formalGrad (permPoly R n) A`.
   - Deduces `perm_hessian_rank_le_sq_sub_one_of_char_dvd`: whenever `((n - 1 : ℕ) : F) = 0` (in
     particular, `char F = p` with `p ∣ (n - 1)`) and `A ≠ 0`, `A` lies in `ker(H(perm_n)|_A)`, forcing
     `(formalHessian (permPoly F n) A).rank ≤ n ^ 2 - 1 < n ^ 2`. This rigorously rules out full-rank
     `n²` Hessian arguments when `p ∣ (n - 1)` and explains why Cai–Chen–Li's `(n - 2)(n - 3)`
     off-diagonal submatrix Gram bound avoids that obstruction completely.
4. **Bordered-Identity Matrix `M_n^v` & Lemmas 2.5, 2.6, 2.7 (`Section 4`):**
   - Defines `cclMatrix R n v : Matrix (Fin (n + 1)) (Fin (n + 1)) R` with `M_{n+1,n+1} = v`,
     `M_{i,i} = M_{i,n+1} = M_{n+1,i} = 1` for `i < n`, and `0` elsewhere, and proves
     `perm_cclMatrix : Matrix.permanent (cclMatrix R n v) = v + (n : R)`.
   - Proves exact off-diagonal Hessian entries (`cclMatrix_hessian_offDiag`, CCL Lemma 2.5), all five
     inner-product cases of the truncated `(n² - n) × (n² - n)` Gram matrix `R_v R_vᵀ`
     (`cclGram_entry`, CCL Lemma 2.6), and the equidiagonal matrix determinant formula
     `det_constDiag_constOffDiag` (CCL Lemma 2.7).
-/

set_option autoImplicit false

namespace PNP.CaiChenLiCharNe2HessianCore

open scoped BigOperators Matrix

private theorem ite_pos {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_neg {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ## Section 1: Formal Permanent, Determinant, Affine Representations & Hessian Chain Rule -/

/-- The generic `n × n` matrix of polynomial indeterminates `X (i, j)`. -/
noncomputable def genericMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The formal `n × n` permanent polynomial `∑ σ ∈ S_n, ∏ i, X_{i, σ(i)}`. -/
noncomputable def permPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  Matrix.permanent (genericMatrix R n)

/-- The formal `m × m` determinant polynomial `∑ σ ∈ S_m, sgn(σ) ∏ i, X_{i, σ(i)}`. -/
noncomputable def detPoly (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  Matrix.det (genericMatrix R m)

/-- Evaluating `permPoly R n` at a matrix `M` recovers `Matrix.permanent M`. -/
theorem eval_permPoly {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (Function.uncurry M) (permPoly R n) = Matrix.permanent M := by
  simp only [permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum, map_prod,
    MvPolynomial.eval_X]
  rfl

/-- Evaluating `detPoly R m` at a matrix `M` recovers `Matrix.det M`. -/
theorem eval_detPoly {R : Type*} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    MvPolynomial.eval (Function.uncurry M) (detPoly R m) = Matrix.det M := by
  simp only [detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply, map_sum, map_zsmul,
    map_prod, MvPolynomial.eval_X, Units.smul_def]
  rfl

/-- An affine-linear `m × m` determinantal representation of a multivariate polynomial `f`:
`det (constPart + ∑ s, linPart s * X_s) = f` in `MvPolynomial σ R`. -/
structure AffineDetRep (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ R) (m : ℕ) where
  -- The constant `m × m` matrix `A(0)`.
  constPart : Matrix (Fin m) (Fin m) R
  -- The homogeneous linear coefficients `L_{(i,j), s}` of `A_{i,j}(X)`.
  linPart : (Fin m × Fin m) → σ → R
  -- The formal polynomial identity `det(A(X)) = f(X)`.
  det_eq :
    Matrix.det (Matrix.of fun i j =>
      MvPolynomial.C (constPart i j) +
        ∑ s : σ, MvPolynomial.C (linPart (i, j) s) * MvPolynomial.X s) = f

/-- Predicate asserting that `f` admits an affine determinantal representation of size `m`. -/
def HasDetRep (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ R) (m : ℕ) : Prop :=
  Nonempty (AffineDetRep R f m)

/-- The matrix of affine-linear polynomials `A(X)` associated to an `AffineDetRep`. -/
noncomputable def AffineDetRep.entryPoly {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) (p : Fin m × Fin m) :
    MvPolynomial σ R :=
  MvPolynomial.C (rep.constPart p.1 p.2) +
    ∑ s : σ, MvPolynomial.C (rep.linPart p s) * MvPolynomial.X s

/-- Evaluating an affine determinantal representation at a point `x₀ : σ → R`. -/
def AffineDetRep.evalAt {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) (x₀ : σ → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => rep.constPart i j + ∑ s : σ, rep.linPart (i, j) s * x₀ s

/-- The affine polynomial identity written via `MvPolynomial.aeval rep.entryPoly (detPoly R m) = f`. -/
theorem AffineDetRep.aeval_detPoly_eq {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) :
    MvPolynomial.aeval rep.entryPoly (detPoly R m) = f := by
  trans Matrix.det (Matrix.of fun i j => rep.entryPoly (i, j))
  · simp only [detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply, map_sum, map_zsmul,
      map_prod, MvPolynomial.aeval_X, Units.smul_def]
  · exact rep.det_eq

/-- Evaluating `rep.evalAt x₀` has determinant equal to `MvPolynomial.eval x₀ f`. -/
theorem AffineDetRep.det_evalAt {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m) (x₀ : σ → R) :
    (rep.evalAt x₀).det = MvPolynomial.eval x₀ f := by
  trans MvPolynomial.eval x₀ (Matrix.det (Matrix.of fun i j => rep.entryPoly (i, j)))
  · simp only [Matrix.det_apply, AffineDetRep.evalAt, AffineDetRep.entryPoly, Matrix.of_apply,
      map_sum, map_zsmul, map_prod, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X,
      Units.smul_def]
  · exact congrArg (MvPolynomial.eval x₀) rep.det_eq

/-- Left and right multiplication of an affine determinantal representation by matrices `C, D`
satisfying `C.det * D.det = 1` produces another size-`m` representation of the same polynomial. -/
def AffineDetRep.mulLeftRight {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {m : ℕ} (rep : AffineDetRep R f m)
    (C D : Matrix (Fin m) (Fin m) R) (hCD : C.det * D.det = 1) :
    AffineDetRep R f m where
  constPart := C * rep.constPart * D
  linPart := fun p s => ∑ a : Fin m, ∑ b : Fin m, C p.1 a * rep.linPart (a, b) s * D b p.2
  det_eq := by
    let MC : Matrix (Fin m) (Fin m) (MvPolynomial σ R) := C.map MvPolynomial.C
    let MD : Matrix (Fin m) (Fin m) (MvPolynomial σ R) := D.map MvPolynomial.C
    let MA : Matrix (Fin m) (Fin m) (MvPolynomial σ R) := Matrix.of fun i j =>
      MvPolynomial.C (rep.constPart i j) +
        ∑ s : σ, MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s
    have hEq :
        Matrix.of (fun i j =>
          MvPolynomial.C ((C * rep.constPart * D) i j) +
            ∑ s : σ, MvPolynomial.C
              (∑ a : Fin m, ∑ b : Fin m, C i a * rep.linPart (a, b) s * D b j) *
              MvPolynomial.X s) = MC * MA * MD := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, MC, MD, MA, Matrix.map_apply,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
      have h2 :
          ∑ s : σ, ∑ a : Fin m, ∑ b : Fin m,
            MvPolynomial.C (C i a) * MvPolynomial.C (rep.linPart (a, b) s) *
              MvPolynomial.C (D b j) * MvPolynomial.X s =
          ∑ b : Fin m, ∑ a : Fin m, ∑ s : σ,
            MvPolynomial.C (C i a) * (MvPolynomial.C (rep.linPart (a, b) s) * MvPolynomial.X s) *
              MvPolynomial.C (D b j) := by
        rw [Finset.sum_comm]
        trans ∑ a : Fin m, ∑ b : Fin m, ∑ s : σ,
          MvPolynomial.C (C i a) * (MvPolynomial.C (rep.linPart (a, b) s) * MvPolynomial.X s) *
            MvPolynomial.C (D b j)
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.sum_comm]
      rw [h2]
    rw [hEq, Matrix.det_mul, Matrix.det_mul, rep.det_eq]
    have hdetC : MC.det = MvPolynomial.C C.det := by
      simpa [MC] using (RingHom.map_det MvPolynomial.C C).symm
    have hdetD : MD.det = MvPolynomial.C D.det := by
      simpa [MD] using (RingHom.map_det MvPolynomial.C D).symm
    rw [hdetC, hdetD]
    calc MvPolynomial.C C.det * f * MvPolynomial.C D.det
        = (MvPolynomial.C C.det * MvPolynomial.C D.det) * f := by ring
      _ = MvPolynomial.C (C.det * D.det) * f := by rw [map_mul]
      _ = f := by rw [hCD, map_one, one_mul]

/-- The formal gradient vector `(∂f/∂x_i)(x₀)` of `f : MvPolynomial σ R` evaluated at `x₀`. -/
noncomputable def formalGrad {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (x₀ : σ → R) : σ → R :=
  fun i => MvPolynomial.eval x₀ (MvPolynomial.pderiv i f)

/-- The formal Hessian matrix `(∂²f / ∂x_j ∂x_i)(x₀)` of `f : MvPolynomial σ R` evaluated at `x₀`. -/
noncomputable def formalHessian {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (x₀ : σ → R) : Matrix σ σ R :=
  Matrix.of fun i j => MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))

/-- Formal partial derivatives commute on multivariate polynomials. -/
theorem pderiv_comm {R : Type*} [CommRing R] {σ : Type*} (i j : σ) (f : MvPolynomial σ R) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i f) =
      MvPolynomial.pderiv i (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    classical
    simp only [MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, hij, Ne.symm hij, ↓reduceIte, tsub_zero]
      have hsub : d - Finsupp.single i 1 - Finsupp.single j 1 =
          d - Finsupp.single j 1 - Finsupp.single i 1 := by
        ext k; simp only [Finsupp.tsub_apply]; omega
      rw [hsub]
      congr 1
      ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

/-- The formal Hessian matrix is symmetric. -/
theorem formalHessian_transpose {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (x₀ : σ → R) :
    (formalHessian f x₀)ᵀ = formalHessian f x₀ := by
  ext i j
  simp only [Matrix.transpose_apply, formalHessian, Matrix.of_apply, pderiv_comm]

/-- First-order chain rule for composing a polynomial `g` with affine-linear forms `A`. -/
theorem pderiv_aeval_affine {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ] [Fintype τ]
    (c : τ → R) (L : τ → σ → R) (g : MvPolynomial τ R) (i : σ) :
    MvPolynomial.pderiv i
      (MvPolynomial.aeval
        (fun k => MvPolynomial.C (c k) + ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s) g) =
    ∑ k : τ, MvPolynomial.C (L k i) *
      MvPolynomial.aeval
        (fun k => MvPolynomial.C (c k) + ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s)
        (MvPolynomial.pderiv k g) := by
  classical
  let A : τ → MvPolynomial σ R :=
    fun k => MvPolynomial.C (c k) + ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s
  change MvPolynomial.pderiv i (MvPolynomial.aeval A g) =
    ∑ k : τ, MvPolynomial.C (L k i) * MvPolynomial.aeval A (MvPolynomial.pderiv k g)
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C,
      map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p t hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp,
      MvPolynomial.pderiv_X, Pi.single_apply]
    have hA : MvPolynomial.pderiv i (A t) = MvPolynomial.C (L t i) := by
      simp only [A, map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Derivation.leibniz,
        MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, mul_zero, add_zero]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hA]
    simp only [smul_eq_mul]
    calc
      MvPolynomial.aeval A p * MvPolynomial.C (L t i) +
          A t * ∑ k : τ, MvPolynomial.C (L k i) * MvPolynomial.aeval A (MvPolynomial.pderiv k p)
        = (∑ k : τ, MvPolynomial.C (L k i) *
            (MvPolynomial.aeval A p * (if k = t then (1 : MvPolynomial σ R) else 0))) +
          (∑ k : τ, MvPolynomial.C (L k i) *
            (A t * MvPolynomial.aeval A (MvPolynomial.pderiv k p))) := by
          congr 1
          · rw [Finset.sum_eq_single t]
            · simp [mul_comm]
            · intro k _ hkt; simp [hkt]
            · intro h; exact absurd (Finset.mem_univ t) h
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : τ, MvPolynomial.C (L k i) *
            MvPolynomial.aeval A
              (p * (if k = t then 1 else 0) + MvPolynomial.X t * MvPolynomial.pderiv k p) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_add]
          congr 1
          by_cases hkt : k = t
          · subst hkt; simp [map_add, map_mul, MvPolynomial.aeval_X]
          · simp [hkt, map_mul, MvPolynomial.aeval_X]
      _ = ∑ k : τ, MvPolynomial.C (L k i) *
            MvPolynomial.aeval A
              (p * (if t = k then 1 else 0) + MvPolynomial.X t * MvPolynomial.pderiv k p) := by
          refine Finset.sum_congr rfl fun k _ => by simp only [eq_comm]

/-- Second-order chain rule for formal Hessians under affine-linear substitution:
`H(g ∘ A)|_{x₀} = Lᵀ · H(g)|_{A(x₀)} · L`, where `L : Matrix τ σ R` has entries `L k i`. -/
theorem formalHessian_aeval_affine {R : Type*} [CommRing R] {σ τ : Type*} [Fintype τ] [Fintype σ]
    (c : τ → R) (L : Matrix τ σ R) (g : MvPolynomial τ R) (x₀ : σ → R) :
    formalHessian
      (MvPolynomial.aeval
        (fun k => MvPolynomial.C (c k) + ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s) g) x₀ =
    Lᵀ * formalHessian g (fun k => c k + ∑ s : σ, L k s * x₀ s) * L := by
  let A : τ → MvPolynomial σ R :=
    fun k => MvPolynomial.C (c k) + ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s
  let y₀ : τ → R := fun k => c k + ∑ s : σ, L k s * x₀ s
  have heval_aeval : ∀ h : MvPolynomial τ R,
      MvPolynomial.eval x₀ (MvPolynomial.aeval A h) = MvPolynomial.eval y₀ h := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p t hp =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
      congr 1
      simp [A, y₀, map_add, map_sum, map_mul]
  ext i j
  simp only [formalHessian, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hterm : ∀ k : τ,
      MvPolynomial.eval x₀
        (MvPolynomial.pderiv j (MvPolynomial.C (L k i) * MvPolynomial.aeval A (MvPolynomial.pderiv k g))) =
      L k i *
        ∑ l : τ, L l j * MvPolynomial.eval y₀ (MvPolynomial.pderiv l (MvPolynomial.pderiv k g)) := by
    intro k
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_affine c L (MvPolynomial.pderiv k g) j]
    simp only [map_mul, MvPolynomial.eval_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [heval_aeval]
  have hLHS :
      MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.aeval A g))) =
      ∑ k : τ, L k i *
        ∑ l : τ, L l j * MvPolynomial.eval y₀ (MvPolynomial.pderiv l (MvPolynomial.pderiv k g)) := by
    rw [pderiv_aeval_affine c L g i, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hLHS]
  calc ∑ k : τ, L k i * ∑ l : τ, L l j * MvPolynomial.eval y₀ (MvPolynomial.pderiv l (MvPolynomial.pderiv k g))
      = ∑ k : τ, ∑ l : τ, L k i * MvPolynomial.eval y₀ (MvPolynomial.pderiv l (MvPolynomial.pderiv k g)) * L l j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : τ, (∑ k : τ, L k i * MvPolynomial.eval y₀ (MvPolynomial.pderiv l (MvPolynomial.pderiv k g))) * L l j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm

/-- Hessian rank monotonicity for any affine determinantal representation over a field `F`:
`(formalHessian f x₀).rank ≤ (formalHessian (detPoly F m) (rep.evalAt x₀)).rank`. -/
theorem formalHessian_rank_le_of_affineDetRep {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m) (x₀ : σ → F) :
    (formalHessian f x₀).rank ≤
      (formalHessian (detPoly F m) (Function.uncurry (rep.evalAt x₀))).rank := by
  let L : Matrix (Fin m × Fin m) σ F := Matrix.of rep.linPart
  have hH : formalHessian f x₀ =
      Lᵀ * formalHessian (detPoly F m) (Function.uncurry (rep.evalAt x₀)) * L := by
    have h1 := formalHessian_aeval_affine (Function.uncurry rep.constPart) L (detPoly F m) x₀
    have haeval : MvPolynomial.aeval
        (fun k : Fin m × Fin m =>
          MvPolynomial.C (Function.uncurry rep.constPart k) +
            ∑ s : σ, MvPolynomial.C (L k s) * MvPolynomial.X s)
        (detPoly F m) = f := rep.aeval_detPoly_eq
    have hy0 : (fun k : Fin m × Fin m =>
        Function.uncurry rep.constPart k + ∑ s : σ, L k s * x₀ s) =
        Function.uncurry (rep.evalAt x₀) := by
      ext ⟨i, j⟩
      rfl
    rw [haeval, hy0] at h1
    exact h1
  rw [hH]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-! ## Section 2: Determinant Hessian Rank Bound (`rank(H_det(Y₀)) ≤ 2m` when `det(Y₀) = 0`) -/

/-- The canonical `m × m` diagonal matrix with `m - s` leading zeros and `s` trailing ones. -/
def diagZeroPrefix (R : Type*) [CommRing R] (m s : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if i = j ∧ m - s ≤ i.val then 1 else 0

/-- Product rule for `MvPolynomial.pderiv` over a finite set `s`. -/
private theorem pderiv_finset_prod {R : Type*} [CommRing R] {σ ι : Type*} [DecidableEq ι]
    (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv v (∏ r ∈ s, f r) =
      ∑ r ∈ s, (∏ u ∈ s.erase r, f u) * MvPolynomial.pderiv v (f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f a), Finset.sum_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hra : r ≠ a := fun h => ha (h ▸ hr)
    have ha_er : a ∉ s.erase r := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hra.symm, Finset.prod_insert ha_er]
    ring

/-- Second partial derivative of a column-indexed permutation monomial `∏ r, X (σ r, r)`. -/
private theorem pderiv_pderiv_perm_prod {R : Type*} [CommRing R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (i j k l : Fin m) :
    MvPolynomial.pderiv (k, l) (MvPolynomial.pderiv (i, j)
      (∏ r : Fin m, (MvPolynomial.X (σ r, r) : MvPolynomial (Fin m × Fin m) R))) =
    if σ j = i ∧ σ l = k ∧ j ≠ l then
      ∏ r ∈ (Finset.univ.erase j).erase l, MvPolynomial.X (σ r, r)
    else 0 := by
  classical
  have h1 : MvPolynomial.pderiv (i, j)
      (∏ r : Fin m, (MvPolynomial.X (σ r, r) : MvPolynomial (Fin m × Fin m) R)) =
      if σ j = i then ∏ r ∈ Finset.univ.erase j, MvPolynomial.X (σ r, r) else 0 := by
    rw [pderiv_finset_prod]
    simp only [MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq]
    by_cases hσ : σ j = i
    · rw [ite_pos hσ]
      rw [Finset.sum_eq_single j]
      · simp [hσ]
      · intro r _ hrj
        have : ¬ (σ r = i ∧ r = j) := fun h => hrj h.2
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [ite_neg hσ]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : ¬ (σ r = i ∧ r = j) := fun h => hσ (h.2 ▸ h.1)
      simp [this]
  rw [h1]
  by_cases hσj : σ j = i
  · simp only [hσj, ↓reduceIte, true_and]
    by_cases hcond : σ l = k ∧ j ≠ l
    · rw [ite_pos hcond, pderiv_finset_prod]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single l]
      · simp [hcond.1]
      · intro r _ hrl
        have : ¬ (σ r = k ∧ r = l) := fun h => hrl h.2
        simp [this]
      · intro hl
        exfalso
        exact hl (Finset.mem_erase.mpr ⟨hcond.2.symm, Finset.mem_univ l⟩)
    · rw [ite_neg hcond, pderiv_finset_prod]
      simp only [MvPolynomial.pderiv_X, Pi.single_apply, Prod.mk.injEq]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hneq : ¬ (σ r = k ∧ r = l) := by
        rintro ⟨hrk, rfl⟩
        exact hcond ⟨hrk, hrj.symm⟩
      simp [hneq]
  · simp [hσj]

/-- Explicit Leibniz formula for the Hessian of `detPoly R m` at any matrix `Y`. -/
theorem formalHessian_detPoly_apply {R : Type*} [CommRing R] {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) R) (i j k l : Fin m) :
    formalHessian (detPoly R m) (Function.uncurry Y) (i, j) (k, l) =
      ∑ σ : Equiv.Perm (Fin m),
        if σ i = j ∧ σ k = l ∧ i ≠ k then
          (Equiv.Perm.sign σ : ℤ) • ∏ r ∈ (Finset.univ.erase i).erase k, Y r (σ r)
        else 0 := by
  have hraw : formalHessian (detPoly R m) (Function.uncurry Y) (i, j) (k, l) =
      ∑ τ : Equiv.Perm (Fin m),
        if τ j = i ∧ τ l = k ∧ j ≠ l then
          (Equiv.Perm.sign τ : ℤ) • ∏ r ∈ (Finset.univ.erase j).erase l, Y (τ r) r
        else 0 := by
    simp only [formalHessian, Matrix.of_apply, detPoly, Matrix.det_apply, genericMatrix,
      map_sum, map_zsmul, Units.smul_def]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [pderiv_pderiv_perm_prod]
    split_ifs with h
    · simp only [map_prod, MvPolynomial.eval_X]; rfl
    · simp
  rw [hraw]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun τ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  have hcond_iff : (τ j = i ∧ τ l = k ∧ j ≠ l) ↔ (τ⁻¹ i = j ∧ τ⁻¹ k = l ∧ i ≠ k) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [← h1]; simp, by rw [← h2]; simp, ?_⟩
      intro hik; exact h3 (τ.injective (h1.trans (hik.trans h2.symm)))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [← h1]; simp, by rw [← h2]; simp, ?_⟩
      intro hjl; exact h3 (τ⁻¹.injective (h1.trans (hjl.trans h2.symm)))
  by_cases h : τ j = i ∧ τ l = k ∧ j ≠ l
  · rw [ite_pos h, ite_pos (hcond_iff.mp h)]
    congr 1
    refine Finset.prod_bij (fun r _ => τ r) ?_ ?_ ?_ ?_
    · intro r hr
      have hrl : r ≠ l := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      refine Finset.mem_erase.mpr ⟨fun he => hrl (τ.injective (he.trans h.2.1.symm)),
        Finset.mem_erase.mpr ⟨fun he => hrj (τ.injective (he.trans h.1.symm)), Finset.mem_univ _⟩⟩
    · intro a _ b _ hab; exact τ.injective hab
    · intro u hu
      refine ⟨τ⁻¹ u, ?_, by simp⟩
      have huk : u ≠ k := (Finset.mem_erase.mp hu).1
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      refine Finset.mem_erase.mpr ⟨fun he => huk (by rw [← h.2.1, ← he]; simp),
        Finset.mem_erase.mpr ⟨fun he => hui (by rw [← h.1, ← he]; simp), Finset.mem_univ _⟩⟩
    · intro r _; simp
  · rw [ite_neg h, ite_neg (mt hcond_iff.mpr h)]

/-- Explicit Leibniz formula for the Hessian of `permPoly R n` at any matrix `A`. -/
theorem formalHessian_permPoly_apply {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) :
    formalHessian (permPoly R n) (Function.uncurry A) (i, j) (k, l) =
      ∑ σ : Equiv.Perm (Fin n),
        if σ i = j ∧ σ k = l ∧ i ≠ k then
          ∏ r ∈ (Finset.univ.erase i).erase k, A r (σ r)
        else 0 := by
  have hraw : formalHessian (permPoly R n) (Function.uncurry A) (i, j) (k, l) =
      ∑ τ : Equiv.Perm (Fin n),
        if τ j = i ∧ τ l = k ∧ j ≠ l then
          ∏ r ∈ (Finset.univ.erase j).erase l, A (τ r) r
        else 0 := by
    simp only [formalHessian, Matrix.of_apply, permPoly, Matrix.permanent, genericMatrix, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [pderiv_pderiv_perm_prod]
    split_ifs with h
    · simp only [map_prod, MvPolynomial.eval_X]; rfl
    · simp
  rw [hraw]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun τ => ?_
  simp only [Equiv.inv_apply]
  have hcond_iff : (τ j = i ∧ τ l = k ∧ j ≠ l) ↔ (τ⁻¹ i = j ∧ τ⁻¹ k = l ∧ i ≠ k) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [← h1]; simp, by rw [← h2]; simp, ?_⟩
      intro hik; exact h3 (τ.injective (h1.trans (hik.trans h2.symm)))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [← h1]; simp, by rw [← h2]; simp, ?_⟩
      intro hjl; exact h3 (τ⁻¹.injective (h1.trans (hjl.trans h2.symm)))
  by_cases h : τ j = i ∧ τ l = k ∧ j ≠ l
  · rw [ite_pos h, ite_pos (hcond_iff.mp h)]
    refine Finset.prod_bij (fun r _ => τ r) ?_ ?_ ?_ ?_
    · intro r hr
      have hrl : r ≠ l := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      refine Finset.mem_erase.mpr ⟨fun he => hrl (τ.injective (he.trans h.2.1.symm)),
        Finset.mem_erase.mpr ⟨fun he => hrj (τ.injective (he.trans h.1.symm)), Finset.mem_univ _⟩⟩
    · intro a _ b _ hab; exact τ.injective hab
    · intro u hu
      refine ⟨τ⁻¹ u, ?_, by simp⟩
      have huk : u ≠ k := (Finset.mem_erase.mp hu).1
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      refine Finset.mem_erase.mpr ⟨fun he => huk (by rw [← h.2.1, ← he]; simp),
        Finset.mem_erase.mpr ⟨fun he => hui (by rw [← h.1, ← he]; simp), Finset.mem_univ _⟩⟩
    · intro r _; simp
  · rw [ite_neg h, ite_neg (mt hcond_iff.mpr h)]

/-- Any matrix `Y` over a field `F` of rank `s` can be reduced by invertible left and right
multipliers `C, D` to `diagZeroPrefix F m s`. -/
theorem exists_invertible_mul_eq_diagZeroPrefix {F : Type*} [Field F] {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) F) :
    ∃ (C D : Matrix (Fin m) (Fin m) F),
      IsUnit C.det ∧ IsUnit D.det ∧ C * Y * D = diagZeroPrefix F m Y.rank := by
  classical
  let s : ℕ := Y.rank
  have hs_le : s ≤ m := by
    simpa [s, Fintype.card_fin] using Matrix.rank_le_card_height Y
  let f : (Fin m → F) →ₗ[F] (Fin m → F) := Matrix.mulVecLin Y
  have hdim_range : Module.finrank F (LinearMap.range f) = s := rfl
  have hdim_ker : Module.finrank F (LinearMap.ker f) = m - s := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun, hdim_range] at hrn
    omega
  -- Basis of `ker f` (length `m - s`) and basis of `range f` (length `s`).
  let bKer : Module.Basis (Fin (m - s)) F (LinearMap.ker f) :=
    (Module.finBasis F (LinearMap.ker f)).reindex (finCongr hdim_ker)
  let bRan : Module.Basis (Fin s) F (LinearMap.range f) :=
    (Module.finBasis F (LinearMap.range f)).reindex (finCongr hdim_range)
  -- Pick preimages `preRan : Fin s → (Fin m → F)` with `f (preRan a) = bRan a`.
  have hpre : ∀ a : Fin s, ∃ v : Fin m → F, f v = (bRan a : Fin m → F) := fun a => (bRan a).2
  choose preRan hpreRan using hpre
  -- Define the `m` column vectors of `D`: first `m - s` from `bKer`, last `s` from `preRan`.
  let dVec : Fin m → (Fin m → F) := fun j =>
    if hj : j.val < m - s then (bKer ⟨j.val, hj⟩ : Fin m → F)
    else preRan ⟨j.val - (m - s), by omega⟩
  -- Prove `dVec` is linearly independent, hence a basis of `Fin m → F`.
  have hd_li : LinearIndependent F dVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Apply `f` to `∑ j, g j • dVec j = 0`: the `bKer` part vanishes, leaving `∑ a, ... • bRan a = 0`.
    have hfg : f (∑ j : Fin m, g j • dVec j) = 0 := by rw [hg, map_zero]
    rw [map_sum] at hfg
    have hran_sum : ∑ a : Fin s, g ⟨m - s + a.val, by omega⟩ • (bRan a : Fin m → F) = 0 := by
      have hsplit :
          (∑ j : Fin m, g j • f (dVec j)) =
          ∑ a : Fin s, g ⟨m - s + a.val, by omega⟩ • (bRan a : Fin m → F) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image (fun a : Fin s => (⟨m - s + a.val, by omega⟩ : Fin m))))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            have hnotlt : ¬ (m - s + a.val < m - s) := by omega
            have hsub : m - s + a.val - (m - s) = a.val := by omega
            simp only [dVec, hnotlt, ↓reduceDIte]
            have hfin : (⟨m - s + a.val - (m - s), by omega⟩ : Fin s) = a := Fin.ext hsub
            rw [hfin, hpreRan]
          · intro a _ b _ hab
            exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · intro j _ hj
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
          have hlt : j.val < m - s := by
            by_contra hge
            exact hj ⟨j.val - (m - s), by omega⟩ (Fin.ext (by dsimp; omega))
          have hker : f (dVec j) = 0 := by
            simp only [dVec, hlt, ↓reduceDIte]
            exact (bKer ⟨j.val, hlt⟩).2
          rw [hker, smul_zero]
      rw [← hsplit]
      simpa [map_smul] using hfg
    have hg_hi : ∀ a : Fin s, g ⟨m - s + a.val, by omega⟩ = 0 := by
      have hli := Fintype.linearIndependent_iff.mp
        (bRan.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _))
      exact hli (fun a => g ⟨m - s + a.val, by omega⟩) hran_sum
    -- Now the remaining `bKer` sum is zero, so `g j = 0` for `j < m - s` as well.
    have hker_sum : ∑ a : Fin (m - s), g ⟨a.val, by omega⟩ • (bKer a : Fin m → F) = 0 := by
      have hsplit :
          (∑ j : Fin m, g j • dVec j) =
          ∑ a : Fin (m - s), g ⟨a.val, by omega⟩ • (bKer a : Fin m → F) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image (fun a : Fin (m - s) => (⟨a.val, by omega⟩ : Fin m))))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp only [dVec, a.isLt, ↓reduceDIte]
          · intro a _ b _ hab
            exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j _ hj
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
          have hge : m - s ≤ j.val := by
            by_contra hlt
            exact hj ⟨j.val, Nat.lt_of_not_ge hlt⟩ (Fin.ext rfl)
          have hzero : g j = 0 := by
            have := hg_hi ⟨j.val - (m - s), by omega⟩
            have hjeq : (⟨m - s + (j.val - (m - s)), by omega⟩ : Fin m) = j :=
              Fin.ext (by dsimp; omega)
            rwa [hjeq] at this
          rw [hzero, zero_smul]
      rwa [← hsplit]
    have hg_lo : ∀ a : Fin (m - s), g ⟨a.val, by omega⟩ = 0 := by
      have hli := Fintype.linearIndependent_iff.mp
        (bKer.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _))
      exact hli (fun a => g ⟨a.val, by omega⟩) hker_sum
    intro j
    by_cases hj : j.val < m - s
    · exact hg_lo ⟨j.val, hj⟩
    · have := hg_hi ⟨j.val - (m - s), by omega⟩
      have hjeq : (⟨m - s + (j.val - (m - s)), by omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp; omega)
      rwa [hjeq] at this
  -- Complement `LinearMap.range f` in `Fin m → F` and pick a basis of length `m - s`.
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hdim_Q : Module.finrank F Q = m - s := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hQ
    rw [Module.finrank_fin_fun, hdim_range] at hadd
    omega
  let bQ : Module.Basis (Fin (m - s)) F Q :=
    (Module.finBasis F Q).reindex (finCongr hdim_Q)
  let cVec : Fin m → (Fin m → F) := fun j =>
    if hj : j.val < m - s then (bQ ⟨j.val, hj⟩ : Fin m → F)
    else (bRan ⟨j.val - (m - s), by omega⟩ : Fin m → F)
  have hc_li : LinearIndependent F cVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let uQ : Q := ∑ a : Fin (m - s), g ⟨a.val, by omega⟩ • bQ a
    let uR : LinearMap.range f :=
      ∑ a : Fin s, g ⟨m - s + a.val, by omega⟩ • bRan a
    have hsum : (uQ : Fin m → F) + (uR : Fin m → F) = 0 := by
      have hsplit : ∑ j : Fin m, g j • cVec j = (uQ : Fin m → F) + (uR : Fin m → F) := by
        let S1 : Finset (Fin m) :=
          Finset.univ.image (fun a : Fin (m - s) => (⟨a.val, by omega⟩ : Fin m))
        let S2 : Finset (Fin m) :=
          Finset.univ.image (fun a : Fin s => (⟨m - s + a.val, by omega⟩ : Fin m))
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
          obtain ⟨a, rfl⟩ := hx1
          obtain ⟨b, hb⟩ := hx2
          have := congrArg Fin.val hb; dsimp at this; omega
        have hunion : S1 ∪ S2 = Finset.univ := by
          ext j
          simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            iff_true]
          by_cases hj : j.val < m - s
          · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · exact Or.inr ⟨⟨j.val - (m - s), by omega⟩, Fin.ext (by dsimp; omega)⟩
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · simp only [uQ, S1, Submodule.coe_sum, Submodule.coe_smul_of_tower]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp only [cVec, a.isLt, ↓reduceDIte]
          · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · simp only [uR, S2, Submodule.coe_sum, Submodule.coe_smul_of_tower]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            have hnotlt : ¬ (m - s + a.val < m - s) := by omega
            have hfin : (⟨m - s + a.val - (m - s), by omega⟩ : Fin s) = a :=
              Fin.ext (by dsimp; omega)
            simp only [cVec, hnotlt, ↓reduceDIte, hfin]
          · intro a _ b _ hab
            exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      rwa [← hsplit]
    have huR_mem : (uR : Fin m → F) ∈ LinearMap.range f ⊓ Q := by
      refine ⟨uR.2, ?_⟩
      have heq : (uR : Fin m → F) = -(uQ : Fin m → F) := eq_neg_of_add_eq_zero_right hsum
      rw [heq]
      exact Q.neg_mem uQ.2
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at huR_mem
    have huR_zero : uR = 0 := Subtype.ext huR_mem
    have huQ_zero : uQ = 0 := Subtype.ext (by rw [huR_mem, add_zero] at hsum; exact hsum)
    have hg_hi : ∀ a : Fin s, g ⟨m - s + a.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bRan.linearIndependent _ huR_zero
    have hg_lo : ∀ a : Fin (m - s), g ⟨a.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bQ.linearIndependent _ huQ_zero
    intro j
    by_cases hj : j.val < m - s
    · exact hg_lo ⟨j.val, hj⟩
    · have := hg_hi ⟨j.val - (m - s), by omega⟩
      have hjeq : (⟨m - s + (j.val - (m - s)), by omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp; omega)
      rwa [hjeq] at this
  -- Helper: a square matrix whose columns are linearly independent has unit determinant.
  have hunit_of_li : ∀ (v : Fin m → (Fin m → F)), LinearIndependent F v →
      IsUnit ((Matrix.of v)ᵀ).det := by
    intro v hv
    let M : Matrix (Fin m) (Fin m) F := (Matrix.of v)ᵀ
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hsum : ∑ j : Fin m, w j • v j = 0 := by
        ext i
        have hi : (w ᵥ* Matrix.of v) i = 0 := by
          simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using congrFun hw i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.of_apply] using hi
      have hw0 := Fintype.linearIndependent_iff.mp hv w hsum
      exact funext hw0
    have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    -- Build a right inverse matrix `N` from surjectivity of `M.mulVecLin`.
    choose nCol hnCol using fun j : Fin m => hsurj (Pi.single j (1 : F))
    let N : Matrix (Fin m) (Fin m) F := (Matrix.of nCol)ᵀ
    have hMN : M * N = 1 := by
      ext i j
      have hcol := congrFun (hnCol j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        using hcol
    exact IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
  -- Form invertible matrices `D` (columns `dVec`) and `C_inv` (columns `cVec`), and set `C = C_inv⁻¹`.
  let D : Matrix (Fin m) (Fin m) F := (Matrix.of dVec)ᵀ
  let Cinv : Matrix (Fin m) (Fin m) F := (Matrix.of cVec)ᵀ
  have hD_unit : IsUnit D.det := hunit_of_li dVec hd_li
  have hCinv_unit : IsUnit Cinv.det := hunit_of_li cVec hc_li
  let C : Matrix (Fin m) (Fin m) F := Cinv⁻¹
  have hC_unit : IsUnit C.det := by
    have hmul : C.det * Cinv.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hCinv_unit, Matrix.det_one]
    exact IsUnit.of_mul_eq_one Cinv.det hmul
  refine ⟨C, D, hC_unit, hD_unit, ?_⟩
  -- Show `Y * D = Cinv * diagZeroPrefix F m s`, then left-multiply by `C = Cinv⁻¹`.
  have hYD : Y * D = Cinv * diagZeroPrefix F m s := by
    ext i j
    have hLHS : (Y * D) i j = f (dVec j) i := by
      simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, D,
        Matrix.transpose_apply, Matrix.of_apply]
    have hRHS : (Cinv * diagZeroPrefix F m s) i j =
        if m - s ≤ j.val then cVec j i else 0 := by
      simp only [Matrix.mul_apply, Cinv, Matrix.transpose_apply, Matrix.of_apply, diagZeroPrefix]
      by_cases hj : m - s ≤ j.val
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · simp [hkj]
    rw [hLHS, hRHS]
    by_cases hj : j.val < m - s
    · have hnotge : ¬ (m - s ≤ j.val) := by omega
      simp only [hnotge, ↓reduceIte]
      have hker : f (dVec j) = 0 := by
        simp only [dVec, hj, ↓reduceDIte]
        exact (bKer ⟨j.val, hj⟩).2
      rw [hker]; rfl
    · have hge : m - s ≤ j.val := by omega
      simp only [hge, ↓reduceIte, dVec, cVec, hj, ↓reduceDIte, hpreRan]
  calc C * Y * D = C * (Y * D) := Matrix.mul_assoc C Y D
    _ = C * (Cinv * diagZeroPrefix F m s) := by rw [hYD]
    _ = (C * Cinv) * diagZeroPrefix F m s := (Matrix.mul_assoc C Cinv _).symm
    _ = diagZeroPrefix F m s := by
        rw [Matrix.nonsing_inv_mul _ hCinv_unit, Matrix.one_mul]

/-- The determinant Hessian rank is invariant under two-sided multiplication `Y ↦ C * Y * D`
by invertible matrices `C, D`. -/
theorem formalHessian_detPoly_rank_mulLeftRight {F : Type*} [Field F] {m : ℕ}
    (Y C D : Matrix (Fin m) (Fin m) F) (hC : IsUnit C.det) (hD : IsUnit D.det) :
    (formalHessian (detPoly F m) (Function.uncurry Y)).rank =
      (formalHessian (detPoly F m) (Function.uncurry (C * Y * D))).rank := by
  have hCD : IsUnit (C.det * D.det) := hC.mul hD
  have hCD_ne : C.det * D.det ≠ 0 := hCD.ne_zero
  -- Let `L` be the linear map `X ↦ C * X * D` on `M_m(F)`.
  let L : Matrix (Fin m × Fin m) (Fin m × Fin m) F :=
    Matrix.of fun p q => C p.1 q.1 * D q.2 p.2
  have haeval : MvPolynomial.aeval
      (fun k : Fin m × Fin m =>
        MvPolynomial.C (0 : F) +
          ∑ s : Fin m × Fin m, MvPolynomial.C (L k s) * MvPolynomial.X s)
      (detPoly F m) =
      MvPolynomial.C (C.det * D.det) * detPoly F m := by
    have hmat :
        Matrix.of (fun i j =>
          MvPolynomial.C (0 : F) +
            ∑ s : Fin m × Fin m, MvPolynomial.C (L (i, j) s) * MvPolynomial.X s) =
        C.map MvPolynomial.C * genericMatrix F m * D.map MvPolynomial.C := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, map_zero, zero_add, L, Fintype.sum_prod_type]
      change (∑ a : Fin m, ∑ b : Fin m, MvPolynomial.C (C i a * D b j) * MvPolynomial.X (a, b)) =
        ∑ b : Fin m, (∑ a : Fin m, MvPolynomial.C (C i a) * MvPolynomial.X (a, b)) * MvPolynomial.C (D b j)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by rw [map_mul]; ring
    have hLHS : MvPolynomial.aeval
        (fun k : Fin m × Fin m =>
          MvPolynomial.C (0 : F) +
            ∑ s : Fin m × Fin m, MvPolynomial.C (L k s) * MvPolynomial.X s)
        (detPoly F m) =
        Matrix.det (Matrix.of (fun i j =>
          MvPolynomial.C (0 : F) +
            ∑ s : Fin m × Fin m, MvPolynomial.C (L (i, j) s) * MvPolynomial.X s)) := by
      simp only [detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply, map_sum, map_zsmul,
        map_prod, MvPolynomial.aeval_X, Units.smul_def]
    rw [hLHS, hmat, Matrix.det_mul, Matrix.det_mul]
    have hdetC :
        (C.map (MvPolynomial.C : F →+* MvPolynomial (Fin m × Fin m) F)).det =
          MvPolynomial.C C.det :=
      (RingHom.map_det (MvPolynomial.C : F →+* MvPolynomial (Fin m × Fin m) F) C).symm
    have hdetD :
        (D.map (MvPolynomial.C : F →+* MvPolynomial (Fin m × Fin m) F)).det =
          MvPolynomial.C D.det :=
      (RingHom.map_det (MvPolynomial.C : F →+* MvPolynomial (Fin m × Fin m) F) D).symm
    rw [hdetC, hdetD]
    change MvPolynomial.C C.det * detPoly F m * MvPolynomial.C D.det = _
    rw [map_mul]; ring
  have hy0 : (fun k : Fin m × Fin m =>
      (0 : F) + ∑ s : Fin m × Fin m, L k s * Function.uncurry Y s) =
      Function.uncurry (C * Y * D) := by
    ext ⟨i, j⟩
    simp only [zero_add, L, Matrix.of_apply, Fintype.sum_prod_type]
    change (∑ a : Fin m, ∑ b : Fin m, C i a * D b j * Y a b) =
      ∑ b : Fin m, (∑ a : Fin m, C i a * Y a b) * D b j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hHess_smul : formalHessian (MvPolynomial.C (C.det * D.det) * detPoly F m) (Function.uncurry Y) =
      (C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y) := by
    ext p q
    simp only [formalHessian, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Derivation.leibniz, MvPolynomial.pderiv_C, mul_zero, add_zero, map_mul, MvPolynomial.eval_C]
  have hChain := formalHessian_aeval_affine (fun _ => (0 : F)) L (detPoly F m) (Function.uncurry Y)
  rw [haeval, hy0, hHess_smul] at hChain
  have hle1 : (formalHessian (detPoly F m) (Function.uncurry Y)).rank ≤
      (formalHessian (detPoly F m) (Function.uncurry (C * Y * D))).rank := by
    have hsc : ((C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y)).rank =
        (formalHessian (detPoly F m) (Function.uncurry Y)).rank := by
      have hsm : (C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y) =
          Matrix.scalar (Fin m × Fin m) (C.det * D.det) *
            formalHessian (detPoly F m) (Function.uncurry Y) := by
        ext p q; simp [Matrix.scalar_apply]
      have hinv : formalHessian (detPoly F m) (Function.uncurry Y) =
          Matrix.scalar (Fin m × Fin m) (C.det * D.det)⁻¹ *
            ((C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y)) := by
        ext p q
        simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
          inv_mul_cancel_left₀ hCD_ne]
      refine le_antisymm ?_ ?_
      · rw [hsm]; exact Matrix.rank_mul_le_right _ _
      · calc (formalHessian (detPoly F m) (Function.uncurry Y)).rank
            = (Matrix.scalar (Fin m × Fin m) (C.det * D.det)⁻¹ *
                ((C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y))).rank :=
              congrArg Matrix.rank hinv
          _ ≤ ((C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y)).rank :=
              Matrix.rank_mul_le_right _ _
    rw [← hsc, hChain]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  -- Reverse direction using `Linv` (`X ↦ C⁻¹ * X * D⁻¹`).
  have hle2 : (formalHessian (detPoly F m) (Function.uncurry (C * Y * D))).rank ≤
      (formalHessian (detPoly F m) (Function.uncurry Y)).rank := by
    let Linv : Matrix (Fin m × Fin m) (Fin m × Fin m) F :=
      Matrix.of fun p q => C⁻¹ p.1 q.1 * D⁻¹ q.2 p.2
    have hLL' : L * Linv = 1 := by
      ext ⟨i, j⟩ ⟨a, b⟩
      simp only [Matrix.mul_apply, Linv, L, Matrix.of_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq]
      have hfactor :
          ∑ r : Fin m, ∑ c : Fin m, C i r * D c j * (C⁻¹ r a * D⁻¹ b c) =
          (∑ r : Fin m, C i r * C⁻¹ r a) * (∑ c : Fin m, D⁻¹ b c * D c j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfactor]
      have h1 : ∑ r : Fin m, C i r * C⁻¹ r a = (1 : Matrix (Fin m) (Fin m) F) i a := by
        simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv C hC) i) a
      have h2 : ∑ c : Fin m, D⁻¹ b c * D c j = (1 : Matrix (Fin m) (Fin m) F) b j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.nonsing_inv_mul D hD) b) j
      rw [h1, h2, Matrix.one_apply, Matrix.one_apply]
      by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hia, hjb, eq_comm]
    have hLLT' : Linvᵀ * Lᵀ = 1 := by
      rw [← Matrix.transpose_mul, hLL', Matrix.transpose_one]
    have hsolve : formalHessian (detPoly F m) (Function.uncurry (C * Y * D)) =
        Linvᵀ * ((C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y)) * Linv := by
      rw [hChain]
      symm
      calc Linvᵀ * (Lᵀ * formalHessian (detPoly F m) (Function.uncurry (C * Y * D)) * L) * Linv
          = (Linvᵀ * Lᵀ) * formalHessian (detPoly F m) (Function.uncurry (C * Y * D)) * (L * Linv) := by
            simp [Matrix.mul_assoc]
        _ = formalHessian (detPoly F m) (Function.uncurry (C * Y * D)) := by
            rw [hLLT', hLL', Matrix.one_mul, Matrix.mul_one]
    rw [hsolve]
    have hsc : ((C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y)).rank ≤
        (formalHessian (detPoly F m) (Function.uncurry Y)).rank := by
      have hsm : (C.det * D.det) • formalHessian (detPoly F m) (Function.uncurry Y) =
          Matrix.scalar (Fin m × Fin m) (C.det * D.det) *
            formalHessian (detPoly F m) (Function.uncurry Y) := by
        ext p q; simp [Matrix.scalar_apply]
      rw [hsm]; exact Matrix.rank_mul_le_right _ _
    exact le_trans (Matrix.rank_mul_le_left _ _) (le_trans (Matrix.rank_mul_le_right _ _) hsc)
  exact le_antisymm hle1 hle2

/-- Helper: for a permutation `σ` contributing a nonzero product in `H_det(diagZeroPrefix F m s)`
at `((i, j), (k, l))`, every `r ∉ {i, k}` must satisfy `σ r = r` and `m - s ≤ r.val`. -/
private theorem diagZeroPrefix_perm_prod_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {m s : ℕ} {σ : Equiv.Perm (Fin m)} {i k : Fin m}
    (h : ∏ r ∈ (Finset.univ.erase i).erase k, diagZeroPrefix R m s r (σ r) ≠ 0) :
    ∀ r : Fin m, r ≠ i → r ≠ k → σ r = r ∧ m - s ≤ r.val := by
  intro r hri hrk
  have hr : r ∈ (Finset.univ.erase i).erase k :=
    Finset.mem_erase.mpr ⟨hrk, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩
  have hne : diagZeroPrefix R m s r (σ r) ≠ 0 := by
    intro h0
    exact h (Finset.prod_eq_zero hr h0)
  simp only [diagZeroPrefix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Classical.not_not] at hne
  exact ⟨hne.1.symm, hne.2⟩

/-- Upper bound on the finrank of the span of an indexed finite family of vectors. -/
private theorem finrank_span_range_le {F V ι : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype ι] (f : ι → V) :
    Module.finrank F (Submodule.span F (Set.range f)) ≤ Fintype.card ι := by
  rw [← Fintype.range_linearCombination]
  calc Module.finrank F (LinearMap.range (Fintype.linearCombination F f))
      ≤ Module.finrank F (ι → F) := LinearMap.finrank_range_le _
    _ = Fintype.card ι := by rw [Module.finrank_pi_fintype]; simp

/-- Case 2 (`m - s = 2`) of `formalHessian_detPoly_diagZeroPrefix_rank_le`. -/
private theorem formalHessian_detPoly_diagZeroPrefix_rank_le_of_add_two {F : Type*} [Field F]
    {m s : ℕ} (h2 : s + 2 = m) :
    (formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))).rank ≤ 2 * m := by
  classical
  let H := formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))
  change H.rank ≤ 2 * m
  have hsupp : ∀ p q : Fin m × Fin m, ¬ (p.1.val < 2 ∧ p.2.val < 2) → H p q = 0 := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hnot
    simp only [H, formalHessian_detPoly_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hcond
    · rcases hcond with ⟨hσi, hσk, _⟩
      have hprod : ∏ r ∈ (Finset.univ.erase i).erase k, diagZeroPrefix F m s r (σ r) = 0 := by
        by_contra hne
        have hall := diagZeroPrefix_perm_prod_ne_zero hne
        let r0 : Fin m := ⟨0, by omega⟩
        let r1 : Fin m := ⟨1, by omega⟩
        have h0in : r0 = i ∨ r0 = k := by
          by_contra h
          push Not at h
          have := (hall r0 h.1 h.2).2; dsimp [r0] at this; omega
        have h1in : r1 = i ∨ r1 = k := by
          by_contra h
          push Not at h
          have := (hall r1 h.1 h.2).2; dsimp [r1] at this; omega
        have hi_lt : i.val < 2 := by
          rcases h0in with h0 | h0 <;> rcases h1in with h1 | h1
          · rw [← h0]; exact Nat.zero_lt_two
          · rw [← h0]; exact Nat.zero_lt_two
          · rw [← h1]; exact Nat.one_lt_two
          · exfalso; have := congrArg Fin.val (h0.trans h1.symm); dsimp [r0, r1] at this; omega
        have hk_lt : k.val < 2 := by
          rcases h0in with h0 | h0 <;> rcases h1in with h1 | h1
          · exfalso; have := congrArg Fin.val (h0.trans h1.symm); dsimp [r0, r1] at this; omega
          · rw [← h1]; exact Nat.one_lt_two
          · rw [← h0]; exact Nat.zero_lt_two
          · rw [← h0]; exact Nat.zero_lt_two
        have hj_lt : j.val < 2 := by
          by_contra hge
          have hji : j ≠ i := fun h => hge (h ▸ hi_lt)
          have hjk : j ≠ k := fun h => hge (h ▸ hk_lt)
          have hfix : σ j = j := (hall j hji hjk).1
          have : i = j := σ.injective (hσi.trans hfix.symm)
          exact hji this.symm
        exact hnot ⟨hi_lt, hj_lt⟩
      rw [hprod, smul_zero]
    · rfl
  let g : Fin 2 × Fin 2 → ((Fin m × Fin m) → F) := fun x =>
    Pi.single (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩) (1 : F)
  have hrange_le : LinearMap.range H.mulVecLin ≤ Submodule.span F (Set.range g) := by
    rintro _ ⟨v, rfl⟩
    have hdecomp : H.mulVecLin v =
        ∑ x : Fin 2 × Fin 2, (H.mulVecLin v (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩)) • g x := by
      ext ⟨i, j⟩
      simp only [Finset.sum_apply, Pi.smul_apply, g, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      by_cases hij : i.val < 2 ∧ j.val < 2
      · let x0 : Fin 2 × Fin 2 := (⟨i.val, hij.1⟩, ⟨j.val, hij.2⟩)
        rw [Finset.sum_eq_single x0]
        · simp [x0]
        · intro x _ hxx0
          have hne : (i, j) ≠ (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩) := by
            intro heq
            apply hxx0
            exact Prod.ext (Fin.ext (congrArg (fun p : Fin m × Fin m => p.1.val) heq).symm)
              (Fin.ext (congrArg (fun p : Fin m × Fin m => p.2.val) heq).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ x0) h
      · rw [Finset.sum_eq_zero]
        · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun q _ => by rw [hsupp (i, j) q hij, zero_mul]
        · intro x _
          have hne : (i, j) ≠ (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩) := by
            intro heq
            apply hij
            have h1 := congrArg (fun p : Fin m × Fin m => p.1.val) heq
            have h2 := congrArg (fun p : Fin m × Fin m => p.2.val) heq
            dsimp at h1 h2
            exact ⟨h1 ▸ x.1.isLt, h2 ▸ x.2.isLt⟩
          simp [hne]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  have hrank : H.rank ≤ 4 := by
    calc H.rank = Module.finrank F (LinearMap.range H.mulVecLin) := rfl
      _ ≤ Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hrange_le
      _ ≤ Fintype.card (Fin 2 × Fin 2) := finrank_span_range_le g
      _ = 4 := by decide
  omega

/-- Case 3 (`m - s = 1`) of `formalHessian_detPoly_diagZeroPrefix_rank_le`. -/
private theorem formalHessian_detPoly_diagZeroPrefix_rank_le_of_add_one {F : Type*} [Field F]
    {m s : ℕ} (h1 : s + 1 = m) :
    (formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))).rank ≤ 2 * m := by
  classical
  let H := formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))
  change H.rank ≤ 2 * m
  have hs1 : m - s = 1 := by omega
  let z0 : Fin m := ⟨0, by omega⟩
  have hentry : ∀ i j k l : Fin m, H (i, j) (k, l) =
      if i = z0 ∧ j = z0 ∧ k = l ∧ k ≠ z0 then 1
      else if k = z0 ∧ l = z0 ∧ i = j ∧ i ≠ z0 then 1
      else if i = z0 ∧ l = z0 ∧ j = k ∧ j ≠ z0 then -1
      else if j = z0 ∧ k = z0 ∧ i = l ∧ i ≠ z0 then -1
      else 0 := by
    intro i j k l
    simp only [H, formalHessian_detPoly_apply]
    have honly : ∀ σ : Equiv.Perm (Fin m),
        (if σ i = j ∧ σ k = l ∧ i ≠ k then
          (Equiv.Perm.sign σ : ℤ) • ∏ r ∈ (Finset.univ.erase i).erase k,
            diagZeroPrefix F m s r (σ r)
         else 0) =
        if σ i = j ∧ σ k = l ∧ i ≠ k ∧ (∀ r, r ≠ i → r ≠ k → σ r = r) ∧
            (i = z0 ∨ k = z0) then
          (Equiv.Perm.sign σ : ℤ) • (1 : F)
        else 0 := by
      intro σ
      by_cases hcond : σ i = j ∧ σ k = l ∧ i ≠ k
      · rw [ite_pos hcond]
        by_cases hprod : ∏ r ∈ (Finset.univ.erase i).erase k, diagZeroPrefix F m s r (σ r) = 0
        · rw [hprod, smul_zero]
          symm
          refine ite_neg ?_
          rintro ⟨_, _, _, hfix, h0⟩
          have hprod1 : ∏ r ∈ (Finset.univ.erase i).erase k, diagZeroPrefix F m s r (σ r) = 1 := by
            refine Finset.prod_eq_one fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hrz : r ≠ z0 := by
              rcases h0 with rfl | rfl
              · exact hri
              · exact hrk
            have hge1 : m - s ≤ r.val := by
              have : r.val ≠ 0 := fun h0v => hrz (Fin.ext h0v)
              omega
            simp only [diagZeroPrefix, Matrix.of_apply, hfix r hri hrk, hge1, and_self, ↓reduceIte]
          exact one_ne_zero (hprod1.symm.trans hprod)
        · have hall := diagZeroPrefix_perm_prod_ne_zero hprod
          have h0 : i = z0 ∨ k = z0 := by
            by_contra h
            push Not at h
            have := (hall z0 h.1.symm h.2.symm).2
            dsimp [z0] at this; omega
          have hfix : ∀ r, r ≠ i → r ≠ k → σ r = r := fun r ha hb => (hall r ha hb).1
          have hprod1 : ∏ r ∈ (Finset.univ.erase i).erase k, diagZeroPrefix F m s r (σ r) = 1 := by
            refine Finset.prod_eq_one fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
            have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have h1' := (hall r hri hrk).1
            have h2' := (hall r hri hrk).2
            simp only [diagZeroPrefix, Matrix.of_apply, h1', h2', and_self, ↓reduceIte]
          rw [hprod1, ite_pos ⟨hcond.1, hcond.2.1, hcond.2.2, hfix, h0⟩]
      · rw [ite_neg hcond, ite_neg (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
    simp_rw [honly]
    split_ifs with c1 c2 c3 c4
    · rcases c1 with ⟨rfl, rfl, rfl, hkz⟩
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
      · simp [hkz.symm]
      · intro σ _ hσ1
        refine ite_neg ?_
        rintro ⟨hσi, hσk, _, hfix, _⟩
        apply hσ1
        refine Equiv.ext fun r => ?_
        by_cases hr1 : r = z0
        · subst hr1; exact hσi
        · by_cases hr2 : r = k
          · subst hr2; exact hσk
          · exact hfix r hr1 hr2
      · intro h; exact absurd (Finset.mem_univ _) h
    · rcases c2 with ⟨rfl, rfl, rfl, hiz⟩
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
      · simp [hiz]
      · intro σ _ hσ1
        refine ite_neg ?_
        rintro ⟨hσi, hσk, _, hfix, _⟩
        apply hσ1
        refine Equiv.ext fun r => ?_
        by_cases hr1 : r = i
        · subst hr1; exact hσi
        · by_cases hr2 : r = z0
          · subst hr2; exact hσk
          · exact hfix r hr1 hr2
      · intro h; exact absurd (Finset.mem_univ _) h
    · rcases c3 with ⟨rfl, rfl, rfl, hjz⟩
      rw [Finset.sum_eq_single (Equiv.swap z0 j)]
      · have hfix_sw : ∀ r : Fin m, r ≠ z0 → r ≠ j → Equiv.swap z0 j r = r :=
          fun r hr1 hr2 => Equiv.swap_apply_of_ne_of_ne hr1 hr2
        rw [ite_pos ⟨Equiv.swap_apply_left z0 j, Equiv.swap_apply_right z0 j,
          hjz.symm, hfix_sw, Or.inl rfl⟩]
        simp [Equiv.Perm.sign_swap hjz.symm]
      · intro σ _ hσ
        refine ite_neg ?_
        rintro ⟨hσi, hσk, _, hfix, _⟩
        apply hσ
        refine Equiv.ext fun r => ?_
        by_cases hr1 : r = z0
        · subst hr1; simp [hσi]
        · by_cases hr2 : r = j
          · subst hr2; simp [hσk]
          · simp [Equiv.swap_apply_of_ne_of_ne hr1 hr2, hfix r hr1 hr2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rcases c4 with ⟨rfl, rfl, rfl, hiz⟩
      rw [Finset.sum_eq_single (Equiv.swap i z0)]
      · have hfix_sw : ∀ r : Fin m, r ≠ i → r ≠ z0 → Equiv.swap i z0 r = r :=
          fun r hr1 hr2 => Equiv.swap_apply_of_ne_of_ne hr1 hr2
        rw [ite_pos ⟨Equiv.swap_apply_left i z0, Equiv.swap_apply_right i z0,
          hiz, hfix_sw, Or.inr rfl⟩]
        simp [Equiv.Perm.sign_swap hiz]
      · intro σ _ hσ
        refine ite_neg ?_
        rintro ⟨hσi, hσk, _, hfix, _⟩
        apply hσ
        refine Equiv.ext fun r => ?_
        by_cases hr1 : r = i
        · subst hr1; simp [hσi]
        · by_cases hr2 : r = z0
          · subst hr2; simp [hσk]
          · simp [Equiv.swap_apply_of_ne_of_ne hr1 hr2, hfix r hr1 hr2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun σ _ => ite_neg ?_
      rintro ⟨hσi, hσk, hik, hfix, h0⟩
      have hj_in : j = i ∨ j = k := by
        by_contra h
        push Not at h
        have hfj := hfix j h.1 h.2
        exact h.1 (σ.injective (hσi.trans hfj.symm)).symm
      have hl_in : l = i ∨ l = k := by
        by_contra h
        push Not at h
        have hfl := hfix l h.1 h.2
        exact h.2 (σ.injective (hσk.trans hfl.symm)).symm
      have hjl : j ≠ l := fun h => hik (σ.injective (hσi.trans (h.trans hσk.symm)))
      rcases h0 with rfl | rfl
      · rcases hj_in with rfl | rfl
        · rcases hl_in with rfl | rfl
          · exact hjl rfl
          · exact c1 ⟨rfl, rfl, rfl, hik.symm⟩
        · rcases hl_in with rfl | rfl
          · exact c3 ⟨rfl, rfl, rfl, hik.symm⟩
          · exact hjl rfl
      · rcases hj_in with rfl | rfl
        · rcases hl_in with rfl | rfl
          · exact hjl rfl
          · exact c2 ⟨rfl, rfl, rfl, hik⟩
        · rcases hl_in with rfl | rfl
          · exact c4 ⟨rfl, rfl, rfl, hik⟩
          · exact hjl rfl
  let nzFin : Finset (Fin m) := Finset.univ.erase z0
  let vDiag : (Fin m × Fin m) → F := fun p => if p.1 = p.2 ∧ p.1 ≠ z0 then 1 else 0
  let ι := Bool ⊕ {t : Fin m // t ≠ z0} ⊕ {t : Fin m // t ≠ z0}
  let g : ι → ((Fin m × Fin m) → F)
    | Sum.inl false => Pi.single (z0, z0) (1 : F)
    | Sum.inl true => vDiag
    | Sum.inr (Sum.inl t) => Pi.single (z0, t.1) (1 : F)
    | Sum.inr (Sum.inr t) => Pi.single (t.1, z0) (1 : F)
  have hcard_ι : Fintype.card ι = 2 * m := by
    have hsub : Fintype.card {t : Fin m // t ≠ z0} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    simp [ι, hsub]
    omega
  have hrange_le : LinearMap.range H.mulVecLin ≤ Submodule.span F (Set.range g) := by
    rintro _ ⟨v, rfl⟩
    have hdecomp : H.mulVecLin v =
        (∑ t ∈ nzFin, v (t, t)) • g (Sum.inl false) +
        (v (z0, z0)) • g (Sum.inl true) +
        ∑ t : {t : Fin m // t ≠ z0}, (-v (t.1, z0)) • g (Sum.inr (Sum.inl t)) +
        ∑ t : {t : Fin m // t ≠ z0}, (-v (z0, t.1)) • g (Sum.inr (Sum.inr t)) := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Pi.add_apply, Pi.smul_apply, g, Pi.single_apply, smul_eq_mul, Finset.sum_apply,
        vDiag, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
      simp_rw [hentry]
      by_cases hi : i = z0 <;> by_cases hj : j = z0
      · subst hi; subst hj
        have hL : ∑ k : Fin m, ∑ l : Fin m,
            (if z0 = z0 ∧ z0 = z0 ∧ k = l ∧ k ≠ z0 then (1 : F)
             else if k = z0 ∧ l = z0 ∧ z0 = z0 ∧ z0 ≠ z0 then 1
             else if z0 = z0 ∧ l = z0 ∧ z0 = k ∧ z0 ≠ z0 then -1
             else if z0 = z0 ∧ k = z0 ∧ z0 = l ∧ z0 ≠ z0 then -1
             else 0) * v (k, l) = ∑ t ∈ nzFin, v (t, t) := by
          trans ∑ k : Fin m, (if k ≠ z0 then v (k, k) else 0)
          · refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k = z0
            · subst hk; simp
            · rw [ite_pos hk, Finset.sum_eq_single k]
              · simp [hk]
              · intro l _ hlk; simp [Ne.symm hlk]
              · intro h; exact absurd (Finset.mem_univ k) h
          · simp [nzFin, Finset.sum_erase_eq_sub, Finset.sum_ite, Finset.filter_ne']
        have hR1 : ∑ t : {t : Fin m // t ≠ z0}, (if z0 = z0 ∧ z0 = t.1 then -v (t.1, z0) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [t.2.symm]
        have hR2 : ∑ t : {t : Fin m // t ≠ z0}, (if z0 = t.1 ∧ z0 = z0 then -v (z0, t.1) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [t.2.symm]
        rw [hL, hR1, hR2]; simp
      · subst hi
        have hL : ∑ k : Fin m, ∑ l : Fin m,
            (if z0 = z0 ∧ j = z0 ∧ k = l ∧ k ≠ z0 then (1 : F)
             else if k = z0 ∧ l = z0 ∧ z0 = j ∧ z0 ≠ z0 then 1
             else if z0 = z0 ∧ l = z0 ∧ j = k ∧ j ≠ z0 then -1
             else if j = z0 ∧ k = z0 ∧ z0 = l ∧ z0 ≠ z0 then -1
             else 0) * v (k, l) = -v (j, z0) := by
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single z0]
            · simp [hj]
            · intro l _ hlz; simp [hj, hlz]
            · intro h; exact absurd (Finset.mem_univ z0) h
          · intro k _ hkj
            refine Finset.sum_eq_zero fun l _ => by simp [hj, Ne.symm hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hR1 : ∑ t : {t : Fin m // t ≠ z0}, (if z0 = z0 ∧ j = t.1 then -v (t.1, z0) else 0) = -v (j, z0) := by
          rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro t _ htj
            have : j ≠ t.1 := fun heq => htj (Subtype.ext heq.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR2 : ∑ t : {t : Fin m // t ≠ z0}, (if z0 = t.1 ∧ j = z0 then -v (z0, t.1) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [hj]
        rw [hL, hR1, hR2]; simp [hj, Ne.symm hj]
      · subst hj
        have hL : ∑ k : Fin m, ∑ l : Fin m,
            (if i = z0 ∧ z0 = z0 ∧ k = l ∧ k ≠ z0 then (1 : F)
             else if k = z0 ∧ l = z0 ∧ i = z0 ∧ i ≠ z0 then 1
             else if i = z0 ∧ l = z0 ∧ z0 = k ∧ z0 ≠ z0 then -1
             else if z0 = z0 ∧ k = z0 ∧ i = l ∧ i ≠ z0 then -1
             else 0) * v (k, l) = -v (z0, i) := by
          rw [Finset.sum_eq_single z0]
          · rw [Finset.sum_eq_single i]
            · simp [hi]
            · intro l _ hli; simp [hi, Ne.symm hli]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro k _ hkz
            refine Finset.sum_eq_zero fun l _ => by simp [hi, hkz]
          · intro h; exact absurd (Finset.mem_univ z0) h
        have hR1 : ∑ t : {t : Fin m // t ≠ z0}, (if i = z0 ∧ z0 = t.1 then -v (t.1, z0) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [hi]
        have hR2 : ∑ t : {t : Fin m // t ≠ z0}, (if i = t.1 ∧ z0 = z0 then -v (z0, t.1) else 0) = -v (z0, i) := by
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro t _ hti
            have : i ≠ t.1 := fun heq => hti (Subtype.ext heq.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR1, hR2]; simp [hi]
      · have hR1 : ∑ t : {t : Fin m // t ≠ z0}, (if i = z0 ∧ j = t.1 then -v (t.1, z0) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [hi]
        have hR2 : ∑ t : {t : Fin m // t ≠ z0}, (if i = t.1 ∧ j = z0 then -v (z0, t.1) else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [hj]
        rw [hR1, hR2]
        by_cases hij : i = j
        · subst hij
          have hL : ∑ k : Fin m, ∑ l : Fin m,
              (if i = z0 ∧ i = z0 ∧ k = l ∧ k ≠ z0 then (1 : F)
               else if k = z0 ∧ l = z0 ∧ i = i ∧ i ≠ z0 then 1
               else if i = z0 ∧ l = z0 ∧ i = k ∧ i ≠ z0 then -1
               else if i = z0 ∧ k = z0 ∧ i = l ∧ i ≠ z0 then -1
               else 0) * v (k, l) = v (z0, z0) := by
            rw [Finset.sum_eq_single z0]
            · rw [Finset.sum_eq_single z0]
              · simp [hi]
              · intro l _ hlz; simp [hi, hlz]
              · intro h; exact absurd (Finset.mem_univ z0) h
            · intro k _ hkz
              refine Finset.sum_eq_zero fun l _ => by simp [hi, hkz]
            · intro h; exact absurd (Finset.mem_univ z0) h
          rw [hL]; simp [hi]
        · have hL : ∑ k : Fin m, ∑ l : Fin m,
              (if i = z0 ∧ j = z0 ∧ k = l ∧ k ≠ z0 then (1 : F)
               else if k = z0 ∧ l = z0 ∧ i = j ∧ i ≠ z0 then 1
               else if i = z0 ∧ l = z0 ∧ j = k ∧ j ≠ z0 then -1
               else if j = z0 ∧ k = z0 ∧ i = l ∧ i ≠ z0 then -1
               else 0) * v (k, l) = 0 :=
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
              simp [hi, hj, hij]
          rw [hL]; simp [hi, hij]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl false, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl true, rfl⟩)
    · exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inl t), rfl⟩)
    · exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr t), rfl⟩)
  calc H.rank = Module.finrank F (LinearMap.range H.mulVecLin) := rfl
    _ ≤ Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hrange_le
    _ ≤ Fintype.card ι := finrank_span_range_le g
    _ = 2 * m := hcard_ι

/-- Explicit support characterization of `H_det(diagZeroPrefix F m s)` for every `s < m`:
- If `s + 3 ≤ m`, the Hessian is identically `0`.
- If `s + 2 = m`, nonzero entries occur only when `i, j, k, l < 2`, giving rank `≤ 4 ≤ 2 * m`.
- If `s + 1 = m`, nonzero entries occur only at `((0,0),(t,t))`, `((t,t),(0,0))`,
  `((0,t),(t,0))`, or `((t,0),(0,t))` with `t ≠ 0`, giving rank `≤ 2 * m`. -/
theorem formalHessian_detPoly_diagZeroPrefix_rank_le {F : Type*} [Field F] {m s : ℕ}
    (hs : s < m) :
    (formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))).rank ≤ 2 * m := by
  classical
  by_cases h3 : s + 3 ≤ m
  · let H := formalHessian (detPoly F m) (Function.uncurry (diagZeroPrefix F m s))
    have hH0 : H = 0 := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [H, formalHessian_detPoly_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      split_ifs with hcond
      · have hprod : ∏ r ∈ (Finset.univ.erase i).erase k, diagZeroPrefix F m s r (σ r) = 0 := by
          by_contra hne
          have hall := diagZeroPrefix_perm_prod_ne_zero hne
          let r0 : Fin m := ⟨0, by omega⟩
          let r1 : Fin m := ⟨1, by omega⟩
          let r2 : Fin m := ⟨2, by omega⟩
          by_cases h0 : r0 ≠ i ∧ r0 ≠ k
          · have := (hall r0 h0.1 h0.2).2; dsimp [r0] at this; omega
          · by_cases h1 : r1 ≠ i ∧ r1 ≠ k
            · have := (hall r1 h1.1 h1.2).2; dsimp [r1] at this; omega
            · have h2 : r2 ≠ i ∧ r2 ≠ k := by
                constructor <;> intro heq <;>
                  (have h0' : r0 = i ∨ r0 = k := by tauto;
                   have h1' : r1 = i ∨ r1 = k := by tauto;
                   rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;>
                     (have := congrArg Fin.val h0'; have := congrArg Fin.val h1';
                      have := congrArg Fin.val heq; dsimp [r0, r1, r2] at *; omega))
              have := (hall r2 h2.1 h2.2).2; dsimp [r2] at this; omega
        rw [hprod, smul_zero]
      · rfl
    change H.rank ≤ 2 * m
    rw [hH0, Matrix.rank_zero]
    exact Nat.zero_le _
  · by_cases h2 : s + 2 = m
    · exact formalHessian_detPoly_diagZeroPrefix_rank_le_of_add_two h2
    · exact formalHessian_detPoly_diagZeroPrefix_rank_le_of_add_one (by omega)

/-- **Determinant Hessian Rank Bound (`detPoly_hessian_rank_le_two_mul`):**
Over **every** field `F` (of arbitrary characteristic), for every `m : ℕ` and every singular
matrix `Y₀ : Matrix (Fin m) (Fin m) F` (`Y₀.det = 0`), the formal Hessian of `det_m` at `Y₀`
has rank at most `2 * m`. -/
theorem detPoly_hessian_rank_le_two_mul {F : Type*} [Field F] {m : ℕ}
    (Y₀ : Matrix (Fin m) (Fin m) F) (hdet : Y₀.det = 0) :
    (formalHessian (detPoly F m) (Function.uncurry Y₀)).rank ≤ 2 * m := by
  by_cases hm : m = 0
  · subst hm
    have hle := Matrix.rank_le_card_height (formalHessian (detPoly F 0) (Function.uncurry Y₀))
    simp only [Fintype.card_prod, Fintype.card_fin, mul_zero, nonpos_iff_eq_zero] at hle
    rw [hle]
    exact Nat.zero_le _
  · have hs_lt : Y₀.rank < m := by
      have hle : Y₀.rank ≤ m := by
        simpa [Fintype.card_fin] using Matrix.rank_le_card_height Y₀
      refine Nat.lt_of_le_of_ne hle ?_
      intro heq
      have hunit : IsUnit Y₀.det := by
        have hker : LinearMap.ker Y₀.mulVecLin = ⊥ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker Y₀.mulVecLin
          rw [Module.finrank_fin_fun] at hrn
          have : Module.finrank F (LinearMap.ker Y₀.mulVecLin) = 0 := by
            change Y₀.rank + _ = m at hrn; omega
          exact Submodule.finrank_eq_zero.mp this
        have hsurj : Function.Surjective Y₀.mulVecLin :=
          LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
        choose nCol hnCol using fun j : Fin m => hsurj (Pi.single j (1 : F))
        let N : Matrix (Fin m) (Fin m) F := (Matrix.of nCol)ᵀ
        have hYN : Y₀ * N = 1 := by
          ext i j
          have hcol := congrFun (hnCol j) i
          simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
            using hcol
        exact IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, hYN, Matrix.det_one])
      exact hunit.ne_zero hdet
    obtain ⟨C, D, hC, hD, hred⟩ := exists_invertible_mul_eq_diagZeroPrefix Y₀
    rw [formalHessian_detPoly_rank_mulLeftRight Y₀ C D hC hD, hred]
    exact formalHessian_detPoly_diagZeroPrefix_rank_le hs_lt

/-- **Mignon–Ressayre / Cai–Chen–Li Hessian Lower-Bound Principle:**
If `f` admits an affine determinantal representation of size `m` over a field `F`, then at every
zero `x₀` of `f`, `(formalHessian f x₀).rank ≤ 2 * m`. -/
theorem two_mul_ge_hessian_rank_of_affineDetRep {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ F} {m : ℕ} (rep : AffineDetRep F f m)
    (x₀ : σ → F) (hzero : MvPolynomial.eval x₀ f = 0) :
    (formalHessian f x₀).rank ≤ 2 * m := by
  have hdet0 : (rep.evalAt x₀).det = 0 := by
    rw [rep.det_evalAt, hzero]
  exact le_trans (formalHessian_rank_le_of_affineDetRep rep x₀)
    (detPoly_hessian_rank_le_two_mul (rep.evalAt x₀) hdet0)

/-! ## Section 3: Euler's Identity & Characteristic-`p` Hessian Rank Cap -/

/-- Euler's first-order identity for any homogeneous polynomial `f` of degree `d`:
`∑ s, X s * pderiv s f = d • f`. -/
theorem euler_pderiv_sum {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∑ s : σ, MvPolynomial.X s * MvPolynomial.pderiv s f = (d : R) • f := by
  classical
  have hcoeff : ∀ m : σ →₀ ℕ,
      (∑ s : σ, MvPolynomial.X s * MvPolynomial.pderiv s f).coeff m =
      ((d : R) • f).coeff m := by
    intro m
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    have hterm : ∀ s : σ,
        (MvPolynomial.X s * MvPolynomial.pderiv s f).coeff m = (m s : R) * f.coeff m := by
      intro s
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hs
      · have hs1 : 1 ≤ m s := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
        rw [MvPolynomial.coeff_pderiv]
        have hadd : m - Finsupp.single s 1 + Finsupp.single s 1 = m := by
          ext k
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hks
          · subst hks; exact Nat.sub_add_cancel hs1
          · omega
        have hval : ((m - Finsupp.single s 1 : σ →₀ ℕ) s) + 1 = m s := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.sub_add_cancel hs1
        have hcast : (((m - Finsupp.single s 1 : σ →₀ ℕ) s : ℕ) : R) + 1 = (m s : R) := by
          rw [← hval, Nat.cast_add, Nat.cast_one]
        rw [hadd, hcast, mul_comm]
      · have h0 : m s = 0 := Finsupp.notMem_support_iff.mp hs
        simp [h0]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    by_cases hcf : f.coeff m = 0
    · simp [hcf]
    · have hdeg : ∑ s ∈ m.support, m s = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hf hcf
      have hsum : (∑ s : σ, (m s : R)) = (d : R) := by
        rw [← Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ m.support)]
        · exact congrArg Nat.cast hdeg
        · intro s _ hs
          exact Finsupp.notMem_support_iff.mp hs
      rw [hsum]
  ext m
  exact hcoeff m

/-- Taking `pderiv i` of a degree-`d` homogeneous polynomial yields a degree-`(d - 1)` homogeneous
polynomial (when `d ≥ 1`). -/
theorem isHomogeneous_pderiv {R : Type*} [CommRing R] {σ : Type*}
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) (i : σ) (hd : 1 ≤ d) :
    (MvPolynomial.pderiv i f).IsHomogeneous (d - 1) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hcf : f.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hm rfl
  have hdeg : (m + Finsupp.single i 1).sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply] using hf hcf
  have hsum : (m + Finsupp.single i 1).sum (fun _ k => k) = m.sum (fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
  have hm_sum : m.sum (fun _ k => k) = d - 1 := by omega
  simpa [Finsupp.weight_apply, Finsupp.sum] using hm_sum

/-- Euler's second-order identity: for any homogeneous polynomial `f` of degree `d ≥ 1`,
`formalHessian f x₀ *ᵥ x₀ = ((d - 1 : ℕ) : R) • formalGrad f x₀`. -/
theorem euler_identity_hessian {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (x₀ : σ → R) :
    formalHessian f x₀ *ᵥ x₀ = ((d - 1 : ℕ) : R) • formalGrad f x₀ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, formalHessian, Matrix.of_apply, Pi.smul_apply,
    formalGrad, smul_eq_mul]
  have hE := congrArg (MvPolynomial.eval x₀)
    (euler_pderiv_sum (isHomogeneous_pderiv hf i hd))
  simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_C] at hE
  calc ∑ j : σ, MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) * x₀ j
      = ∑ j : σ, x₀ j * MvPolynomial.eval x₀ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = ((d - 1 : ℕ) : R) * MvPolynomial.eval x₀ (MvPolynomial.pderiv i f) := hE

/-- The `n × n` permanent polynomial `permPoly R n` is homogeneous of degree `n`. -/
theorem permPoly_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (permPoly R n).IsHomogeneous n := by
  rw [permPoly, Matrix.permanent]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i : Fin n, (genericMatrix R n (σ i) i)).IsHomogeneous (∑ _i : Fin n, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X R (σ i, i)
  simpa using hprod

/-- Euler's identity specialized to the permanent Hessian:
`H(perm_n)|_A *ᵥ vec(A) = (n - 1) • ∇perm_n(A)`. -/
theorem perm_hessian_mulVec_self {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    formalHessian (permPoly R n) (Function.uncurry A) *ᵥ Function.uncurry A =
      ((n - 1 : ℕ) : R) • formalGrad (permPoly R n) (Function.uncurry A) :=
  euler_identity_hessian (permPoly_isHomogeneous R n) hn (Function.uncurry A)

/-- **Euler-Identity Hessian Rank Cap (`perm_hessian_rank_le_sq_sub_one_of_char_dvd`):**
Over any field `F`, if `n ≥ 1`, `((n - 1 : ℕ) : F) = 0` (in particular, `char F = p` with
`p ∣ (n - 1)`), and `A ≠ 0`, then `vec(A)` is a nonzero vector in the kernel of
`H(perm_n)|_A`, forcing `rank(H(perm_n)|_A) ≤ n^2 - 1 < n^2`.
Thus no nonzero matrix `A` can achieve full Hessian rank `n^2` when `p ∣ (n - 1)`. -/
theorem perm_hessian_rank_le_sq_sub_one_of_char_dvd {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (hdiv : ((n - 1 : ℕ) : F) = 0) (A : Matrix (Fin n) (Fin n) F) (hA : A ≠ 0) :
    (formalHessian (permPoly F n) (Function.uncurry A)).rank ≤ n ^ 2 - 1 := by
  let H := formalHessian (permPoly F n) (Function.uncurry A)
  have hker_mem : Function.uncurry A ∈ LinearMap.ker H.mulVecLin := by
    change H *ᵥ Function.uncurry A = 0
    rw [perm_hessian_mulVec_self hn A, hdiv, zero_smul]
  have hvec_ne : Function.uncurry A ≠ 0 := by
    intro h0
    apply hA
    ext i j
    exact congrFun h0 (i, j)
  have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker H.mulVecLin) := by
    by_contra hlt
    have h0 : Module.finrank F (LinearMap.ker H.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker H.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hker_mem
    exact hvec_ne hker_mem
  have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  have hcard : Module.finrank F (Fin n × Fin n → F) = n ^ 2 := by
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcard] at hrn
  change H.rank + Module.finrank F (LinearMap.ker H.mulVecLin) = n ^ 2 at hrn
  change H.rank ≤ n ^ 2 - 1
  omega

/-- Prime-characteristic specialization of `perm_hessian_rank_le_sq_sub_one_of_char_dvd`:
whenever `CharP F p` and `p ∣ (n - 1)`, every nonzero `n × n` matrix `A` over `F` satisfies
`rank(H(perm_n)|_A) ≤ n^2 - 1`. -/
theorem perm_hessian_rank_le_sq_sub_one_of_dvd {F : Type*} [Field F] {p n : ℕ}
    [CharP F p] (hn : 1 ≤ n) (hdvd : p ∣ (n - 1))
    (A : Matrix (Fin n) (Fin n) F) (hA : A ≠ 0) :
    (formalHessian (permPoly F n) (Function.uncurry A)).rank ≤ n ^ 2 - 1 :=
  perm_hessian_rank_le_sq_sub_one_of_char_dvd hn ((CharP.cast_eq_zero_iff F p (n - 1)).mpr hdvd) A hA

/-! ## Section 4: Cai–Chen–Li Bordered-Identity Matrix `M_n^v` & Lemmas 2.5, 2.6, 2.7 -/

/-- Cai–Chen–Li's `(n + 1) × (n + 1)` bordered-identity matrix `M_n^v`:
`M_{n,n} = v`, `M_{i,i} = M_{i,n} = M_{n,i} = 1` for `i < n`, and `0` elsewhere. -/
def cclMatrix (R : Type*) [CommRing R] (n : ℕ) (v : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    if i = Fin.last n ∧ j = Fin.last n then v
    else if i = j ∨ i = Fin.last n ∨ j = Fin.last n then 1
    else 0

/-- Helper: every permutation `σ : Equiv.Perm (Fin (n + 1))` with nonzero product in
`cclMatrix R n v` is either `1` (giving `v`) or a transposition `swap i (Fin.last n)` for
some `i < n` (giving `1`). -/
private theorem cclMatrix_perm_term {R : Type*} [CommRing R] (n : ℕ) (v : R)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (∏ i : Fin (n + 1), cclMatrix R n v i (σ i)) =
      if σ = 1 then v
      else if ∃ k : Fin n, σ = Equiv.swap k.castSucc (Fin.last n) then 1
      else 0 := by
  classical
  by_cases h1 : σ = 1
  · subst h1
    rw [ite_pos rfl]
    simp only [Equiv.Perm.one_apply]
    rw [Fin.prod_univ_castSucc]
    have hfront : ∏ i : Fin n, cclMatrix R n v i.castSucc i.castSucc = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [cclMatrix, Fin.castSucc_ne_last]
    rw [hfront, one_mul]
    simp [cclMatrix]
  · rw [ite_neg h1]
    by_cases hswap : ∃ k : Fin n, σ = Equiv.swap k.castSucc (Fin.last n)
    · rw [ite_pos hswap]
      obtain ⟨k, rfl⟩ := hswap
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hik : i = k.castSucc
      · subst hik
        simp [cclMatrix, Fin.castSucc_ne_last]
      · by_cases hil : i = Fin.last n
        · subst hil
          simp [cclMatrix, (Fin.castSucc_ne_last k).symm]
        · simp [cclMatrix, Equiv.swap_apply_of_ne_of_ne hik hil, hil]
    · rw [ite_neg hswap]
      -- Find an index `i < n` with `σ i ≠ i` and `σ i ≠ Fin.last n`, making `cclMatrix i (σ i) = 0`.
      have hex : ∃ i : Fin (n + 1), i ≠ Fin.last n ∧ σ i ≠ i ∧ σ i ≠ Fin.last n := by
        by_contra hall
        push Not at hall
        by_cases hlast : σ (Fin.last n) = Fin.last n
        · apply h1
          refine Equiv.ext fun i => ?_
          by_cases hi : i = Fin.last n
          · subst hi; exact hlast
          · by_cases hEq : σ i = i
            · exact hEq
            · exfalso
              have htoLast : σ i = Fin.last n := hall i hi hEq
              exact hi (σ.injective (htoLast.trans hlast.symm))
        · let k : Fin n := (σ (Fin.last n)).castPred hlast
          have hk : σ (Fin.last n) = k.castSucc := (Fin.castSucc_castPred _ hlast).symm
          apply hswap
          refine ⟨k, Equiv.ext fun i => ?_⟩
          by_cases hil : i = Fin.last n
          · subst hil; simp [hk]
          · by_cases hik : i = k.castSucc
            · subst hik
              simp only [Equiv.swap_apply_left]
              by_contra hne
              have := hall k.castSucc hil
              have hne_self : σ k.castSucc ≠ k.castSucc := fun heq =>
                (Fin.castSucc_ne_last k) (σ.injective (heq.trans hk.symm))
              exact hne (this hne_self)
            · simp only [Equiv.swap_apply_of_ne_of_ne hik hil]
              by_contra hne
              have hEq := hall i hil hne
              have hkl : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
              have hk1 : σ k.castSucc ≠ k.castSucc := fun h => hkl (σ.injective (h.trans hk.symm))
              have hk2 : σ k.castSucc = Fin.last n := hall k.castSucc hkl hk1
              exact hik (σ.injective (hEq.trans hk2.symm))
      obtain ⟨i, hil, hii, hsil⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [cclMatrix, hil, Ne.symm hii, hsil]

/-- **Permanent of Cai–Chen–Li's Bordered-Identity Matrix (`perm_cclMatrix`):**
For every commutative ring `R`, every `n : ℕ`, and every `v : R`,
`Matrix.permanent (cclMatrix R n v) = v + n`. -/
theorem perm_cclMatrix (R : Type*) [CommRing R] (n : ℕ) (v : R) :
    Matrix.permanent (cclMatrix R n v) = v + (n : R) := by
  classical
  rw [Matrix.permanent]
  have hsymm : ∀ a b : Fin (n + 1), cclMatrix R n v a b = cclMatrix R n v b a := by
    intro a b; simp [cclMatrix, eq_comm, and_comm, or_comm]
  simp_rw [hsymm, cclMatrix_perm_term]
  have h1 : (1 : Equiv.Perm (Fin (n + 1))) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h1, ite_pos rfl]
  congr 1
  let f : Fin n → Equiv.Perm (Fin (n + 1)) := fun k => Equiv.swap k.castSucc (Fin.last n)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval := Equiv.congr_fun hab (Fin.last n)
    simp only [f, Equiv.swap_apply_right] at hval
    exact Fin.castSucc_injective n hval
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase (1 : Equiv.Perm (Fin (n + 1))) := by
    intro σ hσ
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hσ
    obtain ⟨k, rfl⟩ := hσ
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h1eq
    have := Equiv.congr_fun h1eq (Fin.last n)
    simp only [f, Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at this
    exact Fin.castSucc_ne_last k this
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ k : Fin n,
        (if f k = 1 then v
         else if ∃ j : Fin n, f k = Equiv.swap j.castSucc (Fin.last n) then (1 : R) else 0) = 1 := by
      intro k
      have hne1 : f k ≠ 1 := by
        intro h1eq
        have := Equiv.congr_fun h1eq (Fin.last n)
        simp only [f, Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at this
        exact Fin.castSucc_ne_last k this
      rw [ite_neg hne1, ite_pos ⟨k, rfl⟩]
    simp_rw [hterm]
    simp
  · intro σ hσ hnot
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    rw [ite_neg hne1, ite_neg]
    rintro ⟨k, rfl⟩
    exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)

/-- **Cai–Chen–Li Lemma 2.5 (`cclMatrix_hessian_offDiag`):**
For all `i ≠ j : Fin n` and `k ≠ l : Fin n`, the `((i, j), (k, l))` entry of the Hessian
`H(M_n^v)` equals `v + (n - 2)` if `(k, l) = (j, i)`, `1` if `k = j ∧ l ≠ i, j` or
`l = i ∧ k ≠ i, j`, and `0` otherwise. -/
theorem cclMatrix_hessian_offDiag (R : Type*) [CommRing R] {n : ℕ} (v : R)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    formalHessian (permPoly R (n + 1)) (Function.uncurry (cclMatrix R n v))
      (i.castSucc, j.castSucc) (k.castSucc, l.castSucc) =
    if k = j ∧ l = i then v + ((n - 2 : ℕ) : R)
    else if (k = j ∧ l ≠ i ∧ l ≠ j) ∨ (l = i ∧ k ≠ i ∧ k ≠ j) then 1
    else 0 := by
  classical
  rw [formalHessian_permPoly_apply]
  let I : Fin (n + 1) := i.castSucc
  let J : Fin (n + 1) := j.castSucc
  let K : Fin (n + 1) := k.castSucc
  let L : Fin (n + 1) := l.castSucc
  let zN : Fin (n + 1) := Fin.last n
  -- Helper: any permutation `σ` with `σ I = J`, `σ K = L`, `I ≠ K`, and nonzero product over
  -- `r ∉ {I, K}` satisfies: for every `r ∉ {I, K, zN}`, either `σ r = r` or `σ r = zN`!
  have hnonzero_rule : ∀ σ : Equiv.Perm (Fin (n + 1)),
      σ I = J → σ K = L → I ≠ K →
      (∏ r ∈ (Finset.univ.erase I).erase K, cclMatrix R n v r (σ r)) ≠ 0 →
      ∀ r : Fin (n + 1), r ≠ I → r ≠ K → r ≠ zN → σ r = r ∨ σ r = zN := by
    intro σ _ _ _ hne r hrI hrK hrz
    have hmem : r ∈ (Finset.univ.erase I).erase K :=
      Finset.mem_erase.mpr ⟨hrK, Finset.mem_erase.mpr ⟨hrI, Finset.mem_univ r⟩⟩
    have h0 : cclMatrix R n v r (σ r) ≠ 0 := fun h => hne (Finset.prod_eq_zero hmem h)
    have hrz' : r ≠ Fin.last n := hrz
    by_cases h1 : r = σ r
    · exact Or.inl h1.symm
    · by_cases h2 : σ r = Fin.last n
      · exact Or.inr h2
      · exfalso
        apply h0
        simp [cclMatrix, hrz', h1, h2]
  -- Notice `J ≠ zN`, `L ≠ zN`, `I ≠ zN`, `K ≠ zN`.
  have hIz : I ≠ zN := Fin.castSucc_ne_last i
  have hJz : J ≠ zN := Fin.castSucc_ne_last j
  have hKz : K ≠ zN := Fin.castSucc_ne_last k
  have hLz : L ≠ zN := Fin.castSucc_ne_last l
  split_ifs with c1 c2
  · -- Case 1: `k = j ∧ l = i` (`K = J`, `L = I`).
    rcases c1 with ⟨hk, hl⟩; subst k; subst l
    have hIK : I ≠ J := fun h => hij (Fin.castSucc_injective n h)
    -- Nonzero `σ` have `σ I = J`, `σ J = I`, and on `Fin (n + 1) \ {I, J}` act like `1` (giving `v`)
    -- or `swap r zN` for `r ∉ {I, J, zN}` (giving `1`, `n - 2` choices!).
    let base : Equiv.Perm (Fin (n + 1)) := Equiv.swap I J
    let rem : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hcard_rem : rem.card = n - 2 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      simp [rem, Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem]
      omega
    let g : Fin n → Equiv.Perm (Fin (n + 1)) := fun t => base * Equiv.swap t.castSucc zN
    have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        (if σ I = J ∧ σ J = I ∧ I ≠ J then
          ∏ r ∈ (Finset.univ.erase I).erase J, cclMatrix R n v r (σ r) else 0) =
        if σ = base then v
        else if ∃ t ∈ rem, σ = g t then 1
        else 0 := by
      intro σ
      by_cases hbase : σ = base
      · subst hbase
        rw [ite_pos ⟨Equiv.swap_apply_left I J, Equiv.swap_apply_right I J, hIK⟩, ite_pos rfl]
        have hmem_z : zN ∈ (Finset.univ.erase I).erase J :=
          Finset.mem_erase.mpr ⟨hJz.symm, Finset.mem_erase.mpr ⟨hIz.symm, Finset.mem_univ zN⟩⟩
        rw [← Finset.mul_prod_erase _ _ hmem_z]
        have hzval : cclMatrix R n v zN (base zN) = v := by
          have : base zN = zN := Equiv.swap_apply_of_ne_of_ne hIz.symm hJz.symm
          simp [this, cclMatrix, zN]
        have hrest : ∏ r ∈ ((Finset.univ.erase I).erase J).erase zN,
            cclMatrix R n v r (base r) = 1 := by
          refine Finset.prod_eq_one fun r hr => ?_
          have hrz : r ≠ zN := (Finset.mem_erase.mp hr).1
          have hrJ : r ≠ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hrI : r ≠ I := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          have hfix : base r = r := Equiv.swap_apply_of_ne_of_ne hrI hrJ
          simp [hfix, cclMatrix, zN, hrz]
        rw [hzval, hrest, mul_one]
      · rw [ite_neg hbase]
        by_cases hg : ∃ t ∈ rem, σ = g t
        · rw [ite_pos hg]
          obtain ⟨t, ht, rfl⟩ := hg
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have htj : t ≠ j := (Finset.mem_erase.mp ht).1
          have htI : t.castSucc ≠ I := fun h => hti (Fin.castSucc_injective n h)
          have htJ : t.castSucc ≠ J := fun h => htj (Fin.castSucc_injective n h)
          have htz : t.castSucc ≠ zN := Fin.castSucc_ne_last t
          have hgI : g t I = J := by
            simp [g, base, Equiv.swap_apply_of_ne_of_ne htI.symm hIz]
          have hgJ : g t J = I := by
            simp [g, base, Equiv.swap_apply_of_ne_of_ne htJ.symm hJz]
          rw [ite_pos ⟨hgI, hgJ, hIK⟩]
          refine Finset.prod_eq_one fun r hr => ?_
          have hrJ : r ≠ J := (Finset.mem_erase.mp hr).1
          have hrI : r ≠ I := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          by_cases hrt : r = t.castSucc
          · subst hrt
            have hval : g t t.castSucc = zN := by
              simp [g, base, Equiv.swap_apply_of_ne_of_ne hIz.symm hJz.symm]
            simp [hval, cclMatrix, zN, htz]
          · by_cases hrz : r = zN
            · subst hrz
              have hval : g t zN = t.castSucc := by
                simp [g, base, Equiv.swap_apply_of_ne_of_ne htI htJ]
              simp [hval, cclMatrix, zN, htz]
            · have hval : g t r = r := by
                simp [g, base, Equiv.swap_apply_of_ne_of_ne hrt hrz,
                  Equiv.swap_apply_of_ne_of_ne hrI hrJ]
              simp [hval, cclMatrix, zN, hrz]
        · rw [ite_neg hg]
          split_ifs with hcond
          · by_contra hne
            rcases hcond with ⟨hσI, hσJ, _⟩
            have hall := hnonzero_rule σ hσI hσJ hIK hne
            by_cases hsz : σ zN = zN
            · apply hbase
              ext r
              by_cases hrI : r = I
              · subst hrI; simp [base, hσI]
              · by_cases hrJ : r = J
                · subst hrJ; simp [base, hσJ]
                · by_cases hrz : r = zN
                  · subst hrz; simp [base, Equiv.swap_apply_of_ne_of_ne hIz.symm hJz.symm, hsz]
                  · rcases hall r hrI hrJ hrz with hfix | htoz
                    · simp [base, Equiv.swap_apply_of_ne_of_ne hrI hrJ, hfix]
                    · exfalso; exact hrz (σ.injective (htoz.trans hsz.symm))
            · let t : Fin n := (σ zN).castPred hsz
              have ht_eq : σ zN = t.castSucc := (Fin.castSucc_castPred _ hsz).symm
              have htI : t.castSucc ≠ I := fun h => hJz (σ.injective (ht_eq.trans (h.trans hσJ.symm))).symm
              have htJ : t.castSucc ≠ J := fun h => hIz (σ.injective (ht_eq.trans (h.trans hσI.symm))).symm
              have ht_mem : t ∈ rem :=
                Finset.mem_erase.mpr ⟨fun h => htJ (congrArg Fin.castSucc h),
                  Finset.mem_erase.mpr ⟨fun h => htI (congrArg Fin.castSucc h), Finset.mem_univ t⟩⟩
              apply hg
              refine ⟨t, ht_mem, ?_⟩
              ext r
              by_cases hrI : r = I
              · subst hrI; simp [g, base, Equiv.swap_apply_of_ne_of_ne htI.symm hIz, hσI]
              · by_cases hrJ : r = J
                · subst hrJ; simp [g, base, Equiv.swap_apply_of_ne_of_ne htJ.symm hJz, hσJ]
                · by_cases hrz : r = zN
                  · subst hrz; simp [g, base, Equiv.swap_apply_of_ne_of_ne htI htJ, ht_eq]
                  · by_cases hrt : r = t.castSucc
                    · subst hrt
                      have hne_self : σ t.castSucc ≠ t.castSucc :=
                        fun h => (Fin.castSucc_ne_last t) (σ.injective (h.trans ht_eq.symm))
                      have htoz : σ t.castSucc = zN :=
                        (hall t.castSucc htI htJ (Fin.castSucc_ne_last t)).resolve_left hne_self
                      simp [g, base, Equiv.swap_apply_of_ne_of_ne hIz.symm hJz.symm, htoz]
                    · have hne_z : σ r ≠ zN := fun h => by
                        have htz : t.castSucc ≠ zN := Fin.castSucc_ne_last t
                        have hne_t : σ t.castSucc ≠ t.castSucc :=
                          fun he => htz (σ.injective (he.trans ht_eq.symm))
                        have ht_z : σ t.castSucc = zN := (hall t.castSucc htI htJ htz).resolve_left hne_t
                        exact hrt (σ.injective (h.trans ht_z.symm))
                      have hfix : σ r = r := (hall r hrI hrJ hrz).resolve_right hne_z
                      simp [g, base, Equiv.swap_apply_of_ne_of_ne hrt hrz,
                        Equiv.swap_apply_of_ne_of_ne hrI hrJ, hfix]
          · rfl
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ base), ite_pos rfl]
    congr 1
    have hg_inj : Set.InjOn g rem := by
      intro a _ b _ hab
      have hval := Equiv.congr_fun hab zN
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at hval
      exact Fin.castSucc_injective n (base.injective hval)
    have hsub : rem.image g ⊆ Finset.univ.erase base := by
      intro σ hσ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hσ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval := Equiv.congr_fun heq zN
      simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at hval
      exact Fin.castSucc_ne_last t (base.injective hval)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image hg_inj]
      have h1 : ∀ t ∈ rem,
          (if g t = base then v else if ∃ u ∈ rem, g t = g u then (1 : R) else 0) = 1 := by
        intro t ht
        have hne : g t ≠ base := (Finset.mem_erase.mp (hsub (Finset.mem_image_of_mem g ht))).1
        rw [ite_neg hne, ite_pos ⟨t, ht, rfl⟩]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_rem]
    · intro σ hσ hnot
      have hne : σ ≠ base := (Finset.mem_erase.mp hσ).1
      rw [ite_neg hne, ite_neg]
      rintro ⟨t, ht, rfl⟩
      exact hnot (Finset.mem_image_of_mem g ht)
  · -- Case 2: `(k = j ∧ l ≠ i ∧ l ≠ j) ∨ (l = i ∧ k ≠ i ∧ k ≠ j)`: unique 4-cycle permutation!
    rcases c2 with ⟨hk, hli, hlj⟩ | ⟨hl, hki, hkj⟩
    · subst k
      -- Subcase 2a: `k = j`, `l ≠ i, j`. Unique permutation: `I ↦ J ↦ L ↦ zN ↦ I`!
      have hIK : I ≠ J := fun h => hij (Fin.castSucc_injective n h)
      have hIL : I ≠ L := fun h => hli (Fin.castSucc_injective n h).symm
      have hJL : J ≠ L := fun h => hlj (Fin.castSucc_injective n h).symm
      let τ : Equiv.Perm (Fin (n + 1)) :=
        Equiv.swap I J * Equiv.swap J L * Equiv.swap L zN
      -- Check `τ`: `I ↦ J`, `J ↦ L`, `L ↦ zN`, `zN ↦ I`, all others fixed!
      have hτI : τ I = J := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hIL hIz, Equiv.swap_apply_of_ne_of_ne hIK hIL]
      have hτJ : τ J = L := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hJL hJz, Equiv.swap_apply_of_ne_of_ne hIL.symm hJL.symm]
      have hτL : τ L = zN := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hJz.symm hLz.symm,
          Equiv.swap_apply_of_ne_of_ne hIz.symm hJz.symm]
      have hτz : τ zN = I := by
        simp [τ]
      have hτfix : ∀ r, r ≠ I → r ≠ J → r ≠ L → r ≠ zN → τ r = r := by
        intro r h1 h2 h3 h4
        simp [τ, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h2 h3,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [Finset.sum_eq_single τ]
      · rw [ite_pos ⟨hτI, hτJ, hIK⟩]
        refine Finset.prod_eq_one fun r hr => ?_
        have hrJ : r ≠ J := (Finset.mem_erase.mp hr).1
        have hrI : r ≠ I := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        by_cases hrL : r = L
        · subst hrL; simp [hτL, cclMatrix, zN, hLz]
        · by_cases hrz : r = zN
          · subst hrz; simp [hτz, cclMatrix, zN, hIz]
          · simp [hτfix r hrI hrJ hrL hrz, cclMatrix, zN, hrz]
      · intro σ _ hστ
        split_ifs with hcond
        · by_contra hne
          rcases hcond with ⟨hσI, hσJ, _⟩
          have hall := hnonzero_rule σ hσI hσJ hIK hne
          have hσL : σ L = zN :=
            (hall L hIL.symm hJL.symm hLz).resolve_left fun h => hJL (σ.injective (hσJ.trans h.symm))
          have hσfix : ∀ r, r ≠ I → r ≠ J → r ≠ L → r ≠ zN → σ r = r := fun r h1 h2 h3 h4 =>
            (hall r h1 h2 h4).resolve_right fun h => h3 (σ.injective (h.trans hσL.symm))
          have hσz : σ zN = I := by
            by_contra hneI
            have hneJ : σ zN ≠ J := fun h => hIz (σ.injective (h.trans hσI.symm)).symm
            have hneL : σ zN ≠ L := fun h => hJz (σ.injective (h.trans hσJ.symm)).symm
            have hnez : σ zN ≠ zN := fun h => hLz (σ.injective (h.trans hσL.symm)).symm
            have hfix_sz := hσfix (σ zN) hneI hneJ hneL hnez
            exact hnez (σ.injective hfix_sz)
          apply hστ
          refine Equiv.ext fun r => ?_
          by_cases h1 : r = I
          · subst h1; exact hσI.trans hτI.symm
          · by_cases h2 : r = J
            · subst h2; exact hσJ.trans hτJ.symm
            · by_cases h3 : r = L
              · subst h3; exact hσL.trans hτL.symm
              · by_cases h4 : r = zN
                · subst h4; exact hσz.trans hτz.symm
                · exact (hσfix r h1 h2 h3 h4).trans (hτfix r h1 h2 h3 h4).symm
        · rfl
      · intro h; exact absurd (Finset.mem_univ τ) h
    · subst l
      -- Subcase 2b: `l = i`, `k ≠ i, j`. Unique permutation: `K ↦ I ↦ J ↦ zN ↦ K`!
      have hIK : I ≠ K := fun h => hki (Fin.castSucc_injective n h).symm
      have hIJ : I ≠ J := fun h => hij (Fin.castSucc_injective n h)
      have hKJ : K ≠ J := fun h => hkj (Fin.castSucc_injective n h)
      let τ : Equiv.Perm (Fin (n + 1)) :=
        Equiv.swap K I * Equiv.swap I J * Equiv.swap J zN
      have hτK : τ K = I := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hKJ hKz, Equiv.swap_apply_of_ne_of_ne hIK.symm hKJ]
      have hτI : τ I = J := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hIJ hIz, Equiv.swap_apply_of_ne_of_ne hKJ.symm hIJ.symm]
      have hτJ : τ J = zN := by
        simp [τ, Equiv.swap_apply_of_ne_of_ne hIz.symm hJz.symm,
          Equiv.swap_apply_of_ne_of_ne hKz.symm hIz.symm]
      have hτz : τ zN = K := by
        simp [τ]
      have hτfix : ∀ r, r ≠ I → r ≠ K → r ≠ J → r ≠ zN → τ r = r := by
        intro r h1 h2 h3 h4
        simp [τ, Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h3,
          Equiv.swap_apply_of_ne_of_ne h2 h1]
      rw [Finset.sum_eq_single τ]
      · rw [ite_pos ⟨hτI, hτK, hIK⟩]
        refine Finset.prod_eq_one fun r hr => ?_
        have hrK : r ≠ K := (Finset.mem_erase.mp hr).1
        have hrI : r ≠ I := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        by_cases hrJ : r = J
        · subst hrJ; simp [hτJ, cclMatrix, zN, hJz]
        · by_cases hrz : r = zN
          · subst hrz; simp [hτz, cclMatrix, zN, hKz]
          · simp [hτfix r hrI hrK hrJ hrz, cclMatrix, zN, hrz]
      · intro σ _ hστ
        split_ifs with hcond
        · by_contra hne
          rcases hcond with ⟨hσI, hσK, _⟩
          have hall := hnonzero_rule σ hσI hσK hIK hne
          have hσJ : σ J = zN :=
            (hall J hIJ.symm hKJ.symm hJz).resolve_left fun h => hIJ (σ.injective (hσI.trans h.symm))
          have hσfix : ∀ r, r ≠ I → r ≠ K → r ≠ J → r ≠ zN → σ r = r := fun r h1 h2 h3 h4 =>
            (hall r h1 h2 h4).resolve_right fun h => h3 (σ.injective (h.trans hσJ.symm))
          have hσz : σ zN = K := by
            by_contra hneK
            have hneI : σ zN ≠ I := fun h => hKz (σ.injective (h.trans hσK.symm)).symm
            have hneJ : σ zN ≠ J := fun h => hIz (σ.injective (h.trans hσI.symm)).symm
            have hnez : σ zN ≠ zN := fun h => hJz (σ.injective (h.trans hσJ.symm)).symm
            have hfix_sz := hσfix (σ zN) hneI hneK hneJ hnez
            exact hnez (σ.injective hfix_sz)
          apply hστ
          refine Equiv.ext fun r => ?_
          by_cases h1 : r = I
          · subst h1; exact hσI.trans hτI.symm
          · by_cases h2 : r = K
            · subst h2; exact hσK.trans hτK.symm
            · by_cases h3 : r = J
              · subst h3; exact hσJ.trans hτJ.symm
              · by_cases h4 : r = zN
                · subst h4; exact hσz.trans hτz.symm
                · exact (hσfix r h1 h2 h3 h4).trans (hτfix r h1 h2 h3 h4).symm
        · rfl
      · intro h; exact absurd (Finset.mem_univ τ) h
  · -- Case 3: otherwise every summand is `0`!
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hcond
    · by_contra hne
      rcases hcond with ⟨hσI, hσK, hIK⟩
      have hik : i ≠ k := fun h => hIK (congrArg Fin.castSucc h)
      have hjl : j ≠ l := fun h => hIK (σ.injective (hσI.trans ((congrArg Fin.castSucc h).trans hσK.symm)))
      have hkj : k ≠ j := by
        intro heq
        subst heq
        by_cases hli : l = i
        · exact c1 ⟨rfl, hli⟩
        · exact c2 (Or.inl ⟨rfl, hli, hkl.symm⟩)
      have hli : l ≠ i := by
        intro heq
        subst heq
        exact c2 (Or.inr ⟨rfl, hik.symm, hkj⟩)
      have hall := hnonzero_rule σ hσI hσK hIK hne
      -- Both `J` and `L` are distinct elements outside `{I, K, zN}`, and neither can be fixed by `σ`,
      -- forcing `σ J = zN` AND `σ L = zN`, contradicting injectivity of `σ`!
      have hJI : J ≠ I := fun h => hij (Fin.castSucc_injective n h).symm
      have hJK : J ≠ K := fun h => hkj (Fin.castSucc_injective n h).symm
      have hLI : L ≠ I := fun h => hli (Fin.castSucc_injective n h)
      have hLK : L ≠ K := fun h => hkl (Fin.castSucc_injective n h).symm
      have hσJ : σ J = zN := (hall J hJI hJK hJz).resolve_left fun h => hJI (σ.injective (h.trans hσI.symm))
      have hσL : σ L = zN := (hall L hLI hLK hLz).resolve_left fun h => hLK (σ.injective (h.trans hσK.symm))
      exact hjl (Fin.castSucc_injective n (σ.injective (hσJ.trans hσL.symm)))
    · rfl

/-- The index set `S = {(i, j) ∈ Fin n × Fin n | i ≠ j}` of off-diagonal entries (`|S| = n² - n`). -/
abbrev OffDiagIdx (n : ℕ) := { p : Fin n × Fin n // p.1 ≠ p.2 }

/-- The truncated `(n² - n) × (n² - n)` off-diagonal submatrix `R_v` of `H(M_n^v)`. -/
noncomputable def cclSubHessian (R : Type*) [CommRing R] (n : ℕ) (v : R) :
    Matrix (OffDiagIdx n) (OffDiagIdx n) R :=
  Matrix.of fun p q =>
    formalHessian (permPoly R (n + 1)) (Function.uncurry (cclMatrix R n v))
      (p.1.1.castSucc, p.1.2.castSucc) (q.1.1.castSucc, q.1.2.castSucc)

/-- Explicit closed form for entries of `cclSubHessian`. -/
theorem cclSubHessian_apply (R : Type*) [CommRing R] {n : ℕ} (v : R)
    (p q : OffDiagIdx n) :
    cclSubHessian R n v p q =
      if q.1.1 = p.1.2 ∧ q.1.2 = p.1.1 then v + ((n - 2 : ℕ) : R)
      else if (q.1.1 = p.1.2 ∧ q.1.2 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2) ∨
              (q.1.2 = p.1.1 ∧ q.1.1 ≠ p.1.1 ∧ q.1.1 ≠ p.1.2) then 1
      else 0 :=
  cclMatrix_hessian_offDiag R v p.2 q.2

/-- The Gram matrix `R_v * R_vᵀ` of the truncated off-diagonal Hessian submatrix. -/
noncomputable def cclGram (R : Type*) [CommRing R] (n : ℕ) (v : R) :
    Matrix (OffDiagIdx n) (OffDiagIdx n) R :=
  cclSubHessian R n v * (cclSubHessian R n v)ᵀ

/-- Rank chain: `rank(R_v R_vᵀ) ≤ rank(R_v) ≤ rank(H(M_n^v))`. -/
theorem cclGram_rank_le_hessian_rank {F : Type*} [Field F] (n : ℕ) (v : F) :
    (cclGram F n v).rank ≤
      (formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n v))).rank := by
  have h1 : (cclGram F n v).rank ≤ (cclSubHessian F n v).rank :=
    Matrix.rank_mul_le_left _ _
  -- `cclSubHessian F n v` is a submatrix of `formalHessian (permPoly F (n + 1)) (cclMatrix F n v)`.
  let emb : OffDiagIdx n → Fin (n + 1) × Fin (n + 1) :=
    fun p => (p.1.1.castSucc, p.1.2.castSucc)
  let H := formalHessian (permPoly F (n + 1)) (Function.uncurry (cclMatrix F n v))
  have hsub : cclSubHessian F n v = H.submatrix emb emb := by
    ext p q; rfl
  -- Express `H.submatrix emb emb` as `P * H * Pᵀ` where `P` is the coordinate projection matrix.
  let P : Matrix (OffDiagIdx n) (Fin (n + 1) × Fin (n + 1)) F :=
    Matrix.of fun p x => if emb p = x then 1 else 0
  have hPHP : cclSubHessian F n v = P * H * Pᵀ := by
    ext p q
    rw [hsub]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (emb q)]
    · rw [ite_pos rfl, mul_one, Finset.sum_eq_single (emb p)]
      · simp
      · intro x _ hxp; simp [Ne.symm hxp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hyq; simp [Ne.symm hyq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (cclSubHessian F n v).rank ≤ H.rank := by
    rw [hPHP]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  exact le_trans h1 h2

/-- **Cai–Chen–Li Lemma 2.6 (`cclGram_entry`):**
Exact inner products `(R_v R_vᵀ)_{(i,j),(k,l)}` for all `(i, j), (k, l) ∈ OffDiagIdx n` (`n ≥ 3`):
1. `(k, l) = (i, j)`: `(v + n - 2)^2 + 2(n - 2)`;
2. `(k, l) = (j, i)`: `0`;
3. `k = i ∧ l ≠ j` or `l = j ∧ k ≠ i`: `2(v + n - 2) + (n - 3)`;
4. `k = j ∧ l ≠ i` or `l = i ∧ k ≠ j`: `1`;
5. `{k, l} ∩ {i, j} = ∅`: `2`. -/
theorem cclGram_entry (R : Type*) [CommRing R] {n : ℕ} (_hn : 3 ≤ n) (v : R)
    (p q : OffDiagIdx n) :
    cclGram R n v p q =
      let i := p.1.1; let j := p.1.2; let k := q.1.1; let l := q.1.2
      if k = i ∧ l = j then (v + ((n - 2 : ℕ) : R)) ^ 2 + 2 * ((n - 2 : ℕ) : R)
      else if k = j ∧ l = i then 0
      else if (k = i ∧ l ≠ j) ∨ (l = j ∧ k ≠ i) then
        2 * (v + ((n - 2 : ℕ) : R)) + ((n - 3 : ℕ) : R)
      else if (k = j ∧ l ≠ i) ∨ (l = i ∧ k ≠ j) then 1
      else 2 := by
  classical
  let w : R := v + ((n - 2 : ℕ) : R)
  -- Define the entry function `E (i, j) (a, b)` on all pairs `(a, b) : Fin n × Fin n`
  -- (vanishing on the diagonal `a = b`), so the sum over `OffDiagIdx n` equals the sum over `Fin n × Fin n`!
  let E : Fin n × Fin n → Fin n × Fin n → R := fun p r =>
    if r.1 = r.2 then 0
    else if r.1 = p.2 ∧ r.2 = p.1 then w
    else if (r.1 = p.2 ∧ r.2 ≠ p.1) ∨ (r.2 = p.1 ∧ r.1 ≠ p.2) then 1
    else 0
  have hsum_eq : cclGram R n v p q = ∑ a : Fin n, ∑ b : Fin n, E p.1 (a, b) * E q.1 (a, b) := by
    have hE_one : ∀ x y : OffDiagIdx n, cclSubHessian R n v x y = E x.1 y.1 := by
      rintro ⟨⟨x1, x2⟩, hx⟩ ⟨⟨y1, y2⟩, hy⟩
      dsimp only at hx hy
      simp only [cclSubHessian_apply, E, hy, ↓reduceIte]
      by_cases h1 : y1 = x2 ∧ y2 = x1
      · rcases h1 with ⟨rfl, rfl⟩; simp [w]
      · rw [ite_neg h1, ite_neg h1]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro (⟨h1', h2', _⟩ | ⟨h1', _, h3'⟩)
          · exact Or.inl ⟨h1', h2'⟩
          · exact Or.inr ⟨h1', h3'⟩
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · exact Or.inl ⟨h1', h2', fun h => hy (h1'.trans h.symm)⟩
          · exact Or.inr ⟨h1', fun h => hy (h.trans h1'.symm), h2'⟩
    calc cclGram R n v p q
        = ∑ r : OffDiagIdx n, E p.1 r.1 * E q.1 r.1 := by
            simp only [cclGram, Matrix.mul_apply, Matrix.transpose_apply, hE_one]
      _ = ∑ r ∈ Finset.univ.filter (fun r : Fin n × Fin n => r.1 ≠ r.2), E p.1 r * E q.1 r :=
            (Finset.sum_subtype (Finset.univ.filter fun r : Fin n × Fin n => r.1 ≠ r.2)
              (fun r => by simp) (fun r => E p.1 r * E q.1 r)).symm
      _ = ∑ r : Fin n × Fin n, if r.1 ≠ r.2 then E p.1 r * E q.1 r else 0 := Finset.sum_filter _ _
      _ = ∑ r : Fin n × Fin n, E p.1 r * E q.1 r := Finset.sum_congr rfl fun r _ => by
            by_cases hr : r.1 = r.2 <;> simp [hr, E]
      _ = ∑ a : Fin n, ∑ b : Fin n, E p.1 (a, b) * E q.1 (a, b) := Fintype.sum_prod_type _
  rw [hsum_eq]
  rcases p with ⟨⟨i, j⟩, hij⟩
  rcases q with ⟨⟨k, l⟩, hkl⟩
  dsimp only at hij hkl ⊢
  -- Split into the 5 cases.
  split_ifs with c1 c2 c3 c4
  · -- Case 1: `k = i ∧ l = j`
    rcases c1 with ⟨hk, hl⟩; subst k; subst l
    -- Nonzero `(a, b)` are `(j, i)` (weight `w^2`), `(j, b)` for `b ∉ {i, j}` (`n - 2` of weight `1`),
    -- and `(a, i)` for `a ∉ {i, j}` (`n - 2` of weight `1`).
    have hrow : ∀ a : Fin n,
        (∑ b : Fin n, E (i, j) (a, b) * E (i, j) (a, b)) =
        if a = j then w ^ 2 + ((n - 2 : ℕ) : R)
        else if a = i then 0
        else 1 := by
      intro a
      by_cases haj : a = j
      · subst a
        rw [ite_pos rfl]
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hjj : E (i, j) (j, j) * E (i, j) (j, j) = 0 := by simp [E]
        rw [hjj, zero_add, ← Finset.add_sum_erase _ _ hi_mem]
        have hji : E (i, j) (j, i) * E (i, j) (j, i) = w ^ 2 := by
          simp [E, hij.symm, sq]
        rw [hji]
        congr 1
        have h1 : ∀ b ∈ (Finset.univ.erase j).erase i, E (i, j) (j, b) * E (i, j) (j, b) = 1 := by
          intro b hb
          have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
          have hbj : b ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [E, hbj.symm, hbi]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
        rfl
      · rw [ite_neg haj]
        by_cases hai : a = i
        · subst a
          rw [ite_pos rfl]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hbi : b = i
          · subst b; simp [E]
          · simp [E, hbi, Ne.symm hbi, hij]
        · rw [ite_neg hai]
          rw [Finset.sum_eq_single i]
          · simp [E, hai, haj]
          · intro b _ hbi
            by_cases hab : a = b
            · simp [E, hab]
            · simp [E, hab, haj, hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hrow]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_pos rfl,
      ← Finset.add_sum_erase _ _ hi_mem, ite_neg hij, ite_pos rfl, zero_add]
    have hrest : ∑ a ∈ (Finset.univ.erase j).erase i,
        (if a = j then w ^ 2 + ((n - 2 : ℕ) : R) else if a = i then 0 else (1 : R)) =
        ((n - 2 : ℕ) : R) := by
      have h1 : ∀ a ∈ (Finset.univ.erase j).erase i,
          (if a = j then w ^ 2 + ((n - 2 : ℕ) : R) else if a = i then 0 else (1 : R)) = 1 := by
        intro a ha
        have hai : a ≠ i := (Finset.mem_erase.mp ha).1
        have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [hai, haj]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hrest]; ring
  · -- Case 2: `k = j ∧ l = i`
    rcases c2 with ⟨hk, hl⟩; subst k; subst l
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a = b
    · simp [E, hab]
    · by_cases haj : a = j
      · subst a
        by_cases hbi : b = i
        · subst b; simp [E, hij.symm, hij]
        · simp [E, hab, Ne.symm hab, hij.symm, hbi]
      · by_cases hbi : b = i
        · subst b; simp [E, hab, haj, hij]
        · simp [E, hab, haj, hbi]
  · -- Case 3: `(k = i ∧ l ≠ j) ∨ (l = j ∧ k ≠ i)`
    rcases c3 with ⟨hk, hlj⟩ | ⟨hl, hki⟩
    · subst k -- Subcase 3a: `k = i`, `l ≠ j` (`i, j, l` pairwise distinct).
      -- Common support: `(j, i)` (gives `w * 1`), `(l, i)` (gives `1 * w`), and
      -- `(a, i)` for `a ∉ {i, j, l}` (`n - 3` entries of `1 * 1`).
      have hrow : ∀ a : Fin n,
          (∑ b : Fin n, E (i, j) (a, b) * E (i, l) (a, b)) =
          if a = j then w else if a = l then w else if a = i then 0 else 1 := by
        intro a
        by_cases haj : a = j
        · subst a
          rw [ite_pos rfl, Finset.sum_eq_single i]
          · simp [E, hij.symm, hlj.symm]
          · intro b _ hbi
            by_cases hjb : j = b
            · subst b; simp [E]
            · simp [E, hjb, hlj.symm, hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [ite_neg haj]
          by_cases hal : a = l
          · subst a
            rw [ite_pos rfl, Finset.sum_eq_single i]
            · simp [E, hkl.symm, hlj]
            · intro b _ hbi
              by_cases hlb : l = b
              · subst b; simp [E]
              · simp [E, hlb, hlj, hbi]
            · intro h; exact absurd (Finset.mem_univ i) h
          · rw [ite_neg hal]
            by_cases hai : a = i
            · subst a
              rw [ite_pos rfl]
              refine Finset.sum_eq_zero fun b _ => ?_
              by_cases hib : i = b
              · subst b; simp [E]
              · simp [E, hib, hij, Ne.symm hib]
            · rw [ite_neg hai, Finset.sum_eq_single i]
              · simp [E, hai, haj, hal]
              · intro b _ hbi
                by_cases hab : a = b
                · simp [E, hab]
                · simp [E, hab, haj, hal, hbi]
              · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hrow]
      have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
      have hi_mem : i ∈ (Finset.univ.erase j).erase l :=
        Finset.mem_erase.mpr ⟨hkl, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_pos rfl,
        ← Finset.add_sum_erase _ _ hl_mem, ite_neg hlj, ite_pos rfl,
        ← Finset.add_sum_erase _ _ hi_mem, ite_neg hij, ite_neg hkl, ite_pos rfl, zero_add]
      have hrest : ∑ a ∈ ((Finset.univ.erase j).erase l).erase i,
          (if a = j then w else if a = l then w else if a = i then 0 else (1 : R)) =
          ((n - 3 : ℕ) : R) := by
        have h1 : ∀ a ∈ ((Finset.univ.erase j).erase l).erase i,
            (if a = j then w else if a = l then w else if a = i then 0 else (1 : R)) = 1 := by
          intro a ha
          have hai : a ≠ i := (Finset.mem_erase.mp ha).1
          have hal : a ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
          simp [hai, hal, haj]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem hl_mem,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rfl
      rw [hrest]; ring
    · subst l
      -- Subcase 3b: `l = j`, `k ≠ i` (`i, j, k` pairwise distinct).
      -- Common support: `(j, i)` (`w * 1`), `(j, k)` (`1 * w`), and `(j, b)` for `b ∉ {i, j, k}` (`n - 3` of `1 * 1`).
      rw [Finset.sum_eq_single j]
      · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hk_mem : k ∈ (Finset.univ.erase j).erase i :=
          Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ hi_mem,
          ← Finset.add_sum_erase _ _ hk_mem]
        have hjj : E (i, j) (j, j) * E (k, j) (j, j) = 0 := by simp [E]
        have hji : E (i, j) (j, i) * E (k, j) (j, i) = w := by simp [E, hij.symm, hki.symm]
        have hjk : E (i, j) (j, k) * E (k, j) (j, k) = w := by simp [E, hkl.symm, hki]
        rw [hjj, zero_add, hji, hjk]
        have hrest : ∑ b ∈ ((Finset.univ.erase j).erase i).erase k,
            E (i, j) (j, b) * E (k, j) (j, b) = ((n - 3 : ℕ) : R) := by
          have h1 : ∀ b ∈ ((Finset.univ.erase j).erase i).erase k,
              E (i, j) (j, b) * E (k, j) (j, b) = 1 := by
            intro b hb
            have hbk : b ≠ k := (Finset.mem_erase.mp hb).1
            have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
            have hbj : b ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2).1
            simp [E, hbj.symm, hbi, hbk]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem hi_mem,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          rfl
        rw [hrest]; ring
      · intro a _ haj
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hab : a = b
        · simp [E, hab]
        · by_cases hbi : b = i
          · subst b; simp [E, hab, haj, hki.symm]
          · simp [E, hab, haj, hbi]
      · intro h; exact absurd (Finset.mem_univ j) h
  · -- Case 4: `(k = j ∧ l ≠ i) ∨ (l = i ∧ k ≠ j)`: unique common cell `(l, i)` or `(j, k)`!
    rcases c4 with ⟨hk, hli⟩ | ⟨hl, hkj⟩
    · subst k -- `k = j`, `l ≠ i` (`i, j, l` pairwise distinct): unique common cell `(l, i)`!
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single i]
        · simp [E, hli, hkl.symm, hij]
        · intro b _ hbi
          by_cases hlb : l = b
          · subst b; simp [E]
          · simp [E, hlb, hkl.symm, hbi]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro a _ hal
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hab : a = b
        · simp [E, hab]
        · by_cases hbj : b = j
          · subst b; simp [E, hab, hal, hij.symm]
          · simp [E, hab, hal, hbj]
      · intro h; exact absurd (Finset.mem_univ l) h
    · subst l
      -- `l = i`, `k ≠ j` (`i, j, k` pairwise distinct): unique common cell `(j, k)`!
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp [E, hkj.symm, hkl, hij.symm]
        · intro b _ hbk
          by_cases hjb : j = b
          · subst b; simp [E]
          · simp [E, hjb, hbk, hij.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro a _ haj
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hab : a = b
        · simp [E, hab]
        · by_cases hbi : b = i
          · subst b; simp [E, hab, haj, hkl.symm]
          · simp [E, hab, haj, hbi]
      · intro h; exact absurd (Finset.mem_univ j) h
  · -- Case 5: `{i, j} ∩ {k, l} = ∅`: exactly two common cells `(j, k)` and `(l, i)`!
    have hki : k ≠ i := fun h => by
      by_cases hlj : l = j
      · exact c1 ⟨h, hlj⟩
      · exact c3 (Or.inl ⟨h, hlj⟩)
    have hlj : l ≠ j := fun h => c3 (Or.inr ⟨h, hki⟩)
    have hkj : k ≠ j := fun h => by
      by_cases hli : l = i
      · exact c2 ⟨h, hli⟩
      · exact c4 (Or.inl ⟨h, hli⟩)
    have hli : l ≠ i := fun h => c4 (Or.inr ⟨h, hkj⟩)
    have hjl_ne : j ≠ l := hlj.symm
    have hrow : ∀ a : Fin n,
        (∑ b : Fin n, E (i, j) (a, b) * E (k, l) (a, b)) =
        if a = j then 1 else if a = l then 1 else 0 := by
      intro a
      by_cases haj : a = j
      · subst a
        rw [ite_pos rfl, Finset.sum_eq_single k]
        · simp [E, hkj.symm, hki, hjl_ne]
        · intro b _ hbk
          by_cases hjb : j = b
          · subst b; simp [E]
          · simp [E, hjb, hjl_ne, hbk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · rw [ite_neg haj]
        by_cases hal : a = l
        · subst a
          rw [ite_pos rfl, Finset.sum_eq_single i]
          · simp [E, hli, hlj, hki.symm]
          · intro b _ hbi
            by_cases hlb : l = b
            · subst b; simp [E]
            · simp [E, hlb, hlj, hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [ite_neg hal]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hab : a = b
          · simp [E, hab]
          · by_cases hbi : b = i
            · subst b; simp [E, hab, haj, hal, hki.symm]
            · simp [E, hab, haj, hbi]
    simp_rw [hrow]
    have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_pos rfl,
      ← Finset.add_sum_erase _ _ hl_mem, ite_neg hlj, ite_pos rfl]
    have hrest : ∑ a ∈ (Finset.univ.erase j).erase l,
        (if a = j then (1 : R) else if a = l then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hal : a ≠ l := (Finset.mem_erase.mp ha).1
        have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [hal, haj]
    rw [hrest, add_zero]; ring

/-- **Cai–Chen–Li Lemma 2.7 (`det_constDiag_constOffDiag`):**
For any commutative ring `R`, `k ≥ 1`, and scalars `α, β : R`, the `k × k` matrix with diagonal
entries `α` and off-diagonal entries `β` has determinant
`(α + (k - 1) * β) * (α - β) ^ (k - 1)`. -/
theorem det_constDiag_constOffDiag {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (α β : R) :
    (Matrix.of fun i j : Fin k => if i = j then α else β).det =
      (α + ((k - 1 : ℕ) : R) * β) * (α - β) ^ (k - 1) := by
  -- Proof by row operations: add rows `1..k-1` to row `0`, factor out `γ = α + (k - 1) β`,
  -- then subtract `β` times row `0` from each row `i > 0` to reach an upper-triangular matrix!
  let A : Matrix (Fin k) (Fin k) R := Matrix.of fun i j => if i = j then α else β
  let z0 : Fin k := ⟨0, by omega⟩
  let γ : R := α + ((k - 1 : ℕ) : R) * β
  -- Step 1: Lower unitriangular matrix `L1` adding every row `i > 0` to row `0` (`det L1 = 1`).
  let L1 : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => if i = j ∨ i = z0 then 1 else 0
  have hL1_tri : L1.BlockTriangular (fun x : Fin k => x) := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hiz : i ≠ z0 := fun h => by
      subst h; exact Nat.not_lt_zero j.val hij
    simp [L1, hne, hiz]
  have hL1_det : L1.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL1_tri]
    refine Finset.prod_eq_one fun i _ => by simp [L1]
  -- Step 2: `L2` subtracting `β` times row `0` from every row `i > 0` on the matrix `B` with row `0` all `1`s.
  let B : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => if i = z0 then 1 else if i = j then α else β
  have hL1A : L1 * A = Matrix.updateRow B z0 (γ • B z0) := by
    ext i j
    simp only [Matrix.mul_apply, L1, A, Matrix.of_apply, Matrix.updateRow_apply, B,
      Pi.smul_apply, smul_eq_mul]
    by_cases hiz : i = z0
    · subst hiz
      simp only [↓reduceIte, mul_one, one_mul, or_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_pos rfl]
      have hrest : ∑ x ∈ Finset.univ.erase j, (if x = j then α else β) = ((k - 1 : ℕ) : R) * β := by
        have h1 : ∀ x ∈ Finset.univ.erase j, (if x = j then α else β) = β := fun x hx =>
          ite_neg (Finset.mem_erase.mp hx).1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hrest]
    · rw [ite_neg hiz, Finset.sum_eq_single i]
      · simp [hiz]
      · intro x _ hxi; simp [hiz, Ne.symm hxi]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hdetA : A.det = γ * B.det := by
    have h1 : (L1 * A).det = A.det := by rw [Matrix.det_mul, hL1_det, one_mul]
    rw [← h1, hL1A, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  -- Step 3: Lower unitriangular matrix `L2` subtracting `β` times row `0` from each row `i > 0`.
  let L2 : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => if i = j then 1 else if j = z0 then -β else 0
  have hL2_tri : L2.BlockTriangular (fun x : Fin k => OrderDual.toDual x) := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    have hjz : j ≠ z0 := fun h => by subst h; exact Nat.not_lt_zero i.val hlt
    simp [L2, hne, hjz]
  have hL2_det : L2.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L2 hL2_tri]
    refine Finset.prod_eq_one fun i _ => by simp [L2]
  have hL2B_tri : (L2 * B).BlockTriangular (fun x : Fin k => x) := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hiz : i ≠ z0 := fun h => by subst h; exact Nat.not_lt_zero j.val hij
    simp only [Matrix.mul_apply, L2, B, Matrix.of_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_pos rfl, one_mul,
      ite_neg hiz, ite_neg hne]
    have hz_mem : z0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hiz.symm, Finset.mem_univ z0⟩
    rw [← Finset.add_sum_erase _ _ hz_mem, ite_neg hiz, ite_pos rfl, ite_pos rfl, mul_one]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase z0,
        (if i = x then (1 : R) else if x = z0 then -β else 0) *
          (if x = z0 then 1 else if x = j then α else β) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hxz : x ≠ z0 := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [Ne.symm hxi, hxz]
    rw [hrest, add_zero, add_neg_cancel]
  have hdetB : B.det = (α - β) ^ (k - 1) := by
    have h1 : (L2 * B).det = B.det := by rw [Matrix.det_mul, hL2_det, one_mul]
    rw [← h1, Matrix.det_of_isUpperTriangular hL2B_tri]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z0)]
    have hdiag0 : (L2 * B) z0 z0 = 1 := by
      simp only [Matrix.mul_apply, L2, B, Matrix.of_apply]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro x _ hxz; simp [hxz, Ne.symm hxz]
      · intro h; exact absurd (Finset.mem_univ z0) h
    have hdiag_gt : ∀ i ∈ Finset.univ.erase z0, (L2 * B) i i = α - β := by
      intro i hi
      have hiz : i ≠ z0 := (Finset.mem_erase.mp hi).1
      simp only [Matrix.mul_apply, L2, B, Matrix.of_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_pos rfl, one_mul,
        ite_neg hiz, ite_pos rfl]
      have hz_mem : z0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hiz.symm, Finset.mem_univ z0⟩
      rw [← Finset.add_sum_erase _ _ hz_mem, ite_neg hiz, ite_pos rfl, ite_pos rfl, mul_one]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase z0,
          (if i = x then (1 : R) else if x = z0 then -β else 0) *
            (if x = z0 then 1 else if x = i then α else β) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hxz : x ≠ z0 := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [Ne.symm hxi, hxz]
      rw [hrest, add_zero, sub_eq_add_neg]
    rw [hdiag0, one_mul, Finset.prod_congr rfl hdiag_gt, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
  rw [hdetA, hdetB]

end PNP.CaiChenLiCharNe2HessianCore
