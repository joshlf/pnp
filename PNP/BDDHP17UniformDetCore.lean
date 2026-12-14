/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Plestenjak17MinimalDetRepTheorem

/-!
# Boralevi–van Doornmalen–Draisma–Hochstenbach–Plestenjak: Uniform Determinantal Representations

This module formalizes Section 2 and the lower-bound half of Theorem 1.3 of Ada Boralevi, Jasper
van Doornmalen, Jan Draisma, Michiel E. Hochstenbach, and Bor Plestenjak, *"Uniform determinantal
representations"*, *SIAM Journal on Applied Algebra and Geometry* **1** (2017), pp. 415–441
(`doi:10.1137/16M1085656`, `arXiv:1607.04873`).

A *uniform determinantal representation* of the generic `n`-variate polynomial
`p_{n,d} = ∑_{|α| ≤ d} c_α x^α` is an `N × N` matrix `M = M₀ + M₁` whose entries are bi-affine in
the variables `x₁, …, xₙ` and in the coefficient variables `c_α`, with `det M = p_{n,d}` as a
polynomial identity in `K[x][c]`.  The identity is required formally (not merely pointwise), so
all results hold over every field, including the finite fields `𝔽₂` and `𝔽₃`.

## Main definitions

* `simplex n d`: the exponent vectors `α : Fin n → ℕ` with `|α| ≤ d`.
* `xpow K α`: the monomial `x^α`.
* `pencil B₀ B`: the matrix `B₀ + ∑ i, xᵢ Bᵢ` of affine-linear polynomials.
* `UniformDetRep K n d ι`: coefficient data `(A₀, Aᵢ, C_α, C_{α,i})` of a uniform determinantal
  representation with rows and columns indexed by `ι` (Definition 2.1).
* `HasUniformDetRep K n d N` and `minUniformDetSize K n d` (the quantity `N*(n, d)` of
  Definition 2.2).

## Main results

* `UniformDetRep.det_specialize`: the defining identity under an arbitrary specialization.
* `UniformDetRep.mulLeftRight`, `UniformDetRep.transpose`, `UniformDetRep.affineSubst`: the
  `SL_N × SL_N`, transposition, and affine-substitution symmetries (Lemma 2.3, Example 2.4).
* `UniformDetRep.hasDetRep_of_coeffs`: every specialization of the coefficients is an affine
  determinantal representation in the sense of `CaiChenLiCharNe2HessianCore.AffineDetRep`.
* `UniformDetRep.det_M0`, `UniformDetRep.adjugate_evalPencil_ne_zero`,
  `UniformDetRep.rank_evalPencil`: `det M₀ = 0` and `M₀(x̄)` has rank exactly `N - 1` at every
  point `x̄ ∈ Kⁿ` (Lemma 2.5).
* `UniformDetRep.trace_adjugate_mul`: the cofactor identity `tr(adj(M₀) · M_α) = x^α`, and
  `UniformDetRep.restrictTotalDegree_le_mul_cofactorSpace`: `F₁ · V ⊇ F_d` (Lemma 2.6; this is the
  engine of the *lower* bound, correcting the wording of Remark 2.7).
* `UniformDetRep.choose_le_of_cofactor_rows`: the Cramer-kernel dimension count, specializing to
  `UniformDetRep.choose_le` (`C(n + d, n) ≤ N² n + N`, Theorem 1.3 lower bound) and
  `UniformDetRep.choose_le_of_zero_row` (inequality (4.1) for a one-dimensional witness).
* `ConnectedToZero`, `ConnectedToOne`, `ConnectedChain`, `ConnectedChain.toOneFactorRep`,
  `ConnectedChain.toTwoFactorRep`, `ConnectedChain.toTwoFactorRep_triangular`: the unimodular
  construction engine for Lemma 4.2, Propositions 4.3 and 5.2, and explicit unit-determinant
  triangularizing matrices `Q, Z` used in Theorem 7.1 / Example 7.2.
-/

set_option autoImplicit false

namespace PNP.BDDHP17UniformDetCore

open scoped BigOperators Matrix
open MvPolynomial
open PNP.CaiChenLiCharNe2HessianCore (AffineDetRep HasDetRep)

/-! ## Section 1: Exponent simplices, monomials, and affine pencils -/

/-- The set `Δ_d` of exponent vectors `α : Fin n → ℕ` of total degree `|α| ≤ d`. -/
def simplex (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun a => ∑ i, a i ≤ d

/-- Membership in `simplex n d` is the degree bound `|α| ≤ d`. -/
theorem mem_simplex {n d : ℕ} {a : Fin n → ℕ} : a ∈ simplex n d ↔ ∑ i, a i ≤ d := by
  simp only [simplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)

/-- The zero exponent vector lies in every simplex. -/
theorem zero_mem_simplex (n d : ℕ) : (0 : Fin n → ℕ) ∈ simplex n d := by
  simp [mem_simplex]

/-- The simplices are monotone in the degree bound. -/
theorem simplex_mono {n d e : ℕ} (h : d ≤ e) : simplex n d ⊆ simplex n e := fun _ ha =>
  mem_simplex.mpr ((mem_simplex.mp ha).trans h)

/-- The monomial `x^α = ∏ i, xᵢ ^ αᵢ` in `K[x₁, …, xₙ]`. -/
noncomputable def xpow (K : Type*) [CommSemiring K] {n : ℕ} (a : Fin n → ℕ) :
    MvPolynomial (Fin n) K :=
  ∏ i, X i ^ a i

/-- `x^0 = 1`. -/
@[simp] theorem xpow_zero (K : Type*) [CommSemiring K] (n : ℕ) :
    xpow K (0 : Fin n → ℕ) = 1 := by
  simp [xpow]

/-- `x^(α + β) = x^α · x^β`. -/
theorem xpow_add (K : Type*) [CommSemiring K] {n : ℕ} (a b : Fin n → ℕ) :
    xpow K (a + b) = xpow K a * xpow K b := by
  simp [xpow, pow_add, Finset.prod_mul_distrib]

/-- `x^(e_i) = x_i`. -/
theorem xpow_single (K : Type*) [CommSemiring K] {n : ℕ} (i : Fin n) :
    xpow K (Pi.single i 1 : Fin n → ℕ) = X i := by
  classical
  rw [xpow, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The monomial `x^α` as a `Finsupp`-indexed Mathlib monomial. -/
theorem xpow_eq_monomial (K : Type*) [CommSemiring K] {n : ℕ} (a : Fin n → ℕ) :
    xpow K a = monomial (Finsupp.equivFunOnFinite.symm a) 1 := by
  rw [xpow, MvPolynomial.monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
  · rfl
  · intro i
    exact pow_zero _

/-- A ring homomorphism out of `K[x]` sends `x^α` to the product of the images of the variables. -/
theorem map_xpow {K T : Type*} [CommSemiring K] [CommSemiring T] {n : ℕ}
    (f : MvPolynomial (Fin n) K →+* T) (a : Fin n → ℕ) :
    f (xpow K a) = ∏ i, f (X i) ^ a i := by
  simp [xpow, map_prod, map_pow]

/-- The affine pencil `B₀ + ∑ i, xᵢ Bᵢ`, a matrix of polynomials of degree at most one. -/
noncomputable def pencil {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) : Matrix ι ι (MvPolynomial (Fin n) K) :=
  Matrix.of fun r s => C (B0 r s) + ∑ i, C (B i r s) * X i

/-- Entrywise formula for `pencil`. -/
theorem pencil_apply {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) (r s : ι) :
    pencil B0 B r s = C (B0 r s) + ∑ i, C (B i r s) * X i := rfl

/-- The value `B₀ + ∑ i, x̄ᵢ Bᵢ` of an affine pencil at a point `x̄`. -/
def evalPencil {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) (x : Fin n → K) : Matrix ι ι K :=
  Matrix.of fun r s => B0 r s + ∑ i, B i r s * x i

/-- Evaluating the polynomial pencil entrywise at `x̄` gives `evalPencil`. -/
theorem map_eval_pencil {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) (x : Fin n → K) :
    (pencil B0 B).map (MvPolynomial.eval x) = evalPencil B0 B x := by
  ext r s
  simp [pencil, evalPencil]

/-- Every entry of an affine pencil has total degree at most one. -/
theorem totalDegree_pencil_le {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) (r s : ι) :
    (pencil B0 B r s).totalDegree ≤ 1 := by
  rw [pencil_apply]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum_le fun i _ => ?_)
  have hX : (X i : MvPolynomial (Fin n) K).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans (by simp)
  exact (totalDegree_mul _ _).trans (by simpa using hX)

/-! ## Section 2: Uniform determinantal representations (Definitions 2.1 and 2.2) -/

/-- The bi-affine generic matrix `M₀ + ∑_{|α| ≤ d} c_α M_α` over `K[x][c]`, assembled from the
constant coefficient matrices `A₀, Aᵢ` of `M₀` and `C_α, C_{α,i}` of `M_α`. -/
noncomputable def genericMatrix {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*} (d : ℕ)
    (A0 : Matrix ι ι K) (A : Fin n → Matrix ι ι K) (C0 : (Fin n → ℕ) → Matrix ι ι K)
    (C1 : (Fin n → ℕ) → Fin n → Matrix ι ι K) :
    Matrix ι ι (MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) :=
  Matrix.of fun r s =>
    C (pencil A0 A r s) + ∑ a ∈ simplex n d, X a * C (pencil (C0 a) (C1 a) r s)

/-- The generic polynomial `p_{n,d} = ∑_{|α| ≤ d} c_α x^α` of Equation (2.1), as an element of
`K[x][c]` with one coefficient variable `c_α` per exponent vector. -/
noncomputable def genericPoly (K : Type*) [CommSemiring K] (n d : ℕ) :
    MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K) :=
  ∑ a ∈ simplex n d, X a * C (xpow K a)

/-- **Definition 2.1.**  A uniform determinantal representation of the generic polynomial
`p_{n,d}` with rows and columns indexed by `ι`: constant matrices `A₀`, `Aᵢ` (the part `M₀` free
of coefficient variables) and `C_α`, `C_{α,i}` (the part `M₁` linear in the `c_α`) such that
`det (M₀ + ∑ c_α M_α) = p_{n,d}` holds as a polynomial identity. -/
structure UniformDetRep (K : Type*) [CommRing K] (n d : ℕ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  -- The constant term of `M₀`.
  A0 : Matrix ι ι K
  -- The coefficient of `xᵢ` in `M₀`.
  A : Fin n → Matrix ι ι K
  -- The coefficient of `c_α` in `M₁`.
  C0 : (Fin n → ℕ) → Matrix ι ι K
  -- The coefficient of `c_α xᵢ` in `M₁`.
  C1 : (Fin n → ℕ) → Fin n → Matrix ι ι K
  -- The defining polynomial identity `det M = p_{n,d}` in `K[x][c]`.
  det_eq : (genericMatrix d A0 A C0 C1).det = genericPoly K n d

/-- `HasUniformDetRep K n d N` asserts that the generic polynomial of degree `d` in `n` variables
has a uniform determinantal representation of size `N` over `K`. -/
def HasUniformDetRep (K : Type*) [CommRing K] (n d N : ℕ) : Prop :=
  Nonempty (UniformDetRep K n d (Fin N))

/-- **Definition 2.2.**  The minimal size `N*(n, d)` of a uniform determinantal representation of
the generic polynomial of degree `d` in `n` variables over `K`. -/
noncomputable def minUniformDetSize (K : Type*) [CommRing K] (n d : ℕ) : ℕ :=
  sInf {N : ℕ | HasUniformDetRep K n d N}

/-- Any uniform determinantal representation bounds `N*(n, d)` from above. -/
theorem minUniformDetSize_le {K : Type*} [CommRing K] {n d N : ℕ}
    (h : HasUniformDetRep K n d N) : minUniformDetSize K n d ≤ N :=
  Nat.sInf_le h

/-- If some representation exists and every representation has size at least `m`, then
`m ≤ N*(n, d)`. -/
theorem le_minUniformDetSize {K : Type*} [CommRing K] {n d m N₀ : ℕ}
    (h₀ : HasUniformDetRep K n d N₀) (h : ∀ N, HasUniformDetRep K n d N → m ≤ N) :
    m ≤ minUniformDetSize K n d :=
  le_csInf ⟨N₀, h₀⟩ fun N hN => h N hN

/-- If some representation exists, then one of the minimal size `N*(n, d)` exists. -/
theorem hasUniformDetRep_minUniformDetSize {K : Type*} [CommRing K] {n d N₀ : ℕ}
    (h₀ : HasUniformDetRep K n d N₀) : HasUniformDetRep K n d (minUniformDetSize K n d) :=
  Nat.sInf_mem (s := {N : ℕ | HasUniformDetRep K n d N}) ⟨N₀, h₀⟩

namespace UniformDetRep

variable {K : Type*} [CommRing K] {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The part `M₀ = A₀ + ∑ i, xᵢ Aᵢ` of a representation that is free of coefficient variables. -/
noncomputable def M0 (rep : UniformDetRep K n d ι) : Matrix ι ι (MvPolynomial (Fin n) K) :=
  pencil rep.A0 rep.A

/-- The coefficient matrix `M_α = C_α + ∑ i, xᵢ C_{α,i}` of the variable `c_α`. -/
noncomputable def Mc (rep : UniformDetRep K n d ι) (a : Fin n → ℕ) :
    Matrix ι ι (MvPolynomial (Fin n) K) :=
  pencil (rep.C0 a) (rep.C1 a)

/-- **Specialization.**  For every ring homomorphism `f : K[x] →+* T` and every assignment
`g` of the coefficient variables in `T`, the specialized matrix `f(M₀) + ∑ g_α f(M_α)` has
determinant `∑ g_α f(x^α)`. -/
theorem det_specialize (rep : UniformDetRep K n d ι) {T : Type*} [CommRing T]
    (f : MvPolynomial (Fin n) K →+* T) (g : (Fin n → ℕ) → T) :
    (Matrix.of fun r s => f (rep.M0 r s) + ∑ a ∈ simplex n d, g a * f (rep.Mc a r s)).det =
      ∑ a ∈ simplex n d, g a * f (xpow K a) := by
  have h := congrArg (MvPolynomial.eval₂Hom f g) rep.det_eq
  rw [RingHom.map_det] at h
  convert h using 1
  · congr 1
    ext r s
    simp [genericMatrix, M0, Mc]
  · simp [genericPoly]

/-- Matrix form of `pencil`: `B₀ + ∑ i, xᵢ • Bᵢ` with constants embedded entrywise. -/
theorem _root_.PNP.BDDHP17UniformDetCore.pencil_eq_add_sum {κ : Type*}
    (B0 : Matrix κ κ K) (B : Fin n → Matrix κ κ K) :
    pencil B0 B = B0.map C + ∑ i, (X i : MvPolynomial (Fin n) K) • (B i).map C := by
  ext r s
  simp [pencil, Matrix.sum_apply, mul_comm]

/-- Matrix form of `genericMatrix`: `M₀ + ∑ α, c_α • M_α` with `K[x]` embedded entrywise. -/
theorem _root_.PNP.BDDHP17UniformDetCore.genericMatrix_eq {κ : Type*}
    (A0 : Matrix κ κ K) (A : Fin n → Matrix κ κ K) (C0 : (Fin n → ℕ) → Matrix κ κ K)
    (C1 : (Fin n → ℕ) → Fin n → Matrix κ κ K) :
    genericMatrix d A0 A C0 C1 = (pencil A0 A).map C +
      ∑ a ∈ simplex n d,
        (X a : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) • (pencil (C0 a) (C1 a)).map C := by
  ext r s
  simp [genericMatrix, Matrix.sum_apply]

omit [DecidableEq ι] in
/-- Two-sided multiplication of a pencil by constant matrices. -/
theorem _root_.PNP.BDDHP17UniformDetCore.pencil_mul_mul
    (g h B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) :
    pencil (g * B0 * h) (fun i => g * B i * h) = g.map C * pencil B0 B * h.map C := by
  simp only [pencil_eq_add_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul]

/-- Transposition of a pencil. -/
theorem _root_.PNP.BDDHP17UniformDetCore.pencil_transpose {κ : Type*}
    (B0 : Matrix κ κ K) (B : Fin n → Matrix κ κ K) :
    pencil B0ᵀ (fun i => (B i)ᵀ) = (pencil B0 B)ᵀ := by
  ext r s
  simp [pencil]

/-- Reindexing the rows and columns of a representation along an equivalence. -/
def reindex (rep : UniformDetRep K n d ι) {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    UniformDetRep K n d κ where
  A0 := rep.A0.submatrix e.symm e.symm
  A := fun i => (rep.A i).submatrix e.symm e.symm
  C0 := fun a => (rep.C0 a).submatrix e.symm e.symm
  C1 := fun a i => (rep.C1 a i).submatrix e.symm e.symm
  det_eq := by
    rw [← rep.det_eq,
      ← Matrix.det_submatrix_equiv_self e.symm (genericMatrix d rep.A0 rep.A rep.C0 rep.C1)]
    rfl

/-- **Lemma 2.3 (`SL_N × SL_N` symmetry).**  Multiplying a representation on the left and right
by constant matrices `g, h` with `det g · det h = 1` gives another representation. -/
def mulLeftRight (rep : UniformDetRep K n d ι) (g h : Matrix ι ι K) (hgh : g.det * h.det = 1) :
    UniformDetRep K n d ι where
  A0 := g * rep.A0 * h
  A := fun i => g * rep.A i * h
  C0 := fun a => g * rep.C0 a * h
  C1 := fun a i => g * rep.C1 a i * h
  det_eq := by
    have key : genericMatrix d (g * rep.A0 * h) (fun i => g * rep.A i * h)
        (fun a => g * rep.C0 a * h) (fun a i => g * rep.C1 a i * h) =
        (g.map C).map C * genericMatrix d rep.A0 rep.A rep.C0 rep.C1 * (h.map C).map C := by
      simp only [genericMatrix_eq, pencil_mul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul]
    have hdet : ∀ m : Matrix ι ι K,
        ((m.map C).map C :
          Matrix ι ι (MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))).det =
          C (C m.det) := by
      intro m
      rw [RingHom.map_det, RingHom.map_det]
      rfl
    rw [key, Matrix.det_mul, Matrix.det_mul, rep.det_eq, hdet, hdet, mul_right_comm, ← map_mul,
      ← map_mul, hgh, map_one, map_one, one_mul]

/-- The transpose of a representation is a representation. -/
def transpose (rep : UniformDetRep K n d ι) : UniformDetRep K n d ι where
  A0 := rep.A0ᵀ
  A := fun i => (rep.A i)ᵀ
  C0 := fun a => (rep.C0 a)ᵀ
  C1 := fun a i => (rep.C1 a i)ᵀ
  det_eq := by
    rw [← rep.det_eq, ← Matrix.det_transpose (genericMatrix d rep.A0 rep.A rep.C0 rep.C1)]
    congr 1

/-- `M₀` of a two-sided multiple. -/
theorem M0_mulLeftRight (rep : UniformDetRep K n d ι) (g h : Matrix ι ι K)
    (hgh : g.det * h.det = 1) :
    (rep.mulLeftRight g h hgh).M0 = g.map C * rep.M0 * h.map C :=
  pencil_mul_mul g h rep.A0 rep.A

/-- `M_α` of a two-sided multiple. -/
theorem Mc_mulLeftRight (rep : UniformDetRep K n d ι) (g h : Matrix ι ι K)
    (hgh : g.det * h.det = 1) (a : Fin n → ℕ) :
    (rep.mulLeftRight g h hgh).Mc a = g.map C * rep.Mc a * h.map C :=
  pencil_mul_mul g h (rep.C0 a) (rep.C1 a)

/-- **Lemma 2.5, first half.**  The part `M₀` free of coefficient variables is singular:
`det M₀ = 0` in `K[x₁, …, xₙ]`. -/
theorem det_M0 (rep : UniformDetRep K n d ι) : rep.M0.det = 0 := by
  have h := rep.det_specialize (RingHom.id _) (fun _ => 0)
  simp only [RingHom.id_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Specializing the coefficient variables to scalars `c_α ∈ K` gives a matrix of affine-linear
polynomials with determinant `∑ c_α x^α`. -/
theorem det_coeffs (rep : UniformDetRep K n d ι) (c : (Fin n → ℕ) → K) :
    (pencil (rep.A0 + ∑ a ∈ simplex n d, c a • rep.C0 a)
      (fun i => rep.A i + ∑ a ∈ simplex n d, c a • rep.C1 a i)).det =
      ∑ a ∈ simplex n d, C (c a) * xpow K a := by
  have h := rep.det_specialize (RingHom.id _) (fun a => C (c a))
  simp only [RingHom.id_apply] at h
  rw [← h]
  congr 1
  refine Matrix.ext fun r s => ?_
  simp only [pencil, M0, Mc, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, mul_add, add_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  abel

end UniformDetRep

/-! ## Section 3: Jacobi's formula and the cofactor identity (Lemmas 2.5 and 2.6) -/

/-- **Jacobi's formula for polynomial matrices.**  Over any commutative ring, the coefficient of
`t` in `det P(t)` is `tr (adj(P(0)) · P'(0))`. -/
theorem coeff_one_det_polynomial {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι (Polynomial R)) :
    P.det.coeff 1 =
      Matrix.trace ((P.map (Polynomial.evalRingHom 0)).adjugate *
        P.map (fun p => p.coeff 1)) := by
  let A : Matrix ι ι R := P.map (Polynomial.evalRingHom 0)
  let B : Matrix ι ι R := P.map (fun p => p.coeff 1)
  have hR : Matrix.trace (A.adjugate * B) = ∑ j, (A.updateCol j fun i => B i j).det := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  have hprod : ∀ (σ : Equiv.Perm ι) (j : ι),
      ∏ i, (A.updateCol j fun i => B i j) (σ i) i =
        (∏ i ∈ Finset.univ.erase j, A (σ i) i) * B (σ j) j := by
    intro σ j
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  have hd : ∀ p : Polynomial R, p.coeff 1 = (Polynomial.derivative p).eval 0 := by
    intro p
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  change P.det.coeff 1 = Matrix.trace (A.adjugate * B)
  rw [hR, hd]
  simp only [Matrix.det_apply, hprod, Units.smul_def, map_sum, map_zsmul, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, Polynomial.derivative_prod_finset, Polynomial.eval_mul,
    Polynomial.eval_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [A, B, Matrix.map_apply, Polynomial.coe_evalRingHom, ← hd]

/-- **Jacobi's formula (linear perturbation).**  The coefficient of `t` in `det (A + t B)` is
`tr (adj(A) · B)`, over any commutative ring. -/
theorem coeff_one_det_add_X_mul {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) :
    (Matrix.det (Matrix.of fun r s =>
      (Polynomial.C (A r s) + Polynomial.X * Polynomial.C (B r s) : Polynomial R))).coeff 1 =
      Matrix.trace (A.adjugate * B) := by
  rw [coeff_one_det_polynomial]
  have hA : (Matrix.of fun r s =>
      (Polynomial.C (A r s) + Polynomial.X * Polynomial.C (B r s) : Polynomial R)).map
        (Polynomial.evalRingHom 0) = A := by
    ext r s
    simp
  have hB : (Matrix.of fun r s =>
      (Polynomial.C (A r s) + Polynomial.X * Polynomial.C (B r s) : Polynomial R)).map
        (fun p => p.coeff 1) = B := by
    ext r s
    simp
  rw [hA, hB]

/-- A ring homomorphism commutes with `tr (adj(P) · Q)`. -/
theorem map_trace_adjugate_mul {R T : Type*} [CommRing R] [CommRing T] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : R →+* T) (P Q : Matrix ι ι R) :
    f (Matrix.trace (P.adjugate * Q)) = Matrix.trace ((P.map f).adjugate * Q.map f) := by
  have h1 : (P.map f).adjugate = P.adjugate.map f := (RingHom.map_adjugate f P).symm
  rw [h1, ← Matrix.map_mul]
  simp only [Matrix.trace, map_sum, Matrix.diag_apply, Matrix.map_apply]

namespace UniformDetRep

variable {K : Type*} [CommRing K] {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2.6 (cofactor identity).**  For every exponent `α` with `|α| ≤ d`, the part of
`det M` that is linear in `c_α` is `tr (adj(M₀) · M_α)`, and it equals the monomial `x^α`. -/
theorem trace_adjugate_mul (rep : UniformDetRep K n d ι) {a : Fin n → ℕ}
    (ha : a ∈ simplex n d) : Matrix.trace (rep.M0.adjugate * rep.Mc a) = xpow K a := by
  classical
  have h := rep.det_specialize
    (Polynomial.C : MvPolynomial (Fin n) K →+* Polynomial (MvPolynomial (Fin n) K))
    (fun b => if b = a then Polynomial.X else 0)
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', ha, ite_true] at h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  simp only [coeff_one_det_add_X_mul] at h1
  rw [h1]
  simp

/-- The cofactor identity evaluated at a point `x̄ ∈ Kⁿ`. -/
theorem trace_adjugate_evalPencil (rep : UniformDetRep K n d ι) {a : Fin n → ℕ}
    (ha : a ∈ simplex n d) (x : Fin n → K) :
    Matrix.trace ((evalPencil rep.A0 rep.A x).adjugate * evalPencil (rep.C0 a) (rep.C1 a) x) =
      ∏ i, x i ^ a i := by
  have h := congrArg (MvPolynomial.eval x) (rep.trace_adjugate_mul ha)
  rw [map_trace_adjugate_mul, M0, Mc, map_eval_pencil, map_eval_pencil, map_xpow] at h
  simpa using h

/-- **Lemma 2.5, second half (cofactor form).**  At every point `x̄ ∈ Kⁿ` the specialization
`M₀(x̄)` has a nonvanishing cofactor. -/
theorem adjugate_evalPencil_ne_zero [Nontrivial K] (rep : UniformDetRep K n d ι)
    (x : Fin n → K) : (evalPencil rep.A0 rep.A x).adjugate ≠ 0 := by
  intro h0
  have h := rep.trace_adjugate_evalPencil (zero_mem_simplex n d) x
  rw [h0] at h
  simp at h

/-- At every point `x̄ ∈ Kⁿ` the specialization `M₀(x̄)` is singular. -/
theorem det_evalPencil (rep : UniformDetRep K n d ι) (x : Fin n → K) :
    (evalPencil rep.A0 rep.A x).det = 0 := by
  have h := congrArg (MvPolynomial.eval x) rep.det_M0
  rw [RingHom.map_det] at h
  simpa [M0, ← map_eval_pencil] using h

/-- The adjugate of `M₀` is nonzero as a matrix of polynomials. -/
theorem adjugate_M0_ne_zero [Nontrivial K] (rep : UniformDetRep K n d ι) :
    rep.M0.adjugate ≠ 0 := by
  intro h0
  have h := rep.trace_adjugate_mul (zero_mem_simplex n d)
  rw [h0] at h
  simp at h

end UniformDetRep

/-- A singular square matrix over a field with a nonvanishing cofactor has rank exactly
`N - 1`. -/
theorem rank_eq_card_sub_one {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι K) (hdet : B.det = 0) (hadj : B.adjugate ≠ 0) :
    B.rank = Fintype.card ι - 1 := by
  have hrn : B.rank + Module.finrank K (LinearMap.ker B.mulVecLin) = Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h
  have h1 : 1 ≤ Module.finrank K (LinearMap.ker B.mulVecLin) := by
    obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Nat.succ_le_iff, Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨v, LinearMap.mem_ker.mpr hBv⟩, fun h => hv (congrArg Subtype.val h)⟩
  have h2 : Module.finrank K (LinearMap.ker B.mulVecLin) ≤ 1 := by
    by_contra hlt
    have hlt := not_le.mp hlt
    apply hadj
    ext i j
    rw [Matrix.adjugate_apply, Matrix.zero_apply]
    let φ : LinearMap.ker B.mulVecLin →ₗ[K] K :=
      (LinearMap.proj i).comp (Submodule.subtype _)
    have hninj : ¬ Function.Injective φ := by
      intro hinj
      have h := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_self] at h
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hninj
    obtain ⟨w, hw, hw0⟩ := not_forall₂.mp hninj
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w.1, fun h => hw0 (Subtype.ext h), ?_⟩
    funext r
    by_cases hr : r = j
    · subst hr
      have hwi : w.1 i = 0 := LinearMap.mem_ker.mp hw
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hwi]
    · have hBw : B *ᵥ w.1 = 0 := LinearMap.mem_ker.mp w.2
      have hr' := congrFun hBw r
      simpa [Matrix.mulVec, Matrix.updateRow_ne hr] using hr'
  omega

/-- **Lemma 2.5, second half (rank form).**  At every point `x̄ ∈ Kⁿ` the specialization `M₀(x̄)`
of a uniform determinantal representation of size `N` over a field has rank exactly `N - 1`. -/
theorem UniformDetRep.rank_evalPencil {K : Type*} [Field K] {n d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (rep : UniformDetRep K n d ι) (x : Fin n → K) :
    (evalPencil rep.A0 rep.A x).rank = Fintype.card ι - 1 :=
  rank_eq_card_sub_one _ (rep.det_evalPencil x) (rep.adjugate_evalPencil_ne_zero x)

/-! ## Section 4: Counting monomials and the span `F₁ · V ⊇ F_d` -/

/-- The number of exponent vectors of degree at most `d` in `n` variables is `C(n + d, n)`. -/
theorem card_simplex (n d : ℕ) : (simplex n d).card = (n + d).choose n := by
  induction n generalizing d with
  | zero => simp [simplex]
  | succ n ih =>
    have hdecomp : simplex (n + 1) d =
        (Finset.range (d + 1)).biUnion fun k => (simplex n (d - k)).image (Fin.cons k) := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_simplex]
      constructor
      · intro ha
        rw [Fin.sum_univ_succ] at ha
        refine ⟨a 0, by omega, Fin.tail a, ?_, Fin.cons_self_tail a⟩
        simp only [Fin.tail]
        omega
      · rintro ⟨k, hk, b, hb, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    rw [hdecomp, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (Fin.cons_right_injective _), ih]
      have h := Finset.sum_range_reflect (fun j => (n + j).choose n) (d + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [h]
      have h2 := Nat.sum_range_add_choose d n
      simp only [add_comm _ n] at h2
      rw [h2]
      congr 1
      omega
    · intro k _ k' _ hkk'
      rw [Function.onFun, Finset.disjoint_left]
      intro a hak hak'
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hak
      obtain ⟨b', _, hb'⟩ := Finset.mem_image.mp hak'
      have h0 := congrFun hb' 0
      simp only [Fin.cons_zero] at h0
      exact hkk' h0.symm

/-- Bridge to `AlgebraicNaturalProofsCore`: the exponent sum `expSum` is the `Finset` sum. -/
theorem expSum_eq_sum : ∀ {n : ℕ} (e : Fin n → ℕ),
    PNP.AlgebraicNaturalProofsCore.expSum e = ∑ i, e i
  | 0, _ => by simp
  | n + 1, e => by
    rw [Fin.sum_univ_succ]
    exact congrArg (e 0 + ·) (expSum_eq_sum (Fin.tail e))

/-- Bridge to `AlgebraicNaturalProofsCore`: `monomialDim n d = C(n + d, n)`. -/
theorem monomialDim_eq_choose (n d : ℕ) :
    PNP.AlgebraicNaturalProofsCore.monomialDim n d = (n + d).choose n := by
  classical
  rw [← card_simplex, PNP.AlgebraicNaturalProofsCore.monomialDim,
    ← List.toFinset_card_of_nodup (PNP.AlgebraicNaturalProofsCore.allBoundedExps_nodup n d)]
  congr 1
  ext a
  rw [List.mem_toFinset, PNP.AlgebraicNaturalProofsCore.mem_allBoundedExps_iff, mem_simplex,
    expSum_eq_sum]

/-- The monomials `x^α`, `|α| ≤ d`, are linearly independent. -/
theorem linearIndependent_xpow (K : Type*) [CommRing K] (n d : ℕ) :
    LinearIndependent K (fun a : ↥(simplex n d) => xpow K (a : Fin n → ℕ)) := by
  have h := (MvPolynomial.basisMonomials (Fin n) K).linearIndependent
  have hinj : Function.Injective
      (fun a : ↥(simplex n d) => Finsupp.equivFunOnFinite.symm (a : Fin n → ℕ)) :=
    fun a b hab => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hab)
  have h2 := h.comp _ hinj
  convert h2 using 1
  funext a
  simp [xpow_eq_monomial]

/-- Every polynomial of total degree at most `d` is a `K`-combination of the monomials `x^α`
with `|α| ≤ d`. -/
theorem mem_span_xpow {K : Type*} [CommRing K] {n d : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p.totalDegree ≤ d) :
    p ∈ Submodule.span K (xpow K '' (simplex n d : Set (Fin n → ℕ))) := by
  rw [← p.support_sum_monomial_coeff]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hs' : (⇑s : Fin n → ℕ) ∈ simplex n d := by
    rw [mem_simplex]
    have h := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hp
  have hmon : monomial s (p.coeff s) = p.coeff s • xpow K (⇑s : Fin n → ℕ) := by
    rw [xpow_eq_monomial, smul_monomial, smul_eq_mul, mul_one,
      show Finsupp.equivFunOnFinite.symm (⇑s : Fin n → ℕ) = s from Finsupp.ext fun _ => rfl]
  rw [hmon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs', rfl⟩)

namespace UniformDetRep

variable {K : Type*} [CommRing K] {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cofactor space `V` of Lemma 2.6: the `K`-span of the entries of `adj(M₀)`, i.e. of the
signed `(N - 1) × (N - 1)` subdeterminants of `M₀`. -/
noncomputable def cofactorSpace (rep : UniformDetRep K n d ι) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun p : ι × ι => rep.M0.adjugate p.1 p.2)

/-- Each monomial `x^α`, `|α| ≤ d`, lies in the product `F₁ · V`. -/
theorem xpow_mem_mul_cofactorSpace (rep : UniformDetRep K n d ι) {a : Fin n → ℕ}
    (ha : a ∈ simplex n d) :
    xpow K a ∈ restrictTotalDegree (Fin n) K 1 * rep.cofactorSpace := by
  rw [← rep.trace_adjugate_mul ha]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
  rw [mul_comm (rep.M0.adjugate j i)]
  exact Submodule.mul_mem_mul ((mem_restrictTotalDegree _ _ _).mpr (totalDegree_pencil_le _ _ _ _))
    (Submodule.subset_span ⟨(j, i), rfl⟩)

/-- **Lemma 2.6.**  The space `V` spanned by the `(N - 1) × (N - 1)` subdeterminants of `M₀`
satisfies `F₁ · V ⊇ F_d`.  (This containment drives the *lower* bounds on `N*(n, d)`; Remark 2.7
of the paper calls it an upper bound by a slip of the pen.) -/
theorem restrictTotalDegree_le_mul_cofactorSpace (rep : UniformDetRep K n d ι) :
    restrictTotalDegree (Fin n) K d ≤ restrictTotalDegree (Fin n) K 1 * rep.cofactorSpace := by
  intro p hp
  refine Submodule.span_le.mpr ?_ (mem_span_xpow ((mem_restrictTotalDegree _ _ _).mp hp))
  rintro _ ⟨a, ha, rfl⟩
  exact rep.xpow_mem_mul_cofactorSpace ha

end UniformDetRep

/-! ## Section 5: The Cramer-kernel dimension count (Theorem 1.3, lower bound) -/

/-- The monomial `1` or `x_m` attached to an optional variable index. -/
noncomputable def optMono (K : Type*) [CommSemiring K] {n : ℕ} :
    Option (Fin n) → MvPolynomial (Fin n) K
  | none => 1
  | some m => X m

/-- The coefficient vector of an entry of an affine pencil: the constant term at `none` and the
coefficient of `x_m` at `some m`. -/
def pencilCoeff {K : Type*} {n : ℕ} {ι : Type*} (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K)
    (r s : ι) : Option (Fin n) → K
  | none => B0 r s
  | some m => B m r s

/-- An entry of a pencil is the combination of `1, x₁, …, xₙ` with its coefficient vector. -/
theorem pencil_apply_eq_sum_optMono {K : Type*} [CommSemiring K] {n : ℕ} {ι : Type*}
    (B0 : Matrix ι ι K) (B : Fin n → Matrix ι ι K) (r s : ι) :
    pencil B0 B r s = ∑ o, C (pencilCoeff B0 B r s o) * optMono K o := by
  rw [Fintype.sum_option]
  simp [pencil, pencilCoeff, optMono]

/-- **Cramer-kernel dimension count (pencil form).**  Given a singular affine pencil
`M₀ = A₀ + ∑ xᵢ Aᵢ` and affine pencils `M_α` satisfying `tr(adj(M₀) · M_α) = x^α` for all
`|α| ≤ d`, together with a row subset `I` supporting all nonzero cofactors,
`C(n + d, n) + |I| (N - 1) ≤ |I| · N · (n + 1)`. -/
theorem choose_le_of_pencil_cofactors {K : Type*} [Field K] {n d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A0 : Matrix ι ι K) (A : Fin n → Matrix ι ι K)
    (C0 : (Fin n → ℕ) → Matrix ι ι K) (C1 : (Fin n → ℕ) → Fin n → Matrix ι ι K)
    (hdet : (pencil A0 A).det = 0)
    (htr : ∀ a ∈ simplex n d,
      Matrix.trace ((pencil A0 A).adjugate * pencil (C0 a) (C1 a)) = xpow K a)
    (I : Finset ι) (hI : ∀ i, i ∉ I → ∀ j, (pencil A0 A).adjugate j i = 0) :
    (n + d).choose n + I.card * (Fintype.card ι - 1) ≤ I.card * Fintype.card ι * (n + 1) := by
  classical
  have hadj : (pencil A0 A).adjugate ≠ 0 := by
    intro h0
    have h := htr 0 (zero_mem_simplex n d)
    rw [h0] at h
    simp at h
  obtain ⟨j0, i0, h0⟩ : ∃ j0 i0, (pencil A0 A).adjugate j0 i0 ≠ 0 := by
    by_contra h
    exact hadj (Matrix.ext fun j i => not_not.mp fun hne => h ⟨j, i, hne⟩)
  let w : ↥I × ι × Option (Fin n) → MvPolynomial (Fin n) K := fun p =>
    optMono K p.2.2 * (pencil A0 A).adjugate p.2.1 p.1
  let φ : (↥I × ι × Option (Fin n) → K) →ₗ[K] MvPolynomial (Fin n) K :=
    Fintype.linearCombination K w
  have hφ : ∀ ℓ : ↥I × ι × Option (Fin n) → K, φ ℓ =
      ∑ i : ↥I, ∑ j, (∑ o, C (ℓ (i, j, o)) * optMono K o) * (pencil A0 A).adjugate j i := by
    intro ℓ
    simp only [φ, Fintype.linearCombination_apply, w, Fintype.sum_prod_type, Finset.sum_mul,
      smul_eq_C_mul, mul_assoc]
  -- The image of `φ` contains every monomial of degree at most `d`.
  have hrange : ∀ a ∈ simplex n d, xpow K a ∈ LinearMap.range φ := by
    intro a ha
    refine ⟨fun p => pencilCoeff (C0 a) (C1 a) p.1 p.2.1 p.2.2, ?_⟩
    rw [hφ, ← htr a ha]
    simp only [← pencil_apply_eq_sum_optMono, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_coe_sort I (fun i => ∑ j, pencil (C0 a) (C1 a) i j *
      (pencil A0 A).adjugate j i)]
    refine (Finset.sum_subset (Finset.subset_univ I) ?_).trans ?_
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by rw [hI i hi j, mul_zero]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- The Cramer family in the kernel of `φ`.
  let T : Matrix (↥I × {r : ι // r ≠ i0}) (↥I × ι × Option (Fin n)) K :=
    Matrix.of fun q p => if q.1 = p.1 then pencilCoeff A0 A q.2.1 p.2.1 p.2.2 else 0
  let ψ : (↥I × {r : ι // r ≠ i0} → K) →ₗ[K] (↥I × ι × Option (Fin n) → K) := T.vecMulLinear
  have hψ : ∀ (G : ↥I × {r : ι // r ≠ i0} → K) (p : ↥I × ι × Option (Fin n)), ψ G p =
      ∑ r : {r : ι // r ≠ i0}, G (p.1, r) * pencilCoeff A0 A r.1 p.2.1 p.2.2 := by
    intro G p
    simp only [ψ, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, T, Matrix.of_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hrow : ∀ (G : ↥I × {r : ι // r ≠ i0} → K) (i : ↥I) (j : ι),
      ∑ o, C (ψ G (i, j, o)) * optMono K o =
        ∑ r : {r : ι // r ≠ i0}, C (G (i, r)) * pencil A0 A r.1 j := by
    intro G i j
    simp only [hψ, map_sum, map_mul, Finset.sum_mul, pencil_apply_eq_sum_optMono,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hker : ∀ G : ↥I × {r : ι // r ≠ i0} → K, φ (ψ G) = 0 := by
    intro G
    rw [hφ]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hmul : ∑ j, pencil A0 A r.1 j * (pencil A0 A).adjugate j i =
        (pencil A0 A * (pencil A0 A).adjugate) r.1 i := by
      rw [Matrix.mul_apply]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hmul, Matrix.mul_adjugate, hdet]
    simp
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro G hG
    funext ⟨i, r⟩
    let g : ι → MvPolynomial (Fin n) K := fun r' =>
      if h : r' ≠ i0 then C (G (i, ⟨r', h⟩)) else 0
    have hdet' : ((pencil A0 A).updateRow i0 (Pi.single j0 1)).det ≠ 0 := by
      rwa [← Matrix.adjugate_apply]
    have hg : Matrix.vecMul g ((pencil A0 A).updateRow i0 (Pi.single j0 1)) = 0 := by
      funext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i0]
      have h1 : g i0 = 0 := by simp [g]
      rw [h1, zero_mul, zero_add]
      have h2 : ∀ r' : {r : ι // r ≠ i0},
          g r'.1 * ((pencil A0 A).updateRow i0 (Pi.single j0 1)) r'.1 j =
            C (G (i, r')) * pencil A0 A r'.1 j := by
        intro r'
        rw [Matrix.updateRow_ne r'.2]
        simp [g, r'.2]
      rw [Finset.sum_congr rfl fun r' _ => h2 r', ← hrow, hG]
      simp
    have hg0 := congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet' hg) r.1
    simpa [g, r.2] using hg0
  -- Rank–nullity.
  have hdim : Module.finrank K (↥I × ι × Option (Fin n) → K) =
      I.card * Fintype.card ι * (n + 1) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_prod, Fintype.card_option, mul_assoc]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have h1 : (n + d).choose n ≤ Module.finrank K (LinearMap.range φ) := by
    rw [← card_simplex, ← Fintype.card_coe, ← finrank_span_eq_card (linearIndependent_xpow K n d)]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hrange a a.2
  have h2 : I.card * (Fintype.card ι - 1) ≤ Module.finrank K (LinearMap.ker φ) := by
    have hcod := LinearMap.finrank_le_finrank_of_injective
      (f := ψ.codRestrict (LinearMap.ker φ) fun G => LinearMap.mem_ker.mpr (hker G))
      (fun G G' h => hinj (congrArg Subtype.val h))
    rw [Module.finrank_fintype_fun_eq_card] at hcod
    simpa [Fintype.card_prod, Fintype.card_subtype_compl] using hcod
  omega

namespace UniformDetRep

variable {K : Type*} [Field K] {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cramer-kernel dimension count.**  Let `I` be a set of rows of `M₀` containing every row
with a nonvanishing cofactor.  The map `(ℓ_{ij}) ↦ ∑_{i ∈ I, j} ℓ_{ij} · adj(M₀)_{ji}` on
`|I| · N` affine-linear forms has all of `F_d` in its image (Lemma 2.6), and by Cramer's rule its
kernel contains the `|I| · (N - 1)`-dimensional family built from `N - 1` linearly independent
rows of `M₀`.  Hence `C(n + d, n) + |I| (N - 1) ≤ |I| · N · (n + 1)`. -/
theorem choose_le_of_cofactor_rows (rep : UniformDetRep K n d ι) (I : Finset ι)
    (hI : ∀ i, i ∉ I → ∀ j, rep.M0.adjugate j i = 0) :
    (n + d).choose n + I.card * (Fintype.card ι - 1) ≤ I.card * Fintype.card ι * (n + 1) :=
  choose_le_of_pencil_cofactors rep.A0 rep.A rep.C0 rep.C1 rep.det_M0
    (fun _ ha => rep.trace_adjugate_mul ha) I hI

/-- **Theorem 1.3, lower bound.**  A uniform determinantal representation of size `N` of the
generic polynomial of degree `d` in `n` variables over a field satisfies
`C(n + d, n) ≤ N² n + N`. -/
theorem choose_le {N : ℕ} (rep : UniformDetRep K n d (Fin N)) :
    (n + d).choose n ≤ N ^ 2 * n + N := by
  have h := rep.choose_le_of_cofactor_rows Finset.univ (fun i hi => absurd (Finset.mem_univ i) hi)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using h
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    nlinarith [h]

/-- **Inequality (4.1).**  If some row of `M₀` vanishes identically (a compression space with a
one-dimensional witness), then `C(n + d, n) ≤ N n + 1`. -/
theorem choose_le_of_zero_row {N : ℕ} (rep : UniformDetRep K n d (Fin N)) (i0 : Fin N)
    (h0 : ∀ j, rep.A0 i0 j = 0) (h1 : ∀ m j, rep.A m i0 j = 0) :
    (n + d).choose n ≤ N * n + 1 := by
  have hrow : ∀ j, rep.M0 i0 j = 0 := by
    intro j
    simp [M0, pencil, h0, h1]
  have h := rep.choose_le_of_cofactor_rows {i0} (by
    intro i hi j
    have hi' : i0 ≠ i := fun h => hi (by simp [h])
    rw [Matrix.adjugate_apply]
    refine Matrix.det_eq_zero_of_row_eq_zero i0 fun k => ?_
    rw [Matrix.updateRow_ne hi', hrow])
  simp only [Finset.card_singleton, Fintype.card_fin, one_mul] at h
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i0.elim0
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  nlinarith [h]

end UniformDetRep

/-! ## Section 6: Specializations are affine determinantal representations -/

/-- Every polynomial of total degree at most `d` is recovered from its coefficients on the
simplex `Δ_d`. -/
theorem sum_coeff_mul_xpow {K : Type*} [CommRing K] {n d : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p.totalDegree ≤ d) :
    ∑ a ∈ simplex n d, C (p.coeff (Finsupp.equivFunOnFinite.symm a)) * xpow K a = p := by
  classical
  have hsub : p.support.image (fun s : Fin n →₀ ℕ => (⇑s : Fin n → ℕ)) ⊆ simplex n d := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_simplex]
    have h := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hp
  have hsymm : ∀ s : Fin n →₀ ℕ, Finsupp.equivFunOnFinite.symm (⇑s : Fin n → ℕ) = s :=
    fun s => Finsupp.ext fun _ => rfl
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun s _ t _ h => DFunLike.coe_injective h]
    conv_rhs => rw [← p.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [xpow_eq_monomial, C_mul_monomial, mul_one, hsymm]
  · intro a _ hna
    have hns : Finsupp.equivFunOnFinite.symm a ∉ p.support := fun h =>
      hna (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    rw [MvPolynomial.notMem_support_iff.mp hns]
    simp

namespace UniformDetRep

variable {K : Type*} [CommRing K] {n d : ℕ}

/-- Specializing the coefficient variables of a uniform representation of size `N` to scalars
gives an affine determinantal representation, in the sense of
`CaiChenLiCharNe2HessianCore.AffineDetRep`, of the specialized polynomial. -/
def toAffineDetRep {N : ℕ} (rep : UniformDetRep K n d (Fin N)) (c : (Fin n → ℕ) → K) :
    AffineDetRep K (∑ a ∈ simplex n d, C (c a) * xpow K a) N where
  constPart := rep.A0 + ∑ a ∈ simplex n d, c a • rep.C0 a
  linPart := fun p s => (rep.A s + ∑ a ∈ simplex n d, c a • rep.C1 a s) p.1 p.2
  det_eq := rep.det_coeffs c

end UniformDetRep

/-- **Uniformity.**  A uniform determinantal representation of size `N` for degree `d` yields an
affine determinantal representation of size `N` of *every* polynomial of total degree at most
`d`. -/
theorem HasUniformDetRep.hasDetRep {K : Type*} [CommRing K] {n d N : ℕ}
    (h : HasUniformDetRep K n d N) {p : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ d) :
    HasDetRep K p N := by
  obtain ⟨rep⟩ := h
  have hrep := rep.toAffineDetRep (fun a => p.coeff (Finsupp.equivFunOnFinite.symm a))
  rw [sum_coeff_mul_xpow hp] at hrep
  exact ⟨hrep⟩

/-- The determinantal complexity of every polynomial of degree at most `d` is bounded by the
size of any uniform determinantal representation. -/
theorem HasUniformDetRep.detComplexity_le {K : Type*} [CommRing K] {n d N : ℕ}
    (h : HasUniformDetRep K n d N) {p : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ d) :
    PNP.Plestenjak17MinimalDetRepTheorem.detComplexity K p ≤ N :=
  Nat.sInf_le (h.hasDetRep hp)

/-- The trivial degree bound of the introduction: in at least one variable, a uniform
representation for degree `d` has size at least `d`. -/
theorem HasUniformDetRep.degree_le {K : Type*} [CommRing K] [Nontrivial K] {n d N : ℕ}
    (hn : 0 < n) (h : HasUniformDetRep K n d N) : d ≤ N := by
  have hdeg : ((X ⟨0, hn⟩ : MvPolynomial (Fin n) K) ^ d).totalDegree = d := by
    rw [totalDegree_X_pow]
  have h2 := PNP.Plestenjak17MinimalDetRepTheorem.totalDegree_le_of_hasDetRep
    (h.hasDetRep hdeg.le)
  rwa [hdeg] at h2

/-! ## Section 7: The affine group action (Lemma 2.3 and Example 2.4) -/

/-- The `K`-algebra endomorphism `xᵢ ↦ bᵢ + ∑ j, Pᵢⱼ xⱼ` of `K[x₁, …, xₙ]` induced by an affine
map of `Kⁿ`. -/
noncomputable def affineHom {K : Type*} [CommRing K] {n : ℕ} (P : Matrix (Fin n) (Fin n) K)
    (b : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i => C (b i) + ∑ j, C (P i j) * X j

/-- An affine substitution maps affine pencils to affine pencils. -/
theorem affineHom_pencil {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}
    (P : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (B0 : Matrix ι ι K)
    (B : Fin n → Matrix ι ι K) (r s : ι) :
    affineHom P b (pencil B0 B r s) =
      pencil (B0 + ∑ i, b i • B i) (fun j => ∑ i, P i j • B i) r s := by
  simp only [affineHom, pencil, Matrix.of_apply, map_add, map_sum, map_mul, aeval_C, aeval_X,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, algebraMap_eq, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x y => C (B x r s) * (C (P x y) * X y))]
  simp only [mul_comm, mul_left_comm, add_assoc]

/-- Pencils are linear in their coefficient matrices. -/
theorem pencil_sum_smul {K : Type*} [CommRing K] {n : ℕ} {ι κ : Type*} (t : Finset κ)
    (c : κ → K) (B0 : κ → Matrix ι ι K) (B : κ → Fin n → Matrix ι ι K) (r s : ι) :
    pencil (∑ β ∈ t, c β • B0 β) (fun j => ∑ β ∈ t, c β • B β j) r s =
      ∑ β ∈ t, C (c β) * pencil (B0 β) (B β) r s := by
  simp only [pencil, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- An affine substitution does not raise the degree of a monomial. -/
theorem totalDegree_affineHom_xpow_le {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (a : Fin n → ℕ) :
    (affineHom P b (xpow K a)).totalDegree ≤ ∑ i, a i := by
  rw [xpow, map_prod]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have h1 : (affineHom P b (X i)).totalDegree ≤ 1 := by
    have h := totalDegree_pencil_le (K := K) (ι := Unit) (fun _ _ => b i)
      (fun j _ _ => P i j) () ()
    simpa [affineHom, pencil] using h
  calc a i * (affineHom P b (X i)).totalDegree ≤ a i * 1 := Nat.mul_le_mul_left _ h1
    _ = a i := mul_one _

namespace UniformDetRep

variable {K : Type*} [CommRing K] {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2.3 (affine substitution, coefficient form).**  Substituting
`xᵢ ↦ bᵢ + ∑ j, Pᵢⱼ xⱼ` and re-expanding the coefficient variables through a matrix `σ` with
`∑_β σ_{βγ} · (x^β ∘ g) = x^γ` turns a uniform representation into another one of the same size:
this is the action `M ↦ M(g⁻¹ x, ρ(g)⁻¹ c)` of the paper. -/
noncomputable def affineSubst (rep : UniformDetRep K n d ι) (P : Matrix (Fin n) (Fin n) K)
    (b : Fin n → K) (σ : (Fin n → ℕ) → (Fin n → ℕ) → K)
    (hσ : ∀ γ ∈ simplex n d,
      ∑ β ∈ simplex n d, C (σ β γ) * affineHom P b (xpow K β) = xpow K γ) :
    UniformDetRep K n d ι where
  A0 := rep.A0 + ∑ i, b i • rep.A i
  A := fun j => ∑ i, P i j • rep.A i
  C0 := fun γ => ∑ β ∈ simplex n d, σ β γ • (rep.C0 β + ∑ i, b i • rep.C1 β i)
  C1 := fun γ j => ∑ β ∈ simplex n d, σ β γ • ∑ i, P i j • rep.C1 β i
  det_eq := by
    have h := rep.det_specialize
      ((C : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)).comp
        (affineHom P b : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K))
      (fun β => ∑ γ ∈ simplex n d, X γ * C (C (σ β γ)))
    simp only [RingHom.comp_apply, RingHom.coe_coe] at h
    have hR : (∑ β ∈ simplex n d, (∑ γ ∈ simplex n d,
        (X γ : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) * C (C (σ β γ))) *
          C (affineHom P b (xpow K β))) = genericPoly K n d := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hterm : (∑ β ∈ simplex n d,
          (X γ : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) * C (C (σ β γ)) *
            C (affineHom P b (xpow K β))) =
          X γ * C (∑ β ∈ simplex n d, C (σ β γ) * affineHom P b (xpow K β)) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, mul_assoc]
      rw [hterm, hσ γ hγ]
    rw [← hR, ← h]
    refine congrArg Matrix.det (Matrix.ext fun r s => ?_)
    simp only [genericMatrix, Matrix.of_apply, M0, Mc, affineHom_pencil]
    refine congrArg (_ + ·) ?_
    calc ∑ γ ∈ simplex n d,
          (X γ : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
            C (pencil (∑ β ∈ simplex n d, σ β γ • (rep.C0 β + ∑ i, b i • rep.C1 β i))
              (fun j => ∑ β ∈ simplex n d, σ β γ • ∑ i, P i j • rep.C1 β i) r s)
        = ∑ γ ∈ simplex n d, ∑ β ∈ simplex n d,
            (X γ : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) * C (C (σ β γ)) *
              C (pencil (rep.C0 β + ∑ i, b i • rep.C1 β i)
                (fun j => ∑ i, P i j • rep.C1 β i) r s) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [pencil_sum_smul, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [map_mul, mul_assoc]
      _ = ∑ β ∈ simplex n d,
            (∑ γ ∈ simplex n d,
              (X γ : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) * C (C (σ β γ))) *
              C (pencil (rep.C0 β + ∑ i, b i • rep.C1 β i)
                (fun j => ∑ i, P i j • rep.C1 β i) r s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]

/-- **Lemma 2.3 (`AGL_n` action).**  If the affine substitution `g : xᵢ ↦ bᵢ + ∑ j, Pᵢⱼ xⱼ` has
an affine inverse `g' : xᵢ ↦ b'ᵢ + ∑ j, P'ᵢⱼ xⱼ`, then `g` acts on uniform determinantal
representations: the re-expansion matrix `σ` is read off from the monomial coefficients of
`x^γ ∘ g'`. -/
noncomputable def affineAct (rep : UniformDetRep K n d ι) (P P' : Matrix (Fin n) (Fin n) K)
    (b b' : Fin n → K)
    (hinv : ∀ i, affineHom P b (affineHom P' b' (X i)) = X i) : UniformDetRep K n d ι :=
  rep.affineSubst P b
    (fun β γ => (affineHom P' b' (xpow K γ)).coeff (Finsupp.equivFunOnFinite.symm β))
    (by
      intro γ hγ
      have hdeg : (affineHom P' b' (xpow K γ)).totalDegree ≤ d :=
        (totalDegree_affineHom_xpow_le P' b' γ).trans (mem_simplex.mp hγ)
      have hcomp : ((affineHom P b).comp (affineHom P' b')) = AlgHom.id K _ :=
        MvPolynomial.algHom_ext fun i => by simpa using hinv i
      have h2 : affineHom P b (affineHom P' b' (xpow K γ)) = xpow K γ := by
        rw [← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
      have h1 := congrArg (affineHom P b) (sum_coeff_mul_xpow hdeg)
      rw [h2, map_sum] at h1
      conv_rhs => rw [← h1]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, ← algebraMap_eq, AlgHom.commutes])

/-- **Lemma 2.3 (`AGL_n` action via an invertible matrix and translation).**  Given `P, P'` with
`P' * P = 1` and a translation `b`, the substitution `xᵢ ↦ bᵢ + ∑ j, Pᵢⱼ xⱼ` acts on uniform
determinantal representations with `M₀ ↦ (affineHom P b)(M₀)`. -/
noncomputable def affineActMat (rep : UniformDetRep K n d ι) (P P' : Matrix (Fin n) (Fin n) K)
    (b : Fin n → K) (hP : P' * P = 1) : UniformDetRep K n d ι :=
  rep.affineAct P P' b (-(P' *ᵥ b)) (by
    intro i
    simp only [affineHom, aeval_X, map_add, map_sum, map_mul, aeval_C, algebraMap_eq,
      Pi.neg_apply, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hconst : (C (-∑ j, P' i j * b j) : MvPolynomial (Fin n) K) +
        ∑ j, C (P' i j) * C (b j) = 0 := by
      simp [map_neg, map_sum, map_mul]
    rw [← add_assoc, hconst, zero_add]
    rw [Finset.sum_comm]
    have hlin : ∀ k, (∑ j, C (P' i j) * (C (P j k) * X k)) =
        C ((P' * P) i k) * X k := by
      intro k
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    simp only [hlin, hP, Matrix.one_apply, apply_ite C, map_one, map_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true])

/-- The `M₀`-part of `rep.affineActMat P P' b hP` is the entrywise image of `rep.M0` under
`affineHom P b`. -/
theorem M0_affineActMat (rep : UniformDetRep K n d ι) (P P' : Matrix (Fin n) (Fin n) K)
    (b : Fin n → K) (hP : P' * P = 1) :
    (rep.affineActMat P P' b hP).M0 = rep.M0.map (affineHom P b) := by
  ext r s
  simp only [affineActMat, affineAct, affineSubst, M0, Matrix.map_apply, affineHom_pencil]

end UniformDetRep

/-! ## Section 8: Higher-degree coefficient dependence (repaired Remark 2.7) -/

/-- **Remark 2.7.**  A generalized uniform determinantal representation `M = M₀ + M₁ + H` where
`M₀` and `M₁` are affine-linear in `x₁, …, xₙ` and the remainder `H` has degree at least `2` in
the coefficient variables `c_α` (every entry of `H` has vanishing constant and linear `c`-terms).
Remark 2.7 of the paper observes that Lemma 2.6—and therefore the Cramer-kernel *lower* bound of
Theorem 1.3 (misprinted as "upper bound" in the paper)—continues to hold in this generality. -/
structure PolyUniformDetRep (K : Type*) [CommRing K] (n d : ℕ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  -- The constant term of `M₀`.
  A0 : Matrix ι ι K
  -- The coefficient of `xᵢ` in `M₀`.
  A : Fin n → Matrix ι ι K
  -- The coefficient of `c_α` in `M₁`.
  C0 : (Fin n → ℕ) → Matrix ι ι K
  -- The coefficient of `c_α xᵢ` in `M₁`.
  C1 : (Fin n → ℕ) → Fin n → Matrix ι ι K
  -- Higher-degree terms in `c_α`.
  H : Matrix ι ι (MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K))
  -- Every monomial occurring in `H` has total `c`-degree at least `2`.
  H_deg_ge_two : ∀ r s m, m ∈ (H r s).support → 2 ≤ m.sum fun _ k => k
  -- The defining identity `det (M₀ + M₁ + H) = p_{n,d}`.
  det_eq : (genericMatrix d A0 A C0 C1 + H).det = genericPoly K n d

namespace PolyUniformDetRep

variable {K : Type*} [CommRing K] {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `c`-free part `M₀` of a generalized uniform representation. -/
noncomputable def M0 (rep : PolyUniformDetRep K n d ι) : Matrix ι ι (MvPolynomial (Fin n) K) :=
  pencil rep.A0 rep.A

/-- The `c_α`-linear part `M_α` of a generalized uniform representation. -/
noncomputable def Mc (rep : PolyUniformDetRep K n d ι) (a : Fin n → ℕ) :
    Matrix ι ι (MvPolynomial (Fin n) K) :=
  pencil (rep.C0 a) (rep.C1 a)

/-- Under specialization `c_β ↦ 0`, the higher-degree remainder `H` vanishes. -/
theorem eval_H_zero (rep : PolyUniformDetRep K n d ι) (r s : ι) :
    MvPolynomial.eval₂Hom (RingHom.id _) (fun _ => (0 : MvPolynomial (Fin n) K)) (rep.H r s) =
      0 := by
  change MvPolynomial.eval₂ (RingHom.id _) (fun _ => (0 : MvPolynomial (Fin n) K)) (rep.H r s) = 0
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h2 := rep.H_deg_ge_two r s m hm
  have hne : m ≠ 0 := by
    intro h0
    subst h0
    simp at h2
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hzero : (∏ b ∈ m.support, (0 : MvPolynomial (Fin n) K) ^ m b) = 0 := by
    refine Finset.prod_eq_zero ha ?_
    exact zero_pow (Finsupp.mem_support_iff.mp ha)
  rw [hzero, mul_zero]

/-- **Remark 2.7 (`det M₀ = 0`).**  Setting all `c_α = 0` gives `det M₀ = 0`. -/
theorem det_M0 (rep : PolyUniformDetRep K n d ι) : rep.M0.det = 0 := by
  have h := congrArg
    (MvPolynomial.eval₂Hom (RingHom.id _) (fun _ => (0 : MvPolynomial (Fin n) K))) rep.det_eq
  rw [RingHom.map_det] at h
  have hR : MvPolynomial.eval₂Hom (RingHom.id _) (fun _ => (0 : MvPolynomial (Fin n) K))
      (genericPoly K n d) = 0 := by
    simp [genericPoly]
  rw [hR] at h
  have hM : (MvPolynomial.eval₂Hom (RingHom.id _)
      (fun _ => (0 : MvPolynomial (Fin n) K))).mapMatrix
      (genericMatrix d rep.A0 rep.A rep.C0 rep.C1 + rep.H) = rep.M0 := by
    refine Matrix.ext fun r s => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add,
      rep.eval_H_zero, add_zero, genericMatrix, Matrix.of_apply, M0, map_sum, map_mul,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply, zero_mul,
      Finset.sum_const_zero]
  rw [hM] at h
  exact h

/-- **Remark 2.7 (cofactor identity).**  Even with higher-degree terms `H` in `c`, the linear
coefficient of `c_α` in `det (M₀ + M₁ + H)` is still `tr (adj(M₀) · M_α) = x^α`. -/
theorem trace_adjugate_mul (rep : PolyUniformDetRep K n d ι) {a : Fin n → ℕ}
    (ha : a ∈ simplex n d) : Matrix.trace (rep.M0.adjugate * rep.Mc a) = xpow K a := by
  classical
  let ev : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K) →+*
      Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun b => if b = a then Polynomial.X else 0)
  have hH_coeff : ∀ r s (k : ℕ), k < 2 → (ev (rep.H r s)).coeff k = 0 := by
    intro r s k hk
    change (MvPolynomial.eval₂ Polynomial.C (fun b => if b = a then Polynomial.X else 0)
      (rep.H r s)).coeff k = 0
    rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hsub : ∀ b ∈ m.support, b = a
    · have hsupp : m.support = {a} := by
        have hne : m ≠ 0 := by
          intro h0
          subst h0
          have := rep.H_deg_ge_two r s 0 hm
          simp at this
        obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hba := hsub b hb
        subst hba
        ext c
        simp only [Finset.mem_singleton]
        exact ⟨hsub c, fun h => h ▸ hb⟩
      have hma : 2 ≤ m a := by
        have h2 := rep.H_deg_ge_two r s m hm
        rw [Finsupp.sum, hsupp, Finset.sum_singleton] at h2
        exact h2
      have hprod : (∏ b ∈ m.support,
          (if b = a then (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) else 0) ^ m b) =
          Polynomial.X ^ m a := by
        simp [hsupp]
      rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [show k ≠ m a by omega]
    · push Not at hsub
      obtain ⟨b, hb, hba⟩ := hsub
      have hprod0 : (∏ c ∈ m.support,
          (if c = a then (Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) else 0) ^ m c) =
          0 := by
        refine Finset.prod_eq_zero hb ?_
        simp [hba, zero_pow (Finsupp.mem_support_iff.mp hb)]
      rw [hprod0, mul_zero, Polynomial.coeff_zero]
  have hdet := congrArg (fun q => (ev q).coeff 1) rep.det_eq
  have hR : (ev (genericPoly K n d)).coeff 1 = xpow K a := by
    have h1 : ev (genericPoly K n d) = Polynomial.X * Polynomial.C (xpow K a) := by
      simp [ev, genericPoly, ite_mul, zero_mul, ha]
    rw [h1]
    simp
  rw [hR, RingHom.map_det, coeff_one_det_polynomial] at hdet
  have hA : ((ev.mapMatrix (genericMatrix d rep.A0 rep.A rep.C0 rep.C1 + rep.H)).map
      (Polynomial.evalRingHom 0)) = rep.M0 := by
    refine Matrix.ext fun r s => ?_
    have hH0 : (ev (rep.H r s)).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact hH_coeff r s 0 (by omega)
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.add_apply, map_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_add]
    rw [hH0, add_zero]
    simp [ev, genericMatrix, M0, ha]
  have hB : ((ev.mapMatrix (genericMatrix d rep.A0 rep.A rep.C0 rep.C1 + rep.H)).map
      (fun p => p.coeff 1)) = rep.Mc a := by
    refine Matrix.ext fun r s => ?_
    have hH1 : (ev (rep.H r s)).coeff 1 = 0 := hH_coeff r s 1 (by omega)
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.add_apply, map_add,
      Polynomial.coeff_add, hH1, add_zero]
    simp [ev, genericMatrix, Mc, ha, ite_mul, zero_mul]
  rw [hA, hB] at hdet
  exact hdet

/-- **Remark 2.7 (repaired lower bound `[BDDHP17-E4]`).**  Every generalized uniform determinantal
representation `M = M₀ + M₁ + H` (polynomial in the `c_α`, affine-linear in the `xᵢ`) over a field
still satisfies the Cramer-kernel lower bound `C(n + d, n) ≤ N² n + N`. -/
theorem choose_le {F : Type*} [Field F] {N : ℕ} (rep : PolyUniformDetRep F n d (Fin N)) :
    (n + d).choose n ≤ N ^ 2 * n + N := by
  have h := choose_le_of_pencil_cofactors rep.A0 rep.A rep.C0 rep.C1 rep.det_M0
    (fun _ ha => rep.trace_adjugate_mul ha) Finset.univ
    (fun i hi => absurd (Finset.mem_univ i) hi)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using h
  · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    nlinarith [h]

end PolyUniformDetRep

/-! ## Section 9: The binary quadric (Examples 1.1 and 2.4) -/

/-- **Example 1.1 (the binary quadric).**  Over any commutative ring, the displayed `3 × 3`
matrix has determinant `c₀₀ + c₁₀ x + c₀₁ y + c₂₀ x² + c₁₁ x y + c₀₂ y²`. -/
theorem example_1_1_det {R : Type*} [CommRing R] (x y c00 c10 c01 c20 c11 c02 : R) :
    Matrix.det !![-x, 1, 0; -y, 0, 1; c00, c10 + c20 * x + c11 * y, c01 + c02 * y] =
      c00 + c10 * x + c01 * y + c20 * x ^ 2 + c11 * x * y + c02 * y ^ 2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- **Example 2.4 (the binary quadric revisited).**  Acting with `g(x, y) = (y, x + 1)` on the
matrix of Example 1.1 produces the displayed matrix, whose determinant is again the generic
binary quadric. -/
theorem example_2_4_det {R : Type*} [CommRing R] (x y c00 c10 c01 c20 c11 c02 : R) :
    Matrix.det !![1 - y, 1, 0; -x, 0, 1;
      c00 + c01 + c02, c01 + c02 + c02 * y + c11 * x, c10 + c11 + c20 * x] =
      c00 + c10 * x + c01 * y + c20 * x ^ 2 + c11 * x * y + c02 * y ^ 2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- **Example 2.4 (substitution check).**  The matrix of Example 2.4 is the matrix of
Example 1.1 after the substitutions `x ↦ y - 1`, `y ↦ x`, `c₀₀ ↦ c₀₀ + c₀₁ + c₀₂`,
`c₁₀ ↦ c₀₁ + 2 c₀₂`, `c₀₁ ↦ c₁₀ + c₁₁`, `c₂₀ ↦ c₀₂`, `c₁₁ ↦ c₁₁`, `c₀₂ ↦ c₂₀`. -/
theorem example_2_4_subst {R : Type*} [CommRing R] (x y c00 c10 c01 c20 c11 c02 : R) :
    (!![-(y - 1), 1, 0; -x, 0, 1;
      c00 + c01 + c02, (c01 + 2 * c02) + c02 * (y - 1) + c11 * x, (c10 + c11) + c20 * x] :
        Matrix (Fin 3) (Fin 3) R) =
      !![1 - y, 1, 0; -x, 0, 1;
        c00 + c01 + c02, c01 + c02 + c02 * y + c11 * x, c10 + c11 + c20 * x] := by
  have h1 : -(y - 1) = 1 - y := by ring
  have h2 : (c01 + 2 * c02) + c02 * (y - 1) + c11 * x = c01 + c02 + c02 * y + c11 * x := by
    ring
  rw [h1, h2]


/-! ## Section 10: Connected chains and the unimodular engine (Lemma 4.2, Props 4.3 & 5.2) -/

/-- **Definition 4.1 (exponent sets).**  A finite set `S` of exponent vectors in `ℕⁿ` is
*connected to `0`* if `0 ∈ S` and every nonzero `α ∈ S` is obtained from some `β ∈ S` by adding
a single standard basis vector `eᵢ`. -/
def ConnectedToZero {n : ℕ} (S : Finset (Fin n → ℕ)) : Prop :=
  (0 : Fin n → ℕ) ∈ S ∧ ∀ α ∈ S, α ≠ 0 → ∃ β ∈ S, ∃ i : Fin n, α = β + Pi.single i 1

/-- **Definition 4.1 (polynomial subspaces).**  A `K`-subspace `V ⊆ K[x₁, …, xₙ]` is
*connected to `1`* if `1 ∈ V` and `V ∩ F_{e+1} ⊆ F₁ · (V ∩ F_e)` for every `e : ℕ`. -/
def ConnectedToOne {K : Type*} [CommRing K] {n : ℕ}
    (V : Submodule K (MvPolynomial (Fin n) K)) : Prop :=
  (1 : MvPolynomial (Fin n) K) ∈ V ∧
    ∀ e : ℕ, V ⊓ restrictTotalDegree (Fin n) K (e + 1) ≤
      restrictTotalDegree (Fin n) K 1 * (V ⊓ restrictTotalDegree (Fin n) K e)

/-- The `K`-linear span of the monomials `x^α` for `α ∈ S`. -/
noncomputable def monomialSpan (K : Type*) [CommRing K] {n : ℕ}
    (S : Finset (Fin n → ℕ)) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (xpow K '' (S : Set (Fin n → ℕ)))

/-- An explicit affine-linear generating chain `f₀ = 1, f₁, …, f_m` in `K[x₁, …, xₙ]` where
each `f_{r+1} = ∑_{k ≤ r} ℓ_{r,k} f_k` with `ℓ_{r,k} ∈ F₁`. -/
structure ConnectedChain (K : Type*) [CommRing K] (n m : ℕ) where
  -- The `m + 1` polynomials `f₀, …, f_m`.
  f : Fin (m + 1) → MvPolynomial (Fin n) K
  -- The constant terms of the affine-linear relations `ℓ_{r,k}`.
  c0 : Fin m → Fin (m + 1) → K
  -- The linear terms of the affine-linear relations `ℓ_{r,k}`.
  c1 : Fin m → Fin (m + 1) → Fin n → K
  -- Normalization `f₀ = 1`.
  f_zero : f 0 = 1
  -- Strict lower-triangularity of `c0`.
  c0_eq_zero : ∀ (r : Fin m) (k : Fin (m + 1)), r.1 + 1 ≤ k.1 → c0 r k = 0
  -- Strict lower-triangularity of `c1`.
  c1_eq_zero : ∀ (r : Fin m) (k : Fin (m + 1)) (i : Fin n), r.1 + 1 ≤ k.1 → c1 r k i = 0
  -- Generating recurrence `f_{r+1} = ∑_k ℓ_{r,k} f_k`.
  f_succ : ∀ r : Fin m,
    f r.succ = ∑ k : Fin (m + 1), (C (c0 r k) + ∑ i, C (c1 r k i) * X i) * f k

namespace ConnectedChain

variable {K : Type*} [CommRing K] {n m : ℕ}

/-- The constant part of the `m × (m + 1)` matrix `M_V` of Lemma 4.2. -/
def matA0 (ch : ConnectedChain K n m) : Matrix (Fin m) (Fin (m + 1)) K :=
  Matrix.of fun r k =>
    if k.1 < r.1 + 1 then -ch.c0 r k
    else if k.1 = r.1 + 1 then 1
    else 0

/-- The coefficient of `xᵢ` in the `m × (m + 1)` matrix `M_V` of Lemma 4.2. -/
def matA (ch : ConnectedChain K n m) (i : Fin n) : Matrix (Fin m) (Fin (m + 1)) K :=
  Matrix.of fun r k => if k.1 < r.1 + 1 then -ch.c1 r k i else 0

/-- The `m × (m + 1)` affine-linear matrix `M_V` of Lemma 4.2: row `r` is
`(-ℓ_{r,0}, …, -ℓ_{r,r}, 1, 0, …, 0)`. -/
noncomputable def mat (ch : ConnectedChain K n m) :
    Matrix (Fin m) (Fin (m + 1)) (MvPolynomial (Fin n) K) :=
  Matrix.of fun r k => C (ch.matA0 r k) + ∑ i, C (ch.matA i r k) * X i

/-- Entrywise formula for `ch.mat`. -/
theorem mat_apply (ch : ConnectedChain K n m) (r : Fin m) (k : Fin (m + 1)) :
    ch.mat r k =
      if k.1 < r.1 + 1 then -(C (ch.c0 r k) + ∑ i, C (ch.c1 r k i) * X i)
      else if k.1 = r.1 + 1 then 1
      else 0 := by
  simp only [mat, matA0, matA, Matrix.of_apply]
  split_ifs with h1 h2
  · simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  · simp
  · simp

/-- `ch.mat` annihilates the column vector `(f₀, …, f_m)ᵀ`. -/
theorem mat_mulVec_f (ch : ConnectedChain K n m) (r : Fin m) :
    ∑ k : Fin (m + 1), ch.mat r k * ch.f k = 0 := by
  have h1 : ∀ k : Fin (m + 1),
      ch.mat r k * ch.f k =
        (if k = r.succ then ch.f r.succ else 0) -
          (C (ch.c0 r k) + ∑ i, C (ch.c1 r k i) * X i) * ch.f k := by
    intro k
    rw [mat_apply]
    by_cases hlt : k.1 < r.1 + 1
    · have hne : k ≠ r.succ := fun h => by subst h; simp at hlt
      simp only [hlt, ite_true, hne, ite_false, zero_sub, neg_mul]
    · by_cases heq : k.1 = r.1 + 1
      · have hkeq : k = r.succ := Fin.ext heq
        subst hkeq
        have hc0 : ch.c0 r r.succ = 0 := ch.c0_eq_zero r r.succ (by simp)
        have hc1 : ∀ i, ch.c1 r r.succ i = 0 := fun i => ch.c1_eq_zero r r.succ i (by simp)
        simp [hc0, hc1]
      · have hne : k ≠ r.succ := fun h => heq (congrArg Fin.val h)
        have hc0 : ch.c0 r k = 0 := ch.c0_eq_zero r k (by omega)
        have hc1 : ∀ i, ch.c1 r k i = 0 := fun i => ch.c1_eq_zero r k i (by omega)
        simp [hlt, heq, hne, hc0, hc1]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← ch.f_succ r, sub_self]

/-- The `(m + 1) × (m + 1)` unit lower-triangular polynomial matrix `U_V` whose zeroth column is
`(f₀, …, f_m)ᵀ` and whose remaining columns are standard basis vectors. -/
noncomputable def unimod (ch : ConnectedChain K n m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) K) :=
  Matrix.of fun i j => if j = 0 then ch.f i else if i = j then 1 else 0

/-- `U_V` is lower triangular (`i < j → U_V i j = 0`) with `1`s on the diagonal, hence
`det U_V = 1`. -/
theorem det_unimod (ch : ConnectedChain K n m) : ch.unimod.det = 1 := by
  have htri : ch.unimod.IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    have hj0 : j ≠ 0 := fun h => by subst h; exact not_lt_of_ge (Fin.zero_le i) hlt
    have hne : i ≠ j := ne_of_lt hlt
    simp [unimod, hj0, hne]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    simp [unimod, ch.f_zero]
  · simp [unimod, hi]

/-- Column `0` of `M_V * U_V` vanishes identically. -/
theorem mat_mul_unimod_zero (ch : ConnectedChain K n m) (r : Fin m) :
    (ch.mat * ch.unimod) r 0 = 0 := by
  simp only [Matrix.mul_apply, unimod, Matrix.of_apply, ite_true]
  exact ch.mat_mulVec_f r

/-- For `j : Fin m`, column `j + 1` of `M_V * U_V` equals column `j + 1` of `M_V`. -/
theorem mat_mul_unimod_succ (ch : ConnectedChain K n m) (r j : Fin m) :
    (ch.mat * ch.unimod) r j.succ = ch.mat r j.succ := by
  simp only [Matrix.mul_apply, unimod, Matrix.of_apply, Fin.succ_ne_zero, ite_false]
  rw [Finset.sum_eq_single j.succ]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Column `r + 1` of row `r` in `M_V` is `1`. -/
theorem mat_succ_self (ch : ConnectedChain K n m) (r : Fin m) : ch.mat r r.succ = 1 := by
  rw [mat_apply]
  simp

/-- Entries strictly above the subdiagonal in `M_V` vanish. -/
theorem mat_succ_of_lt (ch : ConnectedChain K n m) {r j : Fin m} (h : r < j) :
    ch.mat r j.succ = 0 := by
  rw [mat_apply]
  have h1 : ¬ (j.succ.1 < r.1 + 1) := by
    simp only [Fin.val_succ]
    omega
  have h2 : j.succ.1 ≠ r.1 + 1 := by
    simp only [Fin.val_succ]
    omega
  simp only [h1, h2, ite_false]

/-- Placing any row `s` above `M_V` produces an `(m + 1) × (m + 1)` matrix with determinant
`∑_k s_k f_k` over any `K[x]`-algebra `R` (no field or fraction-field assumptions). -/
theorem det_topRow_mat {R : Type*} [CommRing R] (φ : MvPolynomial (Fin n) K →+* R)
    (ch : ConnectedChain K n m) (s : Fin (m + 1) → R) :
    (Matrix.of (Fin.cases s fun r k => φ (ch.mat r k))).det =
      ∑ k : Fin (m + 1), s k * φ (ch.f k) := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of (Fin.cases s fun r k => φ (ch.mat r k))
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R := ch.unimod.map φ
  have hU : U.det = 1 := by
    change (φ.mapMatrix ch.unimod).det = 1
    rw [← RingHom.map_det, ch.det_unimod, map_one]
  have hBU_col0 : ∀ i : Fin (m + 1), (B * U) i 0 =
      Fin.cases (∑ k : Fin (m + 1), s k * φ (ch.f k)) (fun _ => 0) i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [B, U, Matrix.mul_apply, unimod]
    · intro r
      have h0 := congrArg φ (ch.mat_mul_unimod_zero r)
      simp only [map_zero, Matrix.mul_apply, map_sum, map_mul] at h0
      simpa [B, U, Matrix.mul_apply] using h0
  have hsub : ((B * U).submatrix Fin.succ Fin.succ).det = 1 := by
    have htri : ((B * U).submatrix Fin.succ Fin.succ).IsLowerTriangular := by
      intro r j hrj
      have hlt : r < j := hrj
      have h1 := congrArg φ (ch.mat_mul_unimod_succ r j)
      rw [ch.mat_succ_of_lt hlt, map_zero] at h1
      simp only [Matrix.mul_apply, map_sum, map_mul] at h1
      simpa [B, U, Matrix.mul_apply] using h1
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine Finset.prod_eq_one fun r _ => ?_
    have h1 := congrArg φ (ch.mat_mul_unimod_succ r r)
    rw [ch.mat_succ_self r, map_one] at h1
    simp only [Matrix.mul_apply, map_sum, map_mul] at h1
    simpa [B, U, Matrix.mul_apply] using h1
  calc B.det = (B * U).det := by rw [Matrix.det_mul, hU, mul_one]
    _ = ∑ i : Fin (m + 1), (-1) ^ i.1 * (B * U) i 0 *
          ((B * U).submatrix i.succAbove Fin.succ).det := Matrix.det_succ_column_zero (B * U)
    _ = (B * U) 0 0 * ((B * U).submatrix Fin.succ Fin.succ).det := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        have htail : ∀ r : Fin m, (-1 : R) ^ r.succ.1 * (B * U) r.succ 0 *
            ((B * U).submatrix r.succ.succAbove Fin.succ).det = 0 := by
          intro r
          rw [hBU_col0 r.succ]
          simp
        simp only [htail, Finset.sum_const_zero, add_zero]
    _ = ∑ k : Fin (m + 1), s k * φ (ch.f k) := by
        rw [hBU_col0 0, hsub, mul_one]
        rfl

/-- **Lemma 4.2 (signed minor identity).**  For every `j : Fin (m + 1)`, the signed `m × m`
subdeterminant of `M_V` obtained by deleting column `j` equals `f_j`. -/
theorem signed_minor_eq (ch : ConnectedChain K n m) (j : Fin (m + 1)) :
    (-1 : MvPolynomial (Fin n) K) ^ j.1 * (ch.mat.submatrix id j.succAbove).det = ch.f j := by
  have h := ch.det_topRow_mat (RingHom.id _) (Pi.single j 1)
  have hL : (Matrix.of (Fin.cases (Pi.single j (1 : MvPolynomial (Fin n) K))
      fun r k => ch.mat r k)).det =
      (-1 : MvPolynomial (Fin n) K) ^ j.1 * (ch.mat.submatrix id j.succAbove).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single j]
    · simp only [Matrix.of_apply, Fin.cases_zero, Pi.single_eq_same, mul_one]
      congr 1
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hR : ∑ k : Fin (m + 1),
      (Pi.single j (1 : MvPolynomial (Fin n) K) : Fin (m + 1) → MvPolynomial (Fin n) K) k *
        ch.f k = ch.f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  simpa [hL, hR] using h

/-- **Lemma 4.2 (subspace span).**  The `m × m` subdeterminants of `M_V` span the same
`K`-subspace as `{f₀, …, f_m}`. -/
theorem span_minors_eq (ch : ConnectedChain K n m) :
    Submodule.span K (Set.range fun j : Fin (m + 1) => (ch.mat.submatrix id j.succAbove).det) =
      Submodule.span K (Set.range ch.f) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    have h := congrArg ((-1 : MvPolynomial (Fin n) K) ^ j.1 * ·) (ch.signed_minor_eq j)
    have hsq : (-1 : MvPolynomial (Fin n) K) ^ j.1 * (-1 : MvPolynomial (Fin n) K) ^ j.1 = 1 := by
      rw [← mul_pow]
      simp
    rw [← mul_assoc, hsq, one_mul] at h
    rw [h]
    have hsmul : (-1 : MvPolynomial (Fin n) K) ^ j.1 * ch.f j =
        ((-1 : K) ^ j.1) • ch.f j := by
      rw [smul_eq_C_mul, map_pow, map_neg, map_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← ch.signed_minor_eq j]
    have hsmul : (-1 : MvPolynomial (Fin n) K) ^ j.1 * (ch.mat.submatrix id j.succAbove).det =
        ((-1 : K) ^ j.1) • (ch.mat.submatrix id j.succAbove).det := by
      rw [smul_eq_C_mul, map_pow, map_neg, map_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Proposition 4.3 (chain form).**  Given a connected chain `f₀, …, f_m` and affine-linear
representations `x^α = ∑_k ℓ_{α,k} f_k` for all `|α| ≤ d`, placing `∑ c_α ℓ_α` in row `0` above
`M_V` yields a uniform determinantal representation of size `m + 1` whose `M₀` has row `0`
identically zero (a compression space with a one-dimensional witness). -/
def toOneFactorRep {d : ℕ} (ch : ConnectedChain K n m)
    (l0 : (Fin n → ℕ) → Fin (m + 1) → K) (l1 : (Fin n → ℕ) → Fin (m + 1) → Fin n → K)
    (hcov : ∀ a ∈ simplex n d,
      ∑ k : Fin (m + 1), (C (l0 a k) + ∑ i, C (l1 a k i) * X i) * ch.f k = xpow K a) :
    UniformDetRep K n d (Fin (m + 1)) where
  A0 := Matrix.of (Fin.cases (fun _ => 0) ch.matA0)
  A := fun i => Matrix.of (Fin.cases (fun _ => 0) (ch.matA i))
  C0 := fun a => Matrix.of (Fin.cases (l0 a) fun _ _ => 0)
  C1 := fun a i => Matrix.of (Fin.cases (fun k => l1 a k i) fun _ _ => 0)
  det_eq := by
    let s : Fin (m + 1) → MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K) := fun k =>
      ∑ a ∈ simplex n d, X a * C (C (l0 a k) + ∑ i, C (l1 a k i) * X i)
    have hmat : genericMatrix d (Matrix.of (Fin.cases (fun _ => 0) ch.matA0))
        (fun i => Matrix.of (Fin.cases (fun _ => 0) (ch.matA i)))
        (fun a => Matrix.of (Fin.cases (l0 a) fun _ _ => 0))
        (fun a i => Matrix.of (Fin.cases (fun k => l1 a k i) fun _ _ => 0)) =
        Matrix.of (Fin.cases s fun r k => C (ch.mat r k)) := by
      refine Matrix.ext fun i j => ?_
      refine Fin.cases ?_ ?_ i
      · change C (C 0 + ∑ t, C 0 * X t) +
          ∑ a ∈ simplex n d, X a * C (C (l0 a j) + ∑ t, C (l1 a j t) * X t) = s j
        simp [s]
      · intro r
        change C (ch.mat r j) +
          ∑ a ∈ simplex n d, X a * C (C 0 + ∑ t, C 0 * X t) = C (ch.mat r j)
        simp
    rw [hmat, ch.det_topRow_mat C s, genericPoly]
    simp only [s, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hterm : (∑ k : Fin (m + 1),
        (X a : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
          C (C (l0 a k) + ∑ i, C (l1 a k i) * X i) * C (ch.f k)) =
        X a * C (∑ k : Fin (m + 1), (C (l0 a k) + ∑ i, C (l1 a k i) * X i) * ch.f k) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_assoc]
    rw [hterm, hcov a ha]

/-- The `M₀` matrix of `toOneFactorRep` has row `0` identically zero. -/
theorem toOneFactorRep_row_zero {d : ℕ} (ch : ConnectedChain K n m)
    (l0 : (Fin n → ℕ) → Fin (m + 1) → K) (l1 : (Fin n → ℕ) → Fin (m + 1) → Fin n → K)
    (hcov : ∀ a ∈ simplex n d,
      ∑ k : Fin (m + 1), (C (l0 a k) + ∑ i, C (l1 a k i) * X i) * ch.f k = xpow K a) :
    (∀ j, (ch.toOneFactorRep l0 l1 hcov).A0 0 j = 0) ∧
      (∀ i j, (ch.toOneFactorRep l0 l1 hcov).A i 0 j = 0) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ### Two-factor block construction and unimodular triangularization (Prop 5.2 & Thm 7.1) -/

/-- Index permutation moving `0` to `m1`, shifting `1..m1` down to `0..m1-1`, and reversing the
trailing `m2` coordinates `m1+1..m1+m2`.  Used as the column permutation for triangularizing
Proposition 5.2. -/
def twoFactorColPerm (m1 m2 : ℕ) : Equiv.Perm (Fin (m1 + 1 + m2)) where
  toFun := fun j =>
    if h0 : j.1 = 0 then ⟨m1, by omega⟩
    else if h1 : j.1 ≤ m1 then ⟨j.1 - 1, by omega⟩
    else ⟨m1 + 1 + (m1 + m2 - j.1), by omega⟩
  invFun := fun j =>
    if h1 : j.1 < m1 then ⟨j.1 + 1, by omega⟩
    else if h0 : j.1 = m1 then ⟨0, by omega⟩
    else ⟨m1 + 1 + (m1 + m2 - j.1), by omega⟩
  left_inv := fun j => by
    have hj := j.isLt
    ext
    dsimp only
    by_cases h0 : j.1 = 0
    · simp [h0]
    · by_cases h1 : j.1 ≤ m1
      · have hlt : j.1 - 1 < m1 := by omega
        simp [h0, h1, hlt]
        omega
      · have hlt : ¬ m1 + 1 + (m1 + m2 - j.1) < m1 := by omega
        have hne : m1 + 1 + (m1 + m2 - j.1) ≠ m1 := by omega
        simp [h0, h1, hlt, hne]
        omega
  right_inv := fun j => by
    have hj := j.isLt
    ext
    dsimp only
    by_cases h1 : j.1 < m1
    · have hle : j.1 + 1 ≤ m1 := by omega
      simp [h1, hle]
    · by_cases h0 : j.1 = m1
      · simp [h0]
      · have hle : ¬ m1 + 1 + (m1 + m2 - j.1) ≤ m1 := by omega
        simp [h1, h0, hle]
        omega

/-- Index permutation fixing `0..m1` and reversing the trailing `m2` coordinates `m1+1..m1+m2`.
Used as the row permutation for triangularizing Proposition 5.2. -/
def twoFactorRowPerm (m1 m2 : ℕ) : Equiv.Perm (Fin (m1 + 1 + m2)) where
  toFun := fun i =>
    if h : i.1 ≤ m1 then i
    else ⟨m1 + 1 + (m1 + m2 - i.1), by omega⟩
  invFun := fun i =>
    if h : i.1 ≤ m1 then i
    else ⟨m1 + 1 + (m1 + m2 - i.1), by omega⟩
  left_inv := fun i => by
    have hi := i.isLt
    ext
    dsimp only
    by_cases h : i.1 ≤ m1
    · simp [h]
    · have h2 : ¬ m1 + 1 + (m1 + m2 - i.1) ≤ m1 := by omega
      simp [h, h2]
      omega
  right_inv := fun i => by
    have hi := i.isLt
    ext
    dsimp only
    by_cases h : i.1 ≤ m1
    · simp [h]
    · have h2 : ¬ m1 + 1 + (m1 + m2 - i.1) ≤ m1 := by omega
      simp [h, h2]
      omega

/-- The product of signs `sign(twoFactorRowPerm) * sign(twoFactorColPerm)` is `(-1)^m1` (since the
trailing reversal cancels and moving `0` past `m1` positions is an `(m1 + 1)`-cycle). -/
theorem sign_twoFactorRowPerm_mul_colPerm (m1 m2 : ℕ) :
    Equiv.Perm.sign (twoFactorRowPerm m1 m2) * Equiv.Perm.sign (twoFactorColPerm m1 m2) =
      (-1 : ℤˣ) ^ m1 := by
  have hcomp : (twoFactorRowPerm m1 m2 * twoFactorColPerm m1 m2)⁻¹ =
      Fin.cycleRange ⟨m1, by omega⟩ := by
    ext j
    have hjlt_all := j.isLt
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    change ((twoFactorColPerm m1 m2).symm ((twoFactorRowPerm m1 m2).symm j)).1 =
      (Fin.cycleRange ⟨m1, by omega⟩ j).1
    by_cases hjlt : j.1 < m1
    · have hle : j.1 ≤ m1 := by omega
      have hlt : j < ⟨m1, by omega⟩ := Fin.lt_def.mpr hjlt
      rw [Fin.coe_cycleRange_of_lt hlt]
      simp [twoFactorColPerm, twoFactorRowPerm, hle, hjlt]
    · by_cases hjeq : j.1 = m1
      · have hle : j.1 ≤ m1 := by omega
        have heq : j = ⟨m1, by omega⟩ := Fin.ext hjeq
        rw [heq, Fin.cycleRange_self]
        simp [twoFactorColPerm, twoFactorRowPerm]
      · have hgt : ⟨m1, by omega⟩ < j := Fin.lt_def.mpr (by dsimp; omega)
        have hnotle : ¬ j.1 ≤ m1 := by omega
        have h1 : ¬ m1 + 1 + (m1 + m2 - j.1) < m1 := by omega
        have h2 : m1 + 1 + (m1 + m2 - j.1) ≠ m1 := by omega
        rw [Fin.cycleRange_of_gt hgt]
        simp [twoFactorRowPerm, twoFactorColPerm, hnotle, h1, h2]
        omega
  have hsign := congrArg Equiv.Perm.sign hcomp
  rw [map_inv, map_mul, Fin.sign_cycleRange] at hsign
  have hinv : (Equiv.Perm.sign (twoFactorRowPerm m1 m2) *
      Equiv.Perm.sign (twoFactorColPerm m1 m2))⁻¹ =
      Equiv.Perm.sign (twoFactorRowPerm m1 m2) * Equiv.Perm.sign (twoFactorColPerm m1 m2) := by
    rw [Int.units_inv_eq_self]
  simpa [hinv] using hsign

/-- Constant part `A₀` of the two-factor matrix `[M_V, 0; L, M_Wᵀ]` of Proposition 5.2 (size
`m1 + 1 + m2`). -/
def twoFactorA0 {m1 m2 : ℕ} (chV : ConnectedChain K n m1) (chW : ConnectedChain K n m2) :
    Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) K :=
  Matrix.of fun i j =>
    if hi : i.1 < m1 then
      if hj : j.1 ≤ m1 then chV.matA0 ⟨i.1, hi⟩ ⟨j.1, by omega⟩ else 0
    else
      if hj : j.1 ≤ m1 then 0 else chW.matA0 ⟨j.1 - (m1 + 1), by omega⟩ ⟨i.1 - m1, by omega⟩

/-- Linear part `A_t` (coefficient of `x_t`) of the two-factor matrix `[M_V, 0; L, M_Wᵀ]`. -/
def twoFactorA {m1 m2 : ℕ} (chV : ConnectedChain K n m1) (chW : ConnectedChain K n m2)
    (t : Fin n) : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) K :=
  Matrix.of fun i j =>
    if hi : i.1 < m1 then
      if hj : j.1 ≤ m1 then chV.matA t ⟨i.1, hi⟩ ⟨j.1, by omega⟩ else 0
    else
      if hj : j.1 ≤ m1 then 0 else chW.matA t ⟨j.1 - (m1 + 1), by omega⟩ ⟨i.1 - m1, by omega⟩

/-- The two-factor block matrix `[M_V, 0; L, M_Wᵀ]` over any `K[x]`-algebra `R`, for an arbitrary
`(m2 + 1) × (m1 + 1)` bottom-left block `L`. -/
noncomputable def twoFactorMat {R : Type*} [CommRing R] {m1 m2 : ℕ}
    (φ : MvPolynomial (Fin n) K →+* R)
    (chV : ConnectedChain K n m1) (chW : ConnectedChain K n m2)
    (L : Matrix (Fin (m2 + 1)) (Fin (m1 + 1)) R) :
    Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
  Matrix.of fun i j =>
    if hi : i.1 < m1 then
      if hj : j.1 ≤ m1 then φ (chV.mat ⟨i.1, hi⟩ ⟨j.1, by omega⟩) else 0
    else
      if hj : j.1 ≤ m1 then L ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩
      else φ (chW.mat ⟨j.1 - (m1 + 1), by omega⟩ ⟨i.1 - m1, by omega⟩)

/-- Left unimodular matrix `Q` (`det Q = 1`) over `K[x]` triangularizing the two-factor block
matrix `[M_V, 0; L, M_Wᵀ]`: combines `diag(I_{m1}, U_Wᵀ)` with `twoFactorRowPerm` and sign
normalization on row `m1`. -/
noncomputable def twoFactorQ {m1 m2 : ℕ} (chW : ConnectedChain K n m2) :
    Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
  let sL : MvPolynomial (Fin n) K := ((Equiv.Perm.sign (twoFactorRowPerm m1 m2) : ℤ) :
    MvPolynomial (Fin n) K)
  let D : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
    Matrix.diagonal fun i => if i.1 = m1 then sL else 1
  let P : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
    Matrix.of fun i k => if (twoFactorRowPerm m1 m2).symm i = k then 1 else 0
  let Q0 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
    Matrix.of fun i j =>
      if hi : i.1 < m1 then if i = j then 1 else 0
      else if hj : m1 ≤ j.1 then chW.unimod ⟨j.1 - m1, by omega⟩ ⟨i.1 - m1, by omega⟩
      else 0
  D * P * Q0

/-- Right unimodular matrix `Z` (`det Z = 1`) over `K[x]` triangularizing the two-factor block
matrix `[M_V, 0; L, M_Wᵀ]`: combines `diag(U_V, I_{m2})` with `twoFactorColPerm` and sign
normalization on column `m1`. -/
noncomputable def twoFactorZ {m1 m2 : ℕ} (chV : ConnectedChain K n m1) :
    Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
  let sR : MvPolynomial (Fin n) K := ((Equiv.Perm.sign (twoFactorColPerm m1 m2) : ℤ) :
    MvPolynomial (Fin n) K)
  let D : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
    Matrix.diagonal fun j => if j.1 = m1 then sR else 1
  let P : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
    Matrix.of fun k j => if (twoFactorColPerm m1 m2).symm j = k then 1 else 0
  let Z0 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K) :=
    Matrix.of fun i j =>
      if hi : i.1 ≤ m1 then
        if hj : j.1 ≤ m1 then chV.unimod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ else 0
      else if i = j then 1 else 0
  Z0 * P * D

/-- `det (twoFactorQ chW) = 1`. -/
theorem det_twoFactorQ {m1 m2 : ℕ} (chW : ConnectedChain K n m2) :
    (twoFactorQ (m1 := m1) chW).det = 1 := by
  unfold twoFactorQ
  rw [Matrix.det_mul, Matrix.det_mul]
  let sL : MvPolynomial (Fin n) K :=
    ((Equiv.Perm.sign (twoFactorRowPerm m1 m2) : ℤ) : MvPolynomial (Fin n) K)
  have hD : (Matrix.diagonal fun i : Fin (m1 + 1 + m2) =>
      if i.1 = m1 then sL else 1).det = sL := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨m1, by omega⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ m1 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hP : (Matrix.of fun i k : Fin (m1 + 1 + m2) =>
      if (twoFactorRowPerm m1 m2).symm i = k then (1 : MvPolynomial (Fin n) K) else 0).det =
      sL := by
    have hEq : (Matrix.of fun i k : Fin (m1 + 1 + m2) =>
        if (twoFactorRowPerm m1 m2).symm i = k then (1 : MvPolynomial (Fin n) K) else 0) =
        (1 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K)).submatrix
          (twoFactorRowPerm m1 m2).symm id := by
      ext i k
      simp [Matrix.one_apply]
    rw [hEq, Matrix.det_permute, Matrix.det_one, mul_one]
    simp [sL]
  have hQ0 : (Matrix.of fun i j : Fin (m1 + 1 + m2) =>
      if hi : i.1 < m1 then if i = j then 1 else 0
      else if hj : m1 ≤ j.1 then chW.unimod ⟨j.1 - m1, by omega⟩ ⟨i.1 - m1, by omega⟩
      else 0).det = 1 := by
    have htri : (Matrix.of fun i j : Fin (m1 + 1 + m2) =>
        if hi : i.1 < m1 then if i = j then 1 else 0
        else if hj : m1 ≤ j.1 then chW.unimod ⟨j.1 - m1, by omega⟩ ⟨i.1 - m1, by omega⟩
        else 0).IsUpperTriangular := by
      intro i j hij
      have hlt : j.1 < i.1 := hij
      simp only [Matrix.of_apply]
      by_cases hi : i.1 < m1
      · have hne : i ≠ j := fun h => by subst h; omega
        simp [hi, hne]
      · by_cases hj : m1 ≤ j.1
        · have hne0 : (⟨i.1 - m1, by omega⟩ : Fin (m2 + 1)) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          have hne : (⟨j.1 - m1, by omega⟩ : Fin (m2 + 1)) ≠ ⟨i.1 - m1, by omega⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hi, hj, unimod, hne0, hne]
        · simp [hi, hj]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.of_apply]
    by_cases hi : i.1 < m1
    · simp [hi]
    · have hle : m1 ≤ i.1 := by omega
      by_cases heq : i.1 = m1
      · have h0 : (⟨i.1 - m1, by omega⟩ : Fin (m2 + 1)) = 0 := Fin.ext (by simp; omega)
        simp [hi, hle, h0, unimod, chW.f_zero]
      · have hne0 : (⟨i.1 - m1, by omega⟩ : Fin (m2 + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hi, hle, unimod, hne0]
  have hsL : sL * sL = 1 := by
    simp only [sL, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [hD, hP, hQ0, hsL, mul_one]

/-- `det (twoFactorZ chV) = 1`. -/
theorem det_twoFactorZ {m1 m2 : ℕ} (chV : ConnectedChain K n m1) :
    (twoFactorZ (m2 := m2) chV).det = 1 := by
  unfold twoFactorZ
  rw [Matrix.det_mul, Matrix.det_mul]
  let sR : MvPolynomial (Fin n) K :=
    ((Equiv.Perm.sign (twoFactorColPerm m1 m2) : ℤ) : MvPolynomial (Fin n) K)
  have hD : (Matrix.diagonal fun j : Fin (m1 + 1 + m2) =>
      if j.1 = m1 then sR else 1).det = sR := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨m1, by omega⟩]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ m1 := fun h => hj (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hP : (Matrix.of fun k j : Fin (m1 + 1 + m2) =>
      if (twoFactorColPerm m1 m2).symm j = k then (1 : MvPolynomial (Fin n) K) else 0).det =
      sR := by
    have hEq : (Matrix.of fun k j : Fin (m1 + 1 + m2) =>
        if (twoFactorColPerm m1 m2).symm j = k then (1 : MvPolynomial (Fin n) K) else 0) =
        ((1 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) (MvPolynomial (Fin n) K)).submatrix
          (twoFactorColPerm m1 m2).symm id)ᵀ := by
      ext k j
      simp [Matrix.one_apply]
    rw [hEq, Matrix.det_transpose, Matrix.det_permute, Matrix.det_one, mul_one]
    simp [sR]
  have hZ0 : (Matrix.of fun i j : Fin (m1 + 1 + m2) =>
      if hi : i.1 ≤ m1 then
        if hj : j.1 ≤ m1 then chV.unimod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ else 0
      else if i = j then 1 else 0).det = 1 := by
    have htri : (Matrix.of fun i j : Fin (m1 + 1 + m2) =>
        if hi : i.1 ≤ m1 then
          if hj : j.1 ≤ m1 then chV.unimod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ else 0
        else if i = j then 1 else 0).IsLowerTriangular := by
      intro i j hij
      have hlt : i.1 < j.1 := hij
      simp only [Matrix.of_apply]
      by_cases hi : i.1 ≤ m1
      · by_cases hj : j.1 ≤ m1
        · have hj0 : (⟨j.1, by omega⟩ : Fin (m1 + 1)) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            omega
          have hne : (⟨i.1, by omega⟩ : Fin (m1 + 1)) ≠ ⟨j.1, by omega⟩ := by
            intro h
            have := congrArg Fin.val h
            dsimp at this
            omega
          simp [hi, hj, unimod, hj0, hne]
        · simp [hi, hj]
      · have hne : i ≠ j := fun h => by subst h; omega
        simp [hi, hne]
    rw [Matrix.det_of_isLowerTriangular _ htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.of_apply]
    by_cases hi : i.1 ≤ m1
    · by_cases h0 : i.1 = 0
      · have hi0 : (⟨i.1, by omega⟩ : Fin (m1 + 1)) = 0 := Fin.ext (by simp [h0])
        simp [hi, hi0, unimod, chV.f_zero]
      · have hne0 : (⟨i.1, by omega⟩ : Fin (m1 + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp [hi, unimod, hne0]
    · simp [hi]
  have hsR : sR * sR = 1 := by
    simp only [sR, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [hZ0, hP, hD, one_mul, hsR]

/-- **Unimodular triangularization of the two-factor block matrix.**  Over any `K[x]`-algebra `R`,
the product `φ(Q) * twoFactorMat φ chV chW L * φ(Z)` is lower triangular (`i < j → entry = 0`),
has `1` at every diagonal entry `i ≠ m1`, and has
`(-1)^m1 * ∑_{a, b} L a b * φ(g_a) * φ(f_b)` at diagonal entry `(m1, m1)`. -/
theorem twoFactorQ_mul_mat_mul_Z {R : Type*} [CommRing R] {m1 m2 : ℕ}
    (φ : MvPolynomial (Fin n) K →+* R) (chV : ConnectedChain K n m1)
    (chW : ConnectedChain K n m2) (L : Matrix (Fin (m2 + 1)) (Fin (m1 + 1)) R) :
    let T := (twoFactorQ (m1 := m1) chW).map φ * twoFactorMat φ chV chW L *
      (twoFactorZ (m2 := m2) chV).map φ
    (∀ i j : Fin (m1 + 1 + m2), i < j → T i j = 0) ∧
    (∀ i : Fin (m1 + 1 + m2), i.1 ≠ m1 → T i i = 1) ∧
    T ⟨m1, by omega⟩ ⟨m1, by omega⟩ =
      (-1 : R) ^ m1 * ∑ a : Fin (m2 + 1), ∑ b : Fin (m1 + 1),
        L a b * φ (chW.f a) * φ (chV.f b) := by
  let Q0 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
    Matrix.of fun i j =>
      if hi : i.1 < m1 then if i = j then 1 else 0
      else if hj : m1 ≤ j.1 then φ (chW.unimod ⟨j.1 - m1, by omega⟩ ⟨i.1 - m1, by omega⟩)
      else 0
  let Z0 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
    Matrix.of fun i j =>
      if hi : i.1 ≤ m1 then
        if hj : j.1 ≤ m1 then φ (chV.unimod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) else 0
      else if i = j then 1 else 0
  let N0 : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
    Q0 * twoFactorMat φ chV chW L * Z0
  let sL : R := ((Equiv.Perm.sign (twoFactorRowPerm m1 m2) : ℤ) : R)
  let sR : R := ((Equiv.Perm.sign (twoFactorColPerm m1 m2) : ℤ) : R)
  let T := (twoFactorQ (m1 := m1) chW).map φ * twoFactorMat φ chV chW L *
    (twoFactorZ (m2 := m2) chV).map φ
  -- Express `T i j` cleanly in terms of `N0 (rowPerm.symm i) (colPerm.symm j)`.
  have hT_apply : ∀ i j : Fin (m1 + 1 + m2),
      T i j = (if i.1 = m1 then sL else 1) *
        N0 ((twoFactorRowPerm m1 m2).symm i) ((twoFactorColPerm m1 m2).symm j) *
        (if j.1 = m1 then sR else 1) := by
    intro i j
    let DL : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
      Matrix.diagonal fun r => if r.1 = m1 then sL else 1
    let DR : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
      Matrix.diagonal fun c => if c.1 = m1 then sR else 1
    let PL : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
      Matrix.of fun r k => if (twoFactorRowPerm m1 m2).symm r = k then 1 else 0
    let PR : Matrix (Fin (m1 + 1 + m2)) (Fin (m1 + 1 + m2)) R :=
      Matrix.of fun k c => if (twoFactorColPerm m1 m2).symm c = k then 1 else 0
    have hQmap : (twoFactorQ (m1 := m1) chW).map φ = DL * PL * Q0 := by
      simp only [twoFactorQ, Matrix.map_mul]
      congr 1
      · congr 1
        · ext r c
          by_cases hrc : r = c
          · subst hrc
            simp [DL, sL]
            split_ifs <;> simp
          · simp [DL, hrc]
        · ext r c
          simp only [PL, Matrix.map_apply, Matrix.of_apply]
          split_ifs <;> simp
      · ext r c
        simp only [Q0, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp
    have hZmap : (twoFactorZ (m2 := m2) chV).map φ = Z0 * PR * DR := by
      simp only [twoFactorZ, Matrix.map_mul]
      congr 1
      · congr 1
        · ext r c
          simp only [Z0, Matrix.map_apply, Matrix.of_apply]
          split_ifs <;> simp
        · ext r c
          simp only [PR, Matrix.map_apply, Matrix.of_apply]
          split_ifs <;> simp
      · ext r c
        by_cases hrc : r = c
        · subst hrc
          simp [DR, sR]
          split_ifs <;> simp
        · simp [DR, hrc]
    have hTmat : T = DL * (PL * N0 * PR) * DR := by
      change (twoFactorQ (m1 := m1) chW).map φ * twoFactorMat φ chV chW L *
        (twoFactorZ (m2 := m2) chV).map φ = _
      rw [hQmap, hZmap]
      simp only [N0, Matrix.mul_assoc]
    have hmid : (PL * N0 * PR) i j =
        N0 ((twoFactorRowPerm m1 m2).symm i) ((twoFactorColPerm m1 m2).symm j) := by
      simp only [Matrix.mul_apply, PL, PR, Matrix.of_apply]
      rw [Finset.sum_eq_single ((twoFactorColPerm m1 m2).symm j)]
      · rw [Finset.sum_eq_single ((twoFactorRowPerm m1 m2).symm i)]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hTmat]
    simp only [DL, DR, Matrix.mul_diagonal, Matrix.diagonal_mul, hmid]
  -- Compute entries of `N0 = Q0 * M * Z0` in the three row regimes.
  have hN0_top : ∀ (i j : Fin (m1 + 1 + m2)) (hi : i.1 < m1),
      N0 i j = if hj : j.1 ≤ m1 then
          φ ((chV.mat * chV.unimod) ⟨i.1, hi⟩ ⟨j.1, by omega⟩)
        else 0 := by
    intro i j hi
    simp only [N0, Matrix.mul_apply]
    have hQM : ∀ k : Fin (m1 + 1 + m2),
        (∑ r : Fin (m1 + 1 + m2), Q0 i r * twoFactorMat φ chV chW L r k) =
          twoFactorMat φ chV chW L i k := by
      intro k
      simp only [Q0, Matrix.of_apply, hi, dite_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [hQM]
    by_cases hj : j.1 ≤ m1
    · simp only [hj, dite_true]
      have hsum : (∑ k : Fin (m1 + 1 + m2), twoFactorMat φ chV chW L i k * Z0 k j) =
          ∑ k : Fin (m1 + 1), φ (chV.mat ⟨i.1, hi⟩ k) * φ (chV.unimod k ⟨j.1, by omega⟩) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (m1 + 1 + m2) => k.1 ≤ m1)
            (Finset.filter_subset _ _)]
        · refine Finset.sum_bij (fun k hk => ⟨k.1, by
            have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _
            exact Finset.mem_univ _
          · intro a _ b _ hab
            exact Fin.ext (congrArg (fun x : Fin (m1 + 1) => x.1) hab)
          · intro k _
            have hklt := k.isLt
            exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              Fin.ext rfl⟩
          · intro k hk
            have hk1 : k.1 ≤ m1 := (Finset.mem_filter.mp hk).2
            simp [twoFactorMat, Z0, hi, hk1, hj]
        · intro k _ hnk
          have hkgt : ¬ k.1 ≤ m1 := fun h => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [twoFactorMat, hi, hkgt]
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun k _ => (map_mul _ _ _).symm
    · simp only [hj, dite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 ≤ m1
      · simp [Z0, hk, hj]
      · simp [twoFactorMat, hi, hk]
  have hN0_mid_right : ∀ j : Fin (m1 + 1 + m2), m1 < j.1 → N0 ⟨m1, by omega⟩ j = 0 := by
    intro j hj
    have hjnot : ¬ j.1 ≤ m1 := by omega
    simp only [N0, Matrix.mul_apply]
    have hZ : ∀ k : Fin (m1 + 1 + m2), Z0 k j = if k = j then 1 else 0 := by
      intro k
      by_cases hk : k.1 ≤ m1
      · have hne : k ≠ j := fun h => by subst h; omega
        simp [Z0, hk, hjnot, hne]
      · simp [Z0, hk]
    simp only [hZ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hQM : (∑ k : Fin (m1 + 1 + m2), Q0 ⟨m1, by omega⟩ k * twoFactorMat φ chV chW L k j) =
        ∑ a : Fin (m2 + 1), φ (chW.mat ⟨j.1 - (m1 + 1), by omega⟩ a) * φ (chW.f a) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (m1 + 1 + m2) => m1 ≤ k.1)
          (Finset.filter_subset _ _)]
      · refine Finset.sum_bij (fun k hk => ⟨k.1 - m1, by
          have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha1 := (Finset.mem_filter.mp ha).2
          have hb1 := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val hab
          simp at hv
          exact Fin.ext (by omega)
        · intro a _
          have halt := a.isLt
          refine ⟨⟨m1 + a.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          ext
          simp
        · intro k hk
          have hk1 : m1 ≤ k.1 := (Finset.mem_filter.mp hk).2
          have hklt : ¬ k.1 < m1 := by omega
          have h0 : (⟨m1 - m1, by omega⟩ : Fin (m2 + 1)) = 0 := Fin.ext (by simp)
          simp only [Q0, twoFactorMat, Matrix.of_apply, lt_irrefl, dite_false, hk1, dite_true,
            hklt, hjnot, h0, unimod, ite_true, mul_comm]
      · intro k _ hnk
        have hklt : ¬ m1 ≤ k.1 := fun h => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [Q0, hklt]
    rw [hQM]
    have h0 := congrArg φ (chW.mat_mulVec_f ⟨j.1 - (m1 + 1), by omega⟩)
    simp only [map_sum, map_mul, map_zero] at h0
    exact h0
  have hN0_mid_zero : N0 ⟨m1, by omega⟩ ⟨0, by omega⟩ =
      ∑ a : Fin (m2 + 1), ∑ b : Fin (m1 + 1), L a b * φ (chW.f a) * φ (chV.f b) := by
    have hQM : ∀ (k : Fin (m1 + 1 + m2)) (hk : k.1 ≤ m1),
        (∑ r : Fin (m1 + 1 + m2), Q0 ⟨m1, by omega⟩ r * twoFactorMat φ chV chW L r k) =
          ∑ a : Fin (m2 + 1), L a ⟨k.1, by omega⟩ * φ (chW.f a) := by
      intro k hk
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun r : Fin (m1 + 1 + m2) => m1 ≤ r.1)
          (Finset.filter_subset _ _)]
      · refine Finset.sum_bij (fun r hr => ⟨r.1 - m1, by
          have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha1 := (Finset.mem_filter.mp ha).2
          have hb1 := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val hab
          simp at hv
          exact Fin.ext (by omega)
        · intro a _
          have halt := a.isLt
          refine ⟨⟨m1 + a.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          ext
          simp
        · intro r hr
          have hr1 : m1 ≤ r.1 := (Finset.mem_filter.mp hr).2
          have hrlt : ¬ r.1 < m1 := by omega
          have h0 : (⟨m1 - m1, by omega⟩ : Fin (m2 + 1)) = 0 := Fin.ext (by simp)
          simp only [Q0, twoFactorMat, Matrix.of_apply, lt_irrefl, dite_false, hr1, dite_true,
            hrlt, hk, h0, unimod, ite_true, mul_comm]
      · intro r _ hnr
        have hrlt : ¬ m1 ≤ r.1 := fun h => hnr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [Q0, hrlt]
    simp only [N0, Matrix.mul_apply]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (m1 + 1 + m2) => k.1 ≤ m1)
        (Finset.filter_subset _ _)]
    · have hsum : (∑ k ∈ Finset.univ.filter fun k : Fin (m1 + 1 + m2) => k.1 ≤ m1,
          (∑ r : Fin (m1 + 1 + m2), Q0 ⟨m1, by omega⟩ r * twoFactorMat φ chV chW L r k) *
            Z0 k ⟨0, by omega⟩) =
          ∑ b : Fin (m1 + 1),
            (∑ a : Fin (m2 + 1), L a b * φ (chW.f a)) * φ (chV.f b) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1, by
          have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro a _ b _ hab
          exact Fin.ext (congrArg (fun x : Fin (m1 + 1) => x.1) hab)
        · intro b _
          have hblt := b.isLt
          exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext rfl⟩
        · intro k hk
          have hk1 : k.1 ≤ m1 := (Finset.mem_filter.mp hk).2
          rw [hQM k hk1]
          have hZ0 : Z0 k ⟨0, by omega⟩ = φ (chV.f ⟨k.1, by omega⟩) := by
            simp only [Z0, Matrix.of_apply, hk1, dite_true, Nat.zero_le, unimod]
            rfl
          rw [hZ0]
      rw [hsum]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro k _ hnk
      have hkgt : ¬ k.1 ≤ m1 := fun h => hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : k ≠ ⟨0, by omega⟩ := fun h => hkgt (by rw [h]; simp)
      have hZ0 : Z0 k ⟨0, by omega⟩ = 0 := by
        simp only [Z0, Matrix.of_apply, hkgt, dite_false, hne, ite_false]
      rw [hZ0, mul_zero]
  have hN0_bot_right : ∀ (i j : Fin (m1 + 1 + m2)) (hi : m1 < i.1) (hj : m1 < j.1),
      N0 i j = φ (chW.mat ⟨j.1 - (m1 + 1), by omega⟩ ⟨i.1 - m1, by omega⟩) := by
    intro i j hi hj
    have hinot : ¬ i.1 < m1 := by omega
    have hjnot : ¬ j.1 ≤ m1 := by omega
    have hQ : ∀ r : Fin (m1 + 1 + m2), Q0 i r = if r = i then 1 else 0 := by
      intro r
      simp only [Q0, Matrix.of_apply, hinot, dite_false]
      by_cases hr : m1 ≤ r.1
      · have hi0 : (⟨i.1 - m1, by omega⟩ : Fin (m2 + 1)) ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp only [hr, dite_true, unimod, Matrix.of_apply, hi0, ite_false]
        by_cases hri : r = i
        · subst hri; simp
        · have hne : (⟨r.1 - m1, by omega⟩ : Fin (m2 + 1)) ≠ ⟨i.1 - m1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            exact hri (Fin.ext (by omega))
          simp [hri, hne]
      · have hri : r ≠ i := fun h => by subst h; omega
        simp [hr, hri]
    have hZ : ∀ k : Fin (m1 + 1 + m2), Z0 k j = if k = j then 1 else 0 := by
      intro k
      by_cases hk : k.1 ≤ m1
      · have hne : k ≠ j := fun h => by subst h; omega
        simp [Z0, hk, hjnot, hne]
      · simp [Z0, hk]
    simp only [N0, Matrix.mul_apply, hQ, hZ, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [twoFactorMat, hinot, hjnot]
  -- Assemble the three conclusions from `hT_apply` and `hN0_*`.
  change (∀ i j : Fin (m1 + 1 + m2), i < j → T i j = 0) ∧
    (∀ i : Fin (m1 + 1 + m2), i.1 ≠ m1 → T i i = 1) ∧
    T ⟨m1, by omega⟩ ⟨m1, by omega⟩ =
      (-1 : R) ^ m1 * ∑ a : Fin (m2 + 1), ∑ b : Fin (m1 + 1),
        L a b * φ (chW.f a) * φ (chV.f b)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hT_apply]
    have hijv : i.1 < j.1 := hij
    by_cases hi : i.1 < m1
    · have hri : (twoFactorRowPerm m1 m2).symm i = i := by
        ext; simp [twoFactorRowPerm, show i.1 ≤ m1 by omega]
      rw [hri, hN0_top i _ hi]
      by_cases hjlt : j.1 < m1
      · have hcj : (twoFactorColPerm m1 m2).symm j = ⟨j.1 + 1, by omega⟩ := by
          ext; simp [twoFactorColPerm, hjlt]
        have hle : ((twoFactorColPerm m1 m2).symm j).1 ≤ m1 := by rw [hcj]; simp; omega
        simp only [hle, dite_true]
        have heq : (⟨((twoFactorColPerm m1 m2).symm j).1, by omega⟩ : Fin (m1 + 1)) =
            (⟨j.1, hjlt⟩ : Fin m1).succ := by ext; dsimp only; rw [hcj]; rfl
        rw [heq, chV.mat_mul_unimod_succ, chV.mat_succ_of_lt (Fin.lt_def.mpr hijv), map_zero]
        simp
      · by_cases hjeq : j.1 = m1
        · have hcj : (twoFactorColPerm m1 m2).symm j = ⟨0, by omega⟩ := by
            ext; simp [twoFactorColPerm, hjeq]
          have hle : ((twoFactorColPerm m1 m2).symm j).1 ≤ m1 := by rw [hcj]; simp
          simp only [hle, dite_true]
          have h0 : (⟨((twoFactorColPerm m1 m2).symm j).1, by omega⟩ : Fin (m1 + 1)) = 0 := by
            ext; dsimp only; rw [hcj]; rfl
          rw [h0, chV.mat_mul_unimod_zero, map_zero]
          simp
        · have hcjgt : ¬ ((twoFactorColPerm m1 m2).symm j).1 ≤ m1 := by
            simp [twoFactorColPerm, hjlt, hjeq]; omega
          simp only [hcjgt, dite_false]
          simp
    · by_cases hieq : i.1 = m1
      · have hri : (twoFactorRowPerm m1 m2).symm i = ⟨m1, by omega⟩ := by
          ext; simp [twoFactorRowPerm, hieq]
        have hjlt : ¬ j.1 < m1 := by omega
        have hjeq : j.1 ≠ m1 := by omega
        have hcjgt : m1 < ((twoFactorColPerm m1 m2).symm j).1 := by
          simp [twoFactorColPerm, hjlt, hjeq]; omega
        rw [hri, hN0_mid_right _ hcjgt]
        simp
      · have hri_gt : m1 < ((twoFactorRowPerm m1 m2).symm i).1 := by
          have : ¬ i.1 ≤ m1 := by omega
          simp [twoFactorRowPerm, this]; omega
        have hcj_gt : m1 < ((twoFactorColPerm m1 m2).symm j).1 := by
          have h1 : ¬ j.1 < m1 := by omega
          have h2 : j.1 ≠ m1 := by omega
          simp [twoFactorColPerm, h1, h2]; omega
        rw [hN0_bot_right _ _ hri_gt hcj_gt]
        have hlt_w : (⟨((twoFactorColPerm m1 m2).symm j).1 - (m1 + 1), by omega⟩ : Fin m2) <
            ⟨((twoFactorRowPerm m1 m2).symm i).1 - (m1 + 1), by omega⟩ := by
          have hi1 : ¬ i.1 ≤ m1 := by omega
          have hj1 : ¬ j.1 < m1 := by omega
          have hj2 : j.1 ≠ m1 := by omega
          simp [Fin.lt_def, twoFactorRowPerm, twoFactorColPerm, hi1, hj1, hj2]
          omega
        have hsucc : (⟨((twoFactorRowPerm m1 m2).symm i).1 - m1, by omega⟩ : Fin (m2 + 1)) =
            (⟨((twoFactorRowPerm m1 m2).symm i).1 - (m1 + 1), by omega⟩ : Fin m2).succ := by
          ext; simp; omega
        rw [hsucc, chW.mat_succ_of_lt hlt_w, map_zero]
        simp
  · intro i him
    rw [hT_apply]
    simp only [him, ite_false, one_mul, mul_one]
    by_cases hi : i.1 < m1
    · have hri : (twoFactorRowPerm m1 m2).symm i = i := by
        ext; simp [twoFactorRowPerm, show i.1 ≤ m1 by omega]
      have hci : (twoFactorColPerm m1 m2).symm i = ⟨i.1 + 1, by omega⟩ := by
        ext; simp [twoFactorColPerm, hi]
      rw [hri, hN0_top i _ hi]
      have hle : ((twoFactorColPerm m1 m2).symm i).1 ≤ m1 := by rw [hci]; simp; omega
      simp only [hle, dite_true]
      have hsucc : (⟨((twoFactorColPerm m1 m2).symm i).1, by omega⟩ : Fin (m1 + 1)) =
          (⟨i.1, hi⟩ : Fin m1).succ := by ext; dsimp only; rw [hci]; rfl
      rw [hsucc, chV.mat_mul_unimod_succ, chV.mat_succ_self, map_one]
    · have hi1 : ¬ i.1 ≤ m1 := by omega
      have hri_eq_ci : (twoFactorRowPerm m1 m2).symm i = (twoFactorColPerm m1 m2).symm i := by
        ext; simp [twoFactorRowPerm, twoFactorColPerm, hi, him, hi1]
      have hgt : m1 < ((twoFactorRowPerm m1 m2).symm i).1 := by
        simp [twoFactorRowPerm, hi1]; omega
      rw [← hri_eq_ci, hN0_bot_right _ _ hgt hgt]
      have hsucc : (⟨((twoFactorRowPerm m1 m2).symm i).1 - m1, by omega⟩ : Fin (m2 + 1)) =
          (⟨((twoFactorRowPerm m1 m2).symm i).1 - (m1 + 1), by omega⟩ : Fin m2).succ := by
        ext; simp; omega
      rw [hsucc, chW.mat_succ_self, map_one]
  · rw [hT_apply]
    simp only [ite_true]
    have hrm : (twoFactorRowPerm m1 m2).symm ⟨m1, by omega⟩ = ⟨m1, by omega⟩ := by
      ext; simp [twoFactorRowPerm]
    have hcm : (twoFactorColPerm m1 m2).symm ⟨m1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; simp [twoFactorColPerm]
    rw [hrm, hcm, hN0_mid_zero]
    have hs : sL * sR = (-1 : R) ^ m1 := by
      have hsign := sign_twoFactorRowPerm_mul_colPerm m1 m2
      have hcast := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) hsign
      simpa [sL, sR] using hcast
    rw [mul_right_comm, hs]

/-- **Determinant of the two-factor block matrix.**  Over any `K[x]`-algebra `R`,
`det [M_V, 0; L, M_Wᵀ] = (-1)^m1 * ∑_{a, b} L a b * φ(g_a) * φ(f_b)`. -/
theorem det_twoFactorMat {R : Type*} [CommRing R] {m1 m2 : ℕ}
    (φ : MvPolynomial (Fin n) K →+* R) (chV : ConnectedChain K n m1)
    (chW : ConnectedChain K n m2) (L : Matrix (Fin (m2 + 1)) (Fin (m1 + 1)) R) :
    (twoFactorMat φ chV chW L).det =
      (-1 : R) ^ m1 * ∑ a : Fin (m2 + 1), ∑ b : Fin (m1 + 1),
        L a b * φ (chW.f a) * φ (chV.f b) := by
  have hQ : ((twoFactorQ (m1 := m1) chW).map φ).det = 1 := by
    change (φ.mapMatrix (twoFactorQ (m1 := m1) chW)).det = 1
    rw [← RingHom.map_det, det_twoFactorQ, map_one]
  have hZ : ((twoFactorZ (m2 := m2) chV).map φ).det = 1 := by
    change (φ.mapMatrix (twoFactorZ (m2 := m2) chV)).det = 1
    rw [← RingHom.map_det, det_twoFactorZ, map_one]
  obtain ⟨hlt, hdiag, hmid⟩ := twoFactorQ_mul_mat_mul_Z φ chV chW L
  let T := (twoFactorQ (m1 := m1) chW).map φ * twoFactorMat φ chV chW L *
    (twoFactorZ (m2 := m2) chV).map φ
  have htri : T.IsLowerTriangular := fun i j hij => hlt i j hij
  calc (twoFactorMat φ chV chW L).det
      = T.det := by simp only [T, Matrix.det_mul, hQ, hZ, one_mul, mul_one]
    _ = ∏ i : Fin (m1 + 1 + m2), T i i := Matrix.det_of_isLowerTriangular T htri
    _ = T ⟨m1, by omega⟩ ⟨m1, by omega⟩ := by
        rw [Finset.prod_eq_single ⟨m1, by omega⟩]
        · intro i _ hi
          exact hdiag i (fun h => hi (Fin.ext h))
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = _ := hmid

/-- **Proposition 5.2 (chain form).**  Given connected chains `chV` (length `m1 + 1`) and `chW`
(length `m2 + 1`), together with affine-linear forms `ℓ_{α, a, b} ∈ F₁` expressing every monomial
`x^α = ∑_{a, b} ℓ_{α, a, b} · g_a · f_b` for `|α| ≤ d`, the two-factor block matrix yields a
uniform determinantal representation of size `m1 + m2 + 1 = dim V + dim W - 1`. -/
def toTwoFactorRep {d m1 m2 : ℕ} (chV : ConnectedChain K n m1) (chW : ConnectedChain K n m2)
    (l0 : (Fin n → ℕ) → Fin (m2 + 1) → Fin (m1 + 1) → K)
    (l1 : (Fin n → ℕ) → Fin (m2 + 1) → Fin (m1 + 1) → Fin n → K)
    (hcov : ∀ a ∈ simplex n d,
      ∑ r : Fin (m2 + 1), ∑ c : Fin (m1 + 1),
        (C (l0 a r c) + ∑ t, C (l1 a r c t) * X t) * chW.f r * chV.f c = xpow K a) :
    UniformDetRep K n d (Fin (m1 + 1 + m2)) where
  A0 := twoFactorA0 chV chW
  A := twoFactorA chV chW
  C0 := fun a => Matrix.of fun i j =>
    if hi : m1 ≤ i.1 then
      if hj : j.1 ≤ m1 then (-1 : K) ^ m1 * l0 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ else 0
    else 0
  C1 := fun a t => Matrix.of fun i j =>
    if hi : m1 ≤ i.1 then
      if hj : j.1 ≤ m1 then (-1 : K) ^ m1 * l1 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ t else 0
    else 0
  det_eq := by
    let L : Matrix (Fin (m2 + 1)) (Fin (m1 + 1))
        (MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) :=
      Matrix.of fun r c =>
        (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 *
          ∑ a ∈ simplex n d, X a * C (C (l0 a r c) + ∑ t, C (l1 a r c t) * X t)
    have hmat : genericMatrix d (twoFactorA0 chV chW) (twoFactorA chV chW)
        (fun a => Matrix.of fun i j =>
          if hi : m1 ≤ i.1 then
            if hj : j.1 ≤ m1 then (-1 : K) ^ m1 * l0 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩
            else 0
          else 0)
        (fun a t => Matrix.of fun i j =>
          if hi : m1 ≤ i.1 then
            if hj : j.1 ≤ m1 then (-1 : K) ^ m1 * l1 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ t
            else 0
          else 0) = twoFactorMat C chV chW L := by
      refine Matrix.ext fun i j => ?_
      simp only [genericMatrix, twoFactorMat, twoFactorA0, twoFactorA, pencil, mat, Matrix.of_apply]
      by_cases hi : i.1 < m1
      · have hnot : ¬ m1 ≤ i.1 := by omega
        by_cases hj : j.1 ≤ m1 <;> simp [hi, hnot, hj]
      · have hle : m1 ≤ i.1 := by omega
        by_cases hj : j.1 ≤ m1
        · simp only [hi, hle, hj, dite_false, dite_true, map_zero, zero_mul, Finset.sum_const_zero,
            add_zero, zero_add, L, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hsign : C (C ((-1 : K) ^ m1)) =
              (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 := by
            simp
          rw [show C (C ((-1 : K) ^ m1 * l0 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩) +
                ∑ x, C ((-1 : K) ^ m1 * l1 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ x) * X x) =
              C (C ((-1 : K) ^ m1)) * C (C (l0 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩) +
                ∑ x, C (l1 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ x) * X x) by
            simp only [map_mul, ← Finset.mul_sum, ← mul_add, mul_assoc]]
          rw [hsign]
          ring
        · simp [hi, hle, hj]
    rw [hmat, det_twoFactorMat C chV chW L, genericPoly]
    have hsq : (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 *
        (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 = 1 := by
      rw [← mul_pow]
      norm_num
    have hpull : ∀ r c, L r c * C (chW.f r) * C (chV.f c) =
        (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 *
          ∑ a ∈ simplex n d, X a *
            C ((C (l0 a r c) + ∑ t, C (l1 a r c t) * X t) * chW.f r * chV.f c) := by
      intro r c
      simp only [L, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
    simp only [hpull, ← Finset.mul_sum, ← mul_assoc, hsq, one_mul]
    rw [Finset.sum_comm]
    have hswap : (∑ c : Fin (m1 + 1), ∑ r : Fin (m2 + 1), ∑ a ∈ simplex n d,
        (X a : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) *
          C ((C (l0 a r c) + ∑ t, C (l1 a r c t) * X t) * chW.f r * chV.f c)) =
        ∑ a ∈ simplex n d, X a *
          C (∑ r : Fin (m2 + 1), ∑ c : Fin (m1 + 1),
            (C (l0 a r c) + ∑ t, C (l1 a r c t) * X t) * chW.f r * chV.f c) := by
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun a ha => by rw [hcov a ha]

/-- **Unimodular triangularization of `toTwoFactorRep` (for Theorem 7.1 / Example 7.2).**  Every
Proposition 5.2 representation admits unimodular polynomial matrices `Q = twoFactorQ chW` and
`Z = twoFactorZ chV` (`det Q = det Z = 1`) such that `Q * M * Z` is lower triangular with
diagonal entry `p_{n,d}` at index `m1` and `1` at every other diagonal entry. -/
theorem toTwoFactorRep_triangular {d m1 m2 : ℕ} (chV : ConnectedChain K n m1)
    (chW : ConnectedChain K n m2)
    (l0 : (Fin n → ℕ) → Fin (m2 + 1) → Fin (m1 + 1) → K)
    (l1 : (Fin n → ℕ) → Fin (m2 + 1) → Fin (m1 + 1) → Fin n → K)
    (hcov : ∀ a ∈ simplex n d,
      ∑ r : Fin (m2 + 1), ∑ c : Fin (m1 + 1),
        (C (l0 a r c) + ∑ t, C (l1 a r c t) * X t) * chW.f r * chV.f c = xpow K a) :
    let rep := toTwoFactorRep chV chW l0 l1 hcov
    let T := (twoFactorQ (m1 := m1) chW).map C *
      genericMatrix d rep.A0 rep.A rep.C0 rep.C1 * (twoFactorZ (m2 := m2) chV).map C
    (∀ i j : Fin (m1 + 1 + m2), i < j → T i j = 0) ∧
    (∀ i : Fin (m1 + 1 + m2), i.1 ≠ m1 → T i i = 1) ∧
    T ⟨m1, by omega⟩ ⟨m1, by omega⟩ = genericPoly K n d := by
  let L : Matrix (Fin (m2 + 1)) (Fin (m1 + 1))
      (MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) :=
    Matrix.of fun r c =>
      (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 *
        ∑ a ∈ simplex n d, X a * C (C (l0 a r c) + ∑ t, C (l1 a r c t) * X t)
  have hmat : genericMatrix d (toTwoFactorRep chV chW l0 l1 hcov).A0
      (toTwoFactorRep chV chW l0 l1 hcov).A (toTwoFactorRep chV chW l0 l1 hcov).C0
      (toTwoFactorRep chV chW l0 l1 hcov).C1 = twoFactorMat C chV chW L := by
    refine Matrix.ext fun i j => ?_
    simp only [toTwoFactorRep, genericMatrix, twoFactorMat, twoFactorA0, twoFactorA, pencil, mat,
      Matrix.of_apply]
    by_cases hi : i.1 < m1
    · have hnot : ¬ m1 ≤ i.1 := by omega
      by_cases hj : j.1 ≤ m1 <;> simp [hi, hnot, hj]
    · have hle : m1 ≤ i.1 := by omega
      by_cases hj : j.1 ≤ m1
      · simp only [hi, hle, hj, dite_false, dite_true, map_zero, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add, L, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsign : C (C ((-1 : K) ^ m1)) =
            (-1 : MvPolynomial (Fin n → ℕ) (MvPolynomial (Fin n) K)) ^ m1 := by simp
        rw [show C (C ((-1 : K) ^ m1 * l0 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩) +
              ∑ x, C ((-1 : K) ^ m1 * l1 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ x) * X x) =
            C (C ((-1 : K) ^ m1)) * C (C (l0 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩) +
              ∑ x, C (l1 a ⟨i.1 - m1, by omega⟩ ⟨j.1, by omega⟩ x) * X x) by
          simp only [map_mul, ← Finset.mul_sum, ← mul_add, mul_assoc]]
        rw [hsign]
        ring
      · simp [hi, hle, hj]
  obtain ⟨hlt, hdiag, hmid⟩ := twoFactorQ_mul_mat_mul_Z C chV chW L
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simpa [hmat] using hlt i j hij
  · intro i him
    simpa [hmat] using hdiag i him
  · rw [show (twoFactorQ (m1 := m1) chW).map C *
        genericMatrix d (toTwoFactorRep chV chW l0 l1 hcov).A0
          (toTwoFactorRep chV chW l0 l1 hcov).A (toTwoFactorRep chV chW l0 l1 hcov).C0
          (toTwoFactorRep chV chW l0 l1 hcov).C1 * (twoFactorZ (m2 := m2) chV).map C =
        (twoFactorQ (m1 := m1) chW).map C * twoFactorMat C chV chW L *
          (twoFactorZ (m2 := m2) chV).map C by rw [hmat]]
    rw [hmid, ← det_twoFactorMat C chV chW L, ← hmat]
    exact (toTwoFactorRep chV chW l0 l1 hcov).det_eq

end ConnectedChain

end PNP.BDDHP17UniformDetCore
