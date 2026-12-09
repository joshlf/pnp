/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Pi
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import PNP.BunThalerAndOrDualConstruction
import PNP.SherstovApproxDegreeDualCore

/-!
# Orthogonal Content Calculus & Smooth-Tail Dual Polynomials for `OR`

This module formalizes the foundational dual-polynomial calculus on `ℕⁿ` and the smooth-tail
dual polynomial for `OR` from Sections 2–3 and Appendix B of Alexander A. Sherstov and Pei Wu,
*Near-Optimal Lower Bounds on the Threshold Degree and Sign-Rank of AC⁰* (*STOC '19*, pp. 401–412,
`doi:10.1145/3313276.3316408`; *SIAM J. Comput.* 52(2):349–408, 2023,
`doi:10.1137/20M1312459`):

1. **Orthogonal Content & Tensor/Composition Algebra (`Section 1`):**
   - Defines vector `ℓ₁` weight `vecWeight`, coordinatewise `ℓ₁` distance `vecDist`, axis-aligned
     boxes `boxSet` and `cubeSet`, and finite-support orthogonal content `HasOrthGe`.
   - Proves the calculus rules (`hasOrthGeOn_add`, `hasOrthGeOn_tensor`, `hasOrthGe_tensorPow_sub`,
     `tensor_expect_mem_polySubmodule`, `hasOrthGeOn_liftBoolFun_iff`, `hasOrthGe_dualComposition`,
     and `isProbOn_of_orth_sub`).
2. **Smooth-Tail Dual Polynomials for `OR` (`Section 2`):**
   - Proves Appendix Lemma B.2 (`lemmaB2_dual`) via rational divided differences on shifted square
     nodes and elementary rational telescoping.
   - Proves Theorem 3.3 (`sw19ORDual`) via signed convolution of shifted copies of the Lemma B.2
     witness, obtaining strict alternating signs, two-sided polynomial-exponential bounds, and
     orthogonal content `Ω(√n)`.

## References

- Alexander A. Sherstov and Pei Wu (2019/2023), *Near-Optimal Lower Bounds on the Threshold
  Degree and Sign-Rank of AC⁰*, *STOC '19* (`doi:10.1145/3313276.3316408`) / *SIAM J. Comput.*
  (`doi:10.1137/20M1312459`).
-/

set_option autoImplicit false

namespace PNP.SW19SmoothORDualCore

open scoped BigOperators
open Finset

/-! ## Section 1: Vector Weights, Probability Distributions on `ℕⁿ`, & Orthogonal Content -/

/-- The `ℓ₁` weight `|v|₁ = ∑ i, v i` of a vector `v : ι → ℕ`. -/
def vecWeight {ι : Type*} [Fintype ι] (v : ι → ℕ) : ℕ :=
  ∑ i : ι, v i

/-- Coordinatewise distance `|a - b|` on `ℕ`. -/
def natDist (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

/-- `natDist` equals `max a b - min a b`. -/
theorem natDist_eq_max_sub_min (a b : ℕ) : natDist a b = max a b - min a b := by
  dsimp only [natDist]; omega

/-- Coordinatewise `ℓ₁` distance `∑ i, |u i - v i|` between `u, v : ι → ℕ`. -/
def vecDist {ι : Type*} [Fintype ι] (u v : ι → ℕ) : ℕ :=
  ∑ i : ι, natDist (u i) (v i)

/-- The finite box `∏ i, {0, ..., R i}` inside `ι → ℕ`. -/
def boxSet {ι : Type*} [Fintype ι] [DecidableEq ι] (R : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => Finset.Icc 0 (R i)

/-- Membership in `boxSet R` iff every coordinate satisfies `v i ≤ R i`. -/
@[simp] theorem mem_boxSet {ι : Type*} [Fintype ι] [DecidableEq ι] (R v : ι → ℕ) :
    v ∈ boxSet R ↔ ∀ i, v i ≤ R i := by
  simp [boxSet, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The smallest axis-aligned integer box `cube(u, v)` containing `u` and `v`. -/
def cubeSet {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => Finset.Icc (min (u i) (v i)) (max (u i) (v i))

/-- Membership in `cubeSet u v`. -/
@[simp] theorem mem_cubeSet {ι : Type*} [Fintype ι] [DecidableEq ι] (u v x : ι → ℕ) :
    x ∈ cubeSet u v ↔ ∀ i, min (u i) (v i) ≤ x i ∧ x i ≤ max (u i) (v i) := by
  simp [cubeSet, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Coordinatewise difference vector `fun i => natDist (u i) (v i)` for `u, v : ι → ℕ`. -/
def vecAbsSub {ι : Type*} (u v : ι → ℕ) : ι → ℕ :=
  fun i => natDist (u i) (v i)

/-- Weight of `vecAbsSub u v` equals `vecDist u v`. -/
@[simp] theorem vecWeight_vecAbsSub {ι : Type*} [Fintype ι] (u v : ι → ℕ) :
    vecWeight (vecAbsSub u v) = vecDist u v :=
  rfl

/-- `L₁` norm of `φ : (ι → ℕ) → ℝ` over a finite domain `S`. -/
def l1On {ι : Type*} (S : Finset (ι → ℕ)) (φ : (ι → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ S, |φ x|

/-- Euclidean inner product `∑ x ∈ S, φ x * P.eval (fun i => (x i : ℝ))` with a polynomial. -/
noncomputable def innerPolyOn {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (φ : (ι → ℕ) → ℝ) (P : MvPolynomial ι ℝ) : ℝ :=
  ∑ x ∈ S, φ x * MvPolynomial.eval (fun i => (x i : ℝ)) P

/-- Nonnegative finitely supported probability distribution on `ι → ℕ` supported within `S`. -/
def IsProbOn {ι : Type*} (S : Finset (ι → ℕ)) (Λ : (ι → ℕ) → ℝ) : Prop :=
  (∀ x, x ∉ S → Λ x = 0) ∧ (∀ x, 0 ≤ Λ x) ∧ (∑ x ∈ S, Λ x) = 1

/-- Orthogonal content at least `d` (`orth φ ≥ d`) witnessed on a supporting `Finset S`:
`φ` vanishes outside `S` and `∑ x ∈ S, φ x * P(x) = 0` whenever `P.totalDegree < d`. -/
def HasOrthGeOn {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℕ)) (d : ℕ) (φ : (ι → ℕ) → ℝ) : Prop :=
  (∀ x, φ x ≠ 0 → x ∈ S) ∧
    ∀ P : MvPolynomial ι ℝ, P.totalDegree < d → innerPolyOn S φ P = 0

/-- Existential finite-support orthogonal content `orth φ ≥ d`. -/
def HasOrthGe {ι : Type*} [Fintype ι] (d : ℕ) (φ : (ι → ℕ) → ℝ) : Prop :=
  ∃ S : Finset (ι → ℕ), HasOrthGeOn S d φ

/-- Enlarging the carrier `Finset` preserves `innerPolyOn` when `φ` vanishes outside `S`. -/
theorem innerPolyOn_subset {ι : Type*} [Fintype ι] {S T : Finset (ι → ℕ)}
    (hST : S ⊆ T) {φ : (ι → ℕ) → ℝ} (hsupp : ∀ x, φ x ≠ 0 → x ∈ S) (P : MvPolynomial ι ℝ) :
    innerPolyOn T φ P = innerPolyOn S φ P := by
  refine (Finset.sum_subset hST fun x _ hxS => ?_).symm
  have h0 : φ x = 0 := by_contra fun hne => hxS (hsupp x hne)
  rw [h0, zero_mul]

/-- Enlarging the carrier `Finset` preserves `HasOrthGeOn`. -/
theorem hasOrthGeOn_superset {ι : Type*} [Fintype ι] {S T : Finset (ι → ℕ)}
    (hST : S ⊆ T) {d : ℕ} {φ : (ι → ℕ) → ℝ} (h : HasOrthGeOn S d φ) :
    HasOrthGeOn T d φ :=
  ⟨fun x hx => hST (h.1 x hx), fun P hP => by rw [innerPolyOn_subset hST h.1 P]; exact h.2 P hP⟩

/-- Monotonicity of `HasOrthGeOn` in `d`. -/
theorem hasOrthGeOn_mono {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {φ : (ι → ℕ) → ℝ} (h : HasOrthGeOn S d₂ φ) :
    HasOrthGeOn S d₁ φ :=
  ⟨h.1, fun P hP => h.2 P (lt_of_lt_of_le hP hd)⟩

/-- Monotonicity of `HasOrthGe` in `d`. -/
theorem hasOrthGe_mono {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {φ : (ι → ℕ) → ℝ} (h : HasOrthGe d₂ φ) : HasOrthGe d₁ φ :=
  let ⟨S, hS⟩ := h; ⟨S, hasOrthGeOn_mono hd hS⟩

/-- A function satisfying `HasOrthGeOn S d φ` with `1 ≤ d` has zero sum over `S`. -/
theorem sum_eq_zero_of_hasOrthGeOn {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d : ℕ} (hd : 1 ≤ d) {φ : (ι → ℕ) → ℝ} (h : HasOrthGeOn S d φ) :
    (∑ x ∈ S, φ x) = 0 := by
  have h1 := h.2 (1 : MvPolynomial ι ℝ) (by simp; exact hd)
  simpa [innerPolyOn] using h1

/-- Proposition 2.4: if `Λ` is a probability distribution on `S`, `lamTilde` is nonnegative on `S`
and vanishes outside `S`, and `orth(Λ - lamTilde) ≥ 1`, then `lamTilde` is a probability distribution on `S`. -/
theorem isProbOn_of_orth_sub {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {Λ lamTilde : (ι → ℕ) → ℝ} (hΛ : IsProbOn S Λ)
    (hsupp : ∀ x, x ∉ S → lamTilde x = 0) (hnn : ∀ x, 0 ≤ lamTilde x)
    (horth : HasOrthGeOn S 1 (fun x => Λ x - lamTilde x)) :
    IsProbOn S lamTilde := by
  refine ⟨hsupp, hnn, ?_⟩
  have h0 := sum_eq_zero_of_hasOrthGeOn (by decide : 1 ≤ 1) horth
  rw [Finset.sum_sub_distrib, hΛ.2.2] at h0
  linarith

/-- Proposition 2.1(i): orthogonal content is closed under addition (carrying union support). -/
theorem hasOrthGeOn_add {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Finset (ι → ℕ)}
    {d : ℕ} {φ ψ : (ι → ℕ) → ℝ} (hφ : HasOrthGeOn S d φ) (hψ : HasOrthGeOn T d ψ) :
    HasOrthGeOn (S ∪ T) d (fun x => φ x + ψ x) := by
  have hφ' := hasOrthGeOn_superset (Finset.subset_union_left (s₁ := S) (s₂ := T)) hφ
  have hψ' := hasOrthGeOn_superset (Finset.subset_union_right (s₁ := S) (s₂ := T)) hψ
  refine ⟨fun x hx => ?_, fun P hP => ?_⟩
  · by_contra hmem
    have h1 : φ x = 0 := by_contra fun hne => hmem (hφ'.1 x hne)
    have h2 : ψ x = 0 := by_contra fun hne => hmem (hψ'.1 x hne)
    exact hx (by simp [h1, h2])
  · simp only [innerPolyOn, add_mul, Finset.sum_add_distrib]
    rw [show (∑ x ∈ S ∪ T, φ x * _) = innerPolyOn (S ∪ T) φ P from rfl,
      show (∑ x ∈ S ∪ T, ψ x * _) = innerPolyOn (S ∪ T) ψ P from rfl,
      hφ'.2 P hP, hψ'.2 P hP, add_zero]

/-- Orthogonal content is invariant under scalar multiplication. -/
theorem hasOrthGeOn_smul {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d : ℕ} (a : ℝ) {φ : (ι → ℕ) → ℝ} (hφ : HasOrthGeOn S d φ) :
    HasOrthGeOn S d (fun x => a * φ x) :=
  ⟨fun x hx => hφ.1 x (right_ne_zero_of_mul hx), fun P hP => by
    simp only [innerPolyOn, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right a (hφ.2 P hP)⟩

/-- Orthogonal content is closed under negation. -/
theorem hasOrthGeOn_neg {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d : ℕ} {φ : (ι → ℕ) → ℝ} (hφ : HasOrthGeOn S d φ) :
    HasOrthGeOn S d (fun x => -φ x) := by
  have h := hasOrthGeOn_smul (-1) hφ
  simpa using h

/-- Orthogonal content of a finite linear combination over `Finset κ`. -/
theorem hasOrthGe_finsetSum {ι κ : Type*} [Fintype ι] [DecidableEq ι] (K : Finset κ)
    (d : ℕ) (φ : κ → (ι → ℕ) → ℝ) (hφ : ∀ k ∈ K, HasOrthGe d (φ k)) :
    HasOrthGe d (fun x => ∑ k ∈ K, φ k x) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      refine ⟨∅, fun x hx => ?_, fun P _ => by simp [innerPolyOn]⟩
      simp at hx
  | @insert a K ha ih =>
      have ha_orth : HasOrthGe d (φ a) := hφ a (Finset.mem_insert_self a K)
      have hK_orth : HasOrthGe d (fun x => ∑ k ∈ K, φ k x) :=
        ih fun k hk => hφ k (Finset.mem_insert_of_mem hk)
      obtain ⟨Sa, hSa⟩ := ha_orth
      obtain ⟨SK, hSK⟩ := hK_orth
      refine ⟨Sa ∪ SK, ?_⟩
      have hsum := hasOrthGeOn_add hSa hSK
      refine ⟨fun x hx => hsum.1 x ?_, fun P hP => ?_⟩
      · simpa [Finset.sum_insert ha] using hx
      · simpa [innerPolyOn, Finset.sum_insert ha] using hsum.2 P hP

/-- Helper splitting a vector `z : ι₁ ⊕ ι₂ → ℕ` into its left and right components. -/
def sumSplit {ι₁ ι₂ : Type*} (z : ι₁ ⊕ ι₂ → ℕ) : (ι₁ → ℕ) × (ι₂ → ℕ) :=
  (fun i => z (Sum.inl i), fun j => z (Sum.inr j))

/-- Tensor product `(φ ⊗ ψ)(z) = φ(z ∘ inl) * ψ(z ∘ inr)` over `ι₁ ⊕ ι₂`. -/
def tensorFun {ι₁ ι₂ : Type*} (φ : (ι₁ → ℕ) → ℝ) (ψ : (ι₂ → ℕ) → ℝ) :
    (ι₁ ⊕ ι₂ → ℕ) → ℝ :=
  fun z => φ (fun i => z (Sum.inl i)) * ψ (fun j => z (Sum.inr j))

/-- Equivalence `(ι₁ ⊕ ι₂ → ℕ) ≃ (ι₁ → ℕ) × (ι₂ → ℕ)`. -/
def sumDomEquiv (ι₁ ι₂ : Type*) : (ι₁ ⊕ ι₂ → ℕ) ≃ (ι₁ → ℕ) × (ι₂ → ℕ) where
  toFun := sumSplit
  invFun p := Sum.elim p.1 p.2
  left_inv z := by funext x; cases x <;> rfl
  right_inv p := by ext x <;> rfl

/-- Tensor product of finite box carriers over `ι₁ ⊕ ι₂`. -/
def tensorSupport {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S₁ : Finset (ι₁ → ℕ)) (S₂ : Finset (ι₂ → ℕ)) : Finset (ι₁ ⊕ ι₂ → ℕ) :=
  (S₁ ×ˢ S₂).map (sumDomEquiv ι₁ ι₂).symm.toEmbedding

private theorem eval_monomial_one_fintype {ι : Type*} [Fintype ι] (m : ι →₀ ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial m (1 : ℝ)) = ∏ i : ι, x i ^ (m i) := by
  rw [MvPolynomial.eval_monomial, one_mul]
  exact Finsupp.prod_fintype _ _ (fun _ => by simp)

private theorem eval_monomial_coeff_fintype {ι : Type*} [Fintype ι] (m : ι →₀ ℕ)
    (c : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial m c) = c * ∏ i : ι, x i ^ (m i) := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => by simp)

/-- Monomial vanishing on `HasOrthGeOn`: equivalent to vanishing on every monomial of total
degree `< d`. -/
theorem innerPolyOn_monomial_eq_zero {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d : ℕ} {φ : (ι → ℕ) → ℝ} (h : HasOrthGeOn S d φ)
    (m : ι →₀ ℕ) (hm : m.sum (fun _ k => k) < d) :
    (∑ x ∈ S, φ x * ∏ i : ι, (x i : ℝ) ^ (m i)) = 0 := by
  classical
  have hdeg : (MvPolynomial.monomial m (1 : ℝ)).totalDegree < d := by
    rw [MvPolynomial.totalDegree_monomial m one_ne_zero]; exact hm
  have h0 := h.2 (MvPolynomial.monomial m (1 : ℝ)) hdeg
  dsimp only [innerPolyOn] at h0
  simp_rw [eval_monomial_one_fintype] at h0
  exact h0

/-- Reverse direction: vanishing on every monomial of degree `< d` implies `HasOrthGeOn`. -/
theorem hasOrthGeOn_of_monomials {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d : ℕ} {φ : (ι → ℕ) → ℝ} (hsupp : ∀ x, φ x ≠ 0 → x ∈ S)
    (hmono : ∀ m : ι →₀ ℕ, m.sum (fun _ k => k) < d →
      (∑ x ∈ S, φ x * ∏ i : ι, (x i : ℝ) ^ (m i)) = 0) :
    HasOrthGeOn S d φ := by
  classical
  refine ⟨hsupp, fun P hP => ?_⟩
  dsimp only [innerPolyOn]
  conv_lhs => arg 2; ext x; arg 2; rw [P.as_sum, map_sum]
  have heval : ∀ x : ι → ℕ,
      (∑ m ∈ P.support, MvPolynomial.eval (fun i => (x i : ℝ)) (MvPolynomial.monomial m (P.coeff m))) =
        ∑ m ∈ P.support, P.coeff m * ∏ i : ι, (x i : ℝ) ^ (m i) := fun x =>
    Finset.sum_congr rfl fun m _ => eval_monomial_coeff_fintype m (P.coeff m) _
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmd : m.sum (fun _ k => k) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun m : ι →₀ ℕ => m.sum fun _ k => k) hm
  have hpull : (∑ x ∈ S, φ x * (P.coeff m * ∏ i : ι, (x i : ℝ) ^ (m i))) =
      P.coeff m * ∑ x ∈ S, φ x * ∏ i : ι, (x i : ℝ) ^ (m i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  rw [hpull, hmono m (lt_of_le_of_lt hmd hP), mul_zero]

/-- Bijective reindexing of coordinates preserves `HasOrthGe`. -/
theorem hasOrthGe_rename {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) {d : ℕ} {φ : (ι₁ → ℕ) → ℝ} (h : HasOrthGe d φ) :
    HasOrthGe d (fun y : ι₂ → ℕ => φ (fun i => y (e i))) := by
  classical
  obtain ⟨S, hS⟩ := h
  let f : (ι₁ → ℕ) ↪ (ι₂ → ℕ) :=
    ⟨fun x j => x (e.symm j), by
      intro x₁ x₂ h; funext i; have := congrFun h (e i); simpa using this⟩
  refine ⟨S.map f, hasOrthGeOn_of_monomials (fun y hy => ?_) (fun m hm => ?_)⟩
  · have hmem := hS.1 _ hy
    refine Finset.mem_map.mpr ⟨fun i => y (e i), hmem, ?_⟩
    funext j; change y (e (e.symm j)) = y j; simp
  · rw [Finset.sum_map]
    let m' : ι₁ →₀ ℕ := m.comapDomain e e.injective.injOn
    have hm'_sum : m'.sum (fun _ k => k) = m.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Fintype.sum_equiv e (fun i => m' i) (fun j => m j) fun i => rfl
    have h0 := innerPolyOn_monomial_eq_zero hS m' (hm'_sum ▸ hm)
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfx : (fun i => f x (e i)) = x := funext fun i => by
      change x (e.symm (e i)) = x i; simp
    have hprod : (∏ j : ι₂, ((f x j : ℕ) : ℝ) ^ (m j)) =
        ∏ i : ι₁, (x i : ℝ) ^ (m' i) := by
      have hid := Fintype.prod_equiv e (fun i => (x i : ℝ) ^ (m' i))
        (fun j => ((f x j : ℕ) : ℝ) ^ (m j)) (fun i => by
          change (x i : ℝ) ^ (m (e i)) = (x (e.symm (e i)) : ℝ) ^ (m (e i))
          simp)
      exact hid.symm
    rw [hfx, hprod]

/-- Proposition 2.1(ii) (tensor additivity of orthogonal content):
`orth(φ ⊗ ψ) ≥ orth φ + orth ψ`. -/
theorem hasOrthGeOn_tensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {S₁ : Finset (ι₁ → ℕ)} {S₂ : Finset (ι₂ → ℕ)} {d₁ d₂ : ℕ}
    {φ : (ι₁ → ℕ) → ℝ} {ψ : (ι₂ → ℕ) → ℝ}
    (hφ : HasOrthGeOn S₁ d₁ φ) (hψ : HasOrthGeOn S₂ d₂ ψ) :
    HasOrthGeOn (tensorSupport S₁ S₂) (d₁ + d₂) (tensorFun φ ψ) := by
  classical
  refine hasOrthGeOn_of_monomials (fun z hz => ?_) (fun m hm => ?_)
  · have h1 : (fun i => z (Sum.inl i)) ∈ S₁ := hφ.1 _ (left_ne_zero_of_mul hz)
    have h2 : (fun j => z (Sum.inr j)) ∈ S₂ := hψ.1 _ (right_ne_zero_of_mul hz)
    refine Finset.mem_map.mpr ⟨sumSplit z, Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
    exact (sumDomEquiv ι₁ ι₂).left_inv z
  · rw [tensorSupport, Finset.sum_map]
    let m₁ : ι₁ →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
    let m₂ : ι₂ →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
    have hm_split : m.sum (fun _ k => k) = m₁.sum (fun _ k => k) + m₂.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
      rfl
    have hprod_sum : (∑ p ∈ S₁ ×ˢ S₂, tensorFun φ ψ ((sumDomEquiv ι₁ ι₂).symm.toEmbedding p) *
          ∏ a : ι₁ ⊕ ι₂, (((sumDomEquiv ι₁ ι₂).symm.toEmbedding p a : ℕ) : ℝ) ^ (m a)) =
        (∑ x₁ ∈ S₁, φ x₁ * ∏ i : ι₁, (x₁ i : ℝ) ^ (m₁ i)) *
          (∑ x₂ ∈ S₂, ψ x₂ * ∏ j : ι₂, (x₂ j : ℝ) ^ (m₂ j)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hp : (∏ a : ι₁ ⊕ ι₂,
            (((sumDomEquiv ι₁ ι₂).symm.toEmbedding (x₁, x₂) a : ℕ) : ℝ) ^ (m a)) =
          (∏ i : ι₁, (x₁ i : ℝ) ^ (m₁ i)) * (∏ j : ι₂, (x₂ j : ℝ) ^ (m₂ j)) := by
        rw [Fintype.prod_sum_type]
        rfl
      rw [hp]
      change tensorFun φ ψ (Sum.elim x₁ x₂) *
          ((∏ i : ι₁, (x₁ i : ℝ) ^ (m₁ i)) * (∏ j : ι₂, (x₂ j : ℝ) ^ (m₂ j))) = _
      have htf : tensorFun φ ψ (Sum.elim x₁ x₂) = φ x₁ * ψ x₂ := rfl
      rw [htf]
      ring
    rw [hprod_sum]
    have hcase : m₁.sum (fun _ k => k) < d₁ ∨ m₂.sum (fun _ k => k) < d₂ := by omega
    rcases hcase with hlt | hlt
    · rw [innerPolyOn_monomial_eq_zero hφ m₁ hlt, zero_mul]
    · rw [innerPolyOn_monomial_eq_zero hψ m₂ hlt, mul_zero]

/-- Indexed finite tensor product `∏ i, φ i (x i)` on `(Fin n × ι → ℕ) → ℝ`. -/
def piTensorFun {n : ℕ} {ι : Type*} (φ : Fin n → (ι → ℕ) → ℝ) :
    (Fin n × ι → ℕ) → ℝ :=
  fun x => ∏ i : Fin n, φ i (fun j => x (i, j))

/-- Proposition 2.1(ii) iterated over `Fin n`: if every factor `φ i` has `HasOrthGe (d i) (φ i)`,
then `piTensorFun φ` has `HasOrthGe (∑ i, d i) (piTensorFun φ)`. -/
theorem hasOrthGe_piTensor {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : Fin n → ℕ) (φ : Fin n → (ι → ℕ) → ℝ)
    (hφ : ∀ i : Fin n, HasOrthGe (d i) (φ i)) :
    HasOrthGe (∑ i : Fin n, d i) (piTensorFun φ) := by
  classical
  induction n with
  | zero =>
      refine ⟨{fun _ => 0}, ?_⟩
      refine hasOrthGeOn_of_monomials (fun x _ => ?_) (fun m hm => ?_)
      · exact Finset.mem_singleton.mpr (funext fun p => Fin.elim0 p.1)
      · simp at hm
  | succ n ih =>
      let e : (Fin n × ι) ⊕ ι ≃ Fin (n + 1) × ι :=
        { toFun := fun s => match s with
            | Sum.inl (i, j) => (i.castSucc, j)
            | Sum.inr j => (Fin.last n, j)
          invFun := fun (i, j) => Fin.lastCases (Sum.inr j) (fun k => Sum.inl (k, j)) i
          left_inv := fun s => by rcases s with ⟨i, j⟩ | j <;> simp
          right_inv := fun (i, j) => by
            induction i using Fin.lastCases with
            | last => simp
            | cast k => simp }
      have ih' := ih (fun i => d i.castSucc) (fun i => φ i.castSucc) (fun i => hφ i.castSucc)
      obtain ⟨S₁, hS₁⟩ := ih'
      obtain ⟨S₂, hS₂⟩ := hφ (Fin.last n)
      have hten := hasOrthGeOn_tensor hS₁ hS₂
      have hren := hasOrthGe_rename e ⟨_, hten⟩
      have hsum_d : (∑ i : Fin n, d i.castSucc) + d (Fin.last n) = ∑ i : Fin (n + 1), d i :=
        (Fin.sum_univ_castSucc d).symm
      rw [hsum_d] at hren
      convert hren using 1
      funext y
      dsimp only [piTensorFun, tensorFun]
      rw [Fin.prod_univ_castSucc]
      congr 1

/-- Indexed product `piTensorFun` specialized to `ι = Unit` (`Fin n → ℕ`). -/
def vecTensorFun {n : ℕ} (φ : Fin n → ℕ → ℝ) : (Fin n → ℕ) → ℝ :=
  fun x => ∏ i : Fin n, φ i (x i)

/-- If every univariate `φ i : ℕ → ℝ` has `HasOrthGe (d i) (fun u : Unit → ℕ => φ i (u ()))`,
then `vecTensorFun φ` has `HasOrthGe (∑ i, d i) (vecTensorFun φ)`. -/
theorem hasOrthGe_vecTensor {n : ℕ} (d : Fin n → ℕ) (φ : Fin n → ℕ → ℝ)
    (hφ : ∀ i : Fin n, HasOrthGe (d i) (fun u : Unit → ℕ => φ i (u ()))) :
    HasOrthGe (∑ i : Fin n, d i) (vecTensorFun φ) := by
  let e : Fin n × Unit ≃ Fin n :=
    { toFun := fun p => p.1
      invFun := fun i => (i, ())
      left_inv := fun ⟨_, ()⟩ => rfl
      right_inv := fun _ => rfl }
  have hpi := hasOrthGe_piTensor d (fun i (u : Unit → ℕ) => φ i (u ())) hφ
  have heq : vecTensorFun φ = fun y => piTensorFun (fun i (u : Unit → ℕ) => φ i (u ())) fun p => y (e p) :=
    rfl
  rw [heq]
  exact hasOrthGe_rename e hpi

private theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => absurd hp h

/-- Proposition 2.1(iii): `orth(φ^{⊗ n} - ψ^{⊗ n}) ≥ orth(φ - ψ)` for `n ≥ 1`. -/
theorem hasOrthGe_tensorPow_sub {n : ℕ} (_hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (S_sub : Finset (ι → ℕ)) {φ ψ : (ι → ℕ) → ℝ}
    (hsuppφ : ∀ x, φ x ≠ 0 → x ∈ S_sub) (hsuppψ : ∀ x, ψ x ≠ 0 → x ∈ S_sub)
    (hdiff : HasOrthGe d (fun x => φ x - ψ x)) :
    HasOrthGe d (fun x : Fin n × ι → ℕ =>
      (∏ i : Fin n, φ (fun j => x (i, j))) - ∏ i : Fin n, ψ (fun j => x (i, j))) := by
  classical
  have hφ0 : HasOrthGe 0 φ := ⟨S_sub, hsuppφ, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hψ0 : HasOrthGe 0 ψ := ⟨S_sub, hsuppψ, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  let term (k : Fin n) (x : Fin n × ι → ℕ) : ℝ :=
    piTensorFun (fun i : Fin n =>
      if i.val < k.val then ψ else if i.val = k.val then (fun u => φ u - ψ u) else φ) x
  have htele : ∀ x,
      (∏ i : Fin n, φ (fun j => x (i, j))) - ∏ i : Fin n, ψ (fun j => x (i, j)) =
        ∑ k : Fin n, term k x := by
    intro x
    let a (i : Fin n) : ℝ := φ (fun j => x (i, j))
    let b (i : Fin n) : ℝ := ψ (fun j => x (i, j))
    have hrhs : ∀ k : Fin n, term k x = ∏ i : Fin n,
        if i.val < k.val then b i else if i.val = k.val then a i - b i else a i := fun k =>
      Finset.prod_congr rfl fun i _ => by dsimp only [piTensorFun, a, b]; split_ifs <;> rfl
    simp_rw [hrhs]
    have haux : ∀ m : ℕ, ∀ (a' b' : Fin m → ℝ),
        (∏ i : Fin m, a' i) - ∏ i : Fin m, b' i =
          ∑ k : Fin m, ∏ i : Fin m,
            if i.val < k.val then b' i else if i.val = k.val then a' i - b' i else a' i := by
      intro m; induction m with
      | zero => intro a' b'; simp
      | succ m ih' =>
          intro a' b'
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
          have h0 : (∏ i : Fin (m + 1), if i.val < (0 : Fin (m + 1)).val then b' i
              else if i.val = (0 : Fin (m + 1)).val then a' i - b' i else a' i) =
              (a' 0 - b' 0) * ∏ j : Fin m, a' j.succ := by
            rw [Fin.prod_univ_succ]
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_succ,
              Nat.not_lt_zero, Nat.succ_ne_zero]
          have htail : (∑ k : Fin m, ∏ i : Fin (m + 1),
              if i.val < k.succ.val then b' i else if i.val = k.succ.val then a' i - b' i else a' i) =
              b' 0 * ((∏ j : Fin m, a' j.succ) - ∏ j : Fin m, b' j.succ) := by
            rw [ih' (fun j => a' j.succ) (fun j => b' j.succ), Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Fin.prod_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
            congr 1; refine Finset.prod_congr rfl fun j _ => by simp
          rw [h0, htail]; ring
    exact haux n a b
  have hsum_eq : (fun x : Fin n × ι → ℕ =>
      (∏ i : Fin n, φ (fun j => x (i, j))) - ∏ i : Fin n, ψ (fun j => x (i, j))) =
      fun x => ∑ k : Fin n, term k x := funext htele
  rw [hsum_eq]
  refine hasOrthGe_finsetSum Finset.univ d term fun k _ => ?_
  have hd_ge : d ≤ ∑ i : Fin n, (if i.val = k.val then d else 0) := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [Fin.val_ne_of_ne hi]) (by simp)]
    simp
  refine hasOrthGe_mono hd_ge (hasOrthGe_piTensor (fun i => if i.val = k.val then d else 0) _ ?_)
  intro i
  by_cases hlt : i.val < k.val
  · have hne : ¬ (i.val = k.val) := by omega
    have h1 : (if i.val < k.val then ψ else if i.val = k.val then (fun u => φ u - ψ u) else φ) = ψ :=
      ite_t hlt
    have h2 : (if i.val = k.val then d else 0) = 0 := ite_f hne
    rw [h1, h2]; exact hψ0
  · by_cases heq : i.val = k.val
    · have h1 : (if i.val < k.val then ψ else if i.val = k.val then (fun u => φ u - ψ u) else φ) =
          fun u => φ u - ψ u := by rw [ite_f hlt, ite_t heq]
      have h2 : (if i.val = k.val then d else 0) = d := ite_t heq
      rw [h1, h2]; exact hdiff
    · have h1 : (if i.val < k.val then ψ else if i.val = k.val then (fun u => φ u - ψ u) else φ) = φ := by
        rw [ite_f hlt, ite_f heq]
      have h2 : (if i.val = k.val then d else 0) = 0 := ite_f heq
      rw [h1, h2]; exact hφ0

/-- Lifting a function `φ : (ι → ℕ) → ℝ` with finite support on polynomials of degree `< d`:
when `orth(φ₁ - φ₀) ≥ d`, `⟨φ₁, p⟩ = ⟨φ₀, p⟩` for all polynomials of total degree `< d`. -/
theorem innerPolyOn_eq_of_sub_orth {ι : Type*} [Fintype ι] {S : Finset (ι → ℕ)}
    {d : ℕ} {φ₀ φ₁ : (ι → ℕ) → ℝ} (_hsupp₀ : ∀ x, φ₀ x ≠ 0 → x ∈ S)
    (_hsupp₁ : ∀ x, φ₁ x ≠ 0 → x ∈ S)
    (hdiff : HasOrthGeOn S d (fun x => φ₁ x - φ₀ x))
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree < d) :
    innerPolyOn S φ₁ P = innerPolyOn S φ₀ P := by
  have h0 := hdiff.2 P hP
  have hsub : innerPolyOn S (fun x => φ₁ x - φ₀ x) P =
      innerPolyOn S φ₁ P - innerPolyOn S φ₀ P := by
    simp [innerPolyOn, sub_mul, Finset.sum_sub_distrib]
  rw [hsub] at h0
  exact sub_eq_zero.mp h0

private theorem piFinset_prod_sum {n : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset α) (f : Fin n → α → ℝ) :
    (∑ X ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i : Fin n, f i (X i)) =
      ∏ i : Fin n, ∑ x ∈ S, f i x := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hbij :
          (∑ X ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), ∏ i : Fin (m + 1), f i (X i)) =
            ∑ p ∈ S ×ˢ Fintype.piFinset (fun _ : Fin m => S),
              f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
        refine Finset.sum_bij (fun X _ => (X 0, fun i : Fin m => X i.succ)) ?_ ?_ ?_ ?_
        · intro X hX
          rw [Fintype.mem_piFinset] at hX
          exact Finset.mem_product.mpr ⟨hX 0, Fintype.mem_piFinset.mpr fun i => hX i.succ⟩
        · intro X₁ _ X₂ _ h
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact (Prod.mk.inj h).1
          · exact congrFun (Prod.mk.inj h).2 j
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          refine ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr ?_, ?_⟩
          · exact Fin.cases hp1 (fun j => Fintype.mem_piFinset.mp hp2 j)
          · exact Prod.ext (by dsimp only; exact Fin.cons_zero _ _)
              (funext fun j => by dsimp only; exact Fin.cons_succ _ _ _)
        · intro X _; simp [Fin.prod_univ_succ]
      rw [hbij, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ih (fun i => f i.succ)]
      rw [Fin.prod_univ_succ]

/-- Proposition 2.2: if `orth(φ₁ - φ₀) ≥ D` (`D ≥ 1`) with shared finite support `S`, then for
every polynomial `P : MvPolynomial (Fin n × ι) ℝ`, the function `z ↦ ⟨⊗ᵢ φ_{zᵢ}, P⟩` agrees on
`{0, 1}ⁿ` (`Fin n → Bool`) with a multilinear polynomial in `polySubmodule n (P.totalDegree / D)`. -/
theorem tensor_expect_mem_polySubmodule {n D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Finset (ι → ℕ)} {φ₀ φ₁ : (ι → ℕ) → ℝ}
    (hsupp₀ : ∀ x, φ₀ x ≠ 0 → x ∈ S) (hsupp₁ : ∀ x, φ₁ x ≠ 0 → x ∈ S)
    (hdiff : HasOrthGeOn S D (fun x => φ₁ x - φ₀ x))
    (P : MvPolynomial (Fin n × ι) ℝ) :
    (fun z : Fin n → Bool =>
      ∑ X ∈ (Fintype.piFinset fun _ : Fin n => S),
        (∏ i : Fin n, (if z i then φ₁ (X i) else φ₀ (X i))) *
          MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ)) P) ∈
      SherstovApproxDegreeDualCore.polySubmodule n (P.totalDegree / D) := by
  classical
  let evalF (Q : MvPolynomial (Fin n × ι) ℝ) (z : Fin n → Bool) : ℝ :=
    ∑ X ∈ (Fintype.piFinset fun _ : Fin n => S),
      (∏ i : Fin n, (if z i then φ₁ (X i) else φ₀ (X i))) *
        MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ)) Q
  suffices hmono : ∀ m : Fin n × ι →₀ ℕ,
      evalF (MvPolynomial.monomial m (1 : ℝ)) ∈
        SherstovApproxDegreeDualCore.polySubmodule n (m.sum (fun _ k => k) / D) by
    have hsumQ : ∀ z : Fin n → Bool,
        evalF P z = ∑ m ∈ P.support, P.coeff m * evalF (MvPolynomial.monomial m (1 : ℝ)) z := by
      intro z
      dsimp only [evalF]
      have hev : ∀ X : Fin n → ι → ℕ,
          MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ)) P =
            ∑ m ∈ P.support, P.coeff m *
              MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ))
                (MvPolynomial.monomial m (1 : ℝ)) := fun X => by
        conv_lhs => rw [P.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [eval_monomial_coeff_fintype, eval_monomial_one_fintype]
      have hterm : ∀ X : Fin n → ι → ℕ,
          (∏ i : Fin n, if z i then φ₁ (X i) else φ₀ (X i)) *
            MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ)) P =
            ∑ m ∈ P.support, P.coeff m *
              ((∏ i : Fin n, if z i then φ₁ (X i) else φ₀ (X i)) *
                MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ))
                  (MvPolynomial.monomial m (1 : ℝ))) := fun X => by
        rw [hev X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [Finset.sum_congr rfl fun X _ => hterm X, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
    change evalF P ∈ SherstovApproxDegreeDualCore.polySubmodule n (P.totalDegree / D)
    have hsumQ' :
        evalF P = ∑ m ∈ P.support, P.coeff m • evalF (MvPolynomial.monomial m (1 : ℝ)) := by
      funext z
      rw [hsumQ z]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsumQ']
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    have hmd : m.sum (fun _ k => k) ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun m : Fin n × ι →₀ ℕ => m.sum fun _ k => k) hm
    exact SherstovApproxDegreeDualCore.polySubmodule_mono
      (Nat.div_le_div_right hmd) (hmono m)
  intro m
  let mi (i : Fin n) : ι →₀ ℕ :=
    m.comapDomain (fun j : ι => ((i, j) : Fin n × ι))
      (Function.Injective.injOn fun a b h => (Prod.mk.inj h).2)
  have hm_sum : (∑ i : Fin n, (mi i).sum (fun _ k => k)) = m.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hsum_i : ∀ i : Fin n, (mi i).sum (fun _ k => k) = ∑ j : ι, m (i, j) := fun i =>
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    rw [Finset.sum_congr rfl fun i _ => hsum_i i, Fintype.sum_prod_type]
  have hfac : ∀ z : Fin n → Bool,
      evalF (MvPolynomial.monomial m (1 : ℝ)) z =
        ∏ i : Fin n, innerPolyOn S (if z i then φ₁ else φ₀) (MvPolynomial.monomial (mi i) (1 : ℝ)) := by
    intro z
    dsimp only [evalF]
    have hprod_eval : ∀ X : Fin n → ι → ℕ,
        (∏ i : Fin n, (if z i then φ₁ (X i) else φ₀ (X i))) *
          MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ)) (MvPolynomial.monomial m (1 : ℝ)) =
          ∏ i : Fin n, ((if z i then φ₁ (X i) else φ₀ (X i)) *
            MvPolynomial.eval (fun j => ((X i j : ℕ) : ℝ))
              (MvPolynomial.monomial (mi i) (1 : ℝ))) := fun X => by
      simp_rw [eval_monomial_one_fintype, Fintype.prod_prod_type, Finset.prod_mul_distrib]
      congr 1
    rw [Finset.sum_congr rfl fun X _ => hprod_eval X]
    rw [piFinset_prod_sum S (fun i xi => (if z i then φ₁ xi else φ₀ xi) *
      MvPolynomial.eval (fun j => ((xi j : ℕ) : ℝ)) (MvPolynomial.monomial (mi i) (1 : ℝ)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [innerPolyOn]
    cases hzi : z i <;> simp
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => D ≤ (mi i).sum (fun _ k => k)
  have hA_card : A.card ≤ m.sum (fun _ k => k) / D := by
    have hle : A.card * D ≤ ∑ i ∈ A, (mi i).sum (fun _ k => k) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have hle2 : ∑ i ∈ A, (mi i).sum (fun _ k => k) ≤ m.sum (fun _ k => k) := by
      rw [← hm_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => Nat.zero_le _
    exact Nat.le_div_iff_mul_le hD |>.mpr (hle.trans hle2)
  have hconst_term : ∀ i : Fin n,
      ∃ c : ℝ, i ∉ A → ∀ b : Bool,
        innerPolyOn S (if b then φ₁ else φ₀) (MvPolynomial.monomial (mi i) (1 : ℝ)) = c := by
    intro i
    refine ⟨innerPolyOn S φ₀ (MvPolynomial.monomial (mi i) (1 : ℝ)), fun hiA b => ?_⟩
    have hlt : (mi i).sum (fun _ k => k) < D := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiA
      exact hiA
    have hdeg : (MvPolynomial.monomial (mi i) (1 : ℝ)).totalDegree < D := by
      rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]; exact hlt
    cases b
    · rfl
    · exact innerPolyOn_eq_of_sub_orth hsupp₀ hsupp₁ hdiff _ hdeg
  choose constC hconstC using hconst_term
  let linearTerm (i : Fin n) (z : Fin n → Bool) : ℝ :=
    let c0 := innerPolyOn S φ₀ (MvPolynomial.monomial (mi i) (1 : ℝ))
    let c1 := innerPolyOn S φ₁ (MvPolynomial.monomial (mi i) (1 : ℝ))
    ((c0 + c1) / 2) * SherstovApproxDegreeDualCore.walshChi ∅ z +
      ((c0 - c1) / 2) * SherstovApproxDegreeDualCore.walshChi {i} z
  have hlin_eq : ∀ i z,
      innerPolyOn S (if z i then φ₁ else φ₀) (MvPolynomial.monomial (mi i) (1 : ℝ)) =
        linearTerm i z := fun i z => by
    dsimp only [linearTerm]
    by_cases hzi : z i = true <;>
      simp [hzi, SherstovApproxDegreeDualCore.walshChi, SherstovApproxDegreeDualCore.sgn] <;>
      ring
  have hlin_mem : ∀ i, linearTerm i ∈ SherstovApproxDegreeDualCore.polySubmodule n 1 := fun i => by
    dsimp only [linearTerm]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _
        (SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule (by simp))
    · exact Submodule.smul_mem _ _
        (SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule (by simp))
  let globalC : ℝ := ∏ i ∈ Finset.univ \ A, constC i
  have hfinal_eq : evalF (MvPolynomial.monomial m (1 : ℝ)) =
      fun z => globalC * ∏ i ∈ A, linearTerm i z := by
    funext z
    rw [hfac z, ← Finset.prod_sdiff (Finset.subset_univ A)]
    dsimp only [globalC]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => hconstC i (Finset.mem_sdiff.mp hi).2 (z i)
    · refine Finset.prod_congr rfl fun i hi => hlin_eq i z
  rw [hfinal_eq]
  have hprod_mem : ∀ T : Finset (Fin n),
      (fun z => ∏ i ∈ T, linearTerm i z) ∈ SherstovApproxDegreeDualCore.polySubmodule n T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.card_empty]
        have : (fun _ : Fin n → Bool => (1 : ℝ)) = SherstovApproxDegreeDualCore.walshChi ∅ := by
          ext; simp
        rw [this]
        exact SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule le_rfl
    | @insert a T ha ih =>
        have heq : (fun z => ∏ i ∈ insert a T, linearTerm i z) =
            fun z => linearTerm a z * ∏ i ∈ T, linearTerm i z :=
          funext fun z => Finset.prod_insert ha
        rw [heq, Finset.card_insert_of_notMem ha, add_comm]
        exact SherstovApproxDegreeDualCore.mul_mem_polySubmodule (hlin_mem a) ih
  exact SherstovApproxDegreeDualCore.polySubmodule_mono hA_card
    (Submodule.smul_mem _ globalC (hprod_mem A))

/-- Converting a `Bool` dual polynomial `ψ : (Fin n → Bool) → ℝ` orthogonal to `polySubmodule n d`
to `HasOrthGe (Fin n) (d + 1)` on its Boolean `{0, 1}ⁿ` embedding in `ℕⁿ`. -/
def boolToNatVec {n : ℕ} (x : Fin n → Bool) : Fin n → ℕ :=
  fun i => if x i then 1 else 0

/-- Embeds `ψ : (Fin n → Bool) → ℝ` as a finitely supported function on `(Fin n → ℕ) → ℝ`
supported on `{0, 1}ⁿ`. -/
def liftBoolFun {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (v : Fin n → ℕ) : ℝ :=
  if _h : ∀ i, v i ≤ 1 then ψ (fun i => decide (v i = 1)) else 0

/-- Roundtrip identity `liftBoolFun ψ (boolToNatVec x) = ψ x`. -/
@[simp] theorem liftBoolFun_boolToNatVec {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    liftBoolFun ψ (boolToNatVec x) = ψ x := by
  have h1 : ∀ i, boolToNatVec x i ≤ 1 := fun i => by
    dsimp only [boolToNatVec]; cases x i <;> decide
  rw [liftBoolFun, dite_eq_left_iff.mpr fun hn => absurd h1 hn]
  congr 1; funext i; by_cases hxi : x i = true <;> simp [boolToNatVec, hxi]

/-- Boolean `{0, 1}ⁿ` cube inside `Fin n → ℕ`. -/
def boolNatCube (n : ℕ) : Finset (Fin n → ℕ) :=
  boxSet (fun _ : Fin n => 1)

/-- Bijection between `Fin n → Bool` and `boolNatCube n`. -/
theorem sum_boolNatCube {n : ℕ} (f : (Fin n → ℕ) → ℝ) :
    (∑ v ∈ boolNatCube n, f v) = ∑ x : Fin n → Bool, f (boolToNatVec x) := by
  refine (Finset.sum_bij (fun x _ => boolToNatVec x) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro x _
    exact (mem_boxSet _ _).mpr fun i => by dsimp only [boolToNatVec]; cases x i <;> decide
  · intro x₁ _ x₂ _ h
    funext i
    have hi := congrFun h i
    dsimp only [boolToNatVec] at hi
    cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp [h1, h2] at hi ⊢
  · intro v hv
    have hv1 := (mem_boxSet _ _).mp hv
    refine ⟨fun i => decide (v i = 1), Finset.mem_univ _, ?_⟩
    funext i
    have hi := hv1 i
    dsimp only [boolToNatVec]
    have h01 : v i = 0 ∨ v i = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Lifting any polynomial `P : MvPolynomial (Fin n) ℝ` of degree `≤ d` evaluated on `{0, 1}ⁿ`
produces an element of `polySubmodule n d`. -/
theorem mvPolynomial_eval_boolToNatVec_mem_polySubmodule {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    (fun x : Fin n → Bool => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P) ∈
      SherstovApproxDegreeDualCore.polySubmodule n P.totalDegree := by
  classical
  have hvar (i : Fin n) :
      (fun x : Fin n → Bool => ((boolToNatVec x i : ℕ) : ℝ)) ∈
        SherstovApproxDegreeDualCore.polySubmodule n 1 := by
    have heq : (fun x : Fin n → Bool => ((boolToNatVec x i : ℕ) : ℝ)) =
        fun x => (1 / 2 : ℝ) * SherstovApproxDegreeDualCore.walshChi ∅ x +
          (-(1 / 2 : ℝ)) * SherstovApproxDegreeDualCore.walshChi {i} x := by
      funext x
      by_cases hxi : x i = true <;>
        (simp [boolToNatVec, hxi, SherstovApproxDegreeDualCore.walshChi,
          SherstovApproxDegreeDualCore.sgn]; try norm_num)
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule (by simp)))
      (Submodule.smul_mem _ _ (SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule (by simp)))
  have hmon : ∀ m : Fin n →₀ ℕ,
      (fun x : Fin n → Bool => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ))
        (MvPolynomial.monomial m (1 : ℝ))) ∈
        SherstovApproxDegreeDualCore.polySubmodule n (m.sum fun _ k => k) := by
    intro m
    suffices h : ∀ (T : Finset (Fin n)),
        (fun x : Fin n → Bool => ∏ i ∈ T, ((boolToNatVec x i : ℕ) : ℝ) ^ (m i)) ∈
          SherstovApproxDegreeDualCore.polySubmodule n (∑ i ∈ T, m i) by
      have hsub := h Finset.univ
      have heq_s : (∑ i : Fin n, m i) = m.sum fun _ k => k :=
        (Finsupp.sum_fintype m (fun _ k => k) fun _ => rfl).symm
      rw [heq_s] at hsub
      convert hsub using 1
      funext x
      rw [eval_monomial_one_fintype]
    intro T
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty]
        have heq1 : (fun _ : Fin n → Bool => (1 : ℝ)) = SherstovApproxDegreeDualCore.walshChi ∅ := by
          ext; simp
        rw [heq1]
        exact SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule le_rfl
    | @insert a T ha ih =>
        have heq : (fun x : Fin n → Bool => ∏ i ∈ insert a T, ((boolToNatVec x i : ℕ) : ℝ) ^ (m i)) =
            fun x => ((boolToNatVec x a : ℕ) : ℝ) ^ (m a) * ∏ i ∈ T, ((boolToNatVec x i : ℕ) : ℝ) ^ (m i) :=
          funext fun x => Finset.prod_insert ha
        rw [heq, Finset.sum_insert ha]
        have hpow : ∀ k : ℕ, (fun x : Fin n → Bool => ((boolToNatVec x a : ℕ) : ℝ) ^ k) ∈
            SherstovApproxDegreeDualCore.polySubmodule n k := by
          intro k
          induction k with
          | zero =>
              simp only [pow_zero]
              have heq1 : (fun _ : Fin n → Bool => (1 : ℝ)) =
                  SherstovApproxDegreeDualCore.walshChi ∅ := by ext; simp
              rw [heq1]
              exact SherstovApproxDegreeDualCore.walshChi_mem_polySubmodule le_rfl
          | succ k ihk =>
              simp only [pow_succ']
              exact SherstovApproxDegreeDualCore.polySubmodule_mono (by omega)
                (SherstovApproxDegreeDualCore.mul_mem_polySubmodule (hvar a) ihk)
        exact SherstovApproxDegreeDualCore.mul_mem_polySubmodule (hpow (m a)) ih
  have hsum : (fun x : Fin n → Bool => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P) =
      ∑ m ∈ P.support, P.coeff m •
        (fun x : Fin n → Bool => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ))
          (MvPolynomial.monomial m (1 : ℝ))) := by
    funext x
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_monomial_coeff_fintype, Pi.smul_apply, smul_eq_mul, eval_monomial_one_fintype]
  rw [hsum]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hmd : m.sum (fun _ k => k) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum fun _ k => k) hm
  exact SherstovApproxDegreeDualCore.polySubmodule_mono hmd (hmon m)

private theorem eq_sum_walsh_of_mem_polySubmodule {n d : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ SherstovApproxDegreeDualCore.polySubmodule n d) (x : Fin n → Bool) :
    p x = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
      SherstovApproxDegreeDualCore.fourierCoeff p S * SherstovApproxDegreeDualCore.walshChi S x := by
  have hzero := (SherstovApproxDegreeDualCore.mem_polySubmodule_iff_fourier p).mp hp
  rw [SherstovApproxDegreeDualCore.fourier_expansion p x,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤ d)]
  have hrest : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ d),
      SherstovApproxDegreeDualCore.fourierCoeff p S * SherstovApproxDegreeDualCore.walshChi S x) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hzero S (Nat.lt_of_not_le (Finset.mem_filter.mp hS).2), zero_mul]
  rw [hrest, add_zero]

/-- Equivalence of `HasOrthGeOn (boolNatCube n) (d + 1) (liftBoolFun ψ)` with orthogonality
to all Walsh characters of degree `≤ d`. -/
theorem hasOrthGeOn_liftBoolFun_iff {n d : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    HasOrthGeOn (boolNatCube n) (d + 1) (liftBoolFun ψ) ↔
      ∀ S : Finset (Fin n), S.card ≤ d →
        (∑ x : Fin n → Bool, ψ x * SherstovApproxDegreeDualCore.walshChi S x) = 0 := by
  constructor
  · intro h S hS
    let P : MvPolynomial (Fin n) ℝ := ∏ i ∈ S, (1 - 2 * MvPolynomial.X i)
    have hP_deg : P.totalDegree ≤ S.card := by
      classical
      have hgen : ∀ T : Finset (Fin n),
          (∏ i ∈ T, (1 - 2 * MvPolynomial.X i : MvPolynomial (Fin n) ℝ)).totalDegree ≤ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            have hlin : (1 - 2 * MvPolynomial.X a : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
              refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
              rw [show (2 : MvPolynomial (Fin n) ℝ) * MvPolynomial.X a =
                MvPolynomial.C 2 * MvPolynomial.X a from rfl]
              exact (MvPolynomial.totalDegree_mul _ _).trans
                (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
            exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hlin ih |>.trans (by omega))
      exact hgen S
    have h0 := h.2 P (Nat.lt_succ_iff.mpr (hP_deg.trans hS))
    dsimp only [innerPolyOn] at h0
    rw [sum_boolNatCube] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [liftBoolFun_boolToNatVec]
    congr 1
    dsimp only [P, SherstovApproxDegreeDualCore.walshChi]
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hxi : x i = true <;>
      (simp [hxi, boolToNatVec, SherstovApproxDegreeDualCore.sgn]; try norm_num)
  · intro horth
    refine ⟨fun v hv => ?_, fun P hP => ?_⟩
    · by_contra hnot
      have hnot1 : ¬ ∀ i, v i ≤ 1 := fun h => hnot ((mem_boxSet _ _).mpr h)
      exact hv (by simp [liftBoolFun, hnot1])
    · dsimp only [innerPolyOn]
      rw [sum_boolNatCube]
      have hev_mem : (fun x : Fin n → Bool => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P) ∈
          SherstovApproxDegreeDualCore.polySubmodule n d :=
        SherstovApproxDegreeDualCore.polySubmodule_mono (Nat.lt_succ_iff.mp hP)
          (mvPolynomial_eval_boolToNatVec_mem_polySubmodule P)
      let c := SherstovApproxDegreeDualCore.fourierCoeff
        (fun x : Fin n → Bool => MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P)
      have hc : ∀ x : Fin n → Bool,
          MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
              c S * SherstovApproxDegreeDualCore.walshChi S x :=
        eq_sum_walsh_of_mem_polySubmodule hev_mem
      have hcon : ∀ x : Fin n → Bool,
          liftBoolFun ψ (boolToNatVec x) * MvPolynomial.eval (fun i => ((boolToNatVec x i : ℕ) : ℝ)) P =
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
              c S * (ψ x * SherstovApproxDegreeDualCore.walshChi S x) := fun x => by
        rw [liftBoolFun_boolToNatVec, hc x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [Finset.sum_congr rfl fun x _ => hcon x, Finset.sum_comm]
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [← Finset.mul_sum, horth S (Finset.mem_filter.mp hS).2, mul_zero]

/-- Equivalence between `Fin n → ι → ℕ` and `Fin n × ι → ℕ` for uncurrying tensor coordinates. -/
def prodDomEquiv (n : ℕ) (ι : Type*) : (Fin n → ι → ℕ) ≃ (Fin n × ι → ℕ) where
  toFun X p := X p.1 p.2
  invFun x i j := x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corollary 2.3 (dual composition): if `orth(φ₁ - φ₀) ≥ D` (`D ≥ 1`) and `orth(ψ) ≥ d`, then
`∑_{z ∈ {0, 1}ⁿ} ψ(z) ⊗ᵢ φ_{zᵢ}` has orthogonal content at least `d * D`. -/
theorem hasOrthGe_dualComposition {n d D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ℕ)} {φ₀ φ₁ : (ι → ℕ) → ℝ} (hD : 1 ≤ D)
    (hsupp₀ : ∀ x, φ₀ x ≠ 0 → x ∈ S) (hsupp₁ : ∀ x, φ₁ x ≠ 0 → x ∈ S)
    (hdiff : HasOrthGeOn S D (fun x => φ₁ x - φ₀ x))
    (ψ : (Fin n → Bool) → ℝ)
    (hψ : HasOrthGeOn (boolNatCube n) d (liftBoolFun ψ)) :
    HasOrthGeOn ((Fintype.piFinset fun _ : Fin n => S).map (prodDomEquiv n ι).toEmbedding)
      (d * D)
      (fun x : Fin n × ι → ℕ =>
        ∑ z : Fin n → Bool, ψ z * ∏ i : Fin n, if z i then φ₁ (fun j => x (i, j)) else φ₀ (fun j => x (i, j))) := by
  classical
  let Sprod : Finset (Fin n × ι → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => S).map (prodDomEquiv n ι).toEmbedding
  refine ⟨fun x hx => ?_, fun P hP => ?_⟩
  · have hmemX : (fun i j => x (i, j)) ∈ Fintype.piFinset fun _ : Fin n => S := by
      by_contra hnot
      simp only [Fintype.mem_piFinset, not_forall] at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hz0 : ∀ z : Fin n → Bool,
          (∏ i : Fin n, if z i then φ₁ (fun j => x (i, j)) else φ₀ (fun j => x (i, j))) = 0 :=
        fun z => Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
          cases z i₀
          · exact by_contra fun hne => hi₀ (hsupp₀ _ hne)
          · exact by_contra fun hne => hi₀ (hsupp₁ _ hne)
      exact hx (Finset.sum_eq_zero fun z _ => by rw [hz0 z, mul_zero])
    exact Finset.mem_map.mpr ⟨_, hmemX, rfl⟩
  · dsimp only [innerPolyOn, Sprod]
    have hemb : ∀ X : Fin n → ι → ℕ,
        ((prodDomEquiv n ι).toEmbedding X) = prodDomEquiv n ι X := fun _ => rfl
    rw [Finset.sum_map]
    simp_rw [hemb]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hP
    · have hlt_d : P.totalDegree / D ≤ d - 1 := by
        have hlt : P.totalDegree / D < d := (Nat.div_lt_iff_lt_mul hD).mpr (by simpa [mul_comm] using hP)
        omega
      let q : (Fin n → Bool) → ℝ := fun z =>
        ∑ X ∈ Fintype.piFinset fun _ : Fin n => S,
          (∏ i : Fin n, if z i then φ₁ (X i) else φ₀ (X i)) *
            MvPolynomial.eval (fun p => ((X p.1 p.2 : ℕ) : ℝ)) P
      have hq_mem : q ∈ SherstovApproxDegreeDualCore.polySubmodule n (d - 1) :=
        SherstovApproxDegreeDualCore.polySubmodule_mono hlt_d
          (tensor_expect_mem_polySubmodule hD hsupp₀ hsupp₁ hdiff P)
      let c := SherstovApproxDegreeDualCore.fourierCoeff q
      have hc : ∀ z : Fin n → Bool,
          q z = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d - 1),
            c T * SherstovApproxDegreeDualCore.walshChi T z :=
        eq_sum_walsh_of_mem_polySubmodule hq_mem
      have hψ_d : HasOrthGeOn (boolNatCube n) ((d - 1) + 1) (liftBoolFun ψ) := by
        convert hψ using 2; omega
      have hwalsh := (hasOrthGeOn_liftBoolFun_iff ψ).mp hψ_d
      have hswap : (∑ X ∈ Fintype.piFinset fun _ : Fin n => S,
            (∑ z : Fin n → Bool, ψ z * ∏ i : Fin n, if z i then φ₁ (X i) else φ₀ (X i)) *
              MvPolynomial.eval (fun p => ((prodDomEquiv n ι X p : ℕ) : ℝ)) P) =
          ∑ z : Fin n → Bool, ψ z * q z := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        have hpx : (fun p : Fin n × ι => ((prodDomEquiv n ι X p : ℕ) : ℝ)) =
            fun p : Fin n × ι => ((X p.1 p.2 : ℕ) : ℝ) := rfl
        rw [hpx]; ring
      have hev_prod : ∀ X : Fin n → ι → ℕ,
          (∑ z : Fin n → Bool, ψ z * ∏ i : Fin n,
            if z i = true then φ₁ (fun j => prodDomEquiv n ι X (i, j))
            else φ₀ (fun j => prodDomEquiv n ι X (i, j))) *
            MvPolynomial.eval (fun p => ((prodDomEquiv n ι X p : ℕ) : ℝ)) P =
          (∑ z : Fin n → Bool, ψ z * ∏ i : Fin n, if z i then φ₁ (X i) else φ₀ (X i)) *
            MvPolynomial.eval (fun p => ((prodDomEquiv n ι X p : ℕ) : ℝ)) P := fun _ => rfl
      rw [Finset.sum_congr rfl fun X _ => hev_prod X, hswap]
      have hq_exp : ∀ z : Fin n → Bool,
          ψ z * q z = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d - 1),
            c T * (ψ z * SherstovApproxDegreeDualCore.walshChi T z) := fun z => by
        rw [hc z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring
      rw [Finset.sum_congr rfl fun z _ => hq_exp z, Finset.sum_comm]
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [← Finset.mul_sum, hwalsh T (Finset.mem_filter.mp hT).2, mul_zero]

/-! ## Section 2: Smooth-Tail Dual Polynomials for `OR` (Lemma B.2 & Theorem 3.3) -/

/-- Univariate polynomial reduction for `MvPolynomial (Fin 1) ℝ`: sends a `1`-variable
multivariate polynomial to the corresponding `Polynomial ℝ` in `X`. -/
noncomputable def mv1ToPoly (P : MvPolynomial (Fin 1) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) P

private theorem mv1ToPoly_eval (P : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (mv1ToPoly P).eval t = MvPolynomial.eval (fun _ : Fin 1 => t) P := by
  dsimp only [mv1ToPoly]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem mv1ToPoly_natDegree_le (P : MvPolynomial (Fin 1) ℝ) :
    (mv1ToPoly P).natDegree ≤ P.totalDegree := by
  classical
  have hterm : ∀ m ∈ P.support,
      (mv1ToPoly (MvPolynomial.monomial m (P.coeff m))).natDegree ≤ P.totalDegree := fun m hm => by
    have heq : mv1ToPoly (MvPolynomial.monomial m (P.coeff m)) =
        Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) := by
      dsimp only [mv1ToPoly]
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp)]
      simp
    rw [heq]
    have hdeg1 : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree ≤ m 0 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hdeg2 : m 0 ≤ m.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
    have hdeg3 : m.sum (fun _ k => k) ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun m : Fin 1 →₀ ℕ => m.sum fun _ k => k) hm
    omega
  have hsum_eq : mv1ToPoly P = ∑ m ∈ P.support, mv1ToPoly (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum (MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 => Polynomial.X)) _ _
  rw [hsum_eq]
  have hgen : ∀ s : Finset (Fin 1 →₀ ℕ),
      (∀ m ∈ s, (mv1ToPoly (MvPolynomial.monomial m (P.coeff m))).natDegree ≤ P.totalDegree) →
      (∑ m ∈ s, mv1ToPoly (MvPolynomial.monomial m (P.coeff m))).natDegree ≤ P.totalDegree := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
        rw [Finset.sum_insert hm]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (hs m (Finset.mem_insert_self _ _)) (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm')))
  exact hgen P.support hterm

/-- Lifting univariate orthogonal content `∀ P : Polynomial ℝ, P.natDegree < d → ∑ ψ(t) P(t) = 0`
to `HasOrthGeOn (boxSet fun _ : Fin 1 => N) d (fun v => ψ (v 0))`. -/
theorem hasOrthGeOn_fin1_of_poly1D {N d : ℕ} {ψ : ℕ → ℝ}
    (hsupp : ∀ t, ψ t ≠ 0 → t ≤ N)
    (horth : ∀ P : Polynomial ℝ, P.natDegree < d →
      (∑ t ∈ Finset.range (N + 1), ψ t * P.eval (t : ℝ)) = 0) :
    HasOrthGeOn (boxSet (fun _ : Fin 1 => N)) d (fun v : Fin 1 → ℕ => ψ (v 0)) := by
  refine ⟨fun v hv => (mem_boxSet _ _).mpr fun i => by fin_cases i; exact hsupp _ hv, fun P hP => ?_⟩
  dsimp only [innerPolyOn]
  have hbij : (∑ v ∈ boxSet (fun _ : Fin 1 => N),
        ψ (v 0) * MvPolynomial.eval (fun i : Fin 1 => ((v i : ℕ) : ℝ)) P) =
      ∑ t ∈ Finset.range (N + 1), ψ t * (mv1ToPoly P).eval (t : ℝ) := by
    refine (Finset.sum_bij (fun t _ => (fun _ : Fin 1 => t)) ?_ ?_ ?_ ?_).symm
    · intro t ht; exact (mem_boxSet _ _).mpr fun _ => Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    · intro a _ b _ hab; exact congrFun hab 0
    · intro v hv; refine ⟨v 0, Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_boxSet _ _).mp hv 0)), ?_⟩
      funext i; fin_cases i; rfl
    · intro t _; rw [mv1ToPoly_eval]
  rw [hbij]
  exact horth (mv1ToPoly P) (lt_of_le_of_lt (mv1ToPoly_natDegree_le P) hP)

/-- Recovering univariate polynomial orthogonality on `Finset.range (N + 1)` from
`HasOrthGeOn (boxSet fun _ : Fin 1 => N) d (fun v => ψ (v 0))`. -/
theorem poly1D_orth_of_fin1 {N d : ℕ} {ψ : ℕ → ℝ}
    (h : HasOrthGeOn (boxSet (fun _ : Fin 1 => N)) d (fun v : Fin 1 → ℕ => ψ (v 0)))
    (P : Polynomial ℝ) (hP : P.natDegree < d) :
    (∑ t ∈ Finset.range (N + 1), ψ t * P.eval (t : ℝ)) = 0 := by
  let Q : MvPolynomial (Fin 1) ℝ :=
    ∑ k ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff k) * (MvPolynomial.X 0) ^ k
  have hQ_deg : Q.totalDegree < d := by
    have hsum_deg : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ P.natDegree) →
        (∑ k ∈ s, MvPolynomial.C (P.coeff k) * (MvPolynomial.X (0 : Fin 1)) ^ k).totalDegree ≤ P.natDegree := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
          rw [Finset.sum_insert hk]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ?_ (ih fun k' hk' => hs k' (Finset.mem_insert_of_mem hk')))
          have h1 : (MvPolynomial.C (P.coeff k) * (MvPolynomial.X (0 : Fin 1)) ^ k).totalDegree ≤ k :=
            (MvPolynomial.totalDegree_mul _ _).trans (by
              rw [MvPolynomial.totalDegree_C, zero_add]
              exact (MvPolynomial.totalDegree_pow (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) k).trans
                (by rw [MvPolynomial.totalDegree_X]; simp))
          exact h1.trans (hs k (Finset.mem_insert_self _ _))
    exact lt_of_le_of_lt (hsum_deg _ fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hP
  have hQ_eval : ∀ t : ℕ, MvPolynomial.eval (fun _ : Fin 1 => (t : ℝ)) Q = P.eval (t : ℝ) := fun t => by
    dsimp only [Q]; simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
    rw [Polynomial.eval_eq_sum_range]
  have hbij : (∑ t ∈ Finset.range (N + 1), ψ t * P.eval (t : ℝ)) =
      innerPolyOn (boxSet (fun _ : Fin 1 => N)) (fun v : Fin 1 → ℕ => ψ (v 0)) Q := by
    refine Finset.sum_bij (fun t _ => fun _ : Fin 1 => t)
      (fun t ht => (mem_boxSet _ _).mpr fun _ => Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      (fun a _ b _ hab => congrFun hab 0)
      (fun v hv => ⟨v 0, Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_boxSet _ _).mp hv 0)),
        funext fun i => by fin_cases i; rfl⟩)
      fun t _ => by rw [hQ_eval t]
  rw [hbij]; exact h.2 Q hQ_deg

/-- Lifting univariate rational orthogonal content on `Finset.range (N + 1)` to `Polynomial ℝ`. -/
theorem poly1D_orth_of_rat {N d : ℕ} {w : ℕ → ℚ}
    (horthQ : ∀ Q : Polynomial ℚ, Q.degree < (d : WithBot ℕ) →
      (∑ t ∈ Finset.range (N + 1), w t * Q.eval (t : ℚ)) = 0)
    (P : Polynomial ℝ) (hP : P.natDegree < d) :
    (∑ t ∈ Finset.range (N + 1), (w t : ℝ) * P.eval (t : ℝ)) = 0 := by
  have hmono : ∀ k : ℕ, k < d → (∑ t ∈ Finset.range (N + 1), (w t : ℝ) * (t : ℝ) ^ k) = 0 := fun k hk => by
    have hq := horthQ (Polynomial.X ^ k) (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk)
    have hev : ∀ t : ℕ, (Polynomial.X ^ k : Polynomial ℚ).eval (t : ℚ) = (t : ℚ) ^ k := fun _ => by simp
    simp_rw [hev] at hq
    have hcast : (∑ t ∈ Finset.range (N + 1), (w t : ℝ) * (t : ℝ) ^ k) =
        ((∑ t ∈ Finset.range (N + 1), w t * (t : ℚ) ^ k : ℚ) : ℝ) := by push_cast; rfl
    rw [hcast, hq, Rat.cast_zero]
  have hcon : ∀ t ∈ Finset.range (N + 1),
      (w t : ℝ) * P.eval (t : ℝ) =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((w t : ℝ) * (t : ℝ) ^ k) := fun t _ => by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl hcon, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.mul_sum, hmono k (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hP), mul_zero]

private theorem sum_one_div_sq_le_two (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, (1 : ℚ) / (i : ℚ) ^ 2) ≤ 2 := by
  have haux : ∀ k : ℕ, 1 ≤ k → (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / (i : ℚ) ^ 2) ≤ 2 - 1 / (k : ℚ) := by
    intro k hk; induction k with
    | zero => omega
    | succ r ih =>
        rcases eq_or_lt_of_le hk with hr0 | hr1
        · rw [show r = 0 by omega, Finset.Icc_self]; norm_num
        · have hmem : r + 1 ∉ Finset.Icc 1 r := by simp
          have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert hmem]
          have hpr : (0 : ℚ) < r := by exact_mod_cast (by omega : 1 ≤ r)
          have hih := ih (by omega)
          have hstep : 2 - 1 / (r : ℚ) + 1 / ((r + 1 : ℕ) : ℚ) ^ 2 ≤ 2 - 1 / ((r + 1 : ℕ) : ℚ) := by
            push_cast; rw [← sub_nonneg]
            have heq : (2 - 1 / ((r : ℚ) + 1)) - (2 - 1 / (r : ℚ) + 1 / ((r : ℚ) + 1) ^ 2) =
                1 / ((r : ℚ) * ((r : ℚ) + 1) ^ 2) := by field_simp; ring
            rw [heq]; positivity
          linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · linarith [haux m hm, show (0 : ℚ) ≤ 1 / (m : ℚ) by positivity]

private theorem sum_one_div_sq_real_le_two (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    (∑ i ∈ s, (1 : ℝ) / (i : ℝ) ^ 2) ≤ 2 := by
  classical
  let M := s.sup id
  have hsub : s ⊆ Finset.Icc 1 M := fun i hi => Finset.mem_Icc.mpr ⟨hs i hi, Finset.le_sup (f := id) hi⟩
  have h1 : (∑ i ∈ s, (1 : ℝ) / (i : ℝ) ^ 2) ≤ ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2) =
      ((∑ i ∈ Finset.Icc 1 M, (1 : ℚ) / (i : ℚ) ^ 2 : ℚ) : ℝ) := by push_cast; rfl
  rw [h2] at h1; exact h1.trans (by exact_mod_cast sum_one_div_sq_le_two M)

private theorem one_sub_prod_ge_of_le_one {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have hx0 := ha0 x (Finset.mem_insert_self x s)
      have hx1 := ha1 x (Finset.mem_insert_self x s)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
      have hih := ih hs0 fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
      have hmul := mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1)
      nlinarith [mul_nonneg hx0 (Finset.sum_nonneg hs0)]

private theorem telescoping_sq_prod_le {d : ℕ} (hd : 1 ≤ d) :
    (∏ i ∈ Finset.Icc 2 d, ((i : ℚ) ^ 2 / ((i : ℚ) ^ 2 - 1))) ≤ 2 := by
  have hexact : ∀ m : ℕ, 1 ≤ m →
      (∏ i ∈ Finset.Icc 2 m, ((i : ℚ) ^ 2 / ((i : ℚ) ^ 2 - 1))) = 2 * (m : ℚ) / ((m : ℚ) + 1) := by
    intro m hm; induction m with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le hm with hk0 | hk1
        · rw [show k = 0 by omega, show Finset.Icc 2 (0 + 1) = ∅ by decide, Finset.prod_empty]; norm_num
        · have hmem : k + 1 ∉ Finset.Icc 2 k := by simp only [Finset.mem_Icc]; omega
          have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert hmem, ih (by omega)]
          have hpk : (1 : ℚ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          have hden : (((k + 1 : ℕ) : ℚ) ^ 2 - 1) = (k : ℚ) * ((k : ℚ) + 2) := by push_cast; ring
          rw [hden, Nat.cast_add, Nat.cast_one]
          field_simp [show (k : ℚ) ≠ 0 by positivity, show (k : ℚ) + 1 ≠ 0 by positivity,
            show (k : ℚ) + 2 ≠ 0 by positivity]
          ring
  rw [hexact d hd, div_le_iff₀ (by positivity)]
  linarith [show (0 : ℚ) ≤ d by positivity]

private theorem prod_Icc_succ_shift (b a : ℕ) :
    b.factorial * (∏ i ∈ Finset.Icc 1 a, (b + i)) = (b + a).factorial := by
  induction a with
  | zero => simp
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp), mul_left_comm, ih,
        show b + (k + 1) = (b + k) + 1 by omega, Nat.factorial_succ]

private theorem factorial_nat_splits {d m : ℕ} (hmd : m ≤ d) :
    (∏ r ∈ Finset.range m, (d - r)) * (d - m).factorial = d.factorial ∧
    (∏ r ∈ Finset.range m, (d + m - r)) * d.factorial = (d + m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · rw [Finset.prod_range_succ, mul_assoc]
        have heq : d - k = (d - (k + 1)) + 1 := by omega
        have hfac : (d - k) * (d - (k + 1)).factorial = (d - k).factorial := by
          rw [heq, Nat.factorial_succ]
        rw [hfac, h1]
      · rw [Finset.prod_range_succ', show d + (k + 1) - 0 = d + k + 1 by omega]
        have hshift : (∏ x ∈ Finset.range k, (d + (k + 1) - (x + 1))) =
            ∏ x ∈ Finset.range k, (d + k - x) := Finset.prod_congr rfl fun x _ => by omega
        rw [hshift, mul_right_comm, h2, show d + (k + 1) = (d + k) + 1 by omega, Nat.factorial_succ]
        ring

private theorem prod_sq_div_sub_eq_factorials {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    (∏ i ∈ (Finset.Icc 1 d).erase m, (i : ℚ) ^ 2 / |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
      2 * ((d.factorial : ℚ) * (d.factorial : ℚ)) /
        (((d - m).factorial : ℚ) * ((d + m).factorial : ℚ)) := by
  let S := (Finset.Icc 1 d).erase m
  let S₁ := Finset.Icc 1 (m - 1)
  let S₂ := Finset.Icc (m + 1) d
  have hunion : S = S₁ ∪ S₂ := by
    ext i; simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase]; omega
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 => by
    rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩; rcases Finset.mem_Icc.mp hi2 with ⟨h2, _⟩; omega
  have hnum_prod : (∏ i ∈ S, (i : ℚ)) = (d.factorial : ℚ) / (m : ℚ) := by
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hmul : (m : ℚ) * (∏ i ∈ S, (i : ℚ)) = (d.factorial : ℚ) := by
      dsimp only [S]
      rw [Finset.mul_prod_erase (Finset.Icc 1 d) (fun i => (i : ℚ)) (Finset.mem_Icc.mpr ⟨hm1, hmd⟩)]
      have hnat : (∏ i ∈ Finset.Icc 1 d, i) = d.factorial := by simpa using prod_Icc_succ_shift 0 d
      rw [← Nat.cast_prod, hnat]
    exact eq_div_of_mul_eq hm_ne (by rw [mul_comm]; exact hmul)
  have hden1 : (∏ i ∈ S₁, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
      ((m - 1).factorial : ℚ) * ((2 * m - 1).factorial : ℚ) / (m.factorial : ℚ) := by
    have hpos : ∀ i ∈ S₁, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2| =
        ((m - i : ℕ) : ℚ) * ((m + i : ℕ) : ℚ) := fun i hi => by
      have him : i ≤ m := by rcases Finset.mem_Icc.mp hi with ⟨_, h⟩; omega
      have hsq : (0 : ℚ) ≤ (m : ℚ) ^ 2 - (i : ℚ) ^ 2 := by
        have hle : (i : ℚ) ≤ m := by exact_mod_cast him
        nlinarith [show (0 : ℚ) ≤ i by positivity]
      rw [abs_of_nonneg hsq, Nat.cast_sub him]; push_cast; ring
    have hrev : (∏ i ∈ S₁, ((m - i : ℕ) : ℚ)) = ((m - 1).factorial : ℚ) := by
      have hnat : (∏ i ∈ Finset.Icc 1 (m - 1), i) = (m - 1).factorial := by
        simpa using prod_Icc_succ_shift 0 (m - 1)
      have hbij : (∏ i ∈ Finset.Icc 1 (m - 1), ((m - i : ℕ) : ℚ)) =
          ∏ j ∈ Finset.Icc 1 (m - 1), (j : ℚ) := by
        refine Finset.prod_bij (fun i _ => m - i)
          (fun i hi => by
            rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hi) with ⟨hi1, him⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb hab => by
            rcases Finset.mem_Icc.mp (Finset.mem_coe.mp ha) with ⟨_, ha'⟩
            rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hb) with ⟨_, hb'⟩; omega)
          (fun j hj => by
            rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hj) with ⟨hj1, hjm⟩
            exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun _ _ => rfl
      change (∏ i ∈ Finset.Icc 1 (m - 1), ((m - i : ℕ) : ℚ)) = ((m - 1).factorial : ℚ)
      rw [hbij, ← Nat.cast_prod, hnat]
    have hp := prod_Icc_succ_shift m (m - 1)
    rw [show m + (m - 1) = 2 * m - 1 by omega] at hp
    have hp' : (∏ i ∈ S₁, ((m + i : ℕ) : ℚ)) = ((2 * m - 1).factorial : ℚ) / (m.factorial : ℚ) := by
      have hcast : (∏ i ∈ Finset.Icc 1 (m - 1), ((m + i : ℕ) : ℚ)) =
          ((∏ i ∈ Finset.Icc 1 (m - 1), (m + i) : ℕ) : ℚ) := by push_cast; rfl
      refine eq_div_of_mul_eq (by positivity) ?_
      change (∏ i ∈ Finset.Icc 1 (m - 1), ((m + i : ℕ) : ℚ)) * (m.factorial : ℚ) = ((2 * m - 1).factorial : ℚ)
      rw [hcast, mul_comm, ← Nat.cast_mul, hp]
    rw [Finset.prod_congr rfl hpos, Finset.prod_mul_distrib, hrev, hp', mul_div_assoc]
  have hden2 : (∏ i ∈ S₂, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
      ((d - m).factorial : ℚ) * ((d + m).factorial : ℚ) / ((2 * m).factorial : ℚ) := by
    have hbij : (∏ i ∈ S₂, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
        ∏ j ∈ Finset.Icc 1 (d - m), ((j : ℚ) * ((2 * m + j : ℕ) : ℚ)) := by
      change (∏ i ∈ Finset.Icc (m + 1) d, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) = _
      refine Finset.prod_bij (fun i _ => i - m)
        (fun i hi => by
          rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hi) with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab => by
          rcases Finset.mem_Icc.mp (Finset.mem_coe.mp ha) with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hb) with ⟨h2, _⟩; omega)
        (fun j hj => by
          rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hj) with ⟨h1, h2⟩
          exact ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun i hi => by
          rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩
          have hneg : (m : ℚ) ^ 2 - (i : ℚ) ^ 2 ≤ 0 := by
            have : (m : ℚ) ≤ i := by exact_mod_cast (by omega : m ≤ i)
            nlinarith [show (0 : ℚ) ≤ m by positivity]
          rw [abs_of_nonpos hneg, neg_sub, Nat.cast_sub (by omega : m ≤ i)]
          push_cast [show 2 * m + (i - m) = m + i by omega]; ring
    have hp1 : (∏ j ∈ Finset.Icc 1 (d - m), (j : ℚ)) = ((d - m).factorial : ℚ) := by
      have hnat : (∏ j ∈ Finset.Icc 1 (d - m), j) = (d - m).factorial := by
        simpa using prod_Icc_succ_shift 0 (d - m)
      rw [← Nat.cast_prod, hnat]
    have hp2' := prod_Icc_succ_shift (2 * m) (d - m)
    rw [show 2 * m + (d - m) = d + m by omega] at hp2'
    have hp2 : (∏ j ∈ Finset.Icc 1 (d - m), ((2 * m + j : ℕ) : ℚ)) =
        ((d + m).factorial : ℚ) / ((2 * m).factorial : ℚ) := by
      have hcast : (∏ j ∈ Finset.Icc 1 (d - m), ((2 * m + j : ℕ) : ℚ)) =
          ((∏ j ∈ Finset.Icc 1 (d - m), (2 * m + j) : ℕ) : ℚ) := by push_cast; rfl
      refine eq_div_of_mul_eq (by positivity) ?_
      rw [hcast, mul_comm, ← Nat.cast_mul, hp2']
    rw [hbij, Finset.prod_mul_distrib, hp1, hp2, mul_div_assoc]
  have hprod_eq : (∏ i ∈ S, (i : ℚ) ^ 2 / |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
      (∏ i ∈ S, (i : ℚ)) ^ 2 / (∏ i ∈ S, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) := by
    rw [Finset.prod_div_distrib]; congr 1
    simp only [sq]; rw [Finset.prod_mul_distrib]
  rw [hprod_eq, hnum_prod, show (∏ i ∈ S, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) =
      (∏ i ∈ S₁, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|) * ∏ i ∈ S₂, |(m : ℚ) ^ 2 - (i : ℚ) ^ 2| by
    rw [hunion, Finset.prod_union hdisj]]
  rw [hden1, hden2]
  have hm_fac : (m.factorial : ℚ) = (m : ℚ) * ((m - 1).factorial : ℚ) := by
    rw [show (m.factorial : ℚ) = (((m - 1) + 1).factorial : ℚ) by congr 2; omega, Nat.factorial_succ]
    push_cast [show (m - 1 : ℕ) + 1 = m by omega]; rfl
  have h2m_fac : ((2 * m).factorial : ℚ) = 2 * (m : ℚ) * ((2 * m - 1).factorial : ℚ) := by
    rw [show ((2 * m).factorial : ℚ) = (((2 * m - 1) + 1).factorial : ℚ) by congr 2; omega, Nat.factorial_succ]
    push_cast [show (2 * m - 1 : ℕ) + 1 = 2 * m by omega]; ring
  rw [hm_fac, h2m_fac]
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp [hm_ne, show ((m - 1).factorial : ℚ) ≠ 0 by positivity,
    show ((2 * m - 1).factorial : ℚ) ≠ 0 by positivity,
    show ((d - m).factorial : ℚ) ≠ 0 by positivity,
    show ((d + m).factorial : ℚ) ≠ 0 by positivity]

private theorem prod_le_prod_nonneg {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (s : Finset ι) (f g : ι → R) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem factorial_ratio_le_one {d m : ℕ} (hmd : m ≤ d) :
    ((d.factorial : ℚ) * (d.factorial : ℚ)) /
      (((d - m).factorial : ℚ) * ((d + m).factorial : ℚ)) ≤ 1 := by
  obtain ⟨h1, h2⟩ := factorial_nat_splits hmd
  have hnat_le : (∏ r ∈ Finset.range m, (d - r)) ≤ ∏ r ∈ Finset.range m, (d + m - r) :=
    Finset.prod_le_prod fun r _ => by omega
  have hfac_nat : d.factorial * d.factorial ≤ (d - m).factorial * (d + m).factorial := by
    calc d.factorial * d.factorial
        = ((∏ r ∈ Finset.range m, (d - r)) * (d - m).factorial) * d.factorial := by rw [h1]
      _ ≤ ((∏ r ∈ Finset.range m, (d + m - r)) * (d - m).factorial) * d.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnat_le)
      _ = (d - m).factorial * ((∏ r ∈ Finset.range m, (d + m - r)) * d.factorial) := by ring
      _ = (d - m).factorial * (d + m).factorial := by rw [h2]
  rw [div_le_one (by positivity)]
  exact_mod_cast hfac_nat

private theorem factorial_ratio_exp_le {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    ((d.factorial : ℝ) * (d.factorial : ℝ)) /
      (((d - m).factorial : ℝ) * ((d + m).factorial : ℝ)) ≤
      Real.exp (-((m : ℝ) ^ 2) / (2 * (d : ℝ))) := by
  obtain ⟨h1, h2⟩ := factorial_nat_splits hmd
  have h1r : (∏ r ∈ Finset.range m, ((d - r : ℕ) : ℝ)) * ((d - m).factorial : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast h1
  have h2r : (∏ r ∈ Finset.range m, ((d + m - r : ℕ) : ℝ)) * (d.factorial : ℝ) = ((d + m).factorial : ℝ) := by
    exact_mod_cast h2
  have hfac_eq : ((d.factorial : ℝ) * (d.factorial : ℝ)) /
      (((d - m).factorial : ℝ) * ((d + m).factorial : ℝ)) =
      ∏ r ∈ Finset.range m, (((d - r : ℕ) : ℝ) / ((d + m - r : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib]
    rw [show (d.factorial : ℝ) * (d.factorial : ℝ) =
        ((∏ r ∈ Finset.range m, ((d - r : ℕ) : ℝ)) * ((d - m).factorial : ℝ)) * (d.factorial : ℝ) by rw [h1r],
      show ((d - m).factorial : ℝ) * ((d + m).factorial : ℝ) =
        ((d - m).factorial : ℝ) * ((∏ r ∈ Finset.range m, ((d + m - r : ℕ) : ℝ)) * (d.factorial : ℝ)) by rw [h2r]]
    have hpr_ne : (∏ r ∈ Finset.range m, ((d + m - r : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => by
        have := Finset.mem_range.mp hr
        exact Nat.cast_ne_zero.mpr (by omega : d + m - r ≠ 0)
    field_simp [show ((d - m).factorial : ℝ) ≠ 0 by positivity, show (d.factorial : ℝ) ≠ 0 by positivity, hpr_ne]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [hfac_eq]
  have hterm : ∀ r ∈ Finset.range m,
      ((d - r : ℕ) : ℝ) / ((d + m - r : ℕ) : ℝ) ≤ Real.exp (-(m : ℝ) / (2 * (d : ℝ))) := fun r hr => by
    have hrm := Finset.mem_range.mp hr
    have hden_pos : (0 : ℝ) < ((d + m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + m - r)
    have hnum_eq : ((d - r : ℕ) : ℝ) = ((d + m - r : ℕ) : ℝ) - (m : ℝ) := by
      have hc1 : ((d - r : ℕ) : ℝ) = (d : ℝ) - (r : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
      have hc2 : ((d + m - r : ℕ) : ℝ) = (d : ℝ) + (m : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1, hc2]; ring
    have h1eq : ((d - r : ℕ) : ℝ) / ((d + m - r : ℕ) : ℝ) = 1 - (m : ℝ) / ((d + m - r : ℕ) : ℝ) := by
      rw [hnum_eq]; field_simp [ne_of_gt hden_pos]
    have h2le : (m : ℝ) / (2 * (d : ℝ)) ≤ (m : ℝ) / ((d + m - r : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by exact_mod_cast (by omega : d + m - r ≤ 2 * d))
    have h1le : 1 - (m : ℝ) / ((d + m - r : ℕ) : ℝ) ≤ 1 - (m : ℝ) / (2 * (d : ℝ)) := by linarith
    have hexp := Real.add_one_le_exp (-(m : ℝ) / (2 * (d : ℝ)))
    have hnd : -(m : ℝ) / (2 * (d : ℝ)) = -((m : ℝ) / (2 * (d : ℝ))) := neg_div _ _
    calc ((d - r : ℕ) : ℝ) / ((d + m - r : ℕ) : ℝ)
        = 1 - (m : ℝ) / ((d + m - r : ℕ) : ℝ) := h1eq
      _ ≤ 1 - (m : ℝ) / (2 * (d : ℝ)) := h1le
      _ = -(m : ℝ) / (2 * (d : ℝ)) + 1 := by rw [hnd]; ring
      _ ≤ Real.exp (-(m : ℝ) / (2 * (d : ℝ))) := hexp
  calc ∏ r ∈ Finset.range m, (((d - r : ℕ) : ℝ) / ((d + m - r : ℕ) : ℝ))
      ≤ ∏ _r ∈ Finset.range m, Real.exp (-(m : ℝ) / (2 * (d : ℝ))) :=
        prod_le_prod_nonneg (Finset.range m) _ _
          (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hterm
    _ = Real.exp ((m : ℝ) * (-(m : ℝ) / (2 * (d : ℝ)))) := by simp [← Real.exp_nat_mul]
    _ = Real.exp (-((m : ℝ) ^ 2) / (2 * (d : ℝ))) := by congr 1; ring

private theorem exp_neg_le_two_rpow_neg {y x : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-y) ≤ (2 : ℝ) ^ (-x) := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by nlinarith)

private def b2Node (u Δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => u
  | (m + 3) => (m + 1) ^ 2 * Δ

private theorem b2Node_add_two (u Δ : ℕ) {m : ℕ} (hm : 1 ≤ m) : b2Node u Δ (m + 2) = m ^ 2 * Δ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

private theorem b2Node_strictMono {u Δ : ℕ} (hu : 2 ≤ u) (huΔ : u < Δ) : StrictMono (b2Node u Δ) :=
  strictMono_nat_of_lt_succ fun k => by
    rcases k with _ | _ | _ | m
    · show (0 : ℕ) < 1
      exact Nat.zero_lt_one
    · show 1 < u
      omega
    · show u < (0 + 1) ^ 2 * Δ
      simpa using huΔ
    · show (m + 1) ^ 2 * Δ < (m + 1 + 1) ^ 2 * Δ
      exact mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by omega)

private theorem b2Node_parity {u Δ : ℕ} (hu : u % 2 = 0) (hΔ : Δ % 2 = 1) (k : ℕ) :
    b2Node u Δ k % 2 = k % 2 := by
  rcases k with _ | _ | _ | m
  · rfl
  · rfl
  · show u % 2 = 0
    exact hu
  · show ((m + 1) ^ 2 * Δ) % 2 = (m + 3) % 2
    have h1 : ((m + 1) ^ 2 * Δ) % 2 = (m + 1) % 2 := by
      rw [Nat.mul_mod, hΔ, Nat.mul_one, Nat.mod_mod, sq, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> simp [h]
    omega

private def b2Den (u Δ d k : ℕ) : ℚ :=
  ∏ j ∈ (Finset.range (d + 3)).erase k, |(b2Node u Δ k : ℚ) - (b2Node u Δ j : ℚ)|

private theorem b2Den_pos {u Δ : ℕ} (hu : 2 ≤ u) (huΔ : u < Δ) (d k : ℕ) : 0 < b2Den u Δ d k :=
  Finset.prod_pos fun _ hj => abs_pos.mpr <| sub_ne_zero.mpr fun h =>
    (Finset.mem_erase.mp hj).1 ((b2Node_strictMono hu huΔ).injective (Nat.cast_injective h)).symm

private theorem prod_ite_eq_prod_erase (s : Finset ℕ) {a : ℕ} (ha : a ∈ s) (p : ℕ → Prop)
    [DecidablePred p] (hp : ∀ i ∈ s, p i ↔ i = a) (h : ℕ → ℚ) :
    ∏ i ∈ s, (if p i then 1 else h i) = ∏ i ∈ s.erase a, h i := by
  rw [← Finset.mul_prod_erase s (fun i => if p i then 1 else h i) ha, ite_t ((hp a ha).mpr rfl), one_mul]
  exact Finset.prod_congr rfl fun i hi =>
    ite_f fun hpi => (Finset.mem_erase.mp hi).1 ((hp i (Finset.mem_erase.mp hi).2).mp hpi)

private theorem prod_range_add_three (g : ℕ → ℚ) (d : ℕ) :
    ∏ j ∈ Finset.range (d + 3), g j = g 0 * g 1 * g 2 * ∏ i ∈ Finset.Icc 1 d, g (i + 2) := by
  induction d with
  | zero => simp [Finset.prod_range_succ]
  | succ d ih =>
      have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show d + 1 + 3 = (d + 3) + 1 by omega, Finset.prod_range_succ, ih, hsplit,
        Finset.prod_insert (by simp), show d + 1 + 2 = d + 3 by omega]
      ring

private theorem sum_range_add_three (g : ℕ → ℚ) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 3), g j = g 0 + g 1 + g 2 + ∑ i ∈ Finset.Icc 1 d, g (i + 2) := by
  induction d with
  | zero => simp [Finset.sum_range_succ]
  | succ d ih =>
      have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show d + 1 + 3 = (d + 3) + 1 by omega, Finset.sum_range_succ, ih, hsplit,
        Finset.sum_insert (by simp), show d + 1 + 2 = d + 3 by omega]
      ring

private theorem b2Den_split (u Δ d : ℕ) {k : ℕ} (hk : k < d + 3) :
    b2Den u Δ d k =
      (if 0 = k then 1 else |(b2Node u Δ k : ℚ)|) *
      (if 1 = k then 1 else |(b2Node u Δ k : ℚ) - 1|) *
      (if 2 = k then 1 else |(b2Node u Δ k : ℚ) - (u : ℚ)|) *
      ∏ i ∈ Finset.Icc 1 d,
        (if i + 2 = k then 1 else |(b2Node u Δ k : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)|) := by
  have hg0 : |(b2Node u Δ k : ℚ) - (b2Node u Δ 0 : ℚ)| = |(b2Node u Δ k : ℚ)| := by
    show |(b2Node u Δ k : ℚ) - ((0 : ℕ) : ℚ)| = _
    rw [Nat.cast_zero, sub_zero]
  have hg1 : |(b2Node u Δ k : ℚ) - (b2Node u Δ 1 : ℚ)| = |(b2Node u Δ k : ℚ) - 1| := by
    show |(b2Node u Δ k : ℚ) - ((1 : ℕ) : ℚ)| = _
    rw [Nat.cast_one]
  rw [b2Den, ← prod_ite_eq_prod_erase (Finset.range (d + 3)) (Finset.mem_range.mpr hk) (fun j => j = k)
    (fun _ _ => Iff.rfl), prod_range_add_three, hg0, hg1]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i hi => ?_)
  rw [b2Node_add_two u Δ (Finset.mem_Icc.mp hi).1, Nat.cast_mul, Nat.cast_pow]

private theorem b2Den_zero (u Δ d : ℕ) :
    b2Den u Δ d 0 = (u : ℚ) * ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ)) := by
  have hz : ((b2Node u Δ 0 : ℕ) : ℚ) = 0 := Nat.cast_zero
  have hP : ∏ i ∈ Finset.Icc 1 d, (if i + 2 = 0 then (1 : ℚ) else |(0 : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)|) =
      ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ)) :=
    Finset.prod_congr rfl fun i _ => by
      rw [ite_f (show ¬ (i + 2 = 0) by omega), zero_sub, abs_neg,
        abs_of_nonneg (show (0 : ℚ) ≤ (i : ℚ) ^ 2 * (Δ : ℚ) by positivity)]
  rw [b2Den_split u Δ d (by omega), hz, hP, ite_t rfl, ite_f (by decide : ¬ (1 = 0)),
    ite_f (by decide : ¬ (2 = 0)), zero_sub, abs_neg, abs_one, zero_sub, abs_neg, Nat.abs_cast,
    one_mul, one_mul]

private theorem b2Den_one {u Δ : ℕ} (hu : 1 ≤ u) (hΔ : 1 ≤ Δ) (d : ℕ) :
    b2Den u Δ d 1 = ((u : ℚ) - 1) * ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - 1) := by
  have hz : ((b2Node u Δ 1 : ℕ) : ℚ) = 1 := Nat.cast_one
  have huq : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have hΔq : (1 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have hP : ∏ i ∈ Finset.Icc 1 d, (if i + 2 = 1 then (1 : ℚ) else |(1 : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)|) =
      ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - 1) :=
    Finset.prod_congr rfl fun i hi => by
      have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      have h2 : (1 : ℚ) ≤ (i : ℚ) ^ 2 := by nlinarith
      have h1 : (1 : ℚ) ≤ (i : ℚ) ^ 2 * (Δ : ℚ) := by nlinarith
      rw [ite_f (show ¬ (i + 2 = 1) by omega), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [b2Den_split u Δ d (by omega), hz, hP, ite_f (by decide : ¬ (0 = 1)), ite_t rfl,
    ite_f (by decide : ¬ (2 = 1)), abs_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huq),
    one_mul, one_mul]

private theorem b2Den_two {u Δ : ℕ} (hu : 1 ≤ u) (huΔ : u ≤ Δ) (d : ℕ) :
    b2Den u Δ d 2 =
      (u : ℚ) * ((u : ℚ) - 1) * ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)) := by
  have hz : ((b2Node u Δ 2 : ℕ) : ℚ) = (u : ℚ) := rfl
  have huq : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have huΔq : (u : ℚ) ≤ Δ := by exact_mod_cast huΔ
  have hP : ∏ i ∈ Finset.Icc 1 d, (if i + 2 = 2 then (1 : ℚ) else |(u : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)|) =
      ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)) :=
    Finset.prod_congr rfl fun i hi => by
      have hi0 := (Finset.mem_Icc.mp hi).1
      have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast hi0
      have h2 : (1 : ℚ) ≤ (i : ℚ) ^ 2 := by nlinarith
      have h1 : (u : ℚ) ≤ (i : ℚ) ^ 2 * (Δ : ℚ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg Δ : (0 : ℚ) ≤ (Δ : ℚ))]
      rw [ite_f (show ¬ (i + 2 = 2) by omega), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [b2Den_split u Δ d (by omega), hz, hP, ite_f (by decide : ¬ (0 = 2)), ite_f (by decide : ¬ (1 = 2)),
    ite_t rfl, Nat.abs_cast, abs_of_nonneg (sub_nonneg.mpr huq), mul_one]

private theorem b2Den_add_two {u Δ : ℕ} (hu : 1 ≤ u) (huΔ : u ≤ Δ) {d m : ℕ} (hm1 : 1 ≤ m)
    (hmd : m ≤ d) :
    b2Den u Δ d (m + 2) = ((m : ℚ) ^ 2 * (Δ : ℚ)) * ((m : ℚ) ^ 2 * (Δ : ℚ) - 1) *
      ((m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)) *
      ∏ i ∈ (Finset.Icc 1 d).erase m, |(m : ℚ) ^ 2 * (Δ : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)| := by
  have hz : ((b2Node u Δ (m + 2) : ℕ) : ℚ) = (m : ℚ) ^ 2 * (Δ : ℚ) := by
    rw [b2Node_add_two u Δ hm1, Nat.cast_mul, Nat.cast_pow]
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm1
  have huq : (1 : ℚ) ≤ u := by exact_mod_cast hu
  have huΔq : (u : ℚ) ≤ Δ := by exact_mod_cast huΔ
  have hm2 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
  have hS : (u : ℚ) ≤ (m : ℚ) ^ 2 * (Δ : ℚ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm2) (Nat.cast_nonneg Δ : (0 : ℚ) ≤ (Δ : ℚ))]
  rw [b2Den_split u Δ d (by omega), hz,
    prod_ite_eq_prod_erase (Finset.Icc 1 d) (Finset.mem_Icc.mpr ⟨hm1, hmd⟩) (fun i => i + 2 = m + 2)
      (fun i _ => by show i + 2 = m + 2 ↔ i = m; omega),
    ite_f (show ¬ (0 = m + 2) by omega), ite_f (show ¬ (1 = m + 2) by omega),
    ite_f (show ¬ (2 = m + 2) by omega),
    abs_of_nonneg (show (0 : ℚ) ≤ (m : ℚ) ^ 2 * (Δ : ℚ) by positivity),
    abs_of_nonneg (show (0 : ℚ) ≤ (m : ℚ) ^ 2 * (Δ : ℚ) - 1 by linarith),
    abs_of_nonneg (sub_nonneg.mpr hS)]

private theorem b2_prod_pos (Δ d : ℕ) (hΔ : 1 ≤ Δ) :
    0 < ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ)) :=
  Finset.prod_pos fun i hi => by
    have hi1 : (0 : ℚ) < i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hΔq : (0 : ℚ) < Δ := by exact_mod_cast hΔ
    exact mul_pos (pow_pos hi1 2) hΔq

private theorem b2_ratio_one_aux {u Δ P0 P1 : ℚ} (huq : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) (hP0 : 0 < P0)
    (hP1 : 0 < P1) (hP : (Δ - 2) * P0 ≤ Δ * P1) : u * P0 / ((u - 1) * P1) ≤ Δ / (Δ - 4) := by
  obtain rfl : Δ = 2 * u - 1 := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [div_le_div_iff₀ (mul_pos hu1 hP1) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hP hu1.le, hP0]

private theorem b2_ratio_two_aux {u Δ P0 P2 : ℚ} (huq : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) (hP2 : 0 < P2)
    (hr : P0 / P2 ≤ 2 * Δ / (Δ - u)) : u * P0 / (u * (u - 1) * P2) ≤ 8 * Δ / (Δ - 1) ^ 2 := by
  obtain rfl : Δ = 2 * u - 1 := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [div_le_div_iff₀ hP2 (by linarith)] at hr
  rw [div_le_div_iff₀ (mul_pos (mul_pos hu0 hu1) hP2) (pow_pos (by linarith) 2)]
  nlinarith [mul_le_mul_of_nonneg_left hr
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 4) hu0.le) hu1.le)]

private theorem b2_ratio_tail_aux {u S A B C : ℚ} (hS : S ≠ 0) (h1 : S - 1 ≠ 0) (h2 : S - u ≠ 0)
    (hB : B ≠ 0) (hAB : A = C * B) :
    u * (S * A) / (S * (S - 1) * (S - u) * B) = u / ((S - 1) * (S - u)) * C := by
  rw [hAB, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hS h1) h2) hB) (mul_ne_zero h1 h2)]
  ring

private theorem b2_head_le {u Δ m : ℚ} (huq : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) (hm : 1 ≤ m) :
    u / ((m ^ 2 * Δ - 1) * (m ^ 2 * Δ - u)) ≤ (Δ + 1) / (m ^ 4 * (Δ - 1) ^ 2) := by
  obtain rfl : Δ = 2 * u - 1 := by linarith
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hu0 : 0 ≤ u := by linarith
  have h1 : m ^ 2 * (2 * u - 2) ≤ m ^ 2 * (2 * u - 1) - 1 := by nlinarith
  have h2 : m ^ 2 * (u - 1) ≤ m ^ 2 * (2 * u - 1) - u := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hm2)]
  have h3 : 0 < m ^ 2 * (2 * u - 2) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < m ^ 2 * (u - 1) := mul_pos (by linarith) (by linarith)
  have hXY : m ^ 2 * (2 * u - 2) * (m ^ 2 * (u - 1)) ≤
      (m ^ 2 * (2 * u - 1) - 1) * (m ^ 2 * (2 * u - 1) - u) :=
    mul_le_mul h1 h2 h4.le (le_trans h3.le h1)
  have hne : m ^ 4 * (2 * u - 1 - 1) ^ 2 ≠ 0 :=
    (mul_pos (pow_pos (by linarith) 4) (pow_pos (by linarith) 2)).ne'
  calc u / ((m ^ 2 * (2 * u - 1) - 1) * (m ^ 2 * (2 * u - 1) - u))
      ≤ u / (m ^ 2 * (2 * u - 2) * (m ^ 2 * (u - 1))) :=
        div_le_div_of_nonneg_left hu0 (mul_pos h3 h4) hXY
    _ = (2 * u - 1 + 1) / (m ^ 4 * (2 * u - 1 - 1) ^ 2) := by
        rw [div_eq_div_iff (mul_pos h3 h4).ne' hne]; ring

private theorem b2_ratio_one {u Δ : ℕ} (hu : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) (d : ℕ) :
    b2Den u Δ d 0 / b2Den u Δ d 1 ≤ (Δ : ℚ) / ((Δ : ℚ) - 4) := by
  have hΔq : (19 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℚ) < Δ := by linarith
  have huq : 2 * (u : ℚ) = (Δ : ℚ) + 1 := by exact_mod_cast hu
  have hP0 := b2_prod_pos Δ d (by omega)
  have hterm : ∀ i ∈ Finset.Icc 1 d, (19 : ℚ) ≤ (i : ℚ) ^ 2 * (Δ : ℚ) := fun i hi => by
    have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have h2 : (1 : ℚ) ≤ (i : ℚ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hΔ0.le]
  have hP1 : 0 < ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - 1) :=
    Finset.prod_pos fun i hi => by linarith [hterm i hi]
  have hfac : ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - 1) =
      (∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ))) *
        ∏ i ∈ Finset.Icc 1 d, (1 - 1 / ((i : ℚ) ^ 2 * (Δ : ℚ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : (i : ℚ) ^ 2 * (Δ : ℚ) ≠ 0 := (lt_of_lt_of_le (by norm_num) (hterm i hi)).ne'
    rw [mul_sub, mul_one, mul_one_div, div_self hne]
  have hΔS : (Δ : ℚ) * ∑ i ∈ Finset.Icc 1 d, (1 : ℚ) / ((i : ℚ) ^ 2 * (Δ : ℚ)) ≤ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (sum_one_div_sq_le_two d)
    have hi1 : (0 : ℚ) < i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    rw [mul_one_div, div_eq_div_iff (mul_pos (pow_pos hi1 2) hΔ0).ne' (pow_pos hi1 2).ne']
    ring
  have hpg : 1 - ∑ i ∈ Finset.Icc 1 d, (1 : ℚ) / ((i : ℚ) ^ 2 * (Δ : ℚ)) ≤
      ∏ i ∈ Finset.Icc 1 d, (1 - 1 / ((i : ℚ) ^ 2 * (Δ : ℚ))) :=
    one_sub_prod_ge_of_le_one (Finset.Icc 1 d) (fun i => 1 / ((i : ℚ) ^ 2 * (Δ : ℚ)))
      (fun i hi => div_nonneg zero_le_one (by linarith [hterm i hi]))
      (fun i hi => (div_le_one (by linarith [hterm i hi])).mpr (by linarith [hterm i hi]))
  have hΔT : (Δ : ℚ) - 2 ≤ (Δ : ℚ) * ∏ i ∈ Finset.Icc 1 d, (1 - 1 / ((i : ℚ) ^ 2 * (Δ : ℚ))) := by
    nlinarith [mul_le_mul_of_nonneg_left hpg hΔ0.le]
  rw [b2Den_zero, b2Den_one (by omega) (by omega), hfac]
  refine b2_ratio_one_aux huq hΔq hP0 (by rw [← hfac]; exact hP1) ?_
  nlinarith [mul_le_mul_of_nonneg_left hΔT hP0.le]

private theorem b2_ratio_two {u Δ : ℕ} (hu : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) {d : ℕ} (hd : 1 ≤ d) :
    b2Den u Δ d 0 / b2Den u Δ d 2 ≤ 8 * (Δ : ℚ) / ((Δ : ℚ) - 1) ^ 2 := by
  have hΔq : (19 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have huq : 2 * (u : ℚ) = (Δ : ℚ) + 1 := by exact_mod_cast hu
  have huΔ : (u : ℚ) ≤ Δ := by linarith
  have hterm_pos : ∀ i ∈ Finset.Icc 1 d, 0 < (i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ) := fun i hi => by
    have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have h2 : (1 : ℚ) ≤ (i : ℚ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℚ) ≤ (Δ : ℚ))]
  have hP2 : 0 < ∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)) := Finset.prod_pos hterm_pos
  have hr : (∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ))) /
      (∏ i ∈ Finset.Icc 1 d, ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ))) ≤
      2 * (Δ : ℚ) / ((Δ : ℚ) - (u : ℚ)) := by
    rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)]
    have he : (Finset.Icc 1 d).erase 1 = Finset.Icc 2 d := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have htail : ∏ i ∈ Finset.Icc 2 d,
        ((i : ℚ) ^ 2 * (Δ : ℚ) / ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ))) ≤ 2 := by
      refine (prod_le_prod_nonneg (Finset.Icc 2 d) _ (fun i => (i : ℚ) ^ 2 / ((i : ℚ) ^ 2 - 1))
        (fun i hi => ?_) (fun i hi => ?_)).trans (telescoping_sq_prod_le hd)
      · have hi0 := Finset.mem_Icc.mp hi
        have hi' : i ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, hi0.2⟩
        exact div_nonneg (by positivity) (hterm_pos i hi').le
      · have hi0 := Finset.mem_Icc.mp hi
        have hi' : i ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, hi0.2⟩
        have hi2 : (2 : ℚ) ≤ i := by exact_mod_cast hi0.1
        have h4 : (4 : ℚ) ≤ (i : ℚ) ^ 2 := by nlinarith
        show (i : ℚ) ^ 2 * (Δ : ℚ) / ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)) ≤ (i : ℚ) ^ 2 / ((i : ℚ) ^ 2 - 1)
        rw [div_le_div_iff₀ (hterm_pos i hi') (by linarith)]
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (i : ℚ) ^ 2) (sub_nonneg.mpr huΔ)]
    rw [he, Nat.cast_one, one_pow, one_mul]
    calc (Δ : ℚ) / ((Δ : ℚ) - (u : ℚ)) *
          ∏ i ∈ Finset.Icc 2 d, ((i : ℚ) ^ 2 * (Δ : ℚ) / ((i : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)))
        ≤ (Δ : ℚ) / ((Δ : ℚ) - (u : ℚ)) * 2 :=
          mul_le_mul_of_nonneg_left htail (div_nonneg (by linarith) (by linarith))
      _ = 2 * (Δ : ℚ) / ((Δ : ℚ) - (u : ℚ)) := by ring
  rw [b2Den_zero, b2Den_two (by omega) (by omega)]
  exact b2_ratio_two_aux huq hΔq hP2 hr

private theorem b2_ratio_tail {u Δ : ℕ} (hu : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) {d m : ℕ} (hm1 : 1 ≤ m)
    (hmd : m ≤ d) :
    b2Den u Δ d 0 / b2Den u Δ d (m + 2) =
      ((u : ℚ) / (((m : ℚ) ^ 2 * (Δ : ℚ) - 1) * ((m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)))) *
        (2 * ((d.factorial : ℚ) * (d.factorial : ℚ)) /
          (((d - m).factorial : ℚ) * ((d + m).factorial : ℚ))) := by
  have hΔq : (19 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℚ) < Δ := by linarith
  have huq : 2 * (u : ℚ) = (Δ : ℚ) + 1 := by exact_mod_cast hu
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm1
  have hm2 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
  have hS19 : (Δ : ℚ) ≤ (m : ℚ) ^ 2 * (Δ : ℚ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hm2) hΔ0.le]
  have hne : ∀ i ∈ (Finset.Icc 1 d).erase m, (m : ℚ) ^ 2 - (i : ℚ) ^ 2 ≠ 0 := fun i hi =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hi).1
      ((Nat.pow_left_injective two_ne_zero) (by exact_mod_cast h : m ^ 2 = i ^ 2)).symm
  have hAB : ∏ i ∈ (Finset.Icc 1 d).erase m, ((i : ℚ) ^ 2 * (Δ : ℚ)) =
      (∏ i ∈ (Finset.Icc 1 d).erase m, ((i : ℚ) ^ 2 / |(m : ℚ) ^ 2 - (i : ℚ) ^ 2|)) *
        ∏ i ∈ (Finset.Icc 1 d).erase m, |(m : ℚ) ^ 2 * (Δ : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have ha : |(m : ℚ) ^ 2 - (i : ℚ) ^ 2| ≠ 0 := abs_ne_zero.mpr (hne i hi)
    have hcancel : (i : ℚ) ^ 2 = (i : ℚ) ^ 2 / |(m : ℚ) ^ 2 - (i : ℚ) ^ 2| * |(m : ℚ) ^ 2 - (i : ℚ) ^ 2| :=
      (div_eq_iff ha).mp rfl
    rw [← sub_mul, abs_mul, abs_of_pos hΔ0, ← mul_assoc, ← hcancel]
  have hB : ∏ i ∈ (Finset.Icc 1 d).erase m, |(m : ℚ) ^ 2 * (Δ : ℚ) - (i : ℚ) ^ 2 * (Δ : ℚ)| ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => abs_ne_zero.mpr <| by
      rw [← sub_mul]; exact mul_ne_zero (hne i hi) hΔ0.ne'
  rw [b2Den_zero, b2Den_add_two (by omega) (by omega) hm1 hmd, ← prod_sq_div_sub_eq_factorials hm1 hmd,
    ← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨hm1, hmd⟩)]
  have hS0 : (m : ℚ) ^ 2 * (Δ : ℚ) ≠ 0 := (lt_of_lt_of_le hΔ0 hS19).ne'
  have hS1 : (m : ℚ) ^ 2 * (Δ : ℚ) - 1 ≠ 0 := (by linarith : (0 : ℚ) < (m : ℚ) ^ 2 * (Δ : ℚ) - 1).ne'
  have hSu : (m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ) ≠ 0 :=
    (by linarith : (0 : ℚ) < (m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ)).ne'
  exact b2_ratio_tail_aux hS0 hS1 hSu hB hAB

private theorem b2_sum_ratio_le {u Δ : ℕ} (hu : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range (d + 3), b2Den u Δ d 0 / b2Den u Δ d k ≤
      1 + (Δ : ℚ) / ((Δ : ℚ) - 4) + 8 * (Δ : ℚ) / ((Δ : ℚ) - 1) ^ 2 +
        4 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2 := by
  have hΔq : (19 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have huq : 2 * (u : ℚ) = (Δ : ℚ) + 1 := by exact_mod_cast hu
  have hA : (0 : ℚ) ≤ 2 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have htail : ∑ m ∈ Finset.Icc 1 d, b2Den u Δ d 0 / b2Den u Δ d (m + 2) ≤
      4 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2 := by
    calc ∑ m ∈ Finset.Icc 1 d, b2Den u Δ d 0 / b2Den u Δ d (m + 2)
        ≤ ∑ m ∈ Finset.Icc 1 d, (2 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2) * (1 / (m : ℚ) ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp hm
          have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm1
          have hm2 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
          have hm42 : (m : ℚ) ^ 2 ≤ (m : ℚ) ^ 4 := by
            nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (m : ℚ) ^ 2) (sub_nonneg.mpr hm2)]
          have hF : 2 * ((d.factorial : ℚ) * (d.factorial : ℚ)) /
              (((d - m).factorial : ℚ) * ((d + m).factorial : ℚ)) ≤ 2 := by
            rw [mul_div_assoc]
            exact mul_le_of_le_one_right (by norm_num) (factorial_ratio_le_one hmd)
          have hS : (Δ : ℚ) ≤ (m : ℚ) ^ 2 * (Δ : ℚ) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hm2) (by linarith : (0 : ℚ) ≤ (Δ : ℚ))]
          have hh0 : (0 : ℚ) ≤
              (u : ℚ) / (((m : ℚ) ^ 2 * (Δ : ℚ) - 1) * ((m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ))) :=
            div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
          rw [b2_ratio_tail hu hΔ hm1 hmd, mul_one_div, div_div]
          calc (u : ℚ) / (((m : ℚ) ^ 2 * (Δ : ℚ) - 1) * ((m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ))) *
                (2 * ((d.factorial : ℚ) * (d.factorial : ℚ)) /
                  (((d - m).factorial : ℚ) * ((d + m).factorial : ℚ)))
              ≤ (u : ℚ) / (((m : ℚ) ^ 2 * (Δ : ℚ) - 1) * ((m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ))) * 2 :=
                mul_le_mul_of_nonneg_left hF hh0
            _ ≤ ((Δ : ℚ) + 1) / ((m : ℚ) ^ 4 * ((Δ : ℚ) - 1) ^ 2) * 2 :=
                mul_le_mul_of_nonneg_right (b2_head_le huq hΔq hmq) (by norm_num)
            _ ≤ 2 * ((Δ : ℚ) + 1) / (((Δ : ℚ) - 1) ^ 2 * (m : ℚ) ^ 2) := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀
                  (mul_pos (pow_pos (by linarith) 4) (pow_pos (by linarith) 2))
                  (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2))]
                nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * ((Δ : ℚ) + 1))
                  (sq_nonneg ((Δ : ℚ) - 1))) (sub_nonneg.mpr hm42)]
      _ = (2 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2) * ∑ m ∈ Finset.Icc 1 d, (1 : ℚ) / (m : ℚ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_one_div_sq_le_two d) hA
      _ = 4 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2 := by ring
  have hden := b2Den_pos (u := u) (Δ := Δ) (by omega) (by omega) d
  rw [sum_range_add_three, div_self (hden 0).ne']
  linarith [b2_ratio_one hu hΔ d, b2_ratio_two hu hΔ hd, htail]

private theorem b2_tail_ratio_le {u Δ : ℕ} (hu : 2 * u = Δ + 1) (hΔ : 19 ≤ Δ) {d m : ℕ} (hm1 : 1 ≤ m)
    (hmd : m ≤ d) :
    ((b2Den u Δ d 0 / b2Den u Δ d (m + 2) : ℚ) : ℝ) ≤
      (((Δ : ℝ) + 1) / ((m : ℝ) ^ 4 * ((Δ : ℝ) - 1) ^ 2)) *
        (2 * Real.exp (-((m : ℝ) ^ 2) / (2 * (d : ℝ)))) := by
  have hΔq : (19 : ℚ) ≤ Δ := by exact_mod_cast hΔ
  have huq : 2 * (u : ℚ) = (Δ : ℚ) + 1 := by exact_mod_cast hu
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm1
  have hhead : (((u : ℚ) / (((m : ℚ) ^ 2 * (Δ : ℚ) - 1) * ((m : ℚ) ^ 2 * (Δ : ℚ) - (u : ℚ))) : ℚ) : ℝ) ≤
      ((Δ : ℝ) + 1) / ((m : ℝ) ^ 4 * ((Δ : ℝ) - 1) ^ 2) := by
    exact_mod_cast b2_head_le huq hΔq hmq
  have hF : (((2 * ((d.factorial : ℚ) * (d.factorial : ℚ)) /
      (((d - m).factorial : ℚ) * ((d + m).factorial : ℚ)) : ℚ)) : ℝ) ≤
      2 * Real.exp (-((m : ℝ) ^ 2) / (2 * (d : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left (factorial_ratio_exp_le hm1 hmd) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_div_assoc] at h
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using h
  rw [b2_ratio_tail hu hΔ hm1 hmd, Rat.cast_mul]
  exact mul_le_mul hhead hF (Rat.cast_nonneg.mpr (by positivity)) (by positivity)

private def b2Raw (u Δ d t : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (d + 3), if b2Node u Δ k = t then (-1 : ℚ) ^ k / b2Den u Δ d k else 0

private theorem b2Raw_node {u Δ : ℕ} (hmono : StrictMono (b2Node u Δ)) {d k : ℕ} (hk : k < d + 3) :
    b2Raw u Δ d (b2Node u Δ k) = (-1 : ℚ) ^ k / b2Den u Δ d k := by
  rw [b2Raw, Finset.sum_eq_single k, ite_t rfl]
  · intro j _ hj; exact ite_f fun h => hj (hmono.injective h)
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

private theorem b2Raw_off {u Δ d t : ℕ} (ht : ∀ k, k < d + 3 → b2Node u Δ k ≠ t) :
    b2Raw u Δ d t = 0 :=
  Finset.sum_eq_zero fun k hk => ite_f (ht k (Finset.mem_range.mp hk))

private theorem fin_prod_erase_eq_range {n : ℕ} (f : ℕ → ℚ) (i : Fin n) :
    ∏ j ∈ Finset.univ.erase i, f j.val = ∏ j ∈ (Finset.range n).erase i.val, f j := by
  refine Finset.prod_bij (fun j _ => j.val) (fun j hj => ?_) (fun a _ b _ h => Fin.ext h)
    (fun b hb => ?_) (fun _ _ => rfl)
  · exact Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h), Finset.mem_range.mpr j.isLt⟩
  · obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    exact ⟨⟨b, Finset.mem_range.mp hb'⟩,
      Finset.mem_erase.mpr ⟨fun h => hne (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩

private theorem prod_erase_sub_sign {N : ℕ} {s : ℕ → ℚ} (hs : StrictMono s) {k : ℕ} (hk : k < N) :
    ∏ j ∈ (Finset.range N).erase k, (s k - s j) =
      (-1 : ℚ) ^ (N - 1 - k) * ∏ j ∈ (Finset.range N).erase k, |s k - s j| := by
  have hfac : ∀ j ∈ (Finset.range N).erase k,
      s k - s j = (if k < j then (-1 : ℚ) else 1) * |s k - s j| := fun j hj => by
    by_cases hkj : k < j
    · rw [ite_t hkj, abs_of_neg (sub_neg.mpr (hs hkj))]; ring
    · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hkj) (Finset.mem_erase.mp hj).1
      rw [ite_f hkj, abs_of_pos (sub_pos.mpr (hs hjk)), one_mul]
  have hcard : (((Finset.range N).erase k).filter fun j => k < j).card = N - 1 - k := by
    have he : ((Finset.range N).erase k).filter (fun j => k < j) = Finset.Ioo k N := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
    rw [he, Nat.card_Ioo]; omega
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, hcard]

private theorem b2Raw_orth {u Δ : ℕ} (hmono : StrictMono (b2Node u Δ)) {d n : ℕ}
    (hle : ∀ k, k < d + 3 → b2Node u Δ k ≤ n) (Q : Polynomial ℚ)
    (hQ : Q.degree < ((d + 2 : ℕ) : WithBot ℕ)) :
    ∑ t ∈ Finset.range (n + 1), b2Raw u Δ d t * Q.eval (t : ℚ) = 0 := by
  have hswap : ∑ t ∈ Finset.range (n + 1), b2Raw u Δ d t * Q.eval (t : ℚ) =
      ∑ k ∈ Finset.range (d + 3),
        (-1 : ℚ) ^ k / b2Den u Δ d k * Q.eval ((b2Node u Δ k : ℕ) : ℚ) := by
    simp only [b2Raw, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single (b2Node u Δ k), ite_t rfl]
    · intro t _ ht; rw [ite_f (Ne.symm ht), zero_mul]
    · intro habs
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle k (Finset.mem_range.mp hk)))) habs
  have hs : Function.Injective (fun i : Fin (d + 3) => ((b2Node u Δ i.val : ℕ) : ℚ)) :=
    fun a b h => Fin.ext (hmono.injective (Nat.cast_injective h))
  have hdd : ∑ i : Fin (d + 3),
      (∏ j ∈ Finset.univ.erase i, (((b2Node u Δ i.val : ℕ) : ℚ) - ((b2Node u Δ j.val : ℕ) : ℚ)))⁻¹ *
        Q.eval ((b2Node u Δ i.val : ℕ) : ℚ) = 0 :=
    BunThalerAndOrDualConstruction.dividedDiff_ortho_lt_deg (k := d + 2) hs hQ
  have hterm : ∀ i : Fin (d + 3),
      (-1 : ℚ) ^ i.val / b2Den u Δ d i.val * Q.eval ((b2Node u Δ i.val : ℕ) : ℚ) =
        (-1 : ℚ) ^ (d + 2) *
          ((∏ j ∈ Finset.univ.erase i,
            (((b2Node u Δ i.val : ℕ) : ℚ) - ((b2Node u Δ j.val : ℕ) : ℚ)))⁻¹ *
            Q.eval ((b2Node u Δ i.val : ℕ) : ℚ)) := fun i => by
    have hi := i.isLt
    have hprod : ∏ j ∈ Finset.univ.erase i,
        (((b2Node u Δ i.val : ℕ) : ℚ) - ((b2Node u Δ j.val : ℕ) : ℚ)) =
        (-1 : ℚ) ^ (d + 3 - 1 - i.val) * b2Den u Δ d i.val := by
      rw [fin_prod_erase_eq_range (fun j => ((b2Node u Δ i.val : ℕ) : ℚ) - ((b2Node u Δ j : ℕ) : ℚ)) i]
      exact prod_erase_sub_sign (s := fun j => ((b2Node u Δ j : ℕ) : ℚ))
        (fun a b hab => Nat.cast_lt.mpr (hmono hab)) hi
    have he : (-1 : ℚ) ^ (d + 2) * (-1 : ℚ) ^ (d + 3 - 1 - i.val) = (-1 : ℚ) ^ i.val := by
      rw [← pow_add, show d + 2 + (d + 3 - 1 - i.val) = i.val + 2 * (d + 2 - i.val) by omega,
        pow_add, pow_mul]
      norm_num
    rw [hprod, mul_inv, ← inv_pow, inv_neg_one, ← he]
    ring
  rw [hswap, ← Fin.sum_univ_eq_sum_range
    (fun k => (-1 : ℚ) ^ k / b2Den u Δ d k * Q.eval ((b2Node u Δ k : ℕ) : ℚ)) (d + 3),
    Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, hdd, mul_zero]

private theorem b2Raw_l1 {u Δ : ℕ} (hmono : StrictMono (b2Node u Δ)) {d n : ℕ}
    (hden : ∀ k, 0 < b2Den u Δ d k) (hle : ∀ k, k < d + 3 → b2Node u Δ k ≤ n) :
    ∑ t ∈ Finset.range (n + 1), |b2Raw u Δ d t| = ∑ k ∈ Finset.range (d + 3), 1 / b2Den u Δ d k := by
  classical
  have hsub : (Finset.range (d + 3)).image (b2Node u Δ) ⊆ Finset.range (n + 1) := fun t ht => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle k (Finset.mem_range.mp hk)))
  rw [← Finset.sum_subset hsub fun t _ hnt => by
    rw [b2Raw_off fun k hk h => hnt (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, h⟩), abs_zero],
    Finset.sum_image fun a _ b _ h => hmono.injective h]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [b2Raw_node hmono (Finset.mem_range.mp hk), abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (hden k)]

private theorem b2_large_tail_step {u Δ d n M : ℕ} (hu : 2 * u = Δ + 1) (hΔ19 : 19 ≤ Δ)
    (hd1 : 1 ≤ d) (hd_sq : d ^ 2 * Δ ≤ n) (hM1 : 1 ≤ M) (hMd : M ≤ d)
    {c val : ℝ} (hc0 : 0 < c) (hcΔ : c * (Δ : ℝ) ≤ 1 / 25600)
    (hcΔ12 : c * ((Δ : ℝ) + 1) * (Δ : ℝ) ^ 2 ≤ 1 / 64)
    (hsqrt_pos : 0 < Real.sqrt n)
    (habs : val ≤ (b2Den u Δ d 0 : ℝ) / (b2Den u Δ d (M + 2) : ℝ)) :
    val ≤ 1 / (c * (((M ^ 2 * Δ : ℕ) : ℝ) + 1) ^ 2 *
      (2 : ℝ) ^ (c * ((M ^ 2 * Δ : ℕ) : ℝ) / Real.sqrt n)) := by
  have hΔr : (19 : ℝ) ≤ Δ := by exact_mod_cast hΔ19
  have hΔ0 : (0 : ℝ) ≤ Δ := by linarith
  have hsq324 : (324 : ℝ) ≤ ((Δ : ℝ) - 1) ^ 2 := by nlinarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMr2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have htr : ((M ^ 2 * Δ : ℕ) : ℝ) = (M : ℝ) ^ 2 * (Δ : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow]
  rw [htr]
  have hT := b2_tail_ratio_le hu hΔ19 hM1 hMd
  rw [Rat.cast_div] at hT
  have hd_sqrt : (d : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt (by
      exact_mod_cast (Nat.le_mul_of_pos_right (d ^ 2) (by omega : 0 < Δ)).trans hd_sq)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hE_le : c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n ≤ (M : ℝ) ^ 2 / (2 * (d : ℝ)) := by
    rw [div_le_div_iff₀ hsqrt_pos (by linarith)]
    calc c * ((M : ℝ) ^ 2 * (Δ : ℝ)) * (2 * (d : ℝ))
        = (M : ℝ) ^ 2 * ((d : ℝ) * (2 * (c * (Δ : ℝ)))) := by ring
      _ ≤ (M : ℝ) ^ 2 * ((d : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hd0.le) (sq_nonneg _)
      _ = (M : ℝ) ^ 2 * (d : ℝ) := by ring
      _ ≤ (M : ℝ) ^ 2 * Real.sqrt n := mul_le_mul_of_nonneg_left hd_sqrt (sq_nonneg _)
  have hdecay := exp_neg_le_two_rpow_neg (by positivity) hE_le
  rw [← neg_div] at hdecay
  have hlin : (M : ℝ) ^ 2 * (Δ : ℝ) + 1 ≤ 2 * (M : ℝ) ^ 2 * (Δ : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hMr2) hΔ0]
  have hpoly : ((M : ℝ) ^ 2 * (Δ : ℝ) + 1) ^ 2 ≤ 4 * (M : ℝ) ^ 4 * (Δ : ℝ) ^ 2 := by
    calc ((M : ℝ) ^ 2 * (Δ : ℝ) + 1) ^ 2 ≤ (2 * (M : ℝ) ^ 2 * (Δ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
      _ = 4 * (M : ℝ) ^ 4 * (Δ : ℝ) ^ 2 := by ring
  have hcancel : (2 : ℝ) ^ (-(c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n)) *
      (2 : ℝ) ^ (c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hM4 : (0 : ℝ) < (M : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hΔ12 : (0 : ℝ) < ((Δ : ℝ) - 1) ^ 2 := pow_pos (by linarith) 2
  have hH : ((Δ : ℝ) + 1) / ((M : ℝ) ^ 4 * ((Δ : ℝ) - 1) ^ 2) * (M : ℝ) ^ 4 =
      ((Δ : ℝ) + 1) / ((Δ : ℝ) - 1) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos hM4 hΔ12).ne' hΔ12.ne']; ring
  have hω_le : val ≤ ((Δ : ℝ) + 1) / ((M : ℝ) ^ 4 * ((Δ : ℝ) - 1) ^ 2) *
      (2 * (2 : ℝ) ^ (-(c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n))) :=
    (habs.trans hT).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdecay (by norm_num)) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  calc val * (c * ((M : ℝ) ^ 2 * (Δ : ℝ) + 1) ^ 2 *
        (2 : ℝ) ^ (c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n))
      ≤ (((Δ : ℝ) + 1) / ((M : ℝ) ^ 4 * ((Δ : ℝ) - 1) ^ 2) *
          (2 * (2 : ℝ) ^ (-(c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n)))) *
        (c * (4 * (M : ℝ) ^ 4 * (Δ : ℝ) ^ 2) *
          (2 : ℝ) ^ (c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n)) :=
        mul_le_mul hω_le (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly hc0.le) (by positivity)) (by positivity) (by positivity)
    _ = 8 * c * (((Δ : ℝ) + 1) / ((M : ℝ) ^ 4 * ((Δ : ℝ) - 1) ^ 2) * (M : ℝ) ^ 4) * (Δ : ℝ) ^ 2 *
          ((2 : ℝ) ^ (-(c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n)) *
            (2 : ℝ) ^ (c * ((M : ℝ) ^ 2 * (Δ : ℝ)) / Real.sqrt n)) := by ring
    _ = 8 * (c * ((Δ : ℝ) + 1) * (Δ : ℝ) ^ 2) / ((Δ : ℝ) - 1) ^ 2 := by
        rw [hH, hcancel, mul_one]; ring
    _ ≤ 1 := by rw [div_le_one hΔ12]; linarith

private theorem lemmaB2_large {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K Δ : ℕ} (hK1 : 1 ≤ K)
    (hKε : 1 / ε ≤ (K : ℝ)) (hΔK : Δ = 16 * K + 3) {n : ℕ} (hΔn : Δ < n) :
    ∃ ω : ℕ → ℝ,
      (∀ t : ℕ, ω t ≠ 0 → t ≤ n) ∧
      (∑ t ∈ Finset.range (n + 1), |ω t|) = 1 ∧
      (1 - ε) / 2 < ω 0 ∧
      (∀ t : ℕ, t ≤ n → 0 ≤ (-1 : ℝ) ^ t * ω t) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ n →
        |ω t| ≤ 1 / (1 / (64 * ((Δ : ℝ) + 1) ^ 3) * ((t : ℝ) + 1) ^ 2 *
          (2 : ℝ) ^ (1 / (64 * ((Δ : ℝ) + 1) ^ 3) * (t : ℝ) / Real.sqrt n))) ∧
      (∃ D : ℕ, 1 / (64 * ((Δ : ℝ) + 1) ^ 3) * Real.sqrt n < (D : ℝ) ∧
        HasOrthGeOn (boxSet (fun _ : Fin 1 => n)) D (fun v : Fin 1 → ℕ => ω (v 0))) := by
  have hΔ19 : 19 ≤ Δ := by omega
  have hΔr : (19 : ℝ) ≤ Δ := by exact_mod_cast hΔ19
  have hΔ0 : (0 : ℝ) ≤ Δ := by linarith
  have hX3 : (8000 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 3 := by
    calc (8000 : ℝ) = (20 : ℝ) ^ 3 := by norm_num
      _ ≤ ((Δ : ℝ) + 1) ^ 3 := by gcongr; linarith
  have hX2 : (400 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 2 := by nlinarith
  have hsq324 : (324 : ℝ) ≤ ((Δ : ℝ) - 1) ^ 2 := by nlinarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / (64 * ((Δ : ℝ) + 1) ^ 3) := ⟨_, rfl⟩
  rw [← hcdef]
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hcX3 : c * ((Δ : ℝ) + 1) ^ 3 = 1 / 64 := by
    have h : c * (64 * ((Δ : ℝ) + 1) ^ 3) = 1 := by
      rw [hcdef]; exact one_div_mul_cancel (by positivity)
    linarith
  have hc_small : c * 8000 ≤ 1 / 64 := by
    have h := mul_le_mul_of_nonneg_left hX3 hc0.le
    linarith
  have hcΔ : c * (Δ : ℝ) ≤ 1 / 25600 := by
    nlinarith [mul_nonneg (mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ (Δ : ℝ) + 1)) (sub_nonneg.mpr hX2)]
  have hcΔ3 : c * (Δ : ℝ) ^ 3 ≤ 1 / 64 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hΔ0 (by linarith : (Δ : ℝ) ≤ (Δ : ℝ) + 1) 3) hc0.le
    linarith
  have hcΔ12 : c * ((Δ : ℝ) + 1) * (Δ : ℝ) ^ 2 ≤ 1 / 64 := by
    have h2 : (Δ : ℝ) ^ 2 ≤ ((Δ : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hΔ0 (by linarith) 2
    have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc0.le (by linarith : (0 : ℝ) ≤ (Δ : ℝ) + 1))
    nlinarith [h]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, 2 * u = Δ + 1 := ⟨8 * K + 2, by omega⟩
  have hmono := b2Node_strictMono (u := u) (Δ := Δ) (by omega) (by omega)
  have hupar : u % 2 = 0 := by omega
  have hΔpar : Δ % 2 = 1 := by omega
  have huq : 2 * (u : ℝ) = (Δ : ℝ) + 1 := by exact_mod_cast hu
  obtain ⟨d, hd1, hd_sq, hn_lt⟩ : ∃ d : ℕ, 1 ≤ d ∧ d ^ 2 * Δ ≤ n ∧ n < (d + 1) ^ 2 * Δ := by
    refine ⟨Nat.sqrt (n / Δ), Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)),
      ?_, ?_⟩
    · have h := (Nat.le_div_iff_mul_le (by omega : 0 < Δ)).mp (Nat.sqrt_le (n / Δ))
      simpa [sq] using h
    · have h1 := Nat.lt_succ_sqrt (n / Δ)
      have hdiv := Nat.div_add_mod n Δ
      have hmod := Nat.mod_lt n (by omega : 0 < Δ)
      nlinarith
  have hnode_le : ∀ k, k < d + 3 → b2Node u Δ k ≤ n := fun k hk =>
    (hmono.monotone (Nat.le_of_lt_succ hk)).trans (by rw [b2Node_add_two u Δ hd1]; exact hd_sq)
  have hden : ∀ k, 0 < b2Den u Δ d k := b2Den_pos (by omega) (by omega) d
  obtain ⟨Nq, hNq⟩ : ∃ Nq : ℚ, Nq = ∑ t ∈ Finset.range (n + 1), |b2Raw u Δ d t| := ⟨_, rfl⟩
  have hNq_eq : Nq = ∑ k ∈ Finset.range (d + 3), 1 / b2Den u Δ d k :=
    hNq.trans (b2Raw_l1 hmono hden hnode_le)
  have hNq_ge : 1 / b2Den u Δ d 0 ≤ Nq := by
    rw [hNq_eq]
    exact Finset.single_le_sum (f := fun k => 1 / b2Den u Δ d k)
      (fun k _ => (one_div_pos.mpr (hden k)).le) (Finset.mem_range.mpr (by omega))
  have hNq_pos : 0 < Nq := lt_of_lt_of_le (one_div_pos.mpr (hden 0)) hNq_ge
  have hSq : Nq * b2Den u Δ d 0 ≤ 1 + (Δ : ℚ) / ((Δ : ℚ) - 4) + 8 * (Δ : ℚ) / ((Δ : ℚ) - 1) ^ 2 +
      4 * ((Δ : ℚ) + 1) / ((Δ : ℚ) - 1) ^ 2 := by
    have hratio_sum : Nq * b2Den u Δ d 0 =
        ∑ k ∈ Finset.range (d + 3), b2Den u Δ d 0 / b2Den u Δ d k := by
      rw [hNq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [one_div, inv_mul_eq_div]
    exact hratio_sum.le.trans (b2_sum_ratio_le hu hΔ19 hd1)
  have hNr_pos : (0 : ℝ) < (Nq : ℝ) := by exact_mod_cast hNq_pos
  have hDr : ∀ k, (0 : ℝ) < (b2Den u Δ d k : ℝ) := fun k => by exact_mod_cast hden k
  have hD0N : 1 ≤ (b2Den u Δ d 0 : ℝ) * (Nq : ℝ) := by
    have h : (1 : ℚ) ≤ b2Den u Δ d 0 * Nq := by
      have h1 := mul_le_mul_of_nonneg_left hNq_ge (hden 0).le
      rwa [mul_one_div, div_self (hden 0).ne'] at h1
    exact_mod_cast h
  obtain ⟨ω, hω⟩ : ∃ ω : ℕ → ℝ, ∀ t, ω t = (b2Raw u Δ d t : ℝ) / (Nq : ℝ) := ⟨_, fun _ => rfl⟩
  have hsupp : ∀ t : ℕ, ω t ≠ 0 → t ≤ n := fun t ht => by
    by_contra hgt
    exact ht (by rw [hω, b2Raw_off fun k hk h => hgt (le_of_eq_of_le h.symm (hnode_le k hk)),
      Rat.cast_zero, zero_div])
  have hω_node : ∀ k, k < d + 3 →
      ω (b2Node u Δ k) = (-1 : ℝ) ^ k / (b2Den u Δ d k : ℝ) / (Nq : ℝ) := fun k hk => by
    rw [hω, b2Raw_node hmono hk, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  have hω_abs : ∀ k, k < d + 3 →
      |ω (b2Node u Δ k)| ≤ (b2Den u Δ d 0 : ℝ) / (b2Den u Δ d k : ℝ) := fun k hk => by
    rw [hω_node k hk, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (hDr k),
      abs_of_pos hNr_pos, div_div, div_le_div_iff₀ (mul_pos (hDr k) hNr_pos) (hDr k), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hD0N (hDr k).le]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  refine ⟨ω, hsupp, ?_, ?_, ?_, ?_, ⟨d + 2, ?_, ?_⟩⟩
  · have hcast : ∑ t ∈ Finset.range (n + 1), |ω t| =
        ((∑ t ∈ Finset.range (n + 1), |b2Raw u Δ d t| : ℚ) : ℝ) / (Nq : ℝ) := by
      rw [Rat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by rw [hω, abs_div, abs_of_pos hNr_pos, Rat.cast_abs]
    rw [hcast, ← hNq, div_self hNr_pos.ne']
  · have hω0 : ω 0 = 1 / ((b2Den u Δ d 0 : ℝ) * (Nq : ℝ)) := by
      have h := hω_node 0 (by omega)
      rw [pow_zero, div_div] at h
      exact h
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hK0 : (0 : ℝ) < K := by linarith
    have hΔeq : (Δ : ℝ) = 16 * (K : ℝ) + 3 := by exact_mod_cast hΔK
    obtain ⟨x, hx0, hxK⟩ : ∃ x : ℝ, 0 < x ∧ x * (K : ℝ) = 1 :=
      ⟨(K : ℝ)⁻¹, inv_pos.mpr hK0, inv_mul_cancel₀ hK0.ne'⟩
    have hxKK : x * (K : ℝ) * (K : ℝ) = K := by rw [hxK, one_mul]
    have hx1 : x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hKr hx0.le]
    have hεK : 1 ≤ (K : ℝ) * ε := (div_le_iff₀ hε0).mp hKε
    have hxε : x ≤ ε := by
      have hxKε : x * (K : ℝ) * ε = ε := by rw [hxK, one_mul]
      nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hεK)]
    have hB1 : (Δ : ℝ) / ((Δ : ℝ) - 4) ≤ 1 + 4 / 15 * x := by
      rw [div_le_iff₀ (by linarith), hΔeq]
      have h1 : (16 * (K : ℝ) - 1) * x = 16 - x := by linear_combination 16 * hxK
      linarith
    have hB2 : 8 * (Δ : ℝ) / ((Δ : ℝ) - 1) ^ 2 + 4 * ((Δ : ℝ) + 1) / ((Δ : ℝ) - 1) ^ 2 ≤ x := by
      rw [← add_div, div_le_iff₀ (pow_pos (by linarith) 2), hΔeq]
      have h1 : x * (16 * (K : ℝ) + 3 - 1) ^ 2 = 256 * (K : ℝ) + 64 + 4 * x := by
        linear_combination (256 * (K : ℝ) + 64) * hxK
      linarith
    have hS : (b2Den u Δ d 0 : ℝ) * (Nq : ℝ) ≤ 1 + (Δ : ℝ) / ((Δ : ℝ) - 4) +
        8 * (Δ : ℝ) / ((Δ : ℝ) - 1) ^ 2 + 4 * ((Δ : ℝ) + 1) / ((Δ : ℝ) - 1) ^ 2 := by
      have h2 : ((Nq * b2Den u Δ d 0 : ℚ) : ℝ) = (b2Den u Δ d 0 : ℝ) * (Nq : ℝ) := by
        rw [Rat.cast_mul, mul_comm]
      rw [← h2]; exact_mod_cast hSq
    have hS2 : (b2Den u Δ d 0 : ℝ) * (Nq : ℝ) ≤ 2 + 19 / 15 * x := by linarith
    rw [hω0, lt_div_iff₀ (mul_pos (hDr 0) hNr_pos)]
    have hprod := mul_le_mul_of_nonneg_left hS2 (by linarith : (0 : ℝ) ≤ (1 - ε) / 2)
    have hεx : 0 < ε * x := mul_pos hε0 hx0
    linarith
  · intro t _
    by_cases hex : ∃ k, k < d + 3 ∧ b2Node u Δ k = t
    · obtain ⟨k, hk, rfl⟩ := hex
      have hpar : (-1 : ℝ) ^ (b2Node u Δ k) = (-1 : ℝ) ^ k := by
        rw [neg_one_pow_eq_pow_mod_two (n := b2Node u Δ k), b2Node_parity hupar hΔpar k,
          ← neg_one_pow_eq_pow_mod_two]
      have e : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k / (b2Den u Δ d k : ℝ) / (Nq : ℝ)) =
          ((-1 : ℝ) ^ k) ^ 2 / (b2Den u Δ d k : ℝ) / (Nq : ℝ) := by ring
      rw [hpar, hω_node k hk, e]
      exact div_nonneg (div_nonneg (sq_nonneg _) (hDr k).le) hNr_pos.le
    · rw [hω, b2Raw_off fun k hk h => hex ⟨k, hk, h⟩, Rat.cast_zero, zero_div, mul_zero]
  · intro t ht1 _
    by_cases hex : ∃ k, k < d + 3 ∧ b2Node u Δ k = t
    · obtain ⟨k, hk, rfl⟩ := hex
      have hexp2 : ∀ s : ℝ, c * s ≤ 1 → (2 : ℝ) ^ (c * s / Real.sqrt n) ≤ 2 := fun s hs => by
        calc (2 : ℝ) ^ (c * s / Real.sqrt n) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one hsqrt_pos).mpr (hs.trans hsqrt1))
          _ = 2 := Real.rpow_one 2
      rcases k with _ | _ | _ | m
      · exact absurd ht1 (by show ¬ (1 ≤ 0); omega)
      · show |ω 1| ≤ 1 / (c * (((1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n))
        have h1 : |ω 1| ≤ (b2Den u Δ d 0 : ℝ) / (b2Den u Δ d 1 : ℝ) := hω_abs 1 (by omega)
        have hr : (b2Den u Δ d 0 : ℝ) / (b2Den u Δ d 1 : ℝ) ≤ (Δ : ℝ) / ((Δ : ℝ) - 4) := by
          exact_mod_cast b2_ratio_one hu hΔ19 d
        have hle2 : (Δ : ℝ) / ((Δ : ℝ) - 4) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hpw := hexp2 ((1 : ℕ) : ℝ) (by rw [Nat.cast_one, mul_one]; linarith)
        rw [le_div_iff₀ (by positivity)]
        calc |ω 1| * (c * (((1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n))
            ≤ 2 * (c * (((1 : ℕ) : ℝ) + 1) ^ 2 * 2) :=
              mul_le_mul (h1.trans (hr.trans hle2)) (mul_le_mul_of_nonneg_left hpw (by positivity))
                (by positivity) (by norm_num)
          _ = 16 * c := by rw [Nat.cast_one]; ring
          _ ≤ 1 := by linarith
      · show |ω u| ≤ 1 / (c * ((u : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (u : ℝ) / Real.sqrt n))
        have h2 : |ω u| ≤ (b2Den u Δ d 0 : ℝ) / (b2Den u Δ d 2 : ℝ) := hω_abs 2 (by omega)
        have hr : (b2Den u Δ d 0 : ℝ) / (b2Den u Δ d 2 : ℝ) ≤ 8 * (Δ : ℝ) / ((Δ : ℝ) - 1) ^ 2 := by
          exact_mod_cast b2_ratio_two hu hΔ19 hd1
        have hcu : c * (u : ℝ) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (by linarith : (u : ℝ) ≤ (Δ : ℝ)) hc0.le).trans (by linarith)
        have hpw := hexp2 (u : ℝ) hcu
        have hu_sq : ((u : ℝ) + 1) ^ 2 ≤ (Δ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hR : (8 * (Δ : ℝ) / ((Δ : ℝ) - 1) ^ 2) * (c * (Δ : ℝ) ^ 2 * 2) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (pow_pos (by linarith) 2)]
          have heq : 8 * (Δ : ℝ) * (c * (Δ : ℝ) ^ 2 * 2) = 16 * (c * (Δ : ℝ) ^ 3) := by ring
          linarith
        rw [le_div_iff₀ (by positivity)]
        calc |ω u| * (c * ((u : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (u : ℝ) / Real.sqrt n))
            ≤ (8 * (Δ : ℝ) / ((Δ : ℝ) - 1) ^ 2) * (c * (Δ : ℝ) ^ 2 * 2) :=
              mul_le_mul (h2.trans hr)
                (mul_le_mul (mul_le_mul_of_nonneg_left hu_sq hc0.le) hpw (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ ≤ 1 := hR
      · have h3 := hω_abs (m + 3) hk
        exact b2_large_tail_step hu hΔ19 hd1 hd_sq (Nat.succ_pos m) (by omega) hc0 hcΔ hcΔ12
          hsqrt_pos h3
    · rw [hω, b2Raw_off fun k hk h => hex ⟨k, hk, h⟩, Rat.cast_zero, zero_div, abs_zero]
      positivity
  · have hnr : (n : ℝ) < ((d : ℝ) + 1) ^ 2 * (Δ : ℝ) := by exact_mod_cast hn_lt
    have hc1_le : c ≤ 1 := by linarith
    have hc2Δ : c ^ 2 * (Δ : ℝ) ≤ 1 := by
      calc c ^ 2 * (Δ : ℝ) = c * (c * (Δ : ℝ)) := by ring
        _ ≤ 1 * (1 / 25600) := mul_le_mul hc1_le hcΔ (by positivity) zero_le_one
        _ ≤ 1 := by norm_num
    have hsq : (c * Real.sqrt n) ^ 2 < ((d : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc c ^ 2 * (n : ℝ) < c ^ 2 * (((d : ℝ) + 1) ^ 2 * (Δ : ℝ)) :=
            mul_lt_mul_of_pos_left hnr (pow_pos hc0 2)
        _ = ((d : ℝ) + 1) ^ 2 * (c ^ 2 * (Δ : ℝ)) := by ring
        _ ≤ ((d : ℝ) + 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left hc2Δ (sq_nonneg _)
        _ = ((d : ℝ) + 1) ^ 2 := mul_one _
    have h1 : c * Real.sqrt n < (d : ℝ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    push_cast; linarith
  · refine hasOrthGeOn_fin1_of_poly1D hsupp fun P hP => ?_
    have hcon : (∑ t ∈ Finset.range (n + 1), ω t * P.eval (t : ℝ)) =
        (Nq : ℝ)⁻¹ * ∑ t ∈ Finset.range (n + 1), (b2Raw u Δ d t : ℝ) * P.eval (t : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [hω]; ring
    rw [hcon, poly1D_orth_of_rat (b2Raw_orth hmono hnode_le) P hP, mul_zero]

/-- **Appendix Lemma B.2 of Sherstov–Wu:** for every `ε ∈ (0, 1)`, there is an explicit rational
constant `c = c(ε) ∈ (0, 1)` such that for every `n ≥ 1`, there is an explicit function
`ω : ℕ → ℝ` supported on `{0, ..., n}` with `ℓ₁`-norm `1`, `ω 0 > (1 - ε)/2`,
alternating sign `(-1)^t ω t ≥ 0`, exponential tail decay `|ω t| ≤ 1 / (c (t+1)^2 2^{c t / √n})`,
and orthogonal content strictly above `c √n`. -/
theorem lemmaB2_dual {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ ω : ℕ → ℝ,
        (∀ t : ℕ, ω t ≠ 0 → t ≤ n) ∧
        (∑ t ∈ Finset.range (n + 1), |ω t|) = 1 ∧
        (1 - ε) / 2 < ω 0 ∧
        (∀ t : ℕ, t ≤ n → 0 ≤ (-1 : ℝ) ^ t * ω t) ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ n →
          |ω t| ≤ 1 / (c * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))) ∧
        (∃ D : ℕ, c * Real.sqrt n < (D : ℝ) ∧
          HasOrthGeOn (boxSet (fun _ : Fin 1 => n)) D (fun v : Fin 1 → ℕ => ω (v 0))) := by
  let K : ℕ := Nat.ceil (1 / ε)
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr (div_pos one_pos hε0)
  have hKε : 1 / ε ≤ (K : ℝ) := Nat.le_ceil (1 / ε)
  let Δ : ℕ := 16 * K + 3
  have hΔ19 : 19 ≤ Δ := by dsimp only [Δ]; omega
  let c : ℝ := 1 / (64 * ((Δ : ℝ) + 1) ^ 3)
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hΔr : (19 : ℝ) ≤ Δ := by exact_mod_cast hΔ19
  have hpow20 : (8000 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 3 := by
    calc (8000 : ℝ) = (20 : ℝ) ^ 3 := by norm_num
      _ ≤ ((Δ : ℝ) + 1) ^ 3 := by gcongr; linarith
  have hcube : (Δ : ℝ) + 1 ≤ ((Δ : ℝ) + 1) ^ 3 := by
    have hx2 : (1 : ℝ) ≤ ((Δ : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (Δ : ℝ) + 1) (sub_nonneg.mpr hx2)]
  have hc1 : c < 1 := by
    dsimp only [c]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨c, hc0, hc1, fun n hn => ?_⟩
  by_cases hnΔ : n ≤ Δ
  · let ω : ℕ → ℝ := fun t => if t = 0 then 1 / 2 else if t = 1 then -(1 / 2) else 0
    have hω_supp : ∀ t, ω t ≠ 0 → t ≤ n := fun t ht => by
      dsimp only [ω] at ht
      split_ifs at ht with h0 h1
      · omega
      · omega
      · exact absurd rfl ht
    have hω0 : ω 0 = 1 / 2 := by simp [ω]
    have hω1 : ω 1 = -(1 / 2) := by simp [ω]
    refine ⟨ω, hω_supp, ?_, by rw [hω0]; linarith,
      fun t _ => by dsimp only [ω]; split_ifs with h0 h1 <;> [simp [h0]; simp [h1]; norm_num],
      fun t ht1 _ => ?_, ⟨1, ?_, hasOrthGeOn_fin1_of_poly1D hω_supp fun P hP => ?_⟩⟩
    · have h01 : 1 < n + 1 := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr h01⟩)]
      have hrest : ∑ t ∈ ((Finset.range (n + 1)).erase 0).erase 1, |ω t| = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_erase.mp ht).1
          have ht0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [ω, ht0, ht1]
      rw [hrest, add_zero, hω0, hω1]; norm_num
    · by_cases ht1_eq : t = 1
      · subst ht1_eq
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
        have hexp_le : (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n) ≤ 2 := by
          calc (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n)
              ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one (by positivity)).mpr (by rw [Nat.cast_one, mul_one]; exact hc1.le.trans hsqrt1))
            _ = 2 := Real.rpow_one 2
        rw [le_div_iff₀ (by positivity)]
        have h8c : c * 8 ≤ 1 / 2 := by
          dsimp only [c]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        have hmul : c * (((1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n) ≤ c * 8 := by
          calc c * (((1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n)
              = c * 4 * (2 : ℝ) ^ (c * ((1 : ℕ) : ℝ) / Real.sqrt n) := by norm_num
            _ ≤ c * 4 * 2 := by gcongr
            _ = c * 8 := by ring
        have hω1a : |ω 1| = 1 / 2 := by rw [hω1]; norm_num
        rw [hω1a]; linarith
      · have h0 : ω t = 0 := by dsimp only [ω]; rw [ite_f (by omega : t ≠ 0), ite_f ht1_eq]
        rw [h0, abs_zero]; positivity
    · have hsqrt_le : Real.sqrt n ≤ Δ := by
        have h1 : (n : ℝ) ≤ Δ := by exact_mod_cast hnΔ
        calc Real.sqrt n ≤ Real.sqrt ((Δ : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = Δ := Real.sqrt_sq (by positivity)
      rw [Nat.cast_one]
      calc c * Real.sqrt n ≤ c * (Δ : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le hc0.le
        _ < 1 := by
          dsimp only [c]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    · have hPconst : ∀ t : ℝ, P.eval t = P.coeff 0 := fun t => by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp hP)]
        exact Polynomial.eval_C
      have h01 : 1 < n + 1 := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n + 1))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr h01⟩)]
      have hrest : ∑ t ∈ ((Finset.range (n + 1)).erase 0).erase 1, ω t * P.eval (t : ℝ) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_erase.mp ht).1
          have ht0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [ω, ht0, ht1]
      rw [hrest, add_zero, hPconst, hPconst, hω0, hω1]; ring
  · exact lemmaB2_large hε0 hε1 hK1 hKε rfl (Nat.lt_of_not_ge hnΔ)

private def natLiftZ (ω : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then ω k.toNat else 0

private theorem natLiftZ_supp {M : ℕ} {ω : ℕ → ℝ} (hω : ∀ t, ω t ≠ 0 → t ≤ M)
    {k : ℤ} (hk : natLiftZ ω k ≠ 0) : 0 ≤ k ∧ k ≤ M := by
  dsimp only [natLiftZ] at hk; split_ifs at hk with hk0
  · exact ⟨hk0, by have := hω k.toNat hk; omega⟩
  · contradiction

private theorem natLiftZ_sign {M : ℕ} {ω : ℕ → ℝ} (hω_supp : ∀ t, ω t ≠ 0 → t ≤ M)
    (hω_sign : ∀ t ≤ M, 0 ≤ (-1 : ℝ) ^ t * ω t) (k : ℤ) :
    0 ≤ (-1 : ℝ) ^ k.natAbs * natLiftZ ω k := by
  dsimp only [natLiftZ]; split_ifs with hk0
  · by_cases hkM : k.toNat ≤ M
    · rw [show k.natAbs = k.toNat by omega]; exact hω_sign k.toNat hkM
    · have h0 : ω k.toNat = 0 := by_contra fun h => hkM (hω_supp _ h); rw [h0, mul_zero]
  · rw [mul_zero]

private noncomputable def sw19Dec (c : ℝ) (n i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(c * (i : ℝ) / Real.sqrt n)) / (i : ℝ) ^ 2

private theorem sw19Dec_pos {c : ℝ} {n i : ℕ} : 0 ≤ sw19Dec c n i := by
  dsimp only [sw19Dec]; positivity

private theorem sw19_inj_shift_l1_le {M : ℕ} {ω : ℕ → ℝ}
    (hω_supp : ∀ t, ω t ≠ 0 → t ≤ M) (hω_l1 : (∑ t ∈ Finset.range (M + 1), |ω t|) = 1)
    (S : Finset ℕ) (f : ℕ → ℤ) (hf : Set.InjOn f (S : Set ℕ)) :
    (∑ t ∈ S, |natLiftZ ω (f t)|) ≤ 1 := by
  classical
  have hsub : S.filter (fun t => natLiftZ ω (f t) ≠ 0) ⊆ S := Finset.filter_subset _ S
  rw [← Finset.sum_subset hsub fun t ht hnt => by
    have h0 : natLiftZ ω (f t) = 0 := by_contra fun h => hnt (Finset.mem_filter.mpr ⟨ht, h⟩)
    rw [h0, abs_zero]]
  have hsupp : ∀ t ∈ S.filter (fun t => natLiftZ ω (f t) ≠ 0), 0 ≤ f t ∧ f t ≤ M := fun t ht =>
    natLiftZ_supp hω_supp (Finset.mem_filter.mp ht).2
  refine (Finset.sum_le_sum_of_injOn (g := fun s => |ω s|) (t := Finset.range (M + 1))
    (fun t => (f t).toNat)
    (fun a ha b hb hab => by
      have hka := hsupp a (Finset.mem_coe.mp ha)
      have hkb := hsupp b (Finset.mem_coe.mp hb)
      have hab' : (f a).toNat = (f b).toNat := hab
      exact hf (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1 (by omega))
    (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      have hk := hsupp t ht
      have h2 : (f t).toNat < M + 1 := by omega
      exact Finset.mem_range.mpr h2)
    (fun t ht => le_of_eq (by dsimp only [natLiftZ]; rw [ite_t (hsupp t ht).1]))
    (fun _ _ _ => abs_nonneg _)).trans_eq hω_l1

private theorem sw19_conv1_ub {N M n t : ℕ} (ht1 : 1 ≤ t) (hM1 : 1 ≤ M) (hMn : M ≤ n)
    {c : ℝ} (hc0 : 0 < c) {ω : ℕ → ℝ} (hω_supp : ∀ s, ω s ≠ 0 → s ≤ M)
    (hω0_le1 : |ω 0| ≤ 1)
    (hω_tail : ∀ s, 1 ≤ s → s ≤ M →
      |ω s| ≤ 1 / (c * ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (s : ℝ) / Real.sqrt M))) :
    (∑ i ∈ Finset.Icc 1 N, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) ≤
      (36 / c + 4) / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)) := by
  let pow_t : ℝ := (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)
  have hpow_t_pos : 0 < pow_t := by positivity
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht4 : ((t : ℝ) + 1) ^ 2 ≤ 4 * (t : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    nlinarith
  have hsqrt_le : Real.sqrt M ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hMn)
  have hsqrt_M_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM1)
  have hdec_t_le : sw19Dec c n t * |ω 0| ≤ 4 / (((t : ℝ) + 1) ^ 2 * pow_t) := by
    refine (mul_le_of_le_one_right sw19Dec_pos hω0_le1).trans ?_
    dsimp only [sw19Dec, pow_t]
    rw [Real.rpow_neg (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    have heq : ((2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))⁻¹ *
        (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)) = ((t : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hpow_t_pos]
    rw [heq]; exact ht4
  let Sl := (Finset.Icc 1 (t - 1)).filter fun i => i ≤ t / 2
  let Sr := (Finset.Icc 1 (t - 1)).filter fun i => t / 2 < i
  have hsub : Finset.Icc 1 N ⊆ insert t (Sl ∪ Sr) ∪ Finset.Icc (t + 1) N := fun i hi => by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
    by_cases hit : i < t
    · refine Finset.mem_union_left _ (Finset.mem_insert_of_mem ?_)
      by_cases hhalf : i ≤ t / 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, hhalf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, by omega⟩)
    · by_cases heq : i = t
      · subst heq; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hiN⟩)
  have hdisj_lr : Disjoint Sl Sr := Finset.disjoint_left.mpr fun i h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hnt : t ∉ Sl ∪ Sr := by
    simp only [Sl, Sr, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
  have hdisj_top : Disjoint (insert t (Sl ∪ Sr)) (Finset.Icc (t + 1) N) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have hi_gt := (Finset.mem_Icc.mp h2).1
      rcases Finset.mem_insert.mp h1 with rfl | hlr
      · omega
      · simp only [Sl, Sr, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hlr; omega
  have htail_z : ∑ i ∈ Finset.Icc (t + 1) N, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))| = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have : t + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      dsimp only [natLiftZ]; rw [ite_f (show ¬ ((0 : ℤ) ≤ (t : ℤ) - (i : ℤ)) by omega), abs_zero, mul_zero]
  have hmain_le : (∑ i ∈ Finset.Icc 1 N, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) ≤
      sw19Dec c n t * |ω 0| +
        (∑ i ∈ Sl, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) +
        (∑ i ∈ Sr, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg sw19Dec_pos (abs_nonneg _)).trans_eq ?_
    rw [Finset.sum_union hdisj_top, htail_z, add_zero, Finset.sum_insert hnt, Finset.sum_union hdisj_lr]
    simp [natLiftZ]; ring
  have hpt_pair : ∀ i : ℕ, 1 ≤ i → i < t →
      sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))| ≤
        (1 / (c * pow_t)) * ((1 : ℝ) / ((i : ℝ) ^ 2 * ((t - i : ℕ) : ℝ) ^ 2)) := fun i hi1 hit => by
    let s := t - i
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hωZ_eq : |natLiftZ ω ((t : ℤ) - (i : ℤ))| = |ω s| := by
      dsimp only [natLiftZ]; rw [ite_t (by omega : (0 : ℤ) ≤ t - i)]; congr 2; omega
    rw [hωZ_eq]
    by_cases hsM : s ≤ M
    · have hωs := hω_tail s hs1 hsM
      let pow_s := (2 : ℝ) ^ (c * (s : ℝ) / Real.sqrt n)
      have hpow_s_pos : 0 < pow_s := by positivity
      have hωs_n : |ω s| ≤ 1 / (c * (s : ℝ) ^ 2 * pow_s) := by
        have hsq : (s : ℝ) ^ 2 ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ s by positivity]
        have hexp : pow_s ≤ (2 : ℝ) ^ (c * (s : ℝ) / Real.sqrt M) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_left (by positivity) hsqrt_M_pos hsqrt_le)
        have h1 : c * (s : ℝ) ^ 2 * pow_s ≤ c * ((s : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (s : ℝ) / Real.sqrt M) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hsq hexp (by positivity) (by positivity)) (le_of_lt hc0)
        exact hωs.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) h1)
      have hexp_mul : (2 : ℝ) ^ (-(c * (i : ℝ) / Real.sqrt n)) * pow_s⁻¹ = pow_t⁻¹ := by
        dsimp only [pow_s, pow_t]
        rw [← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; have hts : (t : ℝ) = (i : ℝ) + (s : ℝ) := by exact_mod_cast (by omega : t = i + s)
        rw [hts]; ring
      dsimp only [sw19Dec]
      calc ((2 : ℝ) ^ (-(c * (i : ℝ) / Real.sqrt n)) / (i : ℝ) ^ 2) * |ω s|
          ≤ ((2 : ℝ) ^ (-(c * (i : ℝ) / Real.sqrt n)) / (i : ℝ) ^ 2) * (1 / (c * (s : ℝ) ^ 2 * pow_s)) :=
            mul_le_mul_of_nonneg_left hωs_n (by positivity)
        _ = ((2 : ℝ) ^ (-(c * (i : ℝ) / Real.sqrt n)) * pow_s⁻¹) *
              (1 / (c * ((i : ℝ) ^ 2 * (s : ℝ) ^ 2))) := by
            field_simp [ne_of_gt hc0, ne_of_gt hpow_s_pos]
        _ = (1 / (c * pow_t)) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (s : ℝ) ^ 2)) := by
            rw [hexp_mul]
            field_simp [ne_of_gt hc0, ne_of_gt hpow_t_pos]
    · have h0 : ω s = 0 := by_contra fun h => hsM (hω_supp _ h)
      rw [h0, abs_zero, mul_zero]; positivity
  have hsl_ub : (∑ i ∈ Sl, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) ≤
      (18 / c) / (((t : ℝ) + 1) ^ 2 * pow_t) := by
    have hpt : ∀ i ∈ Sl, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))| ≤
        (9 / (c * ((t : ℝ) + 1) ^ 2 * pow_t)) * ((1 : ℝ) / (i : ℝ) ^ 2) := fun i hi => by
      dsimp only [Sl] at hi
      rcases Finset.mem_filter.mp hi with ⟨hmem, hhalf⟩
      rcases Finset.mem_Icc.mp hmem with ⟨hi1, hit1⟩
      have hit : i < t := by omega
      have hsq : ((t : ℝ) + 1) ^ 2 ≤ 9 * ((t - i : ℕ) : ℝ) ^ 2 := by
        have : (t : ℝ) + 1 ≤ 3 * ((t - i : ℕ) : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ 3 * (t - i))
        nlinarith [show (0 : ℝ) ≤ t + 1 by positivity]
      refine (hpt_pair i hi1 hit).trans ?_
      have hi_pos : (0 : ℝ) < (i : ℝ) ^ 2 := by positivity
      have hti_pos : (0 : ℝ) < ((t - i : ℕ) : ℝ) ^ 2 :=
        pow_pos (by exact_mod_cast (show 0 < t - i by omega)) 2
      rw [show (9 / (c * ((t : ℝ) + 1) ^ 2 * pow_t)) * ((1 : ℝ) / (i : ℝ) ^ 2) =
          (1 / (c * pow_t)) * (9 / (((t : ℝ) + 1) ^ 2 * (i : ℝ) ^ 2)) by
        field_simp [ne_of_gt hc0, ne_of_gt hpow_t_pos]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (mul_pos hi_pos hti_pos) (by positivity)]
      calc 1 * (((t : ℝ) + 1) ^ 2 * (i : ℝ) ^ 2)
          = ((t : ℝ) + 1) ^ 2 * (i : ℝ) ^ 2 := one_mul _
        _ ≤ (9 * ((t - i : ℕ) : ℝ) ^ 2) * (i : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 9 * ((i : ℝ) ^ 2 * ((t - i : ℕ) : ℝ) ^ 2) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have h2 := sum_one_div_sq_real_le_two Sl fun i hi => by
      dsimp only [Sl] at hi; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by
      field_simp [ne_of_gt hc0, ne_of_gt hpow_t_pos]; ring)
  have hsr_ub : (∑ i ∈ Sr, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) ≤
      (18 / c) / (((t : ℝ) + 1) ^ 2 * pow_t) := by
    have hpt : ∀ i ∈ Sr, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))| ≤
        (9 / (c * ((t : ℝ) + 1) ^ 2 * pow_t)) * ((1 : ℝ) / ((t - i : ℕ) : ℝ) ^ 2) := fun i hi => by
      dsimp only [Sr] at hi
      rcases Finset.mem_filter.mp hi with ⟨hmem, hhalf⟩
      rcases Finset.mem_Icc.mp hmem with ⟨hi1, hit1⟩
      have hit : i < t := by omega
      have hsq : ((t : ℝ) + 1) ^ 2 ≤ 9 * (i : ℝ) ^ 2 := by
        have : (t : ℝ) + 1 ≤ 3 * (i : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ 3 * i)
        nlinarith [show (0 : ℝ) ≤ t + 1 by positivity]
      refine (hpt_pair i hi1 hit).trans ?_
      have hi_pos : (0 : ℝ) < (i : ℝ) ^ 2 := by positivity
      have hti_pos : (0 : ℝ) < ((t - i : ℕ) : ℝ) ^ 2 :=
        pow_pos (by exact_mod_cast (show 0 < t - i by omega)) 2
      rw [show (9 / (c * ((t : ℝ) + 1) ^ 2 * pow_t)) * ((1 : ℝ) / ((t - i : ℕ) : ℝ) ^ 2) =
          (1 / (c * pow_t)) * (9 / (((t : ℝ) + 1) ^ 2 * ((t - i : ℕ) : ℝ) ^ 2)) by
        field_simp [ne_of_gt hc0, ne_of_gt hpow_t_pos]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (mul_pos hi_pos hti_pos) (by positivity)]
      calc 1 * (((t : ℝ) + 1) ^ 2 * ((t - i : ℕ) : ℝ) ^ 2)
          = ((t : ℝ) + 1) ^ 2 * ((t - i : ℕ) : ℝ) ^ 2 := one_mul _
        _ ≤ (9 * (i : ℝ) ^ 2) * ((t - i : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = 9 * ((i : ℝ) ^ 2 * ((t - i : ℕ) : ℝ) ^ 2) := by ring
    have hsum_shift : (∑ i ∈ Sr, (1 : ℝ) / ((t - i : ℕ) : ℝ) ^ 2) ≤ 2 := by
      have hle_icc : (∑ i ∈ Sr, (1 : ℝ) / ((t - i : ℕ) : ℝ) ^ 2) ≤
          ∑ j ∈ Finset.Icc 1 t, (1 : ℝ) / (j : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_injOn (g := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) (fun i => t - i)
          (fun a ha b hb hab => by
            have ha' : a ∈ Sr := Finset.mem_coe.mp ha
            have hb' : b ∈ Sr := Finset.mem_coe.mp hb
            dsimp only [Sr] at ha' hb'
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).2
            have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).2
            have hab' : t - a = t - b := hab
            omega)
          (fun j hj => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            dsimp only [Sr] at hi
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
            have h2 : 1 ≤ t - i ∧ t - i ≤ t := by omega
            exact Finset.mem_Icc.mpr h2)
          (fun _ _ => le_rfl) (fun j _ _ => by show (0 : ℝ) ≤ 1 / (j : ℝ) ^ 2; positivity)
      exact hle_icc.trans (sum_one_div_sq_real_le_two _ fun j hj => (Finset.mem_Icc.mp hj).1)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_shift (by positivity)).trans_eq (by
      field_simp [ne_of_gt hc0, ne_of_gt hpow_t_pos]; ring)
  linarith [show (36 / c + 4) / (((t : ℝ) + 1) ^ 2 * pow_t) =
      4 / (((t : ℝ) + 1) ^ 2 * pow_t) + (18 / c) / (((t : ℝ) + 1) ^ 2 * pow_t) +
        (18 / c) / (((t : ℝ) + 1) ^ 2 * pow_t) by ring]

private theorem sw19_conv2_ub {N M n t : ℕ} (ht1 : 1 ≤ t)
    {c : ℝ} (hc0 : 0 < c) {ω : ℕ → ℝ} (hω_supp : ∀ s, ω s ≠ 0 → s ≤ M)
    (hω_l1 : (∑ s ∈ Finset.range (M + 1), |ω s|) = 1) (hω0_le1 : |ω 0| ≤ 1) :
    (∑ i ∈ Finset.Icc 1 N, sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))|) ≤
      5 / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)) := by
  let pow_t : ℝ := (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)
  have hpow_t_pos : 0 < pow_t := by positivity
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht4 : ((t : ℝ) + 1) ^ 2 ≤ 4 * (t : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    nlinarith
  have hsub : Finset.Icc 1 N ⊆ insert t (Finset.Icc 1 (t - 1) ∪ Finset.Icc (t + 1) N) := fun i hi => by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
    by_cases hit : i < t
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hi1, by omega⟩))
    · by_cases heq : i = t
      · subst heq; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hiN⟩))
  have hnt : t ∉ Finset.Icc 1 (t - 1) ∪ Finset.Icc (t + 1) N := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (t - 1)) (Finset.Icc (t + 1) N) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hlow_z : ∑ i ∈ Finset.Icc 1 (t - 1), sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))| = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have : i ≤ t - 1 := (Finset.mem_Icc.mp hi).2
      dsimp only [natLiftZ]; rw [ite_f (show ¬ ((0 : ℤ) ≤ (i : ℤ) - (t : ℤ)) by omega), abs_zero, mul_zero]
  have hself_ub : sw19Dec c n t * |natLiftZ ω ((t : ℤ) - (t : ℤ))| ≤ 4 / (((t : ℝ) + 1) ^ 2 * pow_t) := by
    rw [show natLiftZ ω ((t : ℤ) - (t : ℤ)) = ω 0 by simp [natLiftZ]]
    refine (mul_le_of_le_one_right sw19Dec_pos hω0_le1).trans ?_
    dsimp only [sw19Dec, pow_t]
    rw [Real.rpow_neg (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    have heq : ((2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))⁻¹ *
        (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)) = ((t : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hpow_t_pos]
    rw [heq]; exact ht4
  have htail_ub : (∑ i ∈ Finset.Icc (t + 1) N, sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))|) ≤
      1 / (((t : ℝ) + 1) ^ 2 * pow_t) := by
    have hpt : ∀ i ∈ Finset.Icc (t + 1) N, sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))| ≤
        (1 / (((t : ℝ) + 1) ^ 2 * pow_t)) * |natLiftZ ω ((i : ℤ) - (t : ℤ))| := fun i hi => by
      have hi_ge : t + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hdec_le : sw19Dec c n i ≤ 1 / (((t : ℝ) + 1) ^ 2 * pow_t) := by
        dsimp only [sw19Dec, pow_t]
        rw [Real.rpow_neg (by norm_num)]
        have hexp_le : pow_t ≤ (2 : ℝ) ^ (c * (i : ℝ) / Real.sqrt n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t ≤ i)) (le_of_lt hc0)) (by positivity))
        have hsq_le : ((t : ℝ) + 1) ^ 2 ≤ (i : ℝ) ^ 2 := by
          have : (t : ℝ) + 1 ≤ i := by exact_mod_cast hi_ge
          nlinarith [show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity]
        have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc ((2 : ℝ) ^ (c * (i : ℝ) / Real.sqrt n))⁻¹ * (((t : ℝ) + 1) ^ 2 * pow_t)
            = ((t : ℝ) + 1) ^ 2 * (pow_t / ((2 : ℝ) ^ (c * (i : ℝ) / Real.sqrt n))) := by ring
          _ ≤ (i : ℝ) ^ 2 * 1 := mul_le_mul hsq_le ((div_le_one (by positivity)).mpr hexp_le)
              (by positivity) (by positivity)
          _ = 1 * (i : ℝ) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hdec_le (abs_nonneg _)
    have hsum_ωZ := sw19_inj_shift_l1_le hω_supp hω_l1 (Finset.Icc (t + 1) N) (fun i => (i : ℤ) - (t : ℤ))
      (fun a _ b _ hab => by have hab' : (a : ℤ) - (t : ℤ) = (b : ℤ) - (t : ℤ) := hab; omega)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) hsum_ωZ
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _)).trans ?_
  rw [Finset.sum_insert hnt, Finset.sum_union hdisj, hlow_z, zero_add]
  linarith [show 5 / (((t : ℝ) + 1) ^ 2 * pow_t) =
      4 / (((t : ℝ) + 1) ^ 2 * pow_t) + 1 / (((t : ℝ) + 1) ^ 2 * pow_t) by ring]

private theorem sw19_shift_orth_fwd {N M D i : ℕ} (hiN : i + M ≤ N) {ω : ℕ → ℝ}
    (hω_supp : ∀ s, ω s ≠ 0 → s ≤ M)
    (horth : ∀ Q : Polynomial ℝ, Q.natDegree < D → (∑ s ∈ Finset.range (M + 1), ω s * Q.eval (s : ℝ)) = 0)
    (P : Polynomial ℝ) (hP : P.natDegree < D) :
    (∑ t ∈ Finset.range (N + 1), natLiftZ ω ((t : ℤ) - (i : ℤ)) * P.eval (t : ℝ)) = 0 := by
  let T := (Finset.range (N + 1)).filter fun t => i ≤ t ∧ t - i ≤ M
  rw [← Finset.sum_subset (Finset.filter_subset (fun t => i ≤ t ∧ t - i ≤ M) (Finset.range (N + 1))) fun t ht hnt => by
    have h0 : natLiftZ ω ((t : ℤ) - (i : ℤ)) = 0 := by_contra fun h =>
      hnt (Finset.mem_filter.mpr ⟨ht, by have := natLiftZ_supp hω_supp h; omega,
        by have := natLiftZ_supp hω_supp h; omega⟩)
    rw [h0, zero_mul]]
  have hbij : (∑ t ∈ T, natLiftZ ω ((t : ℤ) - (i : ℤ)) * P.eval (t : ℝ)) =
      ∑ s ∈ Finset.range (M + 1), ω s * (P.comp (Polynomial.X + Polynomial.C (i : ℝ))).eval (s : ℝ) := by
    refine Finset.sum_bij (fun t _ => t - i)
      (fun t ht => Finset.mem_range.mpr (by dsimp [T] at ht; have := (Finset.mem_filter.mp ht).2.2; omega))
      (fun a ha b hb hab => by
        dsimp [T] at ha hb; have := (Finset.mem_filter.mp ha).2.1; have := (Finset.mem_filter.mp hb).2.1; omega)
      (fun s hs => by
        have hs' : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact ⟨s + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩)
      fun t ht => by
        dsimp [T] at ht; have hti := (Finset.mem_filter.mp ht).2.1
        dsimp only [natLiftZ]; rw [ite_t (by omega : (0 : ℤ) ≤ t - i)]
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        congr 1
        · congr 1; omega
        · congr 1; exact_mod_cast (by omega : t = t - i + i)
  have hdeg : (P.comp (Polynomial.X + Polynomial.C (i : ℝ))).natDegree < D := by
    have hdeg1 : (Polynomial.X + Polynomial.C (i : ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X])
    calc (P.comp (Polynomial.X + Polynomial.C (i : ℝ))).natDegree
        ≤ P.natDegree * (Polynomial.X + Polynomial.C (i : ℝ)).natDegree := Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hdeg1
      _ < D := by omega
  rw [hbij, horth _ hdeg]

private theorem sw19_shift_orth_bwd {N M D i : ℕ} (hMi : M ≤ i) (hiN : i ≤ N) {ω : ℕ → ℝ}
    (hω_supp : ∀ s, ω s ≠ 0 → s ≤ M)
    (horth : ∀ Q : Polynomial ℝ, Q.natDegree < D → (∑ s ∈ Finset.range (M + 1), ω s * Q.eval (s : ℝ)) = 0)
    (P : Polynomial ℝ) (hP : P.natDegree < D) :
    (∑ t ∈ Finset.range (N + 1), natLiftZ ω ((i : ℤ) - (t : ℤ)) * P.eval (t : ℝ)) = 0 := by
  let T := (Finset.range (N + 1)).filter fun t => t ≤ i ∧ i - t ≤ M
  rw [← Finset.sum_subset (Finset.filter_subset (fun t => t ≤ i ∧ i - t ≤ M) (Finset.range (N + 1))) fun t ht hnt => by
    have h0 : natLiftZ ω ((i : ℤ) - (t : ℤ)) = 0 := by_contra fun h =>
      hnt (Finset.mem_filter.mpr ⟨ht, by have := natLiftZ_supp hω_supp h; omega,
        by have := natLiftZ_supp hω_supp h; omega⟩)
    rw [h0, zero_mul]]
  have hbij : (∑ t ∈ T, natLiftZ ω ((i : ℤ) - (t : ℤ)) * P.eval (t : ℝ)) =
      ∑ s ∈ Finset.range (M + 1), ω s * (P.comp (Polynomial.C (i : ℝ) - Polynomial.X)).eval (s : ℝ) := by
    refine Finset.sum_bij (fun t _ => i - t)
      (fun t ht => Finset.mem_range.mpr (by dsimp [T] at ht; have := (Finset.mem_filter.mp ht).2.2; omega))
      (fun a ha b hb hab => by
        dsimp [T] at ha hb; have := (Finset.mem_filter.mp ha).2.1; have := (Finset.mem_filter.mp hb).2.1; omega)
      (fun s hs => by
        have hs' : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact ⟨i - s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩)
      fun t ht => by
        dsimp [T] at ht; have hit := (Finset.mem_filter.mp ht).2.1
        dsimp only [natLiftZ]; rw [ite_t (by omega : (0 : ℤ) ≤ i - t)]
        simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        congr 1
        · congr 1; omega
        · congr 1; rw [← Nat.cast_sub (by omega : i - t ≤ i), show i - (i - t) = t by omega]
  have hdeg : (P.comp (Polynomial.C (i : ℝ) - Polynomial.X)).natDegree < D := by
    have hdeg1 : (Polynomial.C (i : ℝ) - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X])
    calc (P.comp (Polynomial.C (i : ℝ) - Polynomial.X)).natDegree
        ≤ P.natDegree * (Polynomial.C (i : ℝ) - Polynomial.X).natDegree := Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hdeg1
      _ < D := by omega
  rw [hbij, horth _ hdeg]

/-- **Theorem 3.3 of Sherstov–Wu (`sw19ORDual`):** for every `ε ∈ (0, 1)`, there exist constants
`c', c'' ∈ (0, 1)` such that for all `1 ≤ n ≤ N`, there is an explicit function `ψ : ℕ → ℝ`
supported on `{0, ..., N}` with `ℓ₁`-norm `1`, `ψ 0 > (1 - ε)/2`, strict alternating signs
`(-1)^t ψ t > 0` on `{0, ..., N}`, two-sided polynomial-exponential bounds
`c' / ((t + 1)^2 2^{c'' t / √n}) ≤ |ψ t| ≤ 1 / (c' (t + 1)^2 2^{c'' t / √n})`,
and orthogonal content strictly above `c' √n`. -/
theorem sw19ORDual {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c' c'' : ℝ, 0 < c' ∧ c' < 1 ∧ 0 < c'' ∧ c'' < 1 ∧
      ∀ N n : ℕ, 1 ≤ n → n ≤ N →
        ∃ ψ : ℕ → ℝ,
          (∀ t : ℕ, ψ t ≠ 0 → t ≤ N) ∧
          (∑ t ∈ Finset.range (N + 1), |ψ t|) = 1 ∧
          (1 - ε) / 2 < ψ 0 ∧
          (∀ t : ℕ, t ≤ N → 0 < (-1 : ℝ) ^ t * ψ t) ∧
          (∀ t : ℕ, t ≤ N →
            c' / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' * (t : ℝ) / Real.sqrt n)) ≤ |ψ t| ∧
            |ψ t| ≤ 1 / (c' * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c'' * (t : ℝ) / Real.sqrt n))) ∧
          (∃ D : ℕ, c' * Real.sqrt n < (D : ℝ) ∧
            HasOrthGeOn (boxSet (fun _ : Fin 1 => N)) D (fun v : Fin 1 → ℕ => ψ (v 0))) := by
  obtain ⟨c, hc0, hc1, hB2⟩ := lemmaB2_dual (by linarith : 0 < ε / 6) (by linarith : ε / 6 < 1)
  let δ : ℝ := ε / 4
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; linarith
  let c' : ℝ := min (c / 64) (min ((1 - ε) / 4) (δ * (1 - ε / 6) / 6))
  have hc'0 : 0 < c' :=
    lt_min (by positivity) (lt_min (by linarith) (div_pos (mul_pos hδ0 (by linarith)) (by norm_num)))
  have hc'1 : c' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨c', c, hc'0, hc'1, hc0, hc1, fun N n hn hnN => ?_⟩
  let M : ℕ := (n + 1) / 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hMn : M ≤ n := by dsimp only [M]; omega
  have hMN : M ≤ N := hMn.trans hnN
  obtain ⟨ω, hω_supp, hω_l1, hω_0, hω_sign, hω_tail, ⟨D, hD_gt, hD_orth⟩⟩ := hB2 M hM1
  let Ksplit : ℕ := N - M
  have hMK : M ≤ Ksplit + 1 := by dsimp only [M, Ksplit]; omega
  let Ψ (t : ℕ) : ℝ :=
    if t ≤ N then
      ω t + δ * (
        (∑ i ∈ Finset.Icc 1 Ksplit, (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((t : ℤ) - (i : ℤ))) +
        (∑ i ∈ Finset.Icc (Ksplit + 1) N, (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (t : ℤ))))
    else 0
  have hsqrt_le : Real.sqrt M ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hMn)
  have hsqrt_M_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM1)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hterm1_nn : ∀ t i : ℕ,
      0 ≤ (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((t : ℤ) - (i : ℤ))) :=
    fun t i => by
      rw [show (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((t : ℤ) - (i : ℤ))) =
        sw19Dec c n i * ((-1 : ℝ) ^ (t + i) * natLiftZ ω ((t : ℤ) - (i : ℤ))) from by rw [pow_add]; ring]
      refine mul_nonneg sw19Dec_pos ?_
      by_cases hti : i ≤ t
      · have hnat : ((t : ℤ) - (i : ℤ)).natAbs = t - i := by omega
        have hpar : (t + i) % 2 = (t - i) % 2 := by omega
        rw [show (-1 : ℝ) ^ (t + i) = (-1 : ℝ) ^ ((t : ℤ) - (i : ℤ)).natAbs from by
          rw [hnat, ← Nat.div_add_mod (t + i) 2, ← Nat.div_add_mod (t - i) 2, hpar,
            pow_add, pow_add, pow_mul, pow_mul]; norm_num]
        exact natLiftZ_sign hω_supp hω_sign _
      · rw [show natLiftZ ω ((t : ℤ) - (i : ℤ)) = 0 by dsimp [natLiftZ]; rw [ite_f (by omega)], mul_zero]
  have hterm2_nn : ∀ t i : ℕ,
      0 ≤ (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (t : ℤ))) :=
    fun t i => by
      rw [show (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (t : ℤ))) =
        sw19Dec c n i * ((-1 : ℝ) ^ (t + i) * natLiftZ ω ((i : ℤ) - (t : ℤ))) from by rw [pow_add]; ring]
      refine mul_nonneg sw19Dec_pos ?_
      by_cases hit : t ≤ i
      · have hnat : ((i : ℤ) - (t : ℤ)).natAbs = i - t := by omega
        have hpar : (t + i) % 2 = (i - t) % 2 := by omega
        rw [show (-1 : ℝ) ^ (t + i) = (-1 : ℝ) ^ ((i : ℤ) - (t : ℤ)).natAbs from by
          rw [hnat, ← Nat.div_add_mod (t + i) 2, ← Nat.div_add_mod (i - t) 2, hpar,
            pow_add, pow_add, pow_mul, pow_mul]; norm_num]
        exact natLiftZ_sign hω_supp hω_sign _
      · rw [show natLiftZ ω ((i : ℤ) - (t : ℤ)) = 0 by dsimp [natLiftZ]; rw [ite_f (by omega)], mul_zero]
  have hΨ_sign : ∀ t ≤ N, 0 < (-1 : ℝ) ^ t * Ψ t := fun t htN => by
    dsimp only [Ψ]; rw [ite_t htN, mul_add, mul_add]
    have hω_nn : 0 ≤ (-1 : ℝ) ^ t * ω t := by
      by_cases htM : t ≤ M; exact hω_sign t htM
      have h0 : ω t = 0 := by_contra fun h => htM (hω_supp _ h); rw [h0, mul_zero]
    by_cases ht0 : t = 0
    · subst ht0
      have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 Ksplit,
          (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((0 : ℤ) - (i : ℤ)) :=
        Finset.sum_nonneg fun i _ => by simpa using hterm1_nn 0 i
      have h2 : 0 ≤ ∑ i ∈ Finset.Icc (Ksplit + 1) N,
          (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (0 : ℤ)) :=
        Finset.sum_nonneg fun i _ => by simpa using hterm2_nn 0 i
      have hω0_pos : 0 < ω 0 := by linarith
      simp only [pow_zero, one_mul, Nat.cast_zero]
      linarith [mul_nonneg hδ0.le h1, mul_nonneg hδ0.le h2]
    · have hω_pos : 0 < ω 0 := by linarith [show (0 : ℝ) < (1 - ε / 6) / 2 by linarith]
      have hhit : 0 < (-1 : ℝ) ^ t * (
          (∑ i ∈ Finset.Icc 1 Ksplit, (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((t : ℤ) - (i : ℤ))) +
          (∑ i ∈ Finset.Icc (Ksplit + 1) N, (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (t : ℤ)))) := by
        have hself : (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t * sw19Dec c n t * natLiftZ ω ((t : ℤ) - (t : ℤ))) =
            sw19Dec c n t * ω 0 := by
          have : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by
            rw [← pow_add, show t + t = 2 * t by omega, pow_mul]; norm_num
          rw [show natLiftZ ω ((t : ℤ) - (t : ℤ)) = ω 0 by simp [natLiftZ]]
          linear_combination sw19Dec c n t * ω 0 * this
        have hdec_pos : 0 < sw19Dec c n t := by
          dsimp only [sw19Dec]
          exact div_pos (by positivity) (pow_pos (by exact_mod_cast (Nat.pos_of_ne_zero ht0)) 2)
        by_cases htk : t ≤ Ksplit
        · rw [mul_add, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, htk⟩), hself,
            Finset.mul_sum]
          linarith [mul_pos hdec_pos hω_pos,
            Finset.sum_nonneg (s := (Finset.Icc 1 Ksplit).erase t) fun i _ => hterm1_nn t i,
            Finset.sum_nonneg (s := Finset.Icc (Ksplit + 1) N) fun i _ => hterm2_nn t i]
        · rw [mul_add, Finset.mul_sum, Finset.mul_sum,
            ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, htN⟩), hself]
          linarith [mul_pos hdec_pos hω_pos,
            Finset.sum_nonneg (s := Finset.Icc 1 Ksplit) fun i _ => hterm1_nn t i,
            Finset.sum_nonneg (s := (Finset.Icc (Ksplit + 1) N).erase t) fun i _ => hterm2_nn t i]
      linarith [hω_nn, mul_pos hδ0 hhit]
  have hΨ_abs : ∀ t ≤ N, |Ψ t| = |ω t| + δ * (
      (∑ i ∈ Finset.Icc 1 Ksplit, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) +
      (∑ i ∈ Finset.Icc (Ksplit + 1) N, sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))|)) := fun t htN => by
    rw [← show |(-1 : ℝ) ^ t * Ψ t| = |Ψ t| from by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul],
      abs_of_pos (hΨ_sign t htN)]
    have hexp : (-1 : ℝ) ^ t * Ψ t = (-1 : ℝ) ^ t * ω t + δ * (
        (∑ i ∈ Finset.Icc 1 Ksplit,
          (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((t : ℤ) - (i : ℤ)))) +
        (∑ i ∈ Finset.Icc (Ksplit + 1) N,
          (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (t : ℤ))))) := by
      dsimp only [Ψ]; rw [ite_t htN, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have h0 : (-1 : ℝ) ^ t * ω t = |ω t| := by
      have hnn : 0 ≤ (-1 : ℝ) ^ t * ω t := by
        by_cases htM : t ≤ M; exact hω_sign t htM
        have hz : ω t = 0 := by_contra fun h => htM (hω_supp _ h); rw [hz, mul_zero]
      rw [← abs_of_nonneg hnn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 : ∀ i ∈ Finset.Icc 1 Ksplit,
        (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((t : ℤ) - (i : ℤ))) =
          sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))| := fun i _ => by
      have heq := hterm1_nn t i
      rw [← abs_of_nonneg heq, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
        one_pow, one_pow, one_mul, one_mul, abs_of_nonneg sw19Dec_pos]
    have h2 : ∀ i ∈ Finset.Icc (Ksplit + 1) N,
        (-1 : ℝ) ^ t * ((-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - (t : ℤ))) =
          sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))| := fun i _ => by
      have heq := hterm2_nn t i
      rw [← abs_of_nonneg heq, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
        one_pow, one_pow, one_mul, one_mul, abs_of_nonneg sw19Dec_pos]
    rw [hexp, h0, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  let normΨ : ℝ := ∑ t ∈ Finset.range (N + 1), |Ψ t|
  have hω_rangeN : (∑ t ∈ Finset.range (N + 1), |ω t|) = 1 := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ N + 1)) fun t _ hnt => by
      have h0 : ω t = 0 := by_contra fun h => hnt (Finset.mem_range.mpr (Nat.lt_succ_of_le (hω_supp _ h)))
      simp [h0]]
    exact hω_l1
  have hnormΨ_ge : 1 ≤ normΨ := by
    dsimp only [normΨ]
    rw [Finset.sum_congr rfl fun t ht => hΨ_abs t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)),
      Finset.sum_add_distrib, hω_rangeN]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_nonneg (le_of_lt hδ0) (add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _))))
  have hnormΨ_le : normΨ ≤ 1 + 2 * δ := by
    dsimp only [normΨ]
    rw [Finset.sum_congr rfl fun t ht => hΨ_abs t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)),
      Finset.sum_add_distrib, hω_rangeN, ← Finset.mul_sum]
    have hshift1 : (∑ t ∈ Finset.range (N + 1), ∑ i ∈ Finset.Icc 1 Ksplit,
          sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) ≤ ∑ i ∈ Finset.Icc 1 Ksplit, sw19Dec c n i := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ => ?_; rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right sw19Dec_pos
        (sw19_inj_shift_l1_le hω_supp hω_l1 _ (fun t => (t : ℤ) - (i : ℤ)) fun a _ b _ h => by
          have h' : (a : ℤ) - (i : ℤ) = (b : ℤ) - (i : ℤ) := h; omega)
    have hshift2 : (∑ t ∈ Finset.range (N + 1), ∑ i ∈ Finset.Icc (Ksplit + 1) N,
          sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))|) ≤ ∑ i ∈ Finset.Icc (Ksplit + 1) N, sw19Dec c n i := by
      rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ => ?_; rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right sw19Dec_pos
        (sw19_inj_shift_l1_le hω_supp hω_l1 _ (fun t => (i : ℤ) - (t : ℤ)) fun a _ b _ h => by
          have h' : (i : ℤ) - (a : ℤ) = (i : ℤ) - (b : ℤ) := h; omega)
    have hdec_sum : (∑ i ∈ Finset.Icc 1 Ksplit, sw19Dec c n i) +
        (∑ i ∈ Finset.Icc (Ksplit + 1) N, sw19Dec c n i) ≤ 2 := by
      have hle : ∀ i ∈ Finset.Icc 1 N, sw19Dec c n i ≤ (1 : ℝ) / (i : ℝ) ^ 2 := fun i hi => by
        dsimp only [sw19Dec]
        rw [div_le_div_iff_of_pos_right
          (by exact_mod_cast (by have := (Finset.mem_Icc.mp hi).1; nlinarith : 0 < i ^ 2))]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by linarith [show 0 ≤ c * (i : ℝ) / Real.sqrt n by positivity])
      have hdisj : Disjoint (Finset.Icc 1 Ksplit) (Finset.Icc (Ksplit + 1) N) :=
        Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      have hunion : Finset.Icc 1 Ksplit ∪ Finset.Icc (Ksplit + 1) N ⊆ Finset.Icc 1 N := fun i hi => by
        rcases Finset.mem_union.mp hi with h1 | h2
        · rcases Finset.mem_Icc.mp h1 with ⟨a, b⟩; exact Finset.mem_Icc.mpr ⟨a, by dsimp [Ksplit] at b; omega⟩
        · rcases Finset.mem_Icc.mp h2 with ⟨a, b⟩; exact Finset.mem_Icc.mpr ⟨by omega, b⟩
      rw [← Finset.sum_union hdisj]
      exact (Finset.sum_le_sum fun i hi => hle i (hunion hi)).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans
          (sum_one_div_sq_real_le_two _ fun i hi => (Finset.mem_Icc.mp hi).1))
    rw [Finset.sum_add_distrib]
    nlinarith [hshift1, hshift2, hdec_sum]
  let ψ : ℕ → ℝ := fun t => Ψ t / normΨ
  have hnormΨ_pos : 0 < normΨ := by linarith
  have hψ_l1 : (∑ t ∈ Finset.range (N + 1), |ψ t|) = 1 := by
    have hcast : (∑ t ∈ Finset.range (N + 1), |ψ t|) = ∑ t ∈ Finset.range (N + 1), (|Ψ t| / normΨ) :=
      Finset.sum_congr rfl fun t _ => by dsimp only [ψ]; rw [abs_div, abs_of_pos hnormΨ_pos]
    rw [hcast, ← Finset.sum_div, div_self (ne_of_gt hnormΨ_pos)]
  have hψ0_gt : (1 - ε) / 2 < ψ 0 := by
    have hΨ0_ge : (1 - ε / 6) / 2 < Ψ 0 := by
      dsimp only [Ψ]; rw [ite_t (Nat.zero_le N)]
      have h1nn : 0 ≤ ∑ i ∈ Finset.Icc 1 Ksplit,
          (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω (((0 : ℕ) : ℤ) - (i : ℤ)) :=
        Finset.sum_nonneg fun i _ => by simpa using hterm1_nn 0 i
      have h2nn : 0 ≤ ∑ i ∈ Finset.Icc (Ksplit + 1) N,
          (-1 : ℝ) ^ i * sw19Dec c n i * natLiftZ ω ((i : ℤ) - ((0 : ℕ) : ℤ)) :=
        Finset.sum_nonneg fun i _ => by simpa using hterm2_nn 0 i
      exact lt_add_of_lt_of_nonneg hω_0 (mul_nonneg (le_of_lt hδ0) (add_nonneg h1nn h2nn))
    have hcross : (1 - ε) / 2 ≤ ((1 - ε / 6) / 2) / (1 + 2 * δ) := by
      rw [le_div_iff₀ (by positivity)]; dsimp only [δ]; nlinarith
    have hΨ0_nn : 0 ≤ Ψ 0 := by linarith
    exact lt_of_le_of_lt hcross
      ((div_lt_div_of_pos_right hΨ0_ge (by positivity : 0 < 1 + 2 * δ)).trans_le
        (div_le_div_of_nonneg_left hΨ0_nn hnormΨ_pos hnormΨ_le))
  refine ⟨ψ, fun t ht => by by_contra hgt; exact ht (by simp [ψ, Ψ, hgt]), hψ_l1, hψ0_gt,
    fun t htN => by
      rw [show (-1 : ℝ) ^ t * ψ t = ((-1 : ℝ) ^ t * Ψ t) / normΨ by dsimp only [ψ]; ring]
      exact div_pos (hΨ_sign t htN) hnormΨ_pos,
    fun t htN => ⟨?_, ?_⟩, ⟨D, ?_, ?_⟩⟩
  · by_cases ht0 : t = 0
    · subst ht0
      have h1 : c' ≤ (1 - ε) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hψ0_abs : (1 - ε) / 2 ≤ |ψ 0| := le_trans (le_of_lt hψ0_gt) (le_abs_self _)
      simp only [Nat.cast_zero, zero_add, one_pow, mul_zero, zero_div, Real.rpow_zero, mul_one, div_one]
      linarith
    · have hΨt_lb : δ * sw19Dec c n t * ω 0 ≤ |Ψ t| := by
        rw [hΨ_abs t htN]
        have hself : sw19Dec c n t * |ω 0| ≤
            (∑ i ∈ Finset.Icc 1 Ksplit, sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|) +
            ∑ i ∈ Finset.Icc (Ksplit + 1) N, sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))| := by
          have hω0z : |natLiftZ ω ((t : ℤ) - (t : ℤ))| = |ω 0| := by simp [natLiftZ]
          have ht1_lb : 1 ≤ t := Nat.pos_of_ne_zero ht0
          by_cases htk : t ≤ Ksplit
          · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _))
            calc sw19Dec c n t * |ω 0| = sw19Dec c n t * |natLiftZ ω ((t : ℤ) - (t : ℤ))| := by rw [hω0z]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun i => sw19Dec c n i * |natLiftZ ω ((t : ℤ) - (i : ℤ))|)
                  (fun _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _)) (Finset.mem_Icc.mpr ⟨ht1_lb, htk⟩)
          · refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _)) ?_
            calc sw19Dec c n t * |ω 0| = sw19Dec c n t * |natLiftZ ω ((t : ℤ) - (t : ℤ))| := by rw [hω0z]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun i => sw19Dec c n i * |natLiftZ ω ((i : ℤ) - (t : ℤ))|)
                  (fun _ _ => mul_nonneg sw19Dec_pos (abs_nonneg _))
                  (Finset.mem_Icc.mpr ⟨Nat.lt_of_not_ge htk, htN⟩)
        have hω0_pos : 0 < ω 0 := by linarith [show (0 : ℝ) < (1 - ε / 6) / 2 by linarith]
        rw [← abs_of_pos hω0_pos]; nlinarith [abs_nonneg (ω t)]
      have hc'δ : c' ≤ δ * (1 - ε / 6) / 6 := (min_le_right _ _).trans (min_le_right _ _)
      have hnorm_le32 : normΨ ≤ 3 / 2 := by linarith
      have hω0' : (1 - ε / 6) / 2 ≤ ω 0 := le_of_lt hω_0
      have hω0_nn : 0 ≤ ω 0 := by linarith [show (0 : ℝ) < (1 - ε / 6) / 2 by linarith]
      have hc'_mul : c' * normΨ ≤ δ * ω 0 := by nlinarith
      have ht_sq : (t : ℝ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ t by positivity]
      have hpow_pos : 0 < (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n) := by positivity
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hdec_eq : sw19Dec c n t = ((2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))⁻¹ / (t : ℝ) ^ 2 := by
        dsimp only [sw19Dec]; rw [Real.rpow_neg (by norm_num)]
      calc c' / (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))
          ≤ (δ * ω 0) / (normΨ * (t : ℝ) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc c' * (normΨ * (t : ℝ) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))
                = (c' * normΨ) * (t : ℝ) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n) := by ring
              _ ≤ (δ * ω 0) * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hc'_mul ht_sq (by positivity) (mul_nonneg (le_of_lt hδ0) hω0_nn))
                    (le_of_lt hpow_pos)
              _ = δ * ω 0 * (((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)) := by ring
        _ = (δ * (((2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n))⁻¹ / (t : ℝ) ^ 2) * ω 0) / normΨ := by field_simp
        _ = (δ * sw19Dec c n t * ω 0) / normΨ := by rw [← hdec_eq]
        _ ≤ |Ψ t| / normΨ := div_le_div_of_nonneg_right hΨt_lb (le_of_lt hnormΨ_pos)
        _ = |ψ t| := by dsimp only [ψ]; rw [abs_div, abs_of_pos hnormΨ_pos]
  · have hpow_ub : |ψ t| ≤ |Ψ t| := by
      dsimp only [ψ]; rw [abs_div, abs_of_pos hnormΨ_pos]
      exact div_le_self (abs_nonneg _) hnormΨ_ge
    by_cases ht0 : t = 0
    · subst ht0
      have h0_le : |ψ 0| ≤ 1 :=
        (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ N))).trans_eq hψ_l1
      calc |ψ 0| ≤ 1 := h0_le
        _ ≤ 1 / c' := (one_le_div hc'0).mpr (le_of_lt hc'1)
        _ = _ := by simp
    · let pow_t : ℝ := (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt n)
      have hpow_t_pos : 0 < pow_t := by dsimp only [pow_t]; positivity
      have ht1 : 1 ≤ t := by omega
      have hω0_le1 : |ω 0| ≤ 1 :=
        (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ M))).trans_eq hω_l1
      have hωt_ub : |ω t| ≤ (1 / c) / (((t : ℝ) + 1) ^ 2 * pow_t) := by
        by_cases htM : t ≤ M
        · have hbase := hω_tail t ht1 htM
          have hsqrt_cmp : pow_t ≤ (2 : ℝ) ^ (c * (t : ℝ) / Real.sqrt M) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_div_of_nonneg_left (by positivity) hsqrt_M_pos hsqrt_le)
          refine hbase.trans ?_
          dsimp only [pow_t]
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_cmp (by positivity)) (le_of_lt hc0)
        · have h0 : ω t = 0 := by_contra fun h => htM (hω_supp _ h)
          rw [h0, abs_zero]; positivity
      have hsub1 : Finset.Icc 1 Ksplit ⊆ Finset.Icc 1 N := fun i hi => by
        rcases Finset.mem_Icc.mp hi with ⟨a, b⟩; exact Finset.mem_Icc.mpr ⟨a, by dsimp [Ksplit] at b; omega⟩
      have hsub2 : Finset.Icc (Ksplit + 1) N ⊆ Finset.Icc 1 N := fun i hi => by
        rcases Finset.mem_Icc.mp hi with ⟨a, b⟩; exact Finset.mem_Icc.mpr ⟨by omega, b⟩
      have hs1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
        mul_nonneg sw19Dec_pos (abs_nonneg _)).trans
        (sw19_conv1_ub ht1 hM1 hMn hc0 hω_supp hω0_le1 hω_tail)
      have hs2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ =>
        mul_nonneg sw19Dec_pos (abs_nonneg _)).trans
        (sw19_conv2_ub (n := n) ht1 hc0 hω_supp hω_l1 hω0_le1)
      have hΨt_ub : |Ψ t| ≤ (1 / c + δ * (36 / c + 9)) / (((t : ℝ) + 1) ^ 2 * pow_t) := by
        rw [hΨ_abs t htN]
        calc |ω t| + δ * _ ≤ (1 / c) / (((t : ℝ) + 1) ^ 2 * pow_t) +
                δ * ((36 / c + 4) / (((t : ℝ) + 1) ^ 2 * pow_t) + 5 / (((t : ℝ) + 1) ^ 2 * pow_t)) := by gcongr
          _ = (1 / c + δ * (36 / c + 9)) / (((t : ℝ) + 1) ^ 2 * pow_t) := by ring
      have hc_num : 1 / c + δ * (36 / c + 9) ≤ 1 / c' := by
        have hc'c : c' ≤ c / 64 := min_le_left _ _
        have h9 : (9 : ℝ) ≤ 9 / c := (le_div_iff₀ hc0).mpr (by linarith)
        have h45 : 36 / c + 9 ≤ 45 / c := by
          have : 36 / c + 9 / c = 45 / c := by rw [← add_div]; norm_num
          linarith
        have hδ1 : δ * (36 / c + 9) ≤ 45 / c :=
          (mul_le_mul (by linarith) h45 (by positivity) zero_le_one).trans_eq (one_mul _)
        have h64 : 1 / c + δ * (36 / c + 9) ≤ 64 / c := by
          have h1 : 1 / c + 45 / c = 46 / c := by rw [← add_div]; norm_num
          have h2 : 46 / c ≤ 64 / c := div_le_div_of_nonneg_right (by norm_num) hc0.le
          linarith
        have h64c' : 64 / c ≤ 1 / c' := by rw [div_le_div_iff₀ hc0 hc'0]; linarith
        exact h64.trans h64c'
      calc |ψ t| ≤ |Ψ t| := hpow_ub
        _ ≤ (1 / c + δ * (36 / c + 9)) / (((t : ℝ) + 1) ^ 2 * pow_t) := hΨt_ub
        _ ≤ (1 / c') / (((t : ℝ) + 1) ^ 2 * pow_t) := div_le_div_of_nonneg_right hc_num (by positivity)
        _ = 1 / (c' * ((t : ℝ) + 1) ^ 2 * pow_t) := by rw [div_div, ← mul_assoc]
  · calc c' * Real.sqrt n ≤ (c / 2) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) (by positivity)
      _ ≤ (c / 2) * (Real.sqrt 2 * Real.sqrt M) := by
          have : Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt M := by
            rw [← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt (by exact_mod_cast (by dsimp only [M]; omega : n ≤ 2 * M))
          gcongr
      _ < c * Real.sqrt M := by
          have hsqrt2 : Real.sqrt 2 < 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          calc (c / 2) * (Real.sqrt 2 * Real.sqrt M) < (c / 2) * (2 * Real.sqrt M) := by gcongr
            _ = c * Real.sqrt M := by ring
      _ < D := hD_gt
  · refine hasOrthGeOn_fin1_of_poly1D (fun t ht => by by_contra hgt; exact ht (by simp [ψ, Ψ, hgt])) fun P hP => by
      have hcon : (∑ t ∈ Finset.range (N + 1), ψ t * P.eval (t : ℝ)) =
          normΨ⁻¹ * ∑ t ∈ Finset.range (N + 1), Ψ t * P.eval (t : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by dsimp only [ψ]; ring
      rw [hcon]
      have horth_base : ∀ Q : Polynomial ℝ, Q.natDegree < D →
          (∑ s ∈ Finset.range (M + 1), ω s * Q.eval (s : ℝ)) = 0 := poly1D_orth_of_fin1 hD_orth
      have hterm0 : (∑ t ∈ Finset.range (N + 1), ω t * P.eval (t : ℝ)) = 0 := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ N + 1)) fun t _ hnt => by
          have h0 : ω t = 0 := by_contra fun h => hnt (Finset.mem_range.mpr (Nat.lt_succ_of_le (hω_supp _ h)))
          simp [h0]]
        exact horth_base P hP
      have hΨ_orth : (∑ t ∈ Finset.range (N + 1), Ψ t * P.eval (t : ℝ)) = 0 := by
        have hterm_eq : ∀ t ∈ Finset.range (N + 1),
            Ψ t * P.eval (t : ℝ) = ω t * P.eval (t : ℝ) + δ * (
              (∑ i ∈ Finset.Icc 1 Ksplit, (-1 : ℝ) ^ i * sw19Dec c n i *
                (natLiftZ ω ((t : ℤ) - (i : ℤ)) * P.eval (t : ℝ))) +
              (∑ i ∈ Finset.Icc (Ksplit + 1) N, (-1 : ℝ) ^ i * sw19Dec c n i *
                (natLiftZ ω ((i : ℤ) - (t : ℤ)) * P.eval (t : ℝ)))) := fun t ht => by
          dsimp only [Ψ]; rw [ite_t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), add_mul, mul_assoc, add_mul,
            Finset.sum_mul, Finset.sum_mul]
          congr 2; congr 1
          · refine Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [hterm0, zero_add, Finset.sum_comm, Finset.sum_comm (s := Finset.range (N + 1))]
        rw [Finset.sum_eq_zero fun i hi => by
            have hiK : i + M ≤ N := by have := (Finset.mem_Icc.mp hi).2; dsimp [Ksplit] at this; omega
            rw [← Finset.mul_sum, sw19_shift_orth_fwd hiK hω_supp horth_base P hP, mul_zero],
          Finset.sum_eq_zero fun i hi => by
            rcases Finset.mem_Icc.mp hi with ⟨hik, hiN⟩
            rw [← Finset.mul_sum, sw19_shift_orth_bwd (hMK.trans hik) hiN hω_supp horth_base P hP, mul_zero],
          add_zero, mul_zero]
      rw [hΨ_orth, mul_zero]

end PNP.SW19SmoothORDualCore
