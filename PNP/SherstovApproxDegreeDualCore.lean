/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Boolean Fourier Analysis, Dual Polynomials, & Approximate / Threshold Degree

This module establishes the Boolean Fourier and linear-programming duality foundations for
Alexander A. Sherstov's *The Pattern Matrix Method* (*SIAM J. Comput.* 40(6):1969–2000, 2011,
`doi:10.1137/080733644`; *STOC 2008*, pp. 85–94, `doi:10.1145/1374376.1374392`), 100%
unconditionally in Lean 4 using only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Boolean Fourier Transform & Degree-`d` Polynomial Subspaces (`Section 1`):**
   - Defines `{±1}` sign encoding `sgn`, Walsh characters `walshChi S x`, Fourier coefficients
     `fourierCoeff φ S`, exact Fourier inversion (`fourier_expansion`), Plancherel, and Parseval
     (`parseval_identity`).
   - Proves exact equivalence between the Walsh span `polySubmodule n d` of degree `≤ d`, the
     multilinear `{0, 1}` monomial span `mlSpan n d`, and functions whose Fourier coefficients
     above degree `d` vanish (`mem_polySubmodule_iff_fourier`).

2. **Approximate Degree `deg_ε(f)` & Threshold Degree `deg_±(f)` Duality (`Section 2`):**
   - Defines `HasApproxDegLe f ε d` (`∃ p ∈ polySubmodule n d, ∀ x, |f x - p x| ≤ ε`),
     `HasThresholdDegLe f d` (`∃ p ∈ polySubmodule n d, ∀ x, 0 < f x * p x`), and the dual
     witness predicates `IsApproxDual` and `IsThresholdDual`.
   - Proves exact LP strong duality via Hahn–Banach separation (`geometric_hahn_banach_compact_closed`
     and `geometric_hahn_banach_point_closed`):
     - `approxDeg_gt_iff_exists_dual`: `¬ HasApproxDegLe f ε d ↔ ∃ ψ, IsApproxDual f ε d ψ`.
     - `thresholdDeg_gt_iff_exists_dual`: for `±1`-valued `f`,
       `¬ HasThresholdDegLe f d ↔ ∃ ψ, IsThresholdDual f d ψ`.
   - Proves constant-factor error amplification `approxDeg_two_thirds_le_81_mul_one_third` via
     4-fold composition of the degree-3 odd amplifier `(3 t - t³) / 2`.

3. **Markov Brothers' Inequality, Symmetrization, & Concrete Lower Bounds (`Section 3`):**
   - Derives `markov_deriv_bound` (`|P'(x)| ≤ 2 d² M` on `[-1, 1]`) in a short proof from
     Mathlib's `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`.
   - Proves block-weight symmetrization (`block_symmetrize_univariate_exists` and
     `single_symmetrize_exists`).
   - Establishes concrete lower bounds and explicit dual polynomials for:
     - `PARITY_n`: exact `deg_ε(PARITY_n) = n` for all `0 ≤ ε < 1` and `deg_±(PARITY_n) = n`, with
       smooth flat dual `parityDual n` (`|parityDual n x| = 2^{-n}`).
     - `OR_n` / `AND_n`: Nisan–Szegedy bound `8 d² < n → ¬ HasApproxDegLe (sgnFn orBool) (1/3) d`
       (`Ω(√n)`) and corresponding dual polynomial witness `or_exists_approxDual`.
     - Minsky–Papert `AC⁰` depth-2 DNF `OR_m ∘ AND_{4m²}`: exact threshold-degree lower bound
       `d < m → ¬ HasThresholdDegLe (sgnFn (minskyPapertBool m)) d` (`Ω(N^{1/3})`) and dual
       witness `minskyPapert_exists_thresholdDual`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.SherstovApproxDegreeDualCore

open scoped BigOperators
open Polynomial

/-! ## Section 1: Boolean Fourier Analysis & Degree-`d` Polynomial Subspaces -/

/-- Exact `{±1}` sign encoding of a Boolean: `false ↦ 1`, `true ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- `sgn` turns Boolean XOR into real multiplication. -/
@[simp] theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

/-- Squaring `sgn b` always yields `1`. -/
@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

/-- Absolute value of `sgn b` is always `1`. -/
@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

/-- `sgn b` is nonzero. -/
@[simp] theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> norm_num [sgn]

/-- Sign-valued Boolean function `sgnFn f x := sgn (f x)`. -/
def sgnFn {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → ℝ :=
  fun x => sgn (f x)

/-- Every `sgnFn f` has unit magnitude everywhere. -/
@[simp] theorem abs_sgnFn {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    |sgnFn f x| = 1 :=
  abs_sgn (f x)

/-- Squaring `sgnFn f x` gives `1`. -/
@[simp] theorem sgnFn_mul_self {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    sgnFn f x * sgnFn f x = 1 :=
  sgn_mul_self (f x)

/-- Walsh character `χ_S(x) = ∏ i ∈ S, sgn (x i)`. -/
def walshChi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- `walshChi` of the empty set is constantly `1`. -/
@[simp] theorem walshChi_empty {n : ℕ} (x : Fin n → Bool) :
    walshChi (n := n) ∅ x = 1 := by
  simp [walshChi]

/-- `walshChi S (x ⊕ y) = walshChi S x * walshChi S y`. -/
theorem walshChi_xor {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    walshChi S (fun i => xor (x i) (y i)) = walshChi S x * walshChi S y := by
  simp only [walshChi, sgn_xor, Finset.prod_mul_distrib]

/-- Product of two Walsh characters equals the character of their symmetric difference. -/
theorem walshChi_mul_walshChi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walshChi S x * walshChi T x = walshChi (symmDiff S T) x := by
  classical
  have hS : walshChi S x = ∏ i : Fin n, if i ∈ S then sgn (x i) else 1 := by
    rw [walshChi, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  have hT : walshChi T x = ∏ i : Fin n, if i ∈ T then sgn (x i) else 1 := by
    rw [walshChi, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  have hD : walshChi (symmDiff S T) x =
      ∏ i : Fin n, if i ∈ symmDiff S T then sgn (x i) else 1 := by
    rw [walshChi, ← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  rw [hS, hT, hD, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
    simp [symmDiff, hiS, hiT, sgn_mul_self]

/-- Squaring `walshChi S x` always yields `1`. -/
@[simp] theorem walshChi_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChi S x * walshChi S x = 1 := by
  rw [walshChi_mul_walshChi, symmDiff_self, Finset.bot_eq_empty, walshChi_empty]

/-- Absolute value of `walshChi S x` is always `1`. -/
@[simp] theorem abs_walshChi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |walshChi S x| = 1 := by
  rw [walshChi, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_sgn (x i)

/-- Dual Walsh-sum identity: `∑ S, χ_S x * χ_S y = if x = y then 2^n else 0`. -/
theorem sum_walshChi_eval {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), walshChi S x * walshChi S y) =
      if x = y then (2 ^ n : ℝ) else 0 := by
  have hprod : (∑ S : Finset (Fin n), walshChi S x * walshChi S y) =
      ∏ i : Fin n, (1 + sgn (x i) * sgn (y i)) := by
    rw [Finset.prod_one_add]
    have huniv : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [walshChi, Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    simp [sgn_mul_self]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all [sgn]

/-- Expectation of a single Walsh character over the Boolean hypercube. -/
theorem sum_walshChi {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, walshChi S x) = if S = ∅ then (2 ^ n : ℝ) else 0 := by
  have hprod : (∑ x : Fin n → Bool, walshChi S x) =
      ∏ i : Fin n, ∑ b : Bool, if i ∈ S then sgn b else 1 := by
    have hrewrite : ∀ x : Fin n → Bool,
        walshChi S x = ∏ i : Fin n, if i ∈ S then sgn (x i) else 1 := by
      intro x
      rw [walshChi, ← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun _ _ => rfl
    simp_rw [hrewrite]
    exact (Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)).symm
  rw [hprod]
  by_cases hS : S = ∅
  · subst hS
    simp
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀, sgn]

/-- Orthogonality of Walsh characters: `∑ x, χ_S x * χ_T x = if S = T then 2^n else 0`. -/
theorem sum_walshChi_mul {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Fin n → Bool, walshChi S x * walshChi T x) =
      if S = T then (2 ^ n : ℝ) else 0 := by
  simp_rw [walshChi_mul_walshChi, sum_walshChi]
  by_cases h : S = T
  · subst h
    simp
  · have hne : symmDiff S T ≠ ∅ := by
      intro heq
      exact h (symmDiff_eq_bot.mp (Finset.bot_eq_empty ▸ heq))
    simp [h, hne]

/-- Boolean Fourier coefficient `φ̂(S) = 2^{-n} ∑ x, φ(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (φ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Fin n → Bool, φ x * walshChi S x

/-- Scaling law for `fourierCoeff`. -/
theorem fourierCoeff_smul {n : ℕ} (c : ℝ) (φ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (c • φ) S = c * fourierCoeff φ S := by
  simp only [fourierCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Additivity of `fourierCoeff`. -/
theorem fourierCoeff_add {n : ℕ} (φ ψ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (φ + ψ) S = fourierCoeff φ S + fourierCoeff ψ S := by
  simp only [fourierCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Fourier coefficients of a single Walsh character `walshChi T`. -/
theorem fourierCoeff_walshChi {n : ℕ} (S T : Finset (Fin n)) :
    fourierCoeff (walshChi T) S = if T = S then 1 else 0 := by
  simp only [fourierCoeff]
  have hsum : (∑ x : Fin n → Bool, walshChi T x * walshChi S x) =
      if T = S then (2 ^ n : ℝ) else 0 := sum_walshChi_mul T S
  rw [hsum]
  split_ifs with h
  · have hpos : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    exact_mod_cast inv_mul_cancel₀ hpos
  · simp

/-- Exact Boolean Fourier inversion: `φ x = ∑ S, φ̂(S) χ_S x`. -/
theorem fourier_expansion {n : ℕ} (φ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    φ x = ∑ S : Finset (Fin n), fourierCoeff φ S * walshChi S x := by
  have h1 : (∑ S : Finset (Fin n), fourierCoeff φ S * walshChi S x) =
      ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ y : Fin n → Bool,
        φ y * ∑ S : Finset (Fin n), walshChi S y * walshChi S x := by
    simp only [fourierCoeff, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  have h2 : (∑ y : Fin n → Bool, φ y * ∑ S : Finset (Fin n), walshChi S y * walshChi S x) =
      ((2 ^ n : ℕ) : ℝ) * φ x := by
    have hterm : ∀ y : Fin n → Bool,
        φ y * (∑ S : Finset (Fin n), walshChi S y * walshChi S x) =
        if y = x then ((2 ^ n : ℕ) : ℝ) * φ x else 0 := by
      intro y
      rw [sum_walshChi_eval y x]
      split_ifs with h
      · subst h; push_cast; ring
      · simp
    simp_rw [hterm]
    simp
  rw [h2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Exact Plancherel identity: `2^{-n} ∑ x, φ(x) ψ(x) = ∑ S, φ̂(S) ψ̂(S)`. -/
theorem plancherel_identity {n : ℕ} (φ ψ : (Fin n → Bool) → ℝ) :
    ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Fin n → Bool, φ x * ψ x =
      ∑ S : Finset (Fin n), fourierCoeff φ S * fourierCoeff ψ S := by
  have hL : ∀ x : Fin n → Bool, φ x * ψ x =
      ∑ S : Finset (Fin n), fourierCoeff φ S * (ψ x * walshChi S x) := by
    intro x
    conv_lhs => rw [fourier_expansion φ x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hL]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only [fourierCoeff]
  rw [← Finset.mul_sum]
  ring

/-- Exact Parseval identity: `2^{-n} ∑ x, φ(x)^2 = ∑ S, φ̂(S)^2`. -/
theorem parseval_identity {n : ℕ} (φ : (Fin n → Bool) → ℝ) :
    ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Fin n → Bool, φ x ^ 2 =
      ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 := by
  simpa only [sq] using plancherel_identity φ φ

/-- Bound on each Fourier coefficient from the `ℓ₁` norm: `|φ̂(S)| ≤ 2^{-n} ∑ x, |φ x|`. -/
theorem abs_fourierCoeff_le_l1 {n : ℕ} (φ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    |fourierCoeff φ S| ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : Fin n → Bool, |φ x| := by
  rw [fourierCoeff, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |∑ x : Fin n → Bool, φ x * walshChi S x|
      ≤ ∑ x : Fin n → Bool, |φ x * walshChi S x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin n → Bool, |φ x| := by
        refine Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_walshChi, mul_one]

/-- Degree-`≤ d` multilinear polynomial subspace over `Fin n → Bool`, spanned by all Walsh
characters `walshChi S` with `S.card ≤ d`. -/
noncomputable def polySubmodule (n d : ℕ) : Submodule ℝ ((Fin n → Bool) → ℝ) :=
  Submodule.span ℝ { g : (Fin n → Bool) → ℝ | ∃ S : Finset (Fin n), S.card ≤ d ∧ g = walshChi S }

/-- Every Walsh character of cardinality `≤ d` lies in `polySubmodule n d`. -/
theorem walshChi_mem_polySubmodule {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    walshChi S ∈ polySubmodule n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Any finite linear combination of Walsh characters of cardinality `≤ d` lies in
`polySubmodule n d`. -/
theorem sum_walshChi_mem_polySubmodule {n d : ℕ} (c : Finset (Fin n) → ℝ) :
    (fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
      c S * walshChi S x) ∈ polySubmodule n d := by
  have heq : (fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
      c S * walshChi S x) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d), c S • walshChi S := by
    ext x
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun S hS =>
    Submodule.smul_mem _ _ (walshChi_mem_polySubmodule (Finset.mem_filter.mp hS).2)

/-- `{0, 1}` multilinear indicator monomial `∏ i ∈ T, (if x i then 1 else 0)`. -/
def mlMonomial {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  if ∀ i ∈ T, x i = true then 1 else 0

/-- Expansion of `walshChi S` in `{0, 1}` multilinear indicator monomials of size `≤ S.card`. -/
theorem walshChi_eq_mlSum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChi S x = ∑ T ∈ S.powerset, (-2 : ℝ) ^ T.card * mlMonomial T x := by
  have hsgn : ∀ i : Fin n, sgn (x i) = 1 + (-2 : ℝ) * (if x i = true then 1 else 0) := by
    intro i; cases x i <;> norm_num [sgn]
  rw [walshChi]
  simp_rw [hsgn]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  dsimp only [mlMonomial]
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [h i hi]
  · push Not at h
    obtain ⟨i₀, hi₀, hxi⟩ := h
    have hfalse : x i₀ = false := Bool.eq_false_iff.mpr hxi
    exact Finset.prod_eq_zero hi₀ (by simp [hfalse])

/-- Expansion of `mlMonomial T` in Walsh characters `walshChi S` of size `≤ T.card`. -/
theorem mlMonomial_eq_walshSum {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    mlMonomial T x =
      ((2 ^ T.card : ℕ) : ℝ)⁻¹ * ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * walshChi S x := by
  have hind : mlMonomial T x = ∏ i ∈ T, ((1 : ℝ) + (-1 : ℝ) * sgn (x i)) / 2 := by
    dsimp only [mlMonomial]
    split_ifs with h
    · exact (Finset.prod_eq_one fun i hi => by norm_num [h i hi, sgn]).symm
    · push Not at h
      obtain ⟨i₀, hi₀, hxi⟩ := h
      have hfalse : x i₀ = false := Bool.eq_false_iff.mpr hxi
      exact (Finset.prod_eq_zero hi₀ (by norm_num [hfalse, sgn])).symm
  rw [hind]
  have hdiv : (∏ i ∈ T, ((1 : ℝ) + (-1 : ℝ) * sgn (x i)) / 2) =
      ((2 ^ T.card : ℕ) : ℝ)⁻¹ * ∏ i ∈ T, ((1 : ℝ) + (-1 : ℝ) * sgn (x i)) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
    push_cast
    ring
  rw [hdiv]
  congr 1
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, walshChi]

/-- `mlMonomial T` belongs to `polySubmodule n d` whenever `T.card ≤ d`. -/
theorem mlMonomial_mem_polySubmodule {n d : ℕ} {T : Finset (Fin n)} (hT : T.card ≤ d) :
    mlMonomial T ∈ polySubmodule n d := by
  have heq : mlMonomial T =
      ((2 ^ T.card : ℕ) : ℝ)⁻¹ •
        ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card • walshChi S := by
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mlMonomial_eq_walshSum T x
  rw [heq]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS => ?_)
  have hS_le : S.card ≤ d := le_trans (Finset.card_le_card (Finset.mem_powerset.mp hS)) hT
  exact Submodule.smul_mem _ _ (walshChi_mem_polySubmodule hS_le)

/-- Every `p ∈ polySubmodule n d` has zero Fourier coefficients at cardinalities `> d`. -/
theorem fourierCoeff_eq_zero_of_mem_polySubmodule {n d : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ polySubmodule n d) {S : Finset (Fin n)} (hS : d < S.card) :
    fourierCoeff p S = 0 := by
  induction hp using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨T, hTd, rfl⟩ := hg
      rw [fourierCoeff_walshChi]
      split_ifs with hTS
      · subst hTS; omega
      · rfl
  | zero => simp [fourierCoeff]
  | add x y _ _ hx hy => rw [fourierCoeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [fourierCoeff_smul, hx, mul_zero]

/-- Exact Fourier characterization of `polySubmodule n d`: `p` has degree `≤ d` iff all Fourier
coefficients of order `> d` vanish. -/
theorem mem_polySubmodule_iff_fourier {n d : ℕ} (p : (Fin n → Bool) → ℝ) :
    p ∈ polySubmodule n d ↔ ∀ S : Finset (Fin n), d < S.card → fourierCoeff p S = 0 := by
  constructor
  · intro hp S hS
    exact fourierCoeff_eq_zero_of_mem_polySubmodule hp hS
  · intro hzero
    have heq : p = fun x =>
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
          fourierCoeff p S * walshChi S x := by
      ext x
      rw [fourier_expansion p x,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card ≤ d)]
      have hrest : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card ≤ d),
          fourierCoeff p S * walshChi S x) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hlt : d < S.card := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2
        rw [hzero S hlt, zero_mul]
      rw [hrest, add_zero]
    rw [heq]
    exact sum_walshChi_mem_polySubmodule (fourierCoeff p)

/-- `{0, 1}` monomial span characterization: `p ∈ polySubmodule n d` iff `p` is a linear
combination of `mlMonomial T` with `T.card ≤ d`. -/
theorem mem_polySubmodule_iff_mlSum {n d : ℕ} (p : (Fin n → Bool) → ℝ) :
    p ∈ polySubmodule n d ↔ ∃ c : Finset (Fin n) → ℝ,
      ∀ x, p x = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
        c T * mlMonomial T x := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨S, hSd, rfl⟩ := hg
        refine ⟨fun T => if T ⊆ S then (-2 : ℝ) ^ T.card else 0, fun x => ?_⟩
        rw [walshChi_eq_mlSum]
        have h1 : (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
            (if T ⊆ S then (-2 : ℝ) ^ T.card else 0) * mlMonomial T x) =
            ∑ T ∈ (Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d)).filter (· ⊆ S),
              (-2 : ℝ) ^ T.card * mlMonomial T x := by
          have hite : ∀ T : Finset (Fin n),
              (if T ⊆ S then (-2 : ℝ) ^ T.card else 0) * mlMonomial T x =
                if T ⊆ S then (-2 : ℝ) ^ T.card * mlMonomial T x else 0 := fun T => by
            split_ifs <;> ring
          simp_rw [hite]
          rw [← Finset.sum_filter]
        rw [h1]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
        constructor
        · intro hsub; exact ⟨le_trans (Finset.card_le_card hsub) hSd, hsub⟩
        · intro h; exact h.2
    | zero => exact ⟨fun _ => 0, fun _ => by simp⟩
    | add _ _ _ _ hx hy =>
        obtain ⟨c1, hc1⟩ := hx
        obtain ⟨c2, hc2⟩ := hy
        refine ⟨fun T => c1 T + c2 T, fun x => ?_⟩
        simp only [Pi.add_apply, hc1 x, hc2 x, add_mul, Finset.sum_add_distrib]
    | smul a _ _ hx =>
        obtain ⟨c, hc⟩ := hx
        refine ⟨fun T => a * c T, fun x => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, hc x, Finset.mul_sum, mul_assoc]
  · rintro ⟨c, hc⟩
    have heq : p = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
        c T • mlMonomial T := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hc x
    rw [heq]
    exact Submodule.sum_mem _ fun T hT =>
      Submodule.smul_mem _ _ (mlMonomial_mem_polySubmodule (Finset.mem_filter.mp hT).2)

/-- `polySubmodule n d` is monotone in `d`. -/
theorem polySubmodule_mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    polySubmodule n d₁ ≤ polySubmodule n d₂ := by
  intro p hp
  rw [mem_polySubmodule_iff_fourier] at hp ⊢
  intro S hS
  exact hp S (lt_of_le_of_lt hd hS)

/-- Orthogonality criterion: `ψ` vanishes on `polySubmodule n d` iff `∑ x, ψ x * χ_S x = 0` for
all `S.card ≤ d`. -/
theorem sum_mul_polySubmodule_eq_zero_iff {n d : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    (∀ p ∈ polySubmodule n d, (∑ x : Fin n → Bool, ψ x * p x) = 0) ↔
      (∀ S : Finset (Fin n), S.card ≤ d → (∑ x : Fin n → Bool, ψ x * walshChi S x) = 0) := by
  constructor
  · intro h S hS
    exact h (walshChi S) (walshChi_mem_polySubmodule hS)
  · intro h S hmem
    induction hmem using Submodule.span_induction with
    | mem g hg =>
        obtain ⟨T, hTd, rfl⟩ := hg
        exact h T hTd
    | zero => simp
    | add f g _ _ hf hg =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hf, hg, add_zero]
    | smul a f _ hf =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hf, mul_zero]

/-! ## Section 2: Approximate Degree, Threshold Degree, & LP Strong Duality -/

/-- `f` has `ε`-approximate polynomial degree at most `d` (`deg_ε(f) ≤ d`). -/
def HasApproxDegLe {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ p ∈ polySubmodule n d, ∀ x : Fin n → Bool, |f x - p x| ≤ ε

/-- `f` has polynomial threshold degree at most `d` (`deg_±(f) ≤ d`): some degree-`≤ d`
polynomial strictly agrees in sign with `f` everywhere. -/
def HasThresholdDegLe {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℕ) : Prop :=
  ∃ p ∈ polySubmodule n d, ∀ x : Fin n → Bool, 0 < f x * p x

/-- Dual polynomial witness certifying `deg_ε(f) > d`. -/
def IsApproxDual {n : ℕ} (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ)
    (ψ : (Fin n → Bool) → ℝ) : Prop :=
  (∑ x : Fin n → Bool, |ψ x|) = 1 ∧
  (∀ S : Finset (Fin n), S.card ≤ d → (∑ x : Fin n → Bool, ψ x * walshChi S x) = 0) ∧
  ε < ∑ x : Fin n → Bool, ψ x * f x

/-- Dual polynomial witness certifying `deg_±(f) > d`. -/
def IsThresholdDual {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℕ)
    (ψ : (Fin n → Bool) → ℝ) : Prop :=
  (∑ x : Fin n → Bool, |ψ x|) = 1 ∧
  (∀ S : Finset (Fin n), S.card ≤ d → (∑ x : Fin n → Bool, ψ x * walshChi S x) = 0) ∧
  (∀ x : Fin n → Bool, 0 ≤ ψ x * f x)

/-- Monotonicity of `HasApproxDegLe` in `ε` and `d`. -/
theorem hasApproxDegLe_mono {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε₁ ε₂ : ℝ} {d₁ d₂ : ℕ}
    (hε : ε₁ ≤ ε₂) (hd : d₁ ≤ d₂) (h : HasApproxDegLe f ε₁ d₁) : HasApproxDegLe f ε₂ d₂ := by
  obtain ⟨p, hp, hbd⟩ := h
  exact ⟨p, polySubmodule_mono hd hp, fun x => (hbd x).trans hε⟩

/-- Monotonicity of `HasThresholdDegLe` in `d`. -/
theorem hasThresholdDegLe_mono {n : ℕ} {f : (Fin n → Bool) → ℝ} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (h : HasThresholdDegLe f d₁) : HasThresholdDegLe f d₂ := by
  obtain ⟨p, hp, hpos⟩ := h
  exact ⟨p, polySubmodule_mono hd hp, hpos⟩

/-- Easy (weak-duality) direction: any `IsApproxDual f ε d ψ` blocks `HasApproxDegLe f ε d`. -/
theorem not_hasApproxDegLe_of_dual {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ} {d : ℕ}
    {ψ : (Fin n → Bool) → ℝ} (hψ : IsApproxDual f ε d ψ) : ¬ HasApproxDegLe f ε d := by
  rintro ⟨p, hp, hbd⟩
  have horth : (∑ x : Fin n → Bool, ψ x * p x) = 0 :=
    (sum_mul_polySubmodule_eq_zero_iff ψ).mpr hψ.2.1 p hp
  have hdiff : ∑ x : Fin n → Bool, ψ x * f x ≤ ∑ x : Fin n → Bool, |ψ x| * ε := by
    calc
      ∑ x : Fin n → Bool, ψ x * f x
        = ∑ x : Fin n → Bool, ψ x * (f x - p x) := by
            have hsub : (∑ x : Fin n → Bool, ψ x * (f x - p x)) =
                ∑ x : Fin n → Bool, (ψ x * f x - ψ x * p x) :=
              Finset.sum_congr rfl fun x _ => mul_sub _ _ _
            rw [hsub, Finset.sum_sub_distrib, horth, sub_zero]
      _ ≤ ∑ x : Fin n → Bool, |ψ x * (f x - p x)| :=
            Finset.sum_le_sum fun x _ => le_abs_self _
      _ ≤ ∑ x : Fin n → Bool, |ψ x| * ε := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
  rw [← Finset.sum_mul, hψ.1, one_mul] at hdiff
  linarith [hψ.2.2]

/-- Easy (weak-duality) direction: any `IsThresholdDual f d ψ` blocks `HasThresholdDegLe f d`. -/
theorem not_hasThresholdDegLe_of_dual {n : ℕ} {f : (Fin n → Bool) → ℝ} {d : ℕ}
    {ψ : (Fin n → Bool) → ℝ} (hψ : IsThresholdDual f d ψ)
    (hf : ∀ x : Fin n → Bool, |f x| = 1) : ¬ HasThresholdDegLe f d := by
  rintro ⟨p, hp, hpos⟩
  have horth : (∑ x : Fin n → Bool, ψ x * p x) = 0 :=
    (sum_mul_polySubmodule_eq_zero_iff ψ).mpr hψ.2.1 p hp
  have hsum_pos : 0 < ∑ x : Fin n → Bool, ψ x * p x := by
    have hnonneg : ∀ x : Fin n → Bool, 0 ≤ ψ x * p x := by
      intro x
      have hsq : f x * f x = 1 := by
        rw [← sq, ← sq_abs, hf x, one_pow]
      have hmul : ψ x * p x = (ψ x * f x) * (f x * p x) := by
        calc
          ψ x * p x = ψ x * (f x * f x) * p x := by rw [hsq, mul_one]
          _ = (ψ x * f x) * (f x * p x) := by ring
      rw [hmul]
      exact mul_nonneg (hψ.2.2 x) (le_of_lt (hpos x))
    have hex : ∃ x₀ : Fin n → Bool, ψ x₀ ≠ 0 := by
      by_contra h
      push Not at h
      have hz : (∑ x : Fin n → Bool, |ψ x|) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [h x]
      linarith [hψ.1]
    obtain ⟨x₀, hx₀⟩ := hex
    have hx₀_pos : 0 < ψ x₀ * p x₀ := by
      have hsq : f x₀ * f x₀ = 1 := by
        rw [← sq, ← sq_abs, hf x₀, one_pow]
      have hmul : ψ x₀ * p x₀ = (ψ x₀ * f x₀) * (f x₀ * p x₀) := by
        calc
          ψ x₀ * p x₀ = ψ x₀ * (f x₀ * f x₀) * p x₀ := by rw [hsq, mul_one]
          _ = (ψ x₀ * f x₀) * (f x₀ * p x₀) := by ring
      rw [hmul]
      have hpf : 0 < ψ x₀ * f x₀ := by
        refine lt_of_le_of_ne (hψ.2.2 x₀) ?_
        intro heq
        have hnz : f x₀ ≠ 0 := by intro hf0; have := hf x₀; simp [hf0] at this
        rcases mul_eq_zero.mp heq.symm with h1 | h2
        · exact hx₀ h1
        · exact hnz h2
      exact mul_pos hpf (hpos x₀)
    exact Finset.sum_pos' (fun x _ => hnonneg x) ⟨x₀, Finset.mem_univ x₀, hx₀_pos⟩
  linarith

/-- Helper: represent any continuous linear functional on `(α → ℝ)` as a dot product. -/
private theorem strongDual_pi_apply {α : Type} [Fintype α] [DecidableEq α]
    (L : StrongDual ℝ (α → ℝ)) (g : α → ℝ) :
    L g = ∑ x : α, L (Pi.single x 1) * g x := by
  have hg : g = ∑ x : α, g x • Pi.single x (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **LP Strong Duality for Approximate Degree (`approxDeg_gt_iff_exists_dual`):**
For every `n`, every `f : (Fin n → Bool) → ℝ`, every `ε ≥ 0`, and every `d`,
`deg_ε(f) > d` holds if and only if there exists a dual polynomial `ψ` with `‖ψ‖₁ = 1`,
zero correlation with all monomials of degree `≤ d`, and correlation `> ε` with `f`. -/
theorem approxDeg_gt_iff_exists_dual {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    ¬ HasApproxDegLe f ε d ↔ ∃ ψ : (Fin n → Bool) → ℝ, IsApproxDual f ε d ψ := by
  constructor
  · intro hnot
    let E := (Fin n → Bool) → ℝ
    let V : Set E := (polySubmodule n d : Set E)
    let B : Set E := Metric.closedBall f ε
    have hVconv : Convex ℝ V := (polySubmodule n d).convex
    have hVclosed : IsClosed V := Submodule.closed_of_finiteDimensional (polySubmodule n d)
    have hBconv : Convex ℝ B := convex_closedBall f ε
    have hBcomp : IsCompact B := isCompact_closedBall f ε
    have hdisj : Disjoint V B := by
      rw [Set.disjoint_left]
      intro p hpV hpB
      apply hnot
      refine ⟨p, hpV, fun x => ?_⟩
      have hdist : ‖p - f‖ ≤ ε := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hpB
        exact hpB
      have hpt : |f x - p x| = |p x - f x| := abs_sub_comm _ _
      rw [hpt]
      exact (norm_le_pi_norm (p - f) x).trans hdist
    obtain ⟨L, u, v, hLV, huv, hLB⟩ :=
      geometric_hahn_banach_compact_closed hBconv hBcomp hVconv hVclosed hdisj.symm
    have hLzero : ∀ p ∈ polySubmodule n d, L p = 0 := by
      intro p hp
      by_contra hnz
      let s : ℝ := (v - 1) / L p
      have h1 : v < L (s • p) := hLB (s • p) ((polySubmodule n d).smul_mem s hp)
      have h2 : L (s • p) = v - 1 := by
        rw [map_smul, smul_eq_mul]
        dsimp only [s]
        field_simp [hnz]
      linarith
    have hv_neg : v < 0 := by
      have := hLB 0 (polySubmodule n d).zero_mem
      simpa using this
    have hu_neg : u < 0 := lt_trans huv hv_neg
    let ψ₀ : (Fin n → Bool) → ℝ := fun x => -(L (Pi.single x 1))
    let g_adv : E := fun x => f x - (if 0 ≤ ψ₀ x then ε else -ε)
    have hg_mem : g_adv ∈ B := by
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hε]
      intro x
      dsimp only [g_adv]
      rw [Pi.sub_apply, Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_nonneg hε]
    have hLg : L g_adv < u := hLV g_adv hg_mem
    have hneg_Lg : -u < -L g_adv := neg_lt_neg hLg
    have hval : -L g_adv = (∑ x : Fin n → Bool, ψ₀ x * f x) - ε * ∑ x : Fin n → Bool, |ψ₀ x| := by
      rw [strongDual_pi_apply L g_adv, ← Finset.sum_neg_distrib]
      have hterm : ∀ x : Fin n → Bool, -(L (Pi.single x 1) * g_adv x) =
          ψ₀ x * f x - ε * |ψ₀ x| := by
        intro x
        dsimp only [ψ₀, g_adv]
        split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_neg (lt_of_not_ge h0)]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpos_diff : 0 < (∑ x : Fin n → Bool, ψ₀ x * f x) - ε * ∑ x : Fin n → Bool, |ψ₀ x| := by
      linarith
    have hl1_pos : 0 < ∑ x : Fin n → Bool, |ψ₀ x| := by
      by_contra hle
      have hl1_zero : ∑ x : Fin n → Bool, |ψ₀ x| = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hzero_pt : ∀ x : Fin n → Bool, ψ₀ x = 0 := fun x =>
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
          hl1_zero x (Finset.mem_univ x))
      have hz : (∑ x : Fin n → Bool, ψ₀ x * f x) - ε * ∑ x : Fin n → Bool, |ψ₀ x| = 0 := by
        simp [hzero_pt]
      linarith
    let S_l1 : ℝ := ∑ x : Fin n → Bool, |ψ₀ x|
    have hS_pos : 0 < S_l1 := hl1_pos
    refine ⟨fun x => ψ₀ x / S_l1, ?_, ?_, ?_⟩
    · have hsum : (∑ x : Fin n → Bool, |ψ₀ x / S_l1|) =
          (∑ x : Fin n → Bool, |ψ₀ x|) / S_l1 := by
        simp_rw [abs_div, abs_of_pos hS_pos, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsum]
      exact div_self (ne_of_gt hS_pos)
    · intro S hSd
      have hL_S : L (walshChi S) = 0 := hLzero (walshChi S) (walshChi_mem_polySubmodule hSd)
      rw [strongDual_pi_apply L (walshChi S)] at hL_S
      have hψ_S : (∑ x : Fin n → Bool, ψ₀ x * walshChi S x) = 0 := by
        have : (∑ x : Fin n → Bool, ψ₀ x * walshChi S x) =
            -(∑ x : Fin n → Bool, L (Pi.single x 1) * walshChi S x) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by dsimp only [ψ₀]; ring
        rw [this, hL_S, neg_zero]
      have hdiv : (∑ x : Fin n → Bool, (ψ₀ x / S_l1) * walshChi S x) =
          (∑ x : Fin n → Bool, ψ₀ x * walshChi S x) / S_l1 := by
        simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hdiv, hψ_S, zero_div]
    · have hdiv : (∑ x : Fin n → Bool, (ψ₀ x / S_l1) * f x) =
          (∑ x : Fin n → Bool, ψ₀ x * f x) / S_l1 := by
        simp_rw [div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hdiv, lt_div_iff₀ hS_pos]
      linarith
  · rintro ⟨ψ, hψ⟩
    exact not_hasApproxDegLe_of_dual hψ

/-- **LP Strong Duality for Threshold Degree (`thresholdDeg_gt_iff_exists_dual`):**
For every `n`, every `±1`-valued `f : (Fin n → Bool) → ℝ` (`∀ x, |f x| = 1`), and every `d`,
`deg_±(f) > d` holds iff there exists `ψ` with `‖ψ‖₁ = 1`, `ψ` orthogonal to degree `≤ d`, and
`ψ x * f x ≥ 0` everywhere. -/
theorem thresholdDeg_gt_iff_exists_dual {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x : Fin n → Bool, |f x| = 1) (d : ℕ) :
    ¬ HasThresholdDegLe f d ↔ ∃ ψ : (Fin n → Bool) → ℝ, IsThresholdDual f d ψ := by
  constructor
  · intro hnot
    let I := { S : Finset (Fin n) // S.card ≤ d }
    let E := (Fin n → Bool) → ℝ
    let F := I → ℝ
    let Δ : Set E := { ψ : E | (∀ x, 0 ≤ f x * ψ x) ∧ (∑ x, f x * ψ x) = 1 }
    have hΔconv : Convex ℝ Δ := by
      intro ψ₁ h1 ψ₂ h2 a b ha hb hab
      refine ⟨fun x => ?_, ?_⟩
      · have hlin : f x * (a • ψ₁ + b • ψ₂) x = a * (f x * ψ₁ x) + b * (f x * ψ₂ x) := by
          change f x * (a * ψ₁ x + b * ψ₂ x) = a * (f x * ψ₁ x) + b * (f x * ψ₂ x)
          ring
        rw [hlin]
        exact add_nonneg (mul_nonneg ha (h1.1 x)) (mul_nonneg hb (h2.1 x))
      · have hsum : (∑ x, f x * (a • ψ₁ + b • ψ₂) x) =
            a * (∑ x, f x * ψ₁ x) + b * (∑ x, f x * ψ₂ x) := by
          have hterm : ∀ x, f x * (a • ψ₁ + b • ψ₂) x = a * (f x * ψ₁ x) + b * (f x * ψ₂ x) := by
            intro x
            change f x * (a * ψ₁ x + b * ψ₂ x) = a * (f x * ψ₁ x) + b * (f x * ψ₂ x)
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum, h1.2, h2.2, mul_one, mul_one, hab]
    have hΔclosed : IsClosed Δ := by
      have h1 : IsClosed { ψ : E | ∀ x, 0 ≤ f x * ψ x } := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x =>
          isClosed_le continuous_const (continuous_const.mul (continuous_apply x))
      have h2 : IsClosed { ψ : E | (∑ x, f x * ψ x) = 1 } :=
        isClosed_eq (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x))
          continuous_const
      exact h1.inter h2
    have hΔsub : Δ ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
      intro ψ hψ x _
      have hle1 : f x * ψ x ≤ 1 := by
        have := Finset.single_le_sum (fun y _ => hψ.1 y) (Finset.mem_univ x)
        linarith [hψ.2]
      have habs : |ψ x| = f x * ψ x := by
        have h1 : |f x * ψ x| = f x * ψ x := abs_of_nonneg (hψ.1 x)
        rw [abs_mul, hf x, one_mul] at h1
        exact h1
      exact Set.mem_Icc.mpr (abs_le.mp (habs ▸ hle1))
    have hΔcomp : IsCompact Δ :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔclosed hΔsub
    let Φ : E →ₗ[ℝ] F :=
      { toFun := fun ψ S => ∑ x, ψ x * walshChi S.1 x
        map_add' := fun ψ₁ ψ₂ => by
          ext S
          change ∑ x, (ψ₁ x + ψ₂ x) * walshChi S.1 x =
            (∑ x, ψ₁ x * walshChi S.1 x) + (∑ x, ψ₂ x * walshChi S.1 x)
          simp_rw [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a ψ => by
          ext S
          change ∑ x, (a * ψ x) * walshChi S.1 x = a * ∑ x, ψ x * walshChi S.1 x
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring }
    have hΦcont : Continuous Φ := continuous_pi fun S =>
      continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const
    let K : Set F := Φ '' Δ
    have hKconv : Convex ℝ K := hΔconv.linear_image Φ
    have hKcomp : IsCompact K := hΔcomp.image hΦcont
    have hKclosed : IsClosed K := hKcomp.isClosed
    by_cases hzero : (0 : F) ∈ K
    · obtain ⟨ψ, hψΔ, hψ0⟩ := hzero
      refine ⟨ψ, ?_, ?_, fun x => ?_⟩
      · have hterm : ∀ x, |ψ x| = f x * ψ x := fun x => by
          have h1 : |f x * ψ x| = f x * ψ x := abs_of_nonneg (hψΔ.1 x)
          rw [abs_mul, hf x, one_mul] at h1
          exact h1
        simp_rw [hterm]
        exact hψΔ.2
      · intro S hSd
        exact congrFun hψ0 ⟨S, hSd⟩
      · rw [mul_comm]; exact hψΔ.1 x
    · exfalso
      obtain ⟨L, u, hu0, huK⟩ := geometric_hahn_banach_point_closed hKconv hKclosed hzero
      have hu_pos : 0 < u := by simpa using hu0
      let c : I → ℝ := fun S => L (Pi.single S 1)
      let p : E := fun x => ∑ S : I, c S * walshChi S.1 x
      have hp_mem : p ∈ polySubmodule n d := by
        have heq : p = ∑ S : I, c S • walshChi S.1 := by
          ext x; simp [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [heq]
        exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (walshChi_mem_polySubmodule S.2)
      apply hnot
      refine ⟨p, hp_mem, fun x => ?_⟩
      let ψ_x : E := fun y => if y = x then f x else 0
      have hψ_mem : ψ_x ∈ Δ := by
        refine ⟨fun y => ?_, ?_⟩
        · dsimp only [ψ_x]
          split_ifs with hy
          · subst hy
            have hsq : f y * f y = 1 := by rw [← sq, ← sq_abs, hf y, one_pow]
            linarith
          · simp
        · have hterm : ∀ y, f y * ψ_x y = if y = x then 1 else 0 := fun y => by
            dsimp only [ψ_x]
            split_ifs with hy
            · subst hy; rw [← sq, ← sq_abs, hf y, one_pow]
            · simp
          simp_rw [hterm]
          simp
      have hL_val : L (Φ ψ_x) = f x * p x := by
        rw [strongDual_pi_apply L (Φ ψ_x)]
        have hΦx : ∀ S : I, Φ ψ_x S = f x * walshChi S.1 x := fun S => by
          dsimp only [Φ, ψ_x]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        simp_rw [hΦx]
        dsimp only [p, c]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      have hlt := huK (Φ ψ_x) ⟨ψ_x, hψ_mem, rfl⟩
      rw [hL_val] at hlt
      exact lt_trans hu_pos hlt
  · rintro ⟨ψ, hψ⟩
    exact not_hasThresholdDegLe_of_dual hψ hf

/-- Odd degree-3 polynomial amplifier `amp3(t) = (3 t - t³) / 2`. -/
noncomputable def amp3Poly : ℝ[X] :=
  C (1 / 2 : ℝ) * (C 3 * X - X ^ 3)

/-- Exact evaluation formula for `amp3Poly`. -/
@[simp] theorem amp3Poly_eval (t : ℝ) : amp3Poly.eval t = (3 * t - t ^ 3) / 2 := by
  simp only [amp3Poly, eval_mul, eval_C, eval_sub, eval_X, eval_pow]
  ring

/-- `amp3Poly` is odd: `amp3Poly (-t) = - amp3Poly t`. -/
theorem amp3Poly_neg (t : ℝ) : amp3Poly.eval (-t) = -amp3Poly.eval t := by
  simp only [amp3Poly_eval]
  ring

/-- `amp3Poly` maps `[0, 1]` into `[0, 1]` and satisfies `t ≤ amp3Poly t` on `[0, 1]`. -/
theorem amp3Poly_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ amp3Poly.eval t ∧ amp3Poly.eval t ≤ 1 := by
  rw [amp3Poly_eval]
  constructor
  · have h : 0 ≤ t * (1 - t) * (1 + t) := by positivity
    nlinarith
  · have h : 0 ≤ (1 - t) ^ 2 * (t + 2) := by positivity
    nlinarith

/-- `amp3Poly` is monotone on `[0, 1]`. -/
theorem amp3Poly_mono {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    amp3Poly.eval s ≤ amp3Poly.eval t := by
  simp only [amp3Poly_eval]
  have h1 : 0 ≤ t - s := sub_nonneg.mpr hst
  have h2 : s ^ 2 + s * t + t ^ 2 ≤ 3 := by nlinarith
  have h3 : (3 * t - t ^ 3) - (3 * s - s ^ 3) = (t - s) * (3 - (s ^ 2 + s * t + t ^ 2)) := by
    ring
  nlinarith

/-- Degree bound for `amp3Poly`. -/
theorem amp3Poly_natDegree_le : amp3Poly.natDegree ≤ 3 := by
  dsimp only [amp3Poly]
  have h1 : (C (3 : ℝ) * X - X ^ 3).natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_le (R := ℝ)).trans (by decide))
    · exact natDegree_X_pow_le 3
  exact (natDegree_C_mul_le _ _).trans h1

private theorem ite_one_of_pos (P : Prop) [Decidable P] (h : P) :
    (if P then (1 : ℝ) else 0) = 1 := by
  simp [h]

private theorem ite_zero_of_neg (P : Prop) [Decidable P] (h : ¬ P) :
    (if P then (1 : ℝ) else 0) = 0 := by
  simp [h]

/-- Multilinear polynomial ring composition: `p * q` for polynomials of degrees `d₁, d₂` has
degree `≤ d₁ + d₂` on `{0, 1}^n` (`mlMonomial T₁ * mlMonomial T₂ = mlMonomial (T₁ ∪ T₂)`). -/
theorem mlMonomial_mul {n : ℕ} (T₁ T₂ : Finset (Fin n)) (x : Fin n → Bool) :
    mlMonomial T₁ x * mlMonomial T₂ x = mlMonomial (T₁ ∪ T₂) x := by
  dsimp only [mlMonomial]
  by_cases h1 : ∀ i ∈ T₁, x i = true <;> by_cases h2 : ∀ i ∈ T₂, x i = true
  · have h12 : ∀ i ∈ T₁ ∪ T₂, x i = true := fun i hi =>
      (Finset.mem_union.mp hi).elim (h1 i) (h2 i)
    rw [ite_one_of_pos _ h1, ite_one_of_pos _ h2, ite_one_of_pos _ h12, mul_one]
  · have h12 : ¬ ∀ i ∈ T₁ ∪ T₂, x i = true := fun h =>
      h2 fun i hi => h i (Finset.mem_union_right _ hi)
    rw [ite_one_of_pos _ h1, ite_zero_of_neg _ h2, ite_zero_of_neg _ h12, mul_zero]
  · have h12 : ¬ ∀ i ∈ T₁ ∪ T₂, x i = true := fun h =>
      h1 fun i hi => h i (Finset.mem_union_left _ hi)
    rw [ite_zero_of_neg _ h1, ite_one_of_pos _ h2, ite_zero_of_neg _ h12, zero_mul]
  · have h12 : ¬ ∀ i ∈ T₁ ∪ T₂, x i = true := fun h =>
      h1 fun i hi => h i (Finset.mem_union_left _ hi)
    rw [ite_zero_of_neg _ h1, ite_zero_of_neg _ h2, ite_zero_of_neg _ h12, mul_zero]

/-- Closure of `polySubmodule` under pointwise multiplication (`deg(p * q) ≤ deg(p) + deg(q)`). -/
theorem mul_mem_polySubmodule {n d₁ d₂ : ℕ} {p q : (Fin n → Bool) → ℝ}
    (hp : p ∈ polySubmodule n d₁) (hq : q ∈ polySubmodule n d₂) :
    (fun x => p x * q x) ∈ polySubmodule n (d₁ + d₂) := by
  rw [mem_polySubmodule_iff_mlSum] at hp hq
  obtain ⟨c₁, hc₁⟩ := hp
  obtain ⟨c₂, hc₂⟩ := hq
  let S₁ := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d₁)
  let S₂ := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d₂)
  have hmul : (fun x => p x * q x) =
      ∑ T₁ ∈ S₁, ∑ T₂ ∈ S₂, (c₁ T₁ * c₂ T₂) • mlMonomial (T₁ ∪ T₂) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc₁ x, hc₂ x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
    rw [← mlMonomial_mul]
    ring
  rw [hmul]
  refine Submodule.sum_mem _ fun T₁ hT₁ => Submodule.sum_mem _ fun T₂ hT₂ => ?_
  have h1 : T₁.card ≤ d₁ := (Finset.mem_filter.mp hT₁).2
  have h2 : T₂.card ≤ d₂ := (Finset.mem_filter.mp hT₂).2
  have hcard : (T₁ ∪ T₂).card ≤ d₁ + d₂ :=
    le_trans (Finset.card_union_le T₁ T₂) (Nat.add_le_add h1 h2)
  exact Submodule.smul_mem _ _ (mlMonomial_mem_polySubmodule hcard)

/-- Pointwise evaluation of a univariate polynomial `Q : ℝ[X]` on `p ∈ polySubmodule n d` lies
in `polySubmodule n (Q.natDegree * d)`. -/
theorem poly_comp_mem_polySubmodule {n d : ℕ} (Q : ℝ[X]) {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ polySubmodule n d) :
    (fun x => Q.eval (p x)) ∈ polySubmodule n (Q.natDegree * d) := by
  have hpow : ∀ i : ℕ, (fun x => (p x) ^ i) ∈ polySubmodule n (i * d) := by
    intro i
    induction i with
    | zero =>
        have h0 : (fun x : Fin n → Bool => p x ^ 0) = walshChi (n := n) ∅ := by
          ext x; simp [walshChi]
        rw [h0, Nat.zero_mul]
        exact walshChi_mem_polySubmodule (by simp)
    | succ i ih =>
        have heq : (fun x => p x ^ (i + 1)) = (fun x => p x ^ i * p x) := by
          ext x; rw [pow_succ]
        rw [heq, Nat.succ_mul]
        exact mul_mem_polySubmodule ih hp
  have heq : (fun x => Q.eval (p x)) =
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • (fun x => (p x) ^ i) := by
    ext x
    rw [eval_eq_sum_range]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [heq]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi_le : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Submodule.smul_mem _ _
    (polySubmodule_mono (Nat.mul_le_mul_right d hi_le) (hpow i))

/-- Four-fold iterate of `amp3Poly` satisfies `amp3^[4](1/5) ≥ 2/3`. -/
theorem amp3_iter4_one_fifth_ge :
    (2 / 3 : ℝ) ≤ (amp3Poly.comp (amp3Poly.comp (amp3Poly.comp amp3Poly))).eval (1 / 5 : ℝ) := by
  simp only [eval_comp, amp3Poly_eval]
  norm_num

/-- **Constant-Factor Approximate-Degree Error Amplification:**
If `f : (Fin n → Bool) → Bool` has `(2/3)`-approximate degree `≤ d`, then `f` has
`(1/3)`-approximate degree `≤ 81 * d`. -/
theorem approxDeg_two_thirds_le_81_mul_one_third {n d : ℕ}
    (f : (Fin n → Bool) → Bool) (h : HasApproxDegLe (sgnFn f) (2 / 3) d) :
    HasApproxDegLe (sgnFn f) (1 / 3) (81 * d) := by
  obtain ⟨p, hp, hbd⟩ := h
  let amp4 : ℝ[X] := amp3Poly.comp (amp3Poly.comp (amp3Poly.comp amp3Poly))
  have hdeg4 : amp4.natDegree ≤ 81 := by
    dsimp only [amp4]
    have h1 := natDegree_comp_le (p := amp3Poly) (q := amp3Poly)
    have h2 := natDegree_comp_le (p := amp3Poly) (q := amp3Poly.comp amp3Poly)
    have h3 := natDegree_comp_le (p := amp3Poly) (q := amp3Poly.comp (amp3Poly.comp amp3Poly))
    have ha := amp3Poly_natDegree_le
    nlinarith
  let s : (Fin n → Bool) → ℝ := fun x => (3 / 5 : ℝ) * p x
  have hs_mem : s ∈ polySubmodule n d := (polySubmodule n d).smul_mem (3 / 5 : ℝ) hp
  let q : (Fin n → Bool) → ℝ := fun x => amp4.eval (s x)
  have hq_mem : q ∈ polySubmodule n (81 * d) :=
    polySubmodule_mono (Nat.mul_le_mul_right d hdeg4) (poly_comp_mem_polySubmodule amp4 hs_mem)
  refine ⟨q, hq_mem, fun x => ?_⟩
  have hfx := abs_sgnFn f x
  have hsq : sgnFn f x * sgnFn f x = 1 := sgnFn_mul_self f x
  have hsx_bnd : (1 / 5 : ℝ) ≤ sgnFn f x * s x ∧ sgnFn f x * s x ≤ 1 := by
    have hfp : |1 - sgnFn f x * p x| ≤ 2 / 3 := by
      have heq : 1 - sgnFn f x * p x = sgnFn f x * (sgnFn f x - p x) := by
        calc
          1 - sgnFn f x * p x = sgnFn f x * sgnFn f x - sgnFn f x * p x := by rw [hsq]
          _ = sgnFn f x * (sgnFn f x - p x) := by ring
      rw [heq, abs_mul, hfx, one_mul]
      exact hbd x
    obtain ⟨hl, hu⟩ := abs_le.mp hfp
    dsimp only [s]
    constructor <;> linarith
  have hamp4_neg : ∀ t : ℝ, amp4.eval (-t) = -amp4.eval t := by
    intro t
    simp only [amp4, eval_comp, amp3Poly_neg]
  have hamp_step : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      0 ≤ amp3Poly.eval a ∧ amp3Poly.eval a ≤ amp3Poly.eval b ∧ amp3Poly.eval b ≤ 1 := by
    intro a b ha hab hb
    have ba := amp3Poly_bounds ha (hab.trans hb)
    have bb := amp3Poly_bounds (ha.trans hab) hb
    exact ⟨ha.trans ba.1, amp3Poly_mono ha hab hb, bb.2⟩
  have hamp4_val : ∀ t : ℝ, (1 / 5 : ℝ) ≤ t → t ≤ 1 →
      (2 / 3 : ℝ) ≤ amp4.eval t ∧ amp4.eval t ≤ 1 := by
    intro t ht0 ht1
    have h0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
    obtain ⟨h1a, h1m, h1b⟩ := hamp_step h0 ht0 ht1
    obtain ⟨h2a, h2m, h2b⟩ := hamp_step h1a h1m h1b
    obtain ⟨h3a, h3m, h3b⟩ := hamp_step h2a h2m h2b
    obtain ⟨_, h4m, h4b⟩ := hamp_step h3a h3m h3b
    have hbase : (2 / 3 : ℝ) ≤ amp4.eval (1 / 5 : ℝ) := amp3_iter4_one_fifth_ge
    simp only [amp4, eval_comp] at hbase ⊢
    exact ⟨hbase.trans h4m, h4b⟩
  have hq_sgn : sgnFn f x * q x = amp4.eval (sgnFn f x * s x) := by
    dsimp only [q, sgnFn]
    cases f x
    · simp [sgn]
    · simp only [sgn, ↓reduceIte, neg_mul, one_mul]
      rw [hamp4_neg]
  obtain ⟨hl, hu⟩ := hamp4_val (sgnFn f x * s x) hsx_bnd.1 hsx_bnd.2
  rw [← hq_sgn] at hl hu
  have heq : sgnFn f x - q x = sgnFn f x * (1 - sgnFn f x * q x) := by
    calc
      sgnFn f x - q x = sgnFn f x - (sgnFn f x * sgnFn f x) * q x := by rw [hsq, one_mul]
      _ = sgnFn f x * (1 - sgnFn f x * q x) := by ring
  rw [heq, abs_mul, hfx, one_mul, abs_of_nonneg (by linarith)]
  linarith

/-! ## Section 3: Markov Brothers' Inequality, Symmetrization, & Concrete Lower Bounds -/

/-- **Markov Brothers' Inequality (First Derivative on `[-1, 1]`):**
For every real polynomial `P` of degree at most `d` bounded by `M` on `[-1, 1]`,
`|(derivative P).eval x| ≤ 2 * d^2 * M` for every `x ∈ [-1, 1]`. -/
theorem markov_deriv_bound {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ M) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(derivative P).eval x| ≤ 2 * (d : ℝ) ^ 2 * M := by
  have hunit : ∀ (R : ℝ[X]), R.natDegree ≤ d →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1) →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(derivative R).eval x| ≤ 2 * (d : ℝ) ^ 2 := by
    intro R hRdeg hRbd x hx
    by_cases hd0 : d = 0
    · subst hd0
      have hR0 : R.natDegree = 0 := Nat.eq_zero_of_le_zero hRdeg
      rw [natDegree_eq_zero] at hR0
      obtain ⟨c, rfl⟩ := hR0
      simp
    have hnonneg : ∀ (Q : ℝ[X]), Q.natDegree ≤ d →
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ 1) →
        ∀ y ∈ Set.Icc (0 : ℝ) 1, (derivative Q).eval y ≤ 2 * (d : ℝ) ^ 2 := by
      intro Q hQdeg hQbd y hy
      let a : ℝ := (y - 1) / 2
      let b : ℝ := (y + 1) / 2
      let L : ℝ[X] := C a + C b * X
      let Q1 : ℝ[X] := Q.comp L
      have hQ1_deg : Q1.degree ≤ d := by
        refine natDegree_le_iff_degree_le.mp ?_
        have hLdeg : L.natDegree ≤ 1 := by
          dsimp only [L]
          exact (natDegree_add_le _ _).trans (max_le (by simp)
            ((natDegree_C_mul_le _ _).trans (by simp)))
        calc
          Q1.natDegree ≤ Q.natDegree * L.natDegree := natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul hQdeg hLdeg
          _ = d := mul_one d
      have hQ1_bd : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |Q1.eval z| ≤ 1 := by
        intro z hz
        rw [eval_comp]
        refine hQbd (L.eval z) ⟨?_, ?_⟩ <;>
          · simp only [L, eval_add, eval_C, eval_mul, eval_X, a, b]
            obtain ⟨hy0, hy1⟩ := hy
            obtain ⟨hz0, hz1⟩ := hz
            nlinarith
      have hcheb := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
        (n := d) (P := Q1) (k := 1) (x := 1) le_rfl hQ1_deg hQ1_bd
      simp only [Function.iterate_one] at hcheb
      have hT : (derivative (Polynomial.Chebyshev.T ℝ d)).eval 1 = (d : ℝ) ^ 2 := by
        simpa using (Polynomial.Chebyshev.derivative_T_eval_one (R := ℝ) (d : ℤ))
      have hdQ1 : derivative Q1 = derivative L * ((derivative Q).comp L) := derivative_comp Q L
      have hdL : derivative L = C b := by simp [L]
      have hLeval1 : L.eval 1 = y := by
        dsimp only [L, a, b]
        simp only [eval_add, eval_C, eval_mul, eval_X]
        ring
      have hval1 : (derivative Q1).eval 1 = b * (derivative Q).eval y := by
        rw [hdQ1, hdL, eval_mul, eval_comp, hLeval1, eval_C]
      rw [hval1, hT] at hcheb
      have hb_ge : (1 / 2 : ℝ) ≤ b := by dsimp only [b]; linarith [hy.1]
      have hder_le : (1 / 2 : ℝ) * (derivative Q).eval y ≤ (d : ℝ) ^ 2 ∨
          (derivative Q).eval y ≤ 0 := by
        by_cases hp : 0 ≤ (derivative Q).eval y
        · left; exact (mul_le_mul_of_nonneg_right hb_ge hp).trans hcheb
        · right; exact le_of_not_ge hp
      rcases hder_le with hpos | hneg
      · linarith
      · have hd2 : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by positivity
        exact hneg.trans hd2
    by_cases hx0 : 0 ≤ x
    · have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
      rw [abs_le]
      refine ⟨?_, hnonneg R hRdeg hRbd x hxI⟩
      have hnegR : (-R).natDegree ≤ d := by simpa using hRdeg
      have hnegBd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(-R).eval y| ≤ 1 := fun y hy => by
        simpa using hRbd y hy
      have h1 := hnonneg (-R) hnegR hnegBd x hxI
      simp only [derivative_neg, eval_neg] at h1
      linarith
    · have hnxI : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      let R' : ℝ[X] := R.comp (-X)
      have hR'deg : R'.natDegree ≤ d := by
        calc
          R'.natDegree ≤ R.natDegree * (-X : ℝ[X]).natDegree := natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul hRdeg (by simp)
          _ = d := mul_one d
      have hR'bd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |R'.eval y| ≤ 1 := fun y hy => by
        rw [eval_comp, eval_neg, eval_X]
        exact hRbd (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hdR' : (derivative R').eval (-x) = -(derivative R).eval x := by
        dsimp only [R']
        rw [derivative_comp, derivative_neg, derivative_X, eval_mul, eval_neg, eval_one,
          eval_comp, eval_neg, eval_X, neg_neg]
        ring
      have hnegR' : (-R').natDegree ≤ d := by simpa using hR'deg
      have hnegR'bd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(-R').eval y| ≤ 1 := fun y hy => by
        simpa using hR'bd y hy
      have hup := hnonneg (-R') hnegR' hnegR'bd (-x) hnxI
      have hlo := hnonneg R' hR'deg hR'bd (-x) hnxI
      simp only [derivative_neg, eval_neg] at hup
      rw [hdR'] at hup hlo
      rw [abs_le]
      constructor <;> linarith
  by_cases hM0 : M = 0
  · subst hM0
    have hP0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P.eval x = 0 := fun x hx =>
      abs_nonpos_iff.mp (hbd x hx)
    have hzero : P = 0 := by
      by_contra hPne
      let pts : Finset ℝ := (Finset.range (d + 2)).image (fun k : ℕ =>
        (-1 : ℝ) + (k : ℝ) / (d + 1))
      have hinj : Set.InjOn (fun k : ℕ => (-1 : ℝ) + (k : ℝ) / (d + 1))
          (Finset.range (d + 2)) := by
        intro a _ b _ hab
        have h1 : (a : ℝ) / (d + 1) = (b : ℝ) / (d + 1) := by linarith
        have h2 : (a : ℝ) = (b : ℝ) := by
          have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
          exact (div_left_inj' hd1).mp h1
        exact_mod_cast h2
      have hpts_card : pts.card = d + 2 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hsub : pts.val ⊆ P.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        have hk_le : (k : ℝ) ≤ d + 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hmem : (-1 : ℝ) + (k : ℝ) / (d + 1) ∈ Set.Icc (-1 : ℝ) 1 := by
          refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
          have hd1 : (0 : ℝ) < d + 1 := by positivity
          have hdiv : (k : ℝ) / (d + 1) ≤ 1 := (div_le_one hd1).mpr hk_le
          linarith
        exact (mem_roots hPne).mpr (hP0 _ hmem)
      have hle := Multiset.card_le_card ((Multiset.le_iff_subset pts.nodup).mpr hsub)
      have hpc : pts.val.card = d + 2 := hpts_card
      have hrc := card_roots' P
      omega
    intro x _
    simp [hzero]
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    let R : ℝ[X] := C M⁻¹ * P
    have hRdeg : R.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hdeg
    have hRbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1 := by
      intro x hx
      dsimp only [R]
      rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hMpos), ← div_eq_inv_mul]
      exact (div_le_one hMpos).mpr (hbd x hx)
    intro x hx
    have hder := hunit R hRdeg hRbd x hx
    have hder_eq : (derivative R).eval x = M⁻¹ * (derivative P).eval x := by
      dsimp only [R]
      rw [derivative_C_mul, eval_mul, eval_C]
    rw [hder_eq, abs_mul, abs_of_pos (inv_pos.mpr hMpos), ← div_eq_inv_mul,
      div_le_iff₀ hMpos] at hder
    exact hder

/-- Rescaled Markov Brothers' Inequality on `[0, L]` (`0 < L`):
`|(derivative P).eval t| ≤ 4 * d^2 / L * M` for all `t ∈ [0, L]`. -/
theorem markov_deriv_bound_Icc_zero {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) L, |P.eval t| ≤ M) :
    ∀ t ∈ Set.Icc (0 : ℝ) L, |(derivative P).eval t| ≤ 4 * (d : ℝ) ^ 2 / L * M := by
  intro t ht
  let A : ℝ[X] := C (L / 2) + C (L / 2) * X
  let Q : ℝ[X] := P.comp A
  have hQdeg : Q.natDegree ≤ d := by
    have hAdeg : A.natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hdeg hAdeg).trans (by simp))
  have hQbd : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ M := by
    intro y hy
    rw [eval_comp]
    refine hbd (A.eval y) ⟨?_, ?_⟩ <;>
      · simp only [A, eval_add, eval_C, eval_mul, eval_X]
        obtain ⟨hy0, hy1⟩ := hy
        nlinarith
  let y : ℝ := 2 * t / L - 1
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨ht0, htL⟩ := ht
    have h1 : 0 ≤ 2 * t / L := by positivity
    have h2 : 2 * t / L ≤ 2 := by
      rw [div_le_iff₀ hL]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hAeval : A.eval y = t := by
    simp only [A, eval_add, eval_C, eval_mul, eval_X, y]
    field_simp [ne_of_gt hL]
    ring
  have hdQ : (derivative Q).eval y = (L / 2) * (derivative P).eval t := by
    have hdA : derivative A = C (L / 2) := by simp [A]
    dsimp only [Q]
    rw [derivative_comp, hdA, eval_mul, eval_comp, hAeval, eval_C]
  have hmk := markov_deriv_bound hQdeg hM hQbd y hy_mem
  rw [hdQ, abs_mul, abs_of_pos (by positivity : 0 < L / 2)] at hmk
  have hdiv : |(derivative P).eval t| ≤ (2 * (d : ℝ) ^ 2 * M) / (L / 2) :=
    (le_div_iff₀ (by positivity : 0 < L / 2)).mpr (by linarith)
  have heq : (2 * (d : ℝ) ^ 2 * M) / (L / 2) = 4 * (d : ℝ) ^ 2 / L * M := by
    field_simp [ne_of_gt hL]
    ring
  linarith

/-- Hamming weight of `z : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => z i = true).card

/-- Boolean `OR` function on `n` bits. -/
def orBool {n : ℕ} (z : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, z i = true)

/-- Boolean `AND` function on `n` bits. -/
def andBool {n : ℕ} (z : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, z i = true)

/-- Boolean `PARITY` function on `n` bits. -/
def parityBool {n : ℕ} (z : Fin n → Bool) : Bool :=
  decide (hammingWeight z % 2 = 1)

/-- Exact sign equality `sgn (parityBool z) = walshChi Finset.univ z`. -/
theorem sgn_parityBool {n : ℕ} (z : Fin n → Bool) :
    sgnFn parityBool z = walshChi Finset.univ z := by
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, sgn (z i)) =
        if (S.filter fun i => z i = true).card % 2 = 1 then -1 else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.filter_insert]
        by_cases hza : z a = true
        · have hcard : ((if z a = true then insert a (S.filter fun i => z i = true) else
              S.filter fun i => z i = true)).card = (S.filter fun i => z i = true).card + 1 := by
            simp only [hza, ↓reduceIte]
            exact Finset.card_insert_of_notMem (by simp [ha])
          rw [hcard, ih, hza]
          simp only [sgn, ↓reduceIte]
          rcases Nat.mod_two_eq_zero_or_one (S.filter fun i => z i = true).card with hm | hm
          · have hm1 : ((S.filter fun i => z i = true).card + 1) % 2 = 1 := by
              rw [Nat.add_mod, hm]
            rw [hm, hm1]
            norm_num
          · have hm1 : ((S.filter fun i => z i = true).card + 1) % 2 = 0 := by
              rw [Nat.add_mod, hm]
            rw [hm, hm1]
            norm_num
        · have hzf : z a = false := Bool.eq_false_iff.mpr hza
          have hfilt : (if z a = true then insert a (S.filter fun i => z i = true) else
              S.filter fun i => z i = true) = S.filter fun i => z i = true := by
            simp [hzf]
          rw [hfilt, hzf, ih]
          simp [sgn]
  have h := (hprod Finset.univ).symm
  dsimp only [walshChi]
  by_cases hp : hammingWeight z % 2 = 1
  · have h1 : sgnFn (parityBool (n := n)) z = -1 := by
      dsimp only [sgnFn, parityBool]
      rw [decide_eq_true hp]
      norm_num [sgn]
    have h2 : (if (Finset.univ.filter fun i : Fin n => z i = true).card % 2 = 1 then
        (-1 : ℝ) else 1) = -1 := by
      have hp' : (Finset.univ.filter fun i : Fin n => z i = true).card % 2 = 1 := hp
      simp [hp']
    rw [h1, ← h2]
    exact h
  · have h1 : sgnFn (parityBool (n := n)) z = 1 := by
      dsimp only [sgnFn, parityBool]
      rw [decide_eq_false hp]
      norm_num [sgn]
    have h2 : (if (Finset.univ.filter fun i : Fin n => z i = true).card % 2 = 1 then
        (-1 : ℝ) else 1) = 1 := by
      have hp' : ¬ (Finset.univ.filter fun i : Fin n => z i = true).card % 2 = 1 := hp
      simp [hp']
    rw [h1, ← h2]
    exact h

/-- `orBool z = false ↔ hammingWeight z = 0`. -/
theorem orBool_eq_false_iff {n : ℕ} (z : Fin n → Bool) :
    orBool z = false ↔ hammingWeight z = 0 := by
  simp only [orBool, hammingWeight, decide_eq_false_iff_not, not_exists, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]

/-- `andBool z = true ↔ hammingWeight z = n`. -/
theorem andBool_eq_true_iff {n : ℕ} (z : Fin n → Bool) :
    andBool z = true ↔ hammingWeight z = n := by
  simp only [andBool, hammingWeight, decide_eq_true_eq]
  constructor
  · intro h
    have heq : Finset.univ.filter (fun i : Fin n => z i = true) = Finset.univ := by
      ext i; simp [h i]
    rw [heq, Finset.card_univ, Fintype.card_fin]
  · intro h i
    have hsub := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun j : Fin n => z j = true) Finset.univ)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact h.ge)
    have him : i ∈ Finset.univ.filter (fun j : Fin n => z j = true) := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp him).2

/-- Exact `PARITY_n` approximate degree upper bound: `deg_0(PARITY_n) ≤ n`. -/
theorem parity_hasApproxDegLe_self (n : ℕ) :
    HasApproxDegLe (sgnFn (parityBool (n := n))) 0 n := by
  refine ⟨walshChi Finset.univ, walshChi_mem_polySubmodule (by simp), fun z => ?_⟩
  rw [sgn_parityBool, sub_self, abs_zero]

/-- Smooth flat dual polynomial for `PARITY_n`: `parityDual n z = 2^{-n} χ_{[n]}(z)`. -/
noncomputable def parityDual (n : ℕ) (z : Fin n → Bool) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * walshChi Finset.univ z

/-- `parityDual n` has `ℓ₁`-norm `1`, vanishes on all degree `< n`, has correlation `1` with
`PARITY_n`, and satisfies `|parityDual n z| = 2^{-n}` everywhere. -/
theorem parityDual_spec {n : ℕ} (hn : 1 ≤ n) :
    IsApproxDual (sgnFn (parityBool (n := n))) 0 (n - 1) (parityDual n) ∧
    IsThresholdDual (sgnFn (parityBool (n := n))) (n - 1) (parityDual n) ∧
    (∑ z : Fin n → Bool, parityDual n z * sgnFn (parityBool (n := n)) z) = 1 ∧
    (∀ z : Fin n → Bool, |parityDual n z| = ((2 ^ n : ℕ) : ℝ)⁻¹) := by
  have hl1 : (∑ z : Fin n → Bool, |parityDual n z|) = 1 := by
    have hterm : ∀ z : Fin n → Bool, |parityDual n z| = ((2 ^ n : ℕ) : ℝ)⁻¹ := fun z => by
      dsimp only [parityDual]
      rw [abs_mul, abs_of_nonneg (by positivity), abs_walshChi, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have horth : ∀ S : Finset (Fin n), S.card ≤ n - 1 →
      (∑ z : Fin n → Bool, parityDual n z * walshChi S z) = 0 := by
    intro S hS
    have hne : (Finset.univ : Finset (Fin n)) ≠ S := by
      intro heq
      have hcard := congrArg Finset.card heq
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hsum : (∑ z : Fin n → Bool, parityDual n z * walshChi S z) =
        ((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ z : Fin n → Bool, walshChi Finset.univ z * walshChi S z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by dsimp only [parityDual]; ring
    rw [hsum, sum_walshChi_mul]
    simp [hne]
  have hcorr : ∀ z : Fin n → Bool, 0 ≤ parityDual n z * sgnFn (parityBool (n := n)) z ∧
      parityDual n z * sgnFn (parityBool (n := n)) z = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    intro z
    rw [sgn_parityBool]
    have heq : parityDual n z * walshChi Finset.univ z = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      dsimp only [parityDual]
      rw [mul_assoc, walshChi_mul_self, mul_one]
    exact ⟨heq ▸ by positivity, heq⟩
  have hsum_corr : (∑ z : Fin n → Bool, parityDual n z * sgnFn (parityBool (n := n)) z) = 1 := by
    simp_rw [fun z => (hcorr z).2, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  refine ⟨⟨hl1, horth, ?_⟩, ⟨hl1, horth, fun z => (hcorr z).1⟩, hsum_corr, fun z => ?_⟩
  · linarith
  · dsimp only [parityDual]
    rw [abs_mul, abs_of_nonneg (by positivity), abs_walshChi, mul_one]

/-- `PARITY_n` exact approximate degree lower bound: `¬ HasApproxDegLe (sgnFn parityBool) ε (n - 1)`
for all `1 ≤ n` and `ε < 1`, and `¬ HasThresholdDegLe (sgnFn parityBool) (n - 1)`. -/
theorem parity_deg_exact_lb {n : ℕ} (hn : 1 ≤ n) :
    (∀ {ε : ℝ}, ε < 1 → ¬ HasApproxDegLe (sgnFn (parityBool (n := n))) ε (n - 1)) ∧
    ¬ HasThresholdDegLe (sgnFn (parityBool (n := n))) (n - 1) := by
  obtain ⟨hA, hT, hsum_corr, _⟩ := parityDual_spec hn
  refine ⟨fun {ε} hε => ?_, not_hasThresholdDegLe_of_dual hT (abs_sgnFn _)⟩
  have hA' : IsApproxDual (sgnFn (parityBool (n := n))) ε (n - 1) (parityDual n) :=
    ⟨hA.1, hA.2.1, hsum_corr ▸ hε⟩
  exact not_hasApproxDegLe_of_dual hA'

/-- Helper: counting weight-`w` vectors of length `k` containing subset `T`. -/
private theorem card_weight_superset {k : ℕ} (T : Finset (Fin k)) (w : ℕ) :
    (Finset.univ.filter (fun z : Fin k → Bool =>
      hammingWeight z = w ∧ ∀ r ∈ T, z r = true)).card =
      if w < T.card then 0 else Nat.choose (k - T.card) (w - T.card) := by
  let e : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun z => Finset.univ.filter (fun r => z r = true)
      invFun := fun A r => decide (r ∈ A)
      left_inv := fun z => funext fun r => by cases h : z r <;> simp [h]
      right_inv := fun A => by ext r; simp }
  have hbij : (Finset.univ.filter (fun z : Fin k → Bool =>
      hammingWeight z = w ∧ ∀ r ∈ T, z r = true)).card =
      (Finset.univ.filter (fun A : Finset (Fin k) => A.card = w ∧ T ⊆ A)).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, fun r hr => by simp [e, hz.2 r hr]⟩
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine ⟨e.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r hr => by
        simp [e, hA.2 hr]⟩, e.apply_symm_apply A⟩
      have hcard : (Finset.univ.filter (fun r : Fin k => e.symm A r = true)) = A := by
        ext r; simp [e]
      dsimp only [hammingWeight]; rw [hcard]; exact hA.1
  rw [hbij]
  by_cases hlt : w < T.card
  · simp only [hlt, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A _ ⟨hc, hsub⟩
    have := Finset.card_le_card hsub
    omega
  · simp only [hlt, ↓reduceIte]
    have hcomp : (Finset.univ.filter (fun A : Finset (Fin k) => A.card = w ∧ T ⊆ A)).card =
        (Finset.powersetCard (w - T.card) (Finset.univ \ T)).card := by
      refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
        · rw [Finset.card_sdiff_of_subset hA.2, hA.1]
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
        rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        have hdisj : Disjoint B T := by
          rw [Finset.disjoint_left]
          intro x hx
          exact (Finset.mem_sdiff.mp (hB.1 hx)).2
        refine ⟨B ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega, Finset.subset_union_right⟩⟩,
          Finset.union_sdiff_cancel_right hdisj⟩
    rw [hcomp, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_fin]

/-- Falling-factorial polynomial `descPoly s := ∏ r ∈ Finset.range s, (X - C (r : ℝ))`. -/
noncomputable def descPoly (s : ℕ) : ℝ[X] :=
  ∏ r ∈ Finset.range s, (X - C (r : ℝ))

/-- `descPoly s` has `natDegree ≤ s`. -/
theorem descPoly_natDegree_le (s : ℕ) : (descPoly s).natDegree ≤ s := by
  dsimp only [descPoly]
  refine (natDegree_prod_le (Finset.range s) (fun r : ℕ => X - C (r : ℝ))).trans ?_
  have hle : ∑ r ∈ Finset.range s, (X - C (r : ℝ)).natDegree ≤ ∑ _r ∈ Finset.range s, 1 :=
    Finset.sum_le_sum fun r _ =>
      (natDegree_sub_le (X : ℝ[X]) (C (r : ℝ))).trans
        (max_le (natDegree_X_le (R := ℝ)) (by rw [natDegree_C]; omega))
  exact hle.trans_eq (by simp)

/-- Evaluation of `descPoly s` at integer `w : ℕ` equals `Nat.descFactorial w s`. -/
theorem descPoly_eval_nat (s w : ℕ) :
    (descPoly s).eval (w : ℝ) = (Nat.descFactorial w s : ℝ) := by
  induction s with
  | zero => simp [descPoly]
  | succ s ih =>
      dsimp only [descPoly] at ih ⊢
      rw [Finset.prod_range_succ, eval_mul, ih, eval_sub, eval_X, eval_C,
        Nat.descFactorial_succ, Nat.cast_mul]
      by_cases hw : s ≤ w
      · rw [Nat.cast_sub hw]
        ring
      · have hlt : w < s := Nat.lt_of_not_ge hw
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero]

/-- Exact binomial-vs-falling-factorial identity:
`C(k - s, w - s) * descFactorial k s = C(k, w) * descFactorial w s`. -/
private theorem choose_sub_mul_descFactorial (k s w : ℕ) (hs : s ≤ k) (hw : w ≤ k) :
    (if w < s then 0 else Nat.choose (k - s) (w - s)) * Nat.descFactorial k s =
      Nat.choose k w * Nat.descFactorial w s := by
  by_cases hlt : w < s
  · simp [hlt, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp only [hlt, ↓reduceIte]
    have hsw : s ≤ w := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hw
    have h2 := Nat.choose_mul_factorial_mul_factorial (show w - s ≤ k - s by omega)
    have h3 := Nat.factorial_mul_descFactorial hs
    have h4 := Nat.factorial_mul_descFactorial hsw
    have hsub : k - s - (w - s) = k - w := by omega
    rw [hsub] at h2
    have hpos : 0 < (k - s).factorial * (w - s).factorial * (k - w).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      (k - s).choose (w - s) * k.descFactorial s *
          ((k - s).factorial * (w - s).factorial * (k - w).factorial)
        = ((k - s).choose (w - s) * (w - s).factorial * (k - w).factorial) *
            ((k - s).factorial * k.descFactorial s) := by ring
      _ = (k - s).factorial * k.factorial := by rw [h2, h3]
      _ = (k - s).factorial * (k.choose w * w.factorial * (k - w).factorial) := by rw [← h1]
      _ = (k - s).factorial * (k.choose w * ((w - s).factorial * w.descFactorial s) *
            (k - w).factorial) := by rw [← h4]
      _ = k.choose w * w.descFactorial s *
            ((k - s).factorial * (w - s).factorial * (k - w).factorial) := by ring

/-- Exact symmetrization ratio for a single monomial `mlMonomial T` over weight-`w` vectors. -/
private theorem sum_mlMonomial_weight_eq {k : ℕ} (T : Finset (Fin k)) {w : ℕ} (hw : w ≤ k) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin k → Bool => hammingWeight z = w),
        mlMonomial T z) =
      (Nat.choose k w : ℝ) * ((descPoly T.card).eval (w : ℝ) / (Nat.descFactorial k T.card : ℝ)) := by
  have hfilter : (∑ z ∈ Finset.univ.filter (fun z : Fin k → Bool => hammingWeight z = w),
      mlMonomial T z) =
      ((Finset.univ.filter (fun z : Fin k → Bool =>
        hammingWeight z = w ∧ ∀ r ∈ T, z r = true)).card : ℝ) := by
    have h1 : ∀ z : Fin k → Bool,
        mlMonomial T z = if ∀ r ∈ T, z r = true then 1 else 0 := fun _ => rfl
    simp_rw [h1, Finset.sum_boole]
    congr 2
    ext z
    simp [Finset.mem_filter]
  rw [hfilter, card_weight_superset T w, descPoly_eval_nat]
  have hTle : T.card ≤ k := (Finset.card_le_univ T).trans_eq (Fintype.card_fin k)
  have hdesc_pos : (Nat.descFactorial k T.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hTle))
  have hid : ((if w < T.card then 0 else Nat.choose (k - T.card) (w - T.card) : ℕ) : ℝ) *
        (Nat.descFactorial k T.card : ℝ) =
      (Nat.choose k w : ℝ) * (Nat.descFactorial w T.card : ℝ) := by
    exact_mod_cast choose_sub_mul_descFactorial k T.card w hTle hw
  field_simp [hdesc_pos]
  exact hid

/-- **Single-Block Polynomial Symmetrization (`single_symmetrize_exists`):**
Every `p ∈ polySubmodule n d` has a univariate polynomial `P : ℝ[X]` of degree `≤ d` whose value
at each integer `w ≤ n` equals the average of `p` over weight-`w` Boolean vectors. -/
theorem single_symmetrize_exists {n d : ℕ} {p : (Fin n → Bool) → ℝ} (hp : p ∈ polySubmodule n d) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ w : ℕ, w ≤ n →
      (Nat.choose n w : ℝ) * P.eval (w : ℝ) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w), p z := by
  rw [mem_polySubmodule_iff_mlSum] at hp
  obtain ⟨c, hc⟩ := hp
  let S := Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d)
  let P : ℝ[X] := ∑ T ∈ S, C (c T / (Nat.descFactorial n T.card : ℝ)) * descPoly T.card
  refine ⟨P, ?_, fun w hw => ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun T hT => ?_
    have hTd : T.card ≤ d := (Finset.mem_filter.mp hT).2
    exact (natDegree_C_mul_le _ _).trans ((descPoly_natDegree_le T.card).trans hTd)
  · simp only [P, eval_finsetSum, eval_mul, eval_C]
    rw [Finset.mul_sum]
    have hp_sum : (∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w), p z) =
        ∑ T ∈ S, c T * ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w),
          mlMonomial T z := by
      simp_rw [hc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.mul_sum]
    rw [hp_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [sum_mlMonomial_weight_eq T hw]
    ring

/-- **Nisan–Szegedy Approximate Degree Lower Bound for `OR_n` (`or_not_hasApproxDegLe_of_eight_sq_lt`):**
Whenever `8 * d^2 < n`, `OR_n` cannot be `(1/3)`-approximated by any degree-`≤ d` polynomial
(`deg_{1/3}(OR_n) ≥ √(n / 8)`). -/
theorem or_not_hasApproxDegLe_of_eight_sq_lt {n d : ℕ} (hdn : 8 * d ^ 2 < n) :
    ¬ HasApproxDegLe (sgnFn (orBool (n := n))) (1 / 3) d := by
  have hn_pos : 0 < n := by omega
  rintro ⟨p, hp, hbd⟩
  obtain ⟨P, hPdeg, hPavg⟩ := single_symmetrize_exists hp
  have hPval : ∀ w : ℕ, w ≤ n →
      |P.eval (w : ℝ) - (if w = 0 then (1 : ℝ) else -1)| ≤ 1 / 3 := by
    intro w hw
    have hch_pos : (0 : ℝ) < Nat.choose n w := Nat.cast_pos.mpr (Nat.choose_pos hw)
    have hcard : (Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w)).card =
        Nat.choose n w := by
      have hc := card_weight_superset (∅ : Finset (Fin n)) w
      simp only [Finset.card_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        Finset.notMem_empty, false_implies, implies_true, and_true] at hc
      exact hc
    have hdiff : (Nat.choose n w : ℝ) * (P.eval (w : ℝ) - if w = 0 then (1 : ℝ) else -1) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w),
          (p z - sgnFn (orBool (n := n)) z) := by
      rw [mul_sub, hPavg w hw, Finset.sum_sub_distrib]
      congr 1
      have hterm : ∀ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w),
          sgnFn (orBool (n := n)) z = if w = 0 then (1 : ℝ) else -1 := by
        intro z hz
        have hzw : hammingWeight z = w := (Finset.mem_filter.mp hz).2
        dsimp only [sgnFn]
        by_cases hw0 : w = 0
        · subst hw0
          have hor := (orBool_eq_false_iff z).mpr hzw
          simp [hor, sgn]
        · have hor : orBool z = true := by
            cases h : orBool z
            · exact absurd ((orBool_eq_false_iff z).mp h) (by omega)
            · rfl
          simp [hor, hw0, sgn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    have habs : (Nat.choose n w : ℝ) * |P.eval (w : ℝ) - if w = 0 then (1 : ℝ) else -1| ≤
        (Nat.choose n w : ℝ) * (1 / 3 : ℝ) := by
      calc
        (Nat.choose n w : ℝ) * |P.eval (w : ℝ) - if w = 0 then (1 : ℝ) else -1|
          = |(Nat.choose n w : ℝ) * (P.eval (w : ℝ) - if w = 0 then (1 : ℝ) else -1)| := by
              rw [abs_mul, abs_of_pos hch_pos]
        _ = |∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w),
              (p z - sgnFn (orBool (n := n)) z)| := by rw [hdiff]
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w),
              |p z - sgnFn (orBool (n := n)) z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ Finset.univ.filter (fun z : Fin n → Bool => hammingWeight z = w),
              (1 / 3 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_sub_comm]
            exact hbd z
        _ = (Nat.choose n w : ℝ) * (1 / 3 : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    exact le_of_mul_le_mul_left habs hch_pos
  have hP0 : (2 / 3 : ℝ) ≤ P.eval 0 := by
    have h := hPval 0 (Nat.zero_le n)
    simp only [Nat.cast_zero, ↓reduceIte, abs_le] at h
    linarith
  have hP1 : P.eval 1 ≤ -(2 / 3 : ℝ) := by
    have h := hPval 1 hn_pos
    simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, abs_le] at h
    linarith
  have hPint : ∀ w : ℕ, w ≤ n → |P.eval (w : ℝ)| ≤ 4 / 3 := by
    intro w hw
    have h := hPval w hw
    split_ifs at h with hw0 <;> rw [abs_le] at h ⊢ <;> constructor <;> linarith
  have hcomp : IsCompact (Set.Icc (0 : ℝ) n) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (n : ℝ)).Nonempty := ⟨0, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    hcomp.exists_isMaxOn hne ((Polynomial.continuous P).abs.continuousOn)
  let M : ℝ := |P.eval t₀|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  have hM_bd : ∀ t ∈ Set.Icc (0 : ℝ) n, |P.eval t| ≤ M := fun t ht => isMaxOn_iff.mp ht₀_max t ht
  have hmarkov := markov_deriv_bound_Icc_zero hPdeg (by exact_mod_cast hn_pos) hM_nonneg hM_bd
  have hmvt : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) n → b ∈ Set.Icc (0 : ℝ) n → a ≤ b →
      |P.eval b - P.eval a| ≤ (b - a) * (4 * (d : ℝ) ^ 2 / n * M) := by
    intro a b ha hb hab
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => P.eval t) ((derivative P).eval x) x :=
        fun x _ => P.hasDerivAt x
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
        (fun t => (derivative P).eval t) hlt (Polynomial.continuous P).continuousOn
        (fun x _ => P.hasDerivAt x)
      have hc_in : c ∈ Set.Icc (0 : ℝ) n :=
        ⟨ha.1.trans (le_of_lt hc_mem.1), (le_of_lt hc_mem.2).trans hb.2⟩
      have hsub : 0 < b - a := sub_pos.mpr hlt
      have hslope : |P.eval b - P.eval a| / (b - a) = |(derivative P).eval c| := by
        rw [← abs_of_pos hsub, ← abs_div, hc_eq]
      rw [mul_comm (b - a)]
      exact (div_le_iff₀ hsub).mp (hslope ▸ hmarkov c hc_in)
  let k₀ : ℕ := min n (Nat.floor (t₀ + 1 / 2))
  have hk₀_le : k₀ ≤ n := min_le_left _ _
  have hk₀_mem : (k₀ : ℝ) ∈ Set.Icc (0 : ℝ) n := ⟨by positivity, by exact_mod_cast hk₀_le⟩
  have hk₀_dist : |t₀ - (k₀ : ℝ)| ≤ 1 / 2 := by
    by_cases hfl : n ≤ Nat.floor (t₀ + 1 / 2)
    · have hk_eq : k₀ = n := min_eq_left hfl
      rw [hk_eq]
      have hn_le : (n : ℝ) ≤ t₀ + 1 / 2 := (Nat.le_floor_iff (by linarith [ht₀_mem.1])).mp hfl
      rw [abs_le]
      exact ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.2]⟩
    · have hfl_lt : Nat.floor (t₀ + 1 / 2) < n := Nat.lt_of_not_ge hfl
      have hk_eq : k₀ = Nat.floor (t₀ + 1 / 2) := min_eq_right (le_of_lt hfl_lt)
      rw [hk_eq]
      have hlo : (Nat.floor (t₀ + 1 / 2) : ℝ) ≤ t₀ + 1 / 2 := Nat.floor_le (by linarith [ht₀_mem.1])
      have hhi : t₀ + 1 / 2 < (Nat.floor (t₀ + 1 / 2) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hM_near : M ≤ 4 / 3 + (1 / 2 : ℝ) * (4 * (d : ℝ) ^ 2 / n * M) := by
    have hdiff : |P.eval t₀ - P.eval (k₀ : ℝ)| ≤ (1 / 2 : ℝ) * (4 * (d : ℝ) ^ 2 / n * M) := by
      by_cases htk : t₀ ≤ (k₀ : ℝ)
      · have h1 := hmvt ht₀_mem hk₀_mem htk
        rw [abs_sub_comm] at h1
        have hdist : (k₀ : ℝ) - t₀ ≤ 1 / 2 := by
          rw [abs_le] at hk₀_dist; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hdist (by positivity))
      · have hkt : (k₀ : ℝ) ≤ t₀ := le_of_not_ge htk
        have h1 := hmvt hk₀_mem ht₀_mem hkt
        have hdist : t₀ - (k₀ : ℝ) ≤ 1 / 2 := by
          rw [abs_le] at hk₀_dist; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hdist (by positivity))
    have htri : M ≤ |P.eval (k₀ : ℝ)| + |P.eval t₀ - P.eval (k₀ : ℝ)| := by
      have hadd : P.eval (k₀ : ℝ) + (P.eval t₀ - P.eval (k₀ : ℝ)) = P.eval t₀ := by ring
      calc
        M = |P.eval (k₀ : ℝ) + (P.eval t₀ - P.eval (k₀ : ℝ))| := by dsimp only [M]; rw [hadd]
        _ ≤ |P.eval (k₀ : ℝ)| + |P.eval t₀ - P.eval (k₀ : ℝ)| := abs_add_le _ _
    exact htri.trans (add_le_add (hPint k₀ hk₀_le) hdiff)
  have hratio : 4 * (d : ℝ) ^ 2 / (n : ℝ) < 1 / 2 := by
    have h8 : (8 * (d : ℝ) ^ 2) < (n : ℝ) := by exact_mod_cast hdn
    rw [div_lt_iff₀ (by exact_mod_cast hn_pos)]
    linarith
  have hM_le : M ≤ 16 / 9 := by
    have h1 : (1 / 2 : ℝ) * (4 * (d : ℝ) ^ 2 / n * M) ≤ (1 / 4 : ℝ) * M := by
      have : 4 * (d : ℝ) ^ 2 / n ≤ 1 / 2 := le_of_lt hratio
      nlinarith
    linarith
  have h01 : |P.eval 1 - P.eval 0| ≤ 1 * (4 * (d : ℝ) ^ 2 / n * M) := by
    have hraw := hmvt (a := (0 : ℝ)) (b := (1 : ℝ)) ⟨le_rfl, by positivity⟩
      ⟨by norm_num, by exact_mod_cast hn_pos⟩ (by norm_num)
    norm_num at hraw ⊢
    exact hraw
  have h01_lb : (4 / 3 : ℝ) ≤ |P.eval 1 - P.eval 0| := by
    have : P.eval 0 - P.eval 1 ≥ 4 / 3 := by linarith
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)
  have h01_ub : 1 * (4 * (d : ℝ) ^ 2 / n * M) ≤ (1 / 2 : ℝ) * (16 / 9 : ℝ) := by
    have hpos : 0 ≤ 4 * (d : ℝ) ^ 2 / (n : ℝ) := by positivity
    nlinarith
  linarith

/-- Existence of an explicit `(1/3)`-approximate degree dual polynomial for `OR_n` whenever
`8 * d^2 < n`. -/
theorem or_exists_approxDual {n d : ℕ} (hdn : 8 * d ^ 2 < n) :
    ∃ ψ : (Fin n → Bool) → ℝ, IsApproxDual (sgnFn (orBool (n := n))) (1 / 3) d ψ :=
  (approxDeg_gt_iff_exists_dual (sgnFn (orBool (n := n))) (by norm_num) d).mp
    (or_not_hasApproxDegLe_of_eight_sq_lt hdn)

/-- Exact approximate-degree equivalence between `AND_n` and `OR_n` via negation `z ↦ !z`. -/
theorem and_not_hasApproxDegLe_of_eight_sq_lt {n d : ℕ} (hdn : 8 * d ^ 2 < n) :
    ¬ HasApproxDegLe (sgnFn (andBool (n := n))) (1 / 3) d := by
  rintro ⟨p, hp, hbd⟩
  apply or_not_hasApproxDegLe_of_eight_sq_lt (n := n) (d := d) hdn
  let q : (Fin n → Bool) → ℝ := fun z => -p (fun i => !z i)
  have hq_mem : q ∈ polySubmodule n d := by
    rw [mem_polySubmodule_iff_fourier] at hp ⊢
    intro S hS
    have hcoeff : fourierCoeff q S = -((-1 : ℝ) ^ S.card * fourierCoeff p S) := by
      dsimp only [fourierCoeff, q]
      have hflip : ∀ z : Fin n → Bool,
          walshChi S (fun i => !z i) = (-1 : ℝ) ^ S.card * walshChi S z := by
        intro z
        have hnot : ∀ b : Bool, sgn (!b) = -sgn b := fun b => by cases b <;> norm_num [sgn]
        have heq : ∏ i ∈ S, (-sgn (z i)) = ∏ i ∈ S, ((-1 : ℝ) * sgn (z i)) :=
          Finset.prod_congr rfl fun i _ => by ring
        simp only [walshChi, hnot]
        rw [heq, Finset.prod_mul_distrib, Finset.prod_const]
      let eNot : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun z i => !z i
          invFun := fun z i => !z i
          left_inv := fun z => funext fun i => Bool.not_not (z i)
          right_inv := fun z => funext fun i => Bool.not_not (z i) }
      have hsum : (∑ z : Fin n → Bool, (-p (fun i => !z i)) * walshChi S z) =
          -((-1 : ℝ) ^ S.card * ∑ w : Fin n → Bool, p w * walshChi S w) := by
        have heqv := Fintype.sum_equiv eNot
          (fun z => (-p (fun i => !z i)) * walshChi S z)
          (fun w => -((-1 : ℝ) ^ S.card * (p w * walshChi S w)))
          (fun z => by
            dsimp only [eNot, Equiv.coe_fn_mk]
            rw [hflip z]
            have hneg1 : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
              rw [← mul_pow]; norm_num
            calc
              -p (fun i => !z i) * walshChi S z
                = -(((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) *
                    (p (fun i => !z i) * walshChi S z)) := by
                  rw [hneg1]; ring
              _ = -((-1 : ℝ) ^ S.card * (p (fun i => !z i) * ((-1 : ℝ) ^ S.card * walshChi S z))) := by
                  ring)
        rw [heqv, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hsum]
      ring
    rw [hcoeff, hp S hS, mul_zero, neg_zero]
  refine ⟨q, hq_mem, fun z => ?_⟩
  have hrel : sgnFn (orBool (n := n)) z = -sgnFn (andBool (n := n)) (fun i => !z i) := by
    dsimp only [sgnFn]
    by_cases h : ∃ i : Fin n, z i = true
    · obtain ⟨i, hi⟩ := h
      have hor : orBool z = true := decide_eq_true ⟨i, hi⟩
      have hand : andBool (fun j => !z j) = false := by
        rw [andBool, decide_eq_false_iff_not]
        intro hall; have := hall i; simp [hi] at this
      rw [hor, hand]; norm_num [sgn]
    · have hor : orBool z = false := decide_eq_false h
      have hand : andBool (fun j => !z j) = true := by
        rw [andBool, decide_eq_true_eq]
        intro j
        have hzj : z j = false := Bool.eq_false_iff.mpr fun ht => h ⟨j, ht⟩
        simp [hzj]
      rw [hor, hand]; norm_num [sgn]
  rw [hrel]
  dsimp only [q]
  have heq : -sgnFn (andBool (n := n)) (fun i => !z i) - -p (fun i => !z i) =
      -(sgnFn (andBool (n := n)) (fun i => !z i) - p (fun i => !z i)) := by ring
  rw [heq, abs_neg]
  exact hbd (fun i => !z i)

private theorem fin_mul_snd_pos {m k : ℕ} (p : Fin (m * k)) : 0 < k :=
  Nat.pos_of_ne_zero fun hk => by subst hk; exact Fin.elim0 p

/-- Flatten `(Fin m → Fin k → Bool)` into `(Fin (m * k) → Bool)`. -/
def blockFlatten {m k : ℕ} (z : Fin m → Fin k → Bool) : Fin (m * k) → Bool :=
  fun p => z ⟨p.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ p.isLt)⟩
    ⟨p.val % k, Nat.mod_lt p.val (fin_mul_snd_pos p)⟩

/-- Unflatten `(Fin (m * k) → Bool)` into `(Fin m → Fin k → Bool)`. -/
def blockUnflatten {m k : ℕ} (z : Fin (m * k) → Bool) (i : Fin m) (j : Fin k) : Bool :=
  z ⟨i.val * k + j.val, by
    calc
      i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := (Nat.succ_mul i.val k).symm
      _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩

/-- Left inverse `blockFlatten (blockUnflatten z) = z`. -/
theorem blockFlatten_unflatten {m k : ℕ} (z : Fin (m * k) → Bool) :
    blockFlatten (blockUnflatten z) = z := by
  funext p
  dsimp only [blockFlatten, blockUnflatten]
  apply congrArg z
  apply Fin.ext
  dsimp only
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p.val k

/-- Right inverse `blockUnflatten (blockFlatten z) = z`. -/
theorem blockUnflatten_flatten {m k : ℕ} (z : Fin m → Fin k → Bool) :
    blockUnflatten (blockFlatten z) = z := by
  funext i j
  dsimp only [blockUnflatten, blockFlatten]
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [Nat.mul_comm i.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * k + j.val) % k = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  exact congr (congrArg z (Fin.ext hdiv)) (Fin.ext hmod)

/-- Minsky–Papert `AC^0` depth-2 DNF `OR_m ∘ AND_{4 m^2}` on `m * (4 * m^2)` Boolean inputs. -/
def minskyPapertBool (m : ℕ) (z : Fin (m * (4 * m ^ 2)) → Bool) : Bool :=
  decide (∃ i : Fin m, ∀ j : Fin (4 * m ^ 2), blockUnflatten z i j = true)

/-- **Minsky–Papert Block Symmetrization (`block_symmetrize_exists`):**
Given `p ∈ polySubmodule (m * k) d` and a block weight profile `w : Fin m → ℕ` (`w i ≤ k`),
there exists a family of degree-`≤ d` block polynomials in `(t₁, ..., t_m)` computing the average
of `p` over `z` with block weights `w i`. Specifically, given `wPoly : Fin m → ℝ[X]` of degree
`≤ 2`, composing gives a univariate polynomial `R : ℝ[X]` of degree `≤ 2 * d` matching the
block-weight averages at integer arguments. -/
theorem block_symmetrize_univariate_exists {m k d : ℕ} {p : (Fin (m * k) → Bool) → ℝ}
    (hp : p ∈ polySubmodule (m * k) d) (wPoly : Fin m → ℝ[X])
    (hwdeg : ∀ i : Fin m, (wPoly i).natDegree ≤ 2) :
    ∃ R : ℝ[X], R.natDegree ≤ 2 * d ∧
      ∀ (x : ℝ) (w : Fin m → ℕ), (∀ i, w i ≤ k) → (∀ i, (wPoly i).eval x = (w i : ℝ)) →
        (∏ i : Fin m, (Nat.choose k (w i) : ℝ)) * R.eval x =
          ∑ z ∈ Finset.univ.filter (fun z : Fin m → Fin k → Bool =>
            ∀ i : Fin m, hammingWeight (z i) = w i), p (blockFlatten z) := by
  rw [mem_polySubmodule_iff_mlSum] at hp
  obtain ⟨c, hc⟩ := hp
  let S := Finset.univ.filter (fun T : Finset (Fin (m * k)) => T.card ≤ d)
  let sliceT (T : Finset (Fin (m * k))) (i : Fin m) : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k =>
      (⟨i.val * k + j.val, by
        calc
          i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * k := (Nat.succ_mul i.val k).symm
          _ ≤ m * k := Nat.mul_le_mul_right k i.isLt⟩ : Fin (m * k)) ∈ T
  have hslice_sum : ∀ T : Finset (Fin (m * k)),
      (∑ i : Fin m, (sliceT T i).card) = T.card := by
    intro T
    let eIdx : Fin m × Fin k ≃ Fin (m * k) :=
      { toFun := fun p => ⟨p.1.val * k + p.2.val, by
          calc
            p.1.val * k + p.2.val < p.1.val * k + k := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * k := (Nat.succ_mul p.1.val k).symm
            _ ≤ m * k := Nat.mul_le_mul_right k p.1.isLt⟩
        invFun := fun q => (⟨q.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ q.isLt)⟩,
          ⟨q.val % k, Nat.mod_lt q.val (fin_mul_snd_pos q)⟩)
        left_inv := fun ⟨i, j⟩ => by
          have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j.isLt
          ext
          · dsimp only
            rw [Nat.mul_comm i.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          · dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun q => Fin.ext (by
          dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod q.val k) }
    have hT_card : T.card = (Finset.univ.filter (fun p : Fin m × Fin k => eIdx p ∈ T)).card := by
      refine (Finset.card_bij (fun p _ => eIdx p) ?_ ?_ ?_).symm
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h; exact eIdx.injective h
      · intro q hq; exact ⟨eIdx.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [eIdx.apply_symm_apply]⟩, eIdx.apply_symm_apply q⟩
    have hfib : (∑ i : Fin m, (sliceT T i).card) =
        (Finset.univ : Finset (Σ i : Fin m, { j : Fin k // eIdx (i, j) ∈ T })).card := by
      rw [Finset.card_univ, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Fintype.card_subtype (fun j : Fin k => eIdx (i, j) ∈ T)).symm
    rw [hfib, hT_card]
    refine Finset.card_bij (fun (p : Σ i : Fin m, { j : Fin k // eIdx (i, j) ∈ T }) _ => (p.1, p.2.1))
      ?_ ?_ ?_
    · rintro ⟨i, ⟨j, hj⟩⟩ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · rintro ⟨i₁, ⟨j₁, _⟩⟩ _ ⟨i₂, ⟨j₂, _⟩⟩ _ heq
      cases heq; rfl
    · rintro ⟨i, j⟩ hij
      exact ⟨⟨i, ⟨j, (Finset.mem_filter.mp hij).2⟩⟩, Finset.mem_univ _, rfl⟩
  let R : ℝ[X] := ∑ T ∈ S,
    C (c T / (∏ i : Fin m, (Nat.descFactorial k (sliceT T i).card : ℝ))) *
      ∏ i : Fin m, (descPoly (sliceT T i).card).comp (wPoly i)
  refine ⟨R, ?_, fun x w hwk hwx => ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun T hT => ?_
    have hTd : T.card ≤ d := (Finset.mem_filter.mp hT).2
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le Finset.univ
      (fun i : Fin m => (descPoly (sliceT T i).card).comp (wPoly i))).trans ?_
    calc
      ∑ i : Fin m, ((descPoly (sliceT T i).card).comp (wPoly i)).natDegree
        ≤ ∑ i : Fin m, (descPoly (sliceT T i).card).natDegree * (wPoly i).natDegree :=
            Finset.sum_le_sum fun i _ => natDegree_comp_le
      _ ≤ ∑ i : Fin m, (sliceT T i).card * 2 :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul (descPoly_natDegree_le _) (hwdeg i)
      _ = 2 * ∑ i : Fin m, (sliceT T i).card := by rw [← Finset.sum_mul, mul_comm]
      _ = 2 * T.card := by rw [hslice_sum T]
      _ ≤ 2 * d := Nat.mul_le_mul_left 2 hTd
  · have hmono_split : ∀ (T : Finset (Fin (m * k))) (z : Fin m → Fin k → Bool),
        mlMonomial T (blockFlatten z) = ∏ i : Fin m, mlMonomial (sliceT T i) (z i) := by
      intro T z
      simp only [mlMonomial]
      by_cases hall : ∀ i : Fin m, ∀ j ∈ sliceT T i, z i j = true
      · have hT : ∀ q ∈ T, blockFlatten z q = true := by
          intro q hq
          have hmem : ⟨q.val % k, Nat.mod_lt q.val (fin_mul_snd_pos q)⟩ ∈ sliceT T
              ⟨q.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ q.isLt)⟩ := by
            simp only [sliceT, Finset.mem_filter, Finset.mem_univ, true_and]
            convert hq using 1
            apply Fin.ext
            dsimp only
            rw [Nat.mul_comm]
            exact Nat.div_add_mod q.val k
          exact hall _ _ hmem
        rw [ite_one_of_pos _ hT]
        symm
        exact Finset.prod_eq_one fun i _ => ite_one_of_pos _ (hall i)
      · push Not at hall
        obtain ⟨i₀, j₀, hj₀, hz₀⟩ := hall
        have hj₀_mem := (Finset.mem_filter.mp hj₀).2
        have hnotT : ¬ (∀ q ∈ T, blockFlatten z q = true) := by
          intro hT
          have hval := hT _ hj₀_mem
          have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
          have hbf : blockFlatten z ⟨i₀.val * k + j₀.val, by
              calc
                i₀.val * k + j₀.val < i₀.val * k + k := Nat.add_lt_add_left j₀.isLt _
                _ = (i₀.val + 1) * k := (Nat.succ_mul i₀.val k).symm
                _ ≤ m * k := Nat.mul_le_mul_right k i₀.isLt⟩ = z i₀ j₀ := by
            dsimp only [blockFlatten]
            have hd : (i₀.val * k + j₀.val) / k = i₀.val := by
              rw [Nat.mul_comm i₀.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j₀.isLt,
                Nat.add_zero]
            have hm : (i₀.val * k + j₀.val) % k = j₀.val := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
            exact congr (congrArg z (Fin.ext hd)) (Fin.ext hm)
          rw [hbf] at hval
          exact hz₀ hval
        simp only [hnotT, ↓reduceIte]
        refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
        have : ¬ (∀ j ∈ sliceT T i₀, z i₀ j = true) := fun h => hz₀ (h j₀ hj₀)
        simp [this]
    let ZSet : Finset (Fin m → Fin k → Bool) :=
      Finset.univ.filter (fun z => ∀ i : Fin m, hammingWeight (z i) = w i)
    let Fib (i : Fin m) : Finset (Fin k → Bool) :=
      Finset.univ.filter (fun u => hammingWeight u = w i)
    have hZSet_pi : ZSet = Fintype.piFinset Fib := by
      ext z
      simp [ZSet, Fib, Fintype.mem_piFinset]
    have hsum_T : ∀ T : Finset (Fin (m * k)),
        (∑ z ∈ ZSet, mlMonomial T (blockFlatten z)) =
          ∏ i : Fin m, ∑ u ∈ Fib i, mlMonomial (sliceT T i) u := by
      intro T
      simp_rw [hmono_split]
      rw [hZSet_pi]
      exact (Finset.prod_univ_sum Fib (fun i u => mlMonomial (sliceT T i) u)).symm
    have hR_eval : R.eval x =
        ∑ T ∈ S, (c T / ∏ i : Fin m, (Nat.descFactorial k (sliceT T i).card : ℝ)) *
          ∏ i : Fin m, (descPoly (sliceT T i).card).eval (w i : ℝ) := by
      simp only [R, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_comp]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => by rw [hwx i]
    rw [hR_eval, Finset.mul_sum]
    have hp_sum : (∑ z ∈ ZSet, p (blockFlatten z)) =
        ∑ T ∈ S, c T * ∑ z ∈ ZSet, mlMonomial T (blockFlatten z) := by
      simp_rw [hc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => by rw [Finset.mul_sum]
    rw [hp_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hsum_T T]
    have hprod_eq : (∏ i : Fin m, ∑ u ∈ Fib i, mlMonomial (sliceT T i) u) =
        ∏ i : Fin m, (Nat.choose k (w i) : ℝ) *
          ((descPoly (sliceT T i).card).eval (w i : ℝ) /
            (Nat.descFactorial k (sliceT T i).card : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ => sum_mlMonomial_weight_eq (sliceT T i) (hwk i)
    rw [hprod_eq, Finset.prod_mul_distrib]
    have hdesc_prod : (∏ i : Fin m, (Nat.descFactorial k (sliceT T i).card : ℝ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have hle : (sliceT T i).card ≤ k := by simpa using (sliceT T i).card_le_univ
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hle))
    rw [Finset.prod_div_distrib]
    field_simp [hdesc_prod]

/-- **Minsky–Papert `AC⁰` Threshold-Degree Lower Bound (`minskyPapert_thresholdDeg_lb`):**
For every `m ≥ 1` and `d < m`, `OR_m ∘ AND_{4 m^2}` cannot be sign-represented by any polynomial
of degree `≤ d` (`deg_±(OR_m ∘ AND_{4 m^2}) ≥ m = Ω(N^{1/3})`). -/
theorem minskyPapert_thresholdDeg_lb {m d : ℕ} (hm : 1 ≤ m) (hdm : d < m) :
    ¬ HasThresholdDegLe (sgnFn (minskyPapertBool m)) d := by
  rintro ⟨p, hp, hpos⟩
  let k : ℕ := 4 * m ^ 2
  let wPoly : Fin m → ℝ[X] := fun i =>
    C (k : ℝ) - (X - C (2 * ((i.val + 1 : ℕ) : ℝ))) ^ 2
  have hwdeg : ∀ i : Fin m, (wPoly i).natDegree ≤ 2 := by
    intro i
    dsimp only [wPoly]
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    have hlin : (X - C (2 * ((i.val + 1 : ℕ) : ℝ))).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_X_le (R := ℝ)) (by rw [natDegree_C]; omega))
    exact (natDegree_pow_le).trans (by omega)
  obtain ⟨R, hRdeg, hRavg⟩ := block_symmetrize_univariate_exists hp wPoly hwdeg
  have hwt_spec : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * m + 1 →
      ∃ w : Fin m → ℕ, (∀ i, w i ≤ k) ∧
        (∀ i, (wPoly i).eval (t : ℝ) = (w i : ℝ)) ∧
        (Even t → ∃ i : Fin m, w i = k) ∧
        (Odd t → ∀ i : Fin m, w i < k) := by
    intro t ht1 ht2
    let w : Fin m → ℕ := fun i =>
      k - Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2
    have hdiff_bd : ∀ i : Fin m,
        Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2 < k := by
      intro i
      have hi1 : (i.val + 1 : ℤ) ≥ 1 := by omega
      have hi2 : (i.val + 1 : ℤ) ≤ m := by exact_mod_cast i.isLt
      have ht1z : (1 : ℤ) ≤ t := by exact_mod_cast ht1
      have ht2z : (t : ℤ) ≤ 2 * m + 1 := by exact_mod_cast ht2
      have hsq : Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ≤ 2 * m - 1 := by
        have hm2 : 1 ≤ 2 * m := by omega
        rcases le_or_gt 0 ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) with hnn | hneg
        · have hz : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) ≤
              ((2 * m - 1 : ℕ) : ℤ) := by
            rw [Int.natAbs_of_nonneg hnn]
            omega
          exact Int.ofNat_le.mp hz
        · have hz : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) ≤
              ((2 * m - 1 : ℕ) : ℤ) := by
            rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)]
            omega
          exact Int.ofNat_le.mp hz
      have hsq2 : Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2 ≤ (2 * m - 1) ^ 2 :=
        Nat.pow_le_pow_left hsq 2
      have hk_gt : (2 * m - 1) ^ 2 < k := by
        dsimp only [k]
        zify [show 1 ≤ 2 * m by omega]
        nlinarith
      exact lt_of_le_of_lt hsq2 hk_gt
    refine ⟨w, fun i => Nat.sub_le _ _, fun i => ?_, ?_, ?_⟩
    · dsimp only [wPoly, w]
      simp only [eval_sub, eval_C, eval_pow, eval_X]
      have hle : Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2 ≤ k :=
        le_of_lt (hdiff_bd i)
      rw [Nat.cast_sub hle, Nat.cast_pow]
      have hsq : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℝ) ^ 2 =
          ((t : ℝ) - 2 * ((i.val + 1 : ℕ) : ℝ)) ^ 2 := by
        rcases le_or_gt 0 ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) with hnn | hneg
        · have hz : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) =
              (t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ) := Int.natAbs_of_nonneg hnn
          have hr := congrArg (Int.cast : ℤ → ℝ) hz
          rw [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
            Int.cast_ofNat, Int.cast_natCast] at hr
          rw [hr]
        · have hz : (Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) : ℤ) =
              -((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
          have hr := congrArg (Int.cast : ℤ → ℝ) hz
          rw [Int.cast_natCast, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
            Int.cast_ofNat, Int.cast_natCast] at hr
          rw [hr, neg_sq]
      rw [hsq]
    · intro heven
      obtain ⟨r, hr⟩ := heven
      have hr_pos : 1 ≤ r := by omega
      have hr_le : r ≤ m := by omega
      refine ⟨⟨r - 1, by omega⟩, ?_⟩
      dsimp only [w]
      have hzero : (t : ℤ) - 2 * (((⟨r - 1, by omega⟩ : Fin m).val + 1 : ℕ) : ℤ) = 0 := by
        dsimp only
        omega
      rw [hzero]
      simp
    · intro hodd i
      dsimp only [w]
      have hne : (t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ) ≠ 0 := by
        obtain ⟨r, hr⟩ := hodd
        omega
      have hpos : 0 < Int.natAbs ((t : ℤ) - 2 * ((i.val + 1 : ℕ) : ℤ)) ^ 2 := by
        exact Nat.pow_pos (Int.natAbs_pos.mpr hne)
      have hlt := hdiff_bd i
      omega
  have hR_sign : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * m + 1 →
      (Odd t → 0 < R.eval (t : ℝ)) ∧ (Even t → R.eval (t : ℝ) < 0) := by
    intro t ht1 ht2
    obtain ⟨w, hwk, hwx, hev, hod⟩ := hwt_spec t ht1 ht2
    have havg := hRavg (t : ℝ) w hwk hwx
    let ZSet := Finset.univ.filter (fun z : Fin m → Fin k → Bool =>
      ∀ i : Fin m, hammingWeight (z i) = w i)
    have hZ_ne : ZSet.Nonempty := by
      have hfib : ∀ i : Fin m, (Finset.univ.filter (fun u : Fin k → Bool =>
          hammingWeight u = w i)).Nonempty := fun i => by
        rw [← Finset.card_pos]
        have hc := card_weight_superset (∅ : Finset (Fin k)) (w i)
        simp only [Finset.card_empty, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
          Finset.notMem_empty, false_implies, implies_true, and_true] at hc
        rw [hc]
        exact Nat.choose_pos (hwk i)
      choose u hu using hfib
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (Finset.mem_filter.mp (hu i)).2⟩⟩
    have hprod_pos : 0 < ∏ i : Fin m, (Nat.choose k (w i) : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (hwk i))
    constructor
    · intro ht_odd
      have hterm_pos : ∀ z ∈ ZSet, 0 < p (blockFlatten z) := by
        intro z hz
        have hzw := (Finset.mem_filter.mp hz).2
        have hfalse : minskyPapertBool m (blockFlatten z) = false := by
          simp only [minskyPapertBool, decide_eq_false_iff_not, not_exists]
          intro i hall
          have hwi : hammingWeight (z i) = k := by
            rw [← andBool_eq_true_iff]
            simp only [andBool, decide_eq_true_eq]
            intro j
            have := hall j
            rwa [blockUnflatten_flatten] at this
          have hlt := hod ht_odd i
          rw [← hzw i] at hlt
          exact absurd hwi (ne_of_lt hlt)
        have hpz := hpos (blockFlatten z)
        have hs : sgnFn (minskyPapertBool m) (blockFlatten z) = 1 := by
          simp [sgnFn, hfalse, sgn]
        rw [hs, one_mul] at hpz
        exact hpz
      have hsum_pos : 0 < ∑ z ∈ ZSet, p (blockFlatten z) :=
        Finset.sum_pos (fun z hz => hterm_pos z hz) hZ_ne
      rw [← havg] at hsum_pos
      exact pos_of_mul_pos_right hsum_pos (le_of_lt hprod_pos)
    · intro ht_even
      have hterm_neg : ∀ z ∈ ZSet, p (blockFlatten z) < 0 := by
        intro z hz
        have hzw := (Finset.mem_filter.mp hz).2
        obtain ⟨i₀, hi₀⟩ := hev ht_even
        have htrue : minskyPapertBool m (blockFlatten z) = true := by
          simp only [minskyPapertBool, decide_eq_true_eq]
          refine ⟨i₀, fun j => ?_⟩
          rw [blockUnflatten_flatten]
          have hand : andBool (z i₀) = true := (andBool_eq_true_iff _).mpr ((hzw i₀).trans hi₀)
          simp only [andBool, decide_eq_true_eq] at hand
          exact hand j
        have hpz := hpos (blockFlatten z)
        have hs : sgnFn (minskyPapertBool m) (blockFlatten z) = -1 := by
          simp [sgnFn, htrue, sgn]
        rw [hs, neg_mul, one_mul] at hpz
        linarith
      have hsum_neg : (∑ z ∈ ZSet, p (blockFlatten z)) < 0 := by
        have : 0 < ∑ z ∈ ZSet, (-p (blockFlatten z)) :=
          Finset.sum_pos (fun z hz => neg_pos.mpr (hterm_neg z hz)) hZ_ne
        rw [Finset.sum_neg_distrib] at this
        linarith
      rw [← havg] at hsum_neg
      by_contra hge
      push Not at hge
      have : 0 ≤ (∏ i : Fin m, (Nat.choose k (w i) : ℝ)) * R.eval (t : ℝ) :=
        mul_nonneg (le_of_lt hprod_pos) hge
      linarith
  have hR_ne : R ≠ 0 := by
    intro hz
    have h1 := (hR_sign 1 (by omega) (by omega)).1 (by decide)
    simp [hz] at h1
  have hroots : ∀ t : ℕ, 1 ≤ t → t ≤ 2 * m →
      ∃ r ∈ Set.Ioo (t : ℝ) ((t + 1 : ℕ) : ℝ), r ∈ R.roots := by
    intro t ht1 ht2
    have hle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
    rcases Nat.even_or_odd t with hev | hod
    · have hlt_ev := (hR_sign t ht1 (by omega)).2 hev
      have hod1 : Odd (t + 1) := hev.add_one
      have hgt_od := (hR_sign (t + 1) (by omega) (by omega)).1 hod1
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (R.eval (t : ℝ)) (R.eval ((t + 1 : ℕ) : ℝ)) :=
        ⟨le_of_lt hlt_ev, le_of_lt hgt_od⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc hle (Polynomial.continuous R).continuousOn hzero_mem
      have hr_ne1 : r ≠ (t : ℝ) := fun he => by rw [he] at hr_eq; linarith
      have hr_ne2 : r ≠ ((t + 1 : ℕ) : ℝ) := fun he => by rw [he] at hr_eq; linarith
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne1.symm, lt_of_le_of_ne hr_mem.2 hr_ne2⟩,
        (mem_roots hR_ne).mpr hr_eq⟩
    · have hgt_od := (hR_sign t ht1 (by omega)).1 hod
      have hev1 : Even (t + 1) := hod.add_one
      have hlt_ev := (hR_sign (t + 1) (by omega) (by omega)).2 hev1
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (R.eval ((t + 1 : ℕ) : ℝ)) (R.eval (t : ℝ)) :=
        ⟨le_of_lt hlt_ev, le_of_lt hgt_od⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc' hle (Polynomial.continuous R).continuousOn hzero_mem
      have hr_ne1 : r ≠ (t : ℝ) := fun he => by rw [he] at hr_eq; linarith
      have hr_ne2 : r ≠ ((t + 1 : ℕ) : ℝ) := fun he => by rw [he] at hr_eq; linarith
      exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne1.symm, lt_of_le_of_ne hr_mem.2 hr_ne2⟩,
        (mem_roots hR_ne).mpr hr_eq⟩
  choose r_fn hr_mem hr_root using fun t : Fin (2 * m) =>
    hroots (t.val + 1) (by omega) (by omega)
  let rootSet : Finset ℝ := Finset.univ.image r_fn
  have hinj : Function.Injective r_fn := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have ha := hr_mem a
      have hb := hr_mem b
      have hstep : ((a.val + 1 + 1 : ℕ) : ℝ) ≤ ((b.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show a.val + 1 + 1 ≤ b.val + 1 by omega)
      linarith [ha.2, hb.1]
    · exact hne (Fin.ext heq)
    · have ha := hr_mem a
      have hb := hr_mem b
      have hstep : ((b.val + 1 + 1 : ℕ) : ℝ) ≤ ((a.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show b.val + 1 + 1 ≤ a.val + 1 by omega)
      linarith [hb.2, ha.1]
  have hcard_eq : rootSet.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsub : rootSet.val ⊆ R.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact hr_root t
  have hle_roots := Multiset.card_le_card ((Multiset.le_iff_subset rootSet.nodup).mpr hsub)
  have hrcard : rootSet.val.card = 2 * m := hcard_eq
  have hrc := card_roots' R
  omega

/-- Existence of a threshold-degree dual witness for Minsky–Papert `OR_m ∘ AND_{4 m^2}`
for every `m ≥ 1` and `d < m`. -/
theorem minskyPapert_exists_thresholdDual {m d : ℕ} (hm : 1 ≤ m) (hdm : d < m) :
    ∃ ψ : (Fin (m * (4 * m ^ 2)) → Bool) → ℝ,
      IsThresholdDual (sgnFn (minskyPapertBool m)) d ψ :=
  (thresholdDeg_gt_iff_exists_dual (sgnFn (minskyPapertBool m)) (abs_sgnFn _) d).mp
    (minskyPapert_thresholdDeg_lb hm hdm)

end PNP.SherstovApproxDegreeDualCore
