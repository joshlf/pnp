/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aharonov–Regev (`AR '05`) Dual-Lattice Gaussian Fourier-Smoothing Core

This module formalizes the dual-lattice Gaussian Fourier-smoothing functional of Aharonov and Regev
(*Lattice Problems in NP ∩ coNP*, *J. ACM* 52(5):749–765, 2005, `doi:10.1145/1089023.1089025`):

$$f_L(x) := \frac{\rho_1(L - x)}{\rho_1(L)} = \mathbb{E}_{w \sim D_{L^*, 1}}[\cos(2\pi \langle w, x \rangle)]
\in (0, 1],$$

together with its empirical $N$-sample cosine estimator
$\tilde{f}_W(x) = \frac{1}{N}\sum_{i=1}^N \cos(2\pi\langle w_i, x\rangle)$, Hoeffding concentration
($2\exp(-N\delta^2 / 2)$), Banaszczyk lower and upper tail bounds, and the cheating-prover
counterexample demonstrating why single-point checking $\tilde{f}_W(x_0) \ge \tau$ is unsound while
Gaussian-smoothed neighborhood and covariance-bounded verification eliminates cheating provers.

## Main Results

1. **Dual-Lattice Pairs and Unconditional Poisson Smoothing (`Section 1`–`Section 2`):**
   - `LatticePair n`, `scaledIntLattice`, `scaledCubicLattice`, and `rotatedLattice` with exact
     integer pairing $\langle v, w \rangle \in \mathbb{Z}$ and discrete Gaussian probability $D_{L^*, 1}$.
   - Unconditional `n`-dimensional Poisson summation (`scaledIntLattice_hasPoissonSmoothing`,
     `scaledIntLattice_hasScaledPoissonBound`, `rotatedLattice_hasPoissonSmoothing`,
     `rotatedLattice_hasScaledPoissonBound`) derived directly from `Complex.tsum_exp_neg_quadratic`.
   - Fundamental bounds: $f_L(x) \in (0, 1]$ (`ar05Functional_mem_Ioc`), periodicity
     (`ar05Functional_periodic`), evenness (`ar05Functional_even`), Banaszczyk closeness lower bound
     $f_L(x) \ge \exp(-\pi\|v - x\|^2)$ (`ar05Functional_ge_exp_neg_pi_normSq`, giving $> 2/3$ at
     distance $\le 1/3$), and far-point exponential decay $f_L(x) \le 4^{-n}$ at distance
     $\ge \sqrt{n}$ (`ar05Functional_far_le_quarter_pow`).
2. **Empirical Cosine Estimator & Hoeffding Concentration (`Section 3`):**
   - `empiricalSmoothing W x ∈ [-1, 1]` and unconditional Hoeffding concentration
     $\Pr[|\tilde{f}_W(x) - \mu| \ge \delta] \le 2\exp(-N\delta^2 / 2)$
     (`hoeffding_empiricalSmoothing`).
3. **Single-Point Unsoundness Falsifier & Smoothed Neighborhood Defense (`Section 4`):**
   - Explicit cheating dual vector $w^* \in L^*$ with $\langle w^*, x_0 \rangle \in \mathbb{Z}$
     achieving $\tilde{f}_{W_{\text{cheat}}}(x_0) = 1 \ge \tau$ on a genuine NO-instance
     (`single_point_check_unsound_cheating_prover`, plus choice-free `decide` witness
     `cheating_phase_rational_decide`).
   - Exact $n$-dimensional Gaussian perturbation damping identity
     $\mathbb{E}_{z \sim \mathcal{N}(0, \sigma^2 I_n)}[\cos(2\pi\langle w, x_0 + z\rangle)] =
     \exp(-2\pi^2\sigma^2\|w\|^2)\cos(2\pi\langle w, x_0\rangle)$
     (`gaussian_perturbation_cosine_expectation`), covariance-bounded witness soundness
     $\tilde{f}_W(x) \ge 1 - 2\pi^2 B d^2$ (`ar05_covariance_bounded_witness_sound`), and
     neighborhood refutation of the cheating prover (`neighborhood_shift_refutes_cheating_vector`).

## Prior Work Attribution

Complements (without duplicating) the Lean 4 lattice Poisson and off-center Gaussian tail
formalizations in `https://github.com/cslib-community/cslib-frontier` (`Lattice/Poisson.lean`,
`Gaussian/OffCenterTail.lean`).
-/

set_option autoImplicit false

namespace PNP.AR05FourierLatticeSmoothingCore

open scoped BigOperators Real
open Finset MeasureTheory ProbabilityTheory

/-! ## Section 1: Euclidean Geometry, Gaussian Weights, and Dual-Lattice Pairs -/

/-- Standard Euclidean inner product $\langle u, v \rangle = \sum_i u_i v_i$ on $\mathbb{R}^n$. -/
noncomputable def dot {n : Nat} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm $\|v\|_2^2 = \langle v, v \rangle$ on $\mathbb{R}^n$. -/
noncomputable def normSq {n : Nat} (v : Fin n → ℝ) : ℝ :=
  dot v v

/-- Bilinearity of `dot` on the left. -/
theorem dot_add_left {n : Nat} (u₁ u₂ v : Fin n → ℝ) :
    dot (u₁ + u₂) v = dot u₁ v + dot u₂ v := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Bilinearity of `dot` on the right. -/
theorem dot_add_right {n : Nat} (u v₁ v₂ : Fin n → ℝ) :
    dot u (v₁ + v₂) = dot u v₁ + dot u v₂ := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction on the left of `dot`. -/
theorem dot_sub_left {n : Nat} (u₁ u₂ v : Fin n → ℝ) :
    dot (u₁ - u₂) v = dot u₁ v - dot u₂ v := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Subtraction on the right of `dot`. -/
theorem dot_sub_right {n : Nat} (u v₁ v₂ : Fin n → ℝ) :
    dot u (v₁ - v₂) = dot u v₁ - dot u v₂ := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication on the left of `dot`. -/
theorem dot_smul_left {n : Nat} (c : ℝ) (u v : Fin n → ℝ) :
    dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Scalar multiplication on the right of `dot`. -/
theorem dot_smul_right {n : Nat} (c : ℝ) (u v : Fin n → ℝ) :
    dot u (c • v) = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Negation in the left argument of `dot`. -/
theorem dot_neg_left {n : Nat} (u v : Fin n → ℝ) :
    dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Negation in the right argument of `dot`. -/
theorem dot_neg_right {n : Nat} (u v : Fin n → ℝ) :
    dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Symmetry of `dot`. -/
theorem dot_comm {n : Nat} (u v : Fin n → ℝ) :
    dot u v = dot v u := by
  simp only [dot, mul_comm]

/-- Nonnegativity of `normSq`. -/
theorem normSq_nonneg {n : Nat} (v : Fin n → ℝ) : 0 ≤ normSq v := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Negation invariance of `normSq`. -/
theorem normSq_neg {n : Nat} (v : Fin n → ℝ) : normSq (-v) = normSq v := by
  simp only [normSq, dot, Pi.neg_apply, neg_mul_neg]

/-- Expansion $\|u - v\|_2^2 = \|u\|_2^2 + \|v\|_2^2 - 2\langle u, v \rangle$. -/
theorem normSq_sub {n : Nat} (u v : Fin n → ℝ) :
    normSq (u - v) = normSq u + normSq v - 2 * dot u v := by
  simp only [normSq, dot, Pi.sub_apply]
  have h : ∀ i : Fin n, (u i - v i) * (u i - v i) = u i * u i + v i * v i - 2 * (u i * v i) :=
    fun i => by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Expansion $\|u + v\|_2^2 = \|u\|_2^2 + \|v\|_2^2 + 2\langle u, v \rangle$. -/
theorem normSq_add {n : Nat} (u v : Fin n → ℝ) :
    normSq (u + v) = normSq u + normSq v + 2 * dot u v := by
  simp only [normSq, dot, Pi.add_apply]
  have h : ∀ i : Fin n, (u i + v i) * (u i + v i) = u i * u i + v i * v i + 2 * (u i * v i) :=
    fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Gaussian weight $\rho_s(v) = \exp(-\pi \|v\|_2^2 / s^2)$ at scale $s$. -/
noncomputable def gaussianAt {n : Nat} (s : ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.exp (-Real.pi * normSq v / s ^ 2)

/-- Unit-scale Gaussian mass $\rho_1(v) = \exp(-\pi \|v\|_2^2)$. -/
noncomputable def rho1 {n : Nat} (v : Fin n → ℝ) : ℝ :=
  Real.exp (-Real.pi * normSq v)

/-- Positivity of `rho1`. -/
theorem rho1_pos {n : Nat} (v : Fin n → ℝ) : 0 < rho1 v :=
  Real.exp_pos _

/-- `rho1` is even. -/
theorem rho1_neg {n : Nat} (v : Fin n → ℝ) : rho1 (-v) = rho1 v := by
  simp only [rho1, normSq_neg]

/-- `rho1` agrees with `gaussianAt 1`. -/
theorem rho1_eq_gaussianAt_one {n : Nat} (v : Fin n → ℝ) : rho1 v = gaussianAt 1 v := by
  simp [rho1, gaussianAt]

/-- A full-rank primal/dual lattice pair $(L, L^*)$ in $\mathbb{R}^n$ indexed by $\mathbb{Z}^n$,
with exact integer pairing $\langle v, w \rangle \in \mathbb{Z}$ and summable Gaussian weights. -/
structure LatticePair (n : Nat) : Type where
  -- Primal lattice map $\mathbb{Z}^n \to \mathbb{R}^n$.
  primal : (Fin n → ℤ) → (Fin n → ℝ)
  -- Dual lattice map $\mathbb{Z}^n \to \mathbb{R}^n$.
  dual : (Fin n → ℤ) → (Fin n → ℝ)
  -- Zero maps to zero in `primal`.
  primal_zero : primal 0 = 0
  -- Negation equivariance of `primal`.
  primal_neg : ∀ z : Fin n → ℤ, primal (-z) = -primal z
  -- Additivity of `primal`.
  primal_add : ∀ z₁ z₂ : Fin n → ℤ, primal (z₁ + z₂) = primal z₁ + primal z₂
  -- Zero maps to zero in `dual`.
  dual_zero : dual 0 = 0
  -- Negation equivariance of `dual`.
  dual_neg : ∀ m : Fin n → ℤ, dual (-m) = -dual m
  -- Additivity of `dual`.
  dual_add : ∀ m₁ m₂ : Fin n → ℤ, dual (m₁ + m₂) = dual m₁ + dual m₂
  -- Injectivity of the primal basis parameterization.
  primal_injective : Function.Injective primal
  -- Injectivity of the dual basis parameterization.
  dual_injective : Function.Injective dual
  -- Duality pairing: $\langle L(z), L^*(m) \rangle \in \mathbb{Z}$ for all $z, m \in \mathbb{Z}^n$.
  pairing_int : ∀ z m : Fin n → ℤ, ∃ k : ℤ, dot (primal z) (dual m) = (k : ℝ)
  -- Summability of the shifted primal Gaussian series $\sum_{z} \rho_1(L(z) - x)$.
  summable_primal : ∀ x : Fin n → ℝ, Summable (fun z : Fin n → ℤ => rho1 (primal z - x))
  -- Summability of the dual Gaussian series $\sum_{m} \rho_1(L^*(m))$.
  summable_dual : Summable (fun m : Fin n → ℤ => rho1 (dual m))

/-- Shifted primal lattice Gaussian mass $\rho_1(L - x) = \sum_{z \in \mathbb{Z}^n} \rho_1(L(z) - x)$. -/
noncomputable def primalMass {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) : ℝ :=
  ∑' z : Fin n → ℤ, rho1 (L.primal z - x)

/-- Dual lattice Gaussian mass $\rho_1(L^*) = \sum_{m \in \mathbb{Z}^n} \rho_1(L^*(m))$. -/
noncomputable def dualMass {n : Nat} (L : LatticePair n) : ℝ :=
  ∑' m : Fin n → ℤ, rho1 (L.dual m)

/-- Discrete Gaussian probability mass function $D_{L^*, 1}(m) = \rho_1(L^*(m)) / \rho_1(L^*)$. -/
noncomputable def dualProb {n : Nat} (L : LatticePair n) (m : Fin n → ℤ) : ℝ :=
  rho1 (L.dual m) / dualMass L

/-- The Aharonov–Regev Fourier-smoothing functional $f_L(x) := \rho_1(L - x) / \rho_1(L)$. -/
noncomputable def ar05Functional {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) : ℝ :=
  primalMass L x / primalMass L 0

/-- Dual discrete-Gaussian cosine expectation
$\mathbb{E}_{w \sim D_{L^*, 1}}[\cos(2\pi \langle w, x \rangle)]$. -/
noncomputable def dualCosExpect {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) : ℝ :=
  ∑' m : Fin n → ℤ, dualProb L m * Real.cos (2 * Real.pi * dot (L.dual m) x)

/-- Poisson summation identity for `L`: $f_L(x) = \mathbb{E}_{w \sim D_{L^*, 1}}[\cos(2\pi\langle w, x\rangle)]$. -/
def HasPoissonSmoothing {n : Nat} (L : LatticePair n) : Prop :=
  ∀ x : Fin n → ℝ, ar05Functional L x = dualCosExpect L x

/-- Scaled Poisson summation bound (at parameter $s = 1/2$) yielding Banaszczyk's far-point bound:
`z ↦ exp(-π/4 * ‖L(z) - x‖²)` is summable and bounded by `2^n * ρ₁(L)`. -/
def HasScaledPoissonBound {n : Nat} (L : LatticePair n) : Prop :=
  ∀ x : Fin n → ℝ,
    Summable (fun z : Fin n → ℤ => Real.exp (-Real.pi / 4 * normSq (L.primal z - x))) ∧
    (∑' z : Fin n → ℤ, Real.exp (-Real.pi / 4 * normSq (L.primal z - x))) ≤
      (2 : ℝ) ^ n * primalMass L 0

/-- Strict positivity of `primalMass L x`. -/
theorem primalMass_pos {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) :
    0 < primalMass L x := by
  unfold primalMass
  have hs := L.summable_primal x
  have hle : rho1 (L.primal 0 - x) ≤ ∑' z : Fin n → ℤ, rho1 (L.primal z - x) :=
    hs.le_tsum 0 (fun z _ => le_of_lt (rho1_pos _))
  exact lt_of_lt_of_le (rho1_pos _) hle

/-- Strict positivity of `dualMass L`. -/
theorem dualMass_pos {n : Nat} (L : LatticePair n) : 0 < dualMass L := by
  unfold dualMass
  have hs := L.summable_dual
  have hle : rho1 (L.dual 0) ≤ ∑' m : Fin n → ℤ, rho1 (L.dual m) :=
    hs.le_tsum 0 (fun m _ => le_of_lt (rho1_pos _))
  exact lt_of_lt_of_le (rho1_pos _) hle

/-- Every probability weight `dualProb L m` is strictly positive. -/
theorem dualProb_pos {n : Nat} (L : LatticePair n) (m : Fin n → ℤ) :
    0 < dualProb L m :=
  div_pos (rho1_pos _) (dualMass_pos L)

/-- Summability of `dualProb L`. -/
theorem summable_dualProb {n : Nat} (L : LatticePair n) : Summable (dualProb L) :=
  L.summable_dual.div_const (dualMass L)

/-- The discrete Gaussian distribution $D_{L^*, 1}$ sums to $1$. -/
theorem tsum_dualProb {n : Nat} (L : LatticePair n) :
    ∑' m : Fin n → ℤ, dualProb L m = 1 := by
  unfold dualProb
  rw [tsum_div_const]
  exact div_self (ne_of_gt (dualMass_pos L))

/-- Summability of the weighted cosine series `dualProb L m * cos(2π ⟨L*(m), x⟩)`. -/
theorem summable_dualCos {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) :
    Summable (fun m : Fin n → ℤ => dualProb L m * Real.cos (2 * Real.pi * dot (L.dual m) x)) := by
  refine Summable.of_norm_bounded (summable_dualProb L) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dualProb_pos L m)]
  exact mul_le_of_le_one_right (le_of_lt (dualProb_pos L m)) (Real.abs_cos_le_one _)

/-! ## Section 2: Unconditional Poisson Smoothing and Fundamental `f_L` Bounds -/

/-- Summability of `z : ℤ ↦ ((z : ℝ)^2)⁻¹` (`p = 2` Riemann series over `ℤ`). -/
private theorem summable_inv_int_sq : Summable (fun z : ℤ => ((z : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simp [hnat]

/-- Elementary Gaussian decay bound: for `c > 0`, `z ↦ exp(-c * (z - y)^2)` is summable over `ℤ`. -/
theorem summable_exp_neg_mul_sub_sq {c y : ℝ} (hc : 0 < c) :
    Summable (fun z : ℤ => Real.exp (-c * ((z : ℝ) - y) ^ 2)) := by
  let B : ℝ := 2 * |y| + 1
  let C : ℝ := 4 / c + 1
  have hdom : Summable (fun z : ℤ => C * ((z : ℝ) ^ 2)⁻¹ +
      (if |(z : ℝ)| ≤ B then (1 : ℝ) else 0)) := by
    refine Summable.add (summable_inv_int_sq.mul_left C) ?_
    refine summable_of_ne_finset_zero (s := Finset.Icc (-⌈B⌉ : ℤ) ⌈B⌉) (fun z hz => ?_)
    have hnot : ¬ |(z : ℝ)| ≤ B := by
      intro hle
      apply hz
      rw [Finset.mem_Icc]
      have h1 : (z : ℝ) ≤ (⌈B⌉ : ℝ) := le_trans (le_abs_self _) (hle.trans (Int.le_ceil B))
      have h2 : (-⌈B⌉ : ℤ) ≤ z := by
        have : -(⌈B⌉ : ℝ) ≤ (z : ℝ) := by
          linarith [neg_abs_le (z : ℝ), Int.le_ceil B]
        exact_mod_cast this
      exact ⟨h2, by exact_mod_cast h1⟩
    simp [hnot]
  refine Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) (fun z => ?_) hdom
  by_cases hB : |(z : ℝ)| ≤ B
  · have hle1 : Real.exp (-c * ((z : ℝ) - y) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    have hC0 : 0 ≤ C * ((z : ℝ) ^ 2)⁻¹ := by positivity
    simpa [hB] using le_add_of_nonneg_of_le hC0 hle1
  · have hgt : B < |(z : ℝ)| := lt_of_not_ge hB
    have hz_half : |(z : ℝ)| / 2 ≤ |(z : ℝ) - y| := by
      have htri : |(z : ℝ)| ≤ |(z : ℝ) - y| + |y| := by
        simpa [sub_add_cancel] using abs_add_le ((z : ℝ) - y) y
      have hyB : |y| ≤ |(z : ℝ)| / 2 := by
        have : 2 * |y| ≤ B := by dsimp only [B]; linarith
        linarith
      linarith
    have hzpos : (0 : ℝ) < (z : ℝ) ^ 2 := by
      have hzne : |(z : ℝ)| ≠ 0 := by
        have hB0 : 0 ≤ B := by dsimp only [B]; positivity
        linarith
      exact sq_pos_of_ne_zero (abs_ne_zero.mp hzne)
    have hsq_lb : c * (z : ℝ) ^ 2 / 4 ≤ c * ((z : ℝ) - y) ^ 2 := by
      have h1 : ((z : ℝ) / 2) ^ 2 ≤ ((z : ℝ) - y) ^ 2 := by
        rw [← sq_abs ((z : ℝ) - y), ← sq_abs ((z : ℝ) / 2), abs_div, abs_two]
        exact pow_le_pow_left₀ (by positivity) hz_half 2
      nlinarith
    have harg_pos : 0 < c * (z : ℝ) ^ 2 / 4 := by positivity
    have hexp_le : Real.exp (-c * ((z : ℝ) - y) ^ 2) ≤
        Real.exp (-(c * (z : ℝ) ^ 2 / 4)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hadd1 : c * (z : ℝ) ^ 2 / 4 ≤ Real.exp (c * (z : ℝ) ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (c * (z : ℝ) ^ 2 / 4)]
    have hinv : Real.exp (-(c * (z : ℝ) ^ 2 / 4)) ≤ (c * (z : ℝ) ^ 2 / 4)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ harg_pos hadd1
    have hrew : (c * (z : ℝ) ^ 2 / 4)⁻¹ = (4 / c) * ((z : ℝ) ^ 2)⁻¹ := by
      field_simp
    have hC_ge : (4 / c) * ((z : ℝ) ^ 2)⁻¹ ≤ C * ((z : ℝ) ^ 2)⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp only [C]; linarith
    have hnonneg : 0 ≤ (if |(z : ℝ)| ≤ B then (1 : ℝ) else 0) := by
      by_cases h : |(z : ℝ)| ≤ B <;> simp [h]
    exact le_add_of_le_of_nonneg ((hexp_le.trans hinv).trans (hrew ▸ hC_ge)) hnonneg

/-- Summability of 1D shifted Gaussian `z ↦ exp(-π (d * z - x)^2)` for `d > 0`. -/
theorem summable_exp_neg_pi_scaled_sq (d x : ℝ) (hd : 0 < d) :
    Summable (fun z : ℤ => Real.exp (-Real.pi * (d * (z : ℝ) - x) ^ 2)) := by
  have hc : 0 < Real.pi * d ^ 2 := by positivity
  have hrew : (fun z : ℤ => Real.exp (-Real.pi * (d * (z : ℝ) - x) ^ 2)) =
      fun z : ℤ => Real.exp (-(Real.pi * d ^ 2) * ((z : ℝ) - x / d) ^ 2) := by
    funext z; congr 1
    have hdz : d * (z : ℝ) - x = d * ((z : ℝ) - x / d) := by
      field_simp [ne_of_gt hd]
    rw [hdz, mul_pow]; ring
  rw [hrew]
  exact summable_exp_neg_mul_sub_sq hc

/-- Summability of 1D dual Gaussian cosine-weighted series `m ↦ exp(-π (m / d)^2) * cexp(...)`. -/
theorem summable_complex_dual_1d (d x : ℝ) (hd : 0 < d) :
    Summable (fun m : ℤ =>
      Complex.exp (-Real.pi * (((m : ℝ) / d : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (((m : ℝ) / d : ℝ) : ℂ) * (x : ℂ))) := by
  have hc : 0 < Real.pi / d ^ 2 := by positivity
  have hreal : Summable (fun m : ℤ => Real.exp (-(Real.pi / d ^ 2) * ((m : ℝ) - 0) ^ 2)) :=
    summable_exp_neg_mul_sub_sq hc
  refine Summable.of_norm_bounded hreal (fun m => ?_)
  rw [Complex.norm_exp]
  have hre : ((-Real.pi : ℂ) * (((m : ℝ) / d : ℝ) : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / d : ℝ) : ℂ) * (x : ℂ)).re =
      -(Real.pi / d ^ 2) * ((m : ℝ) - 0) ^ 2 := by
    have h1 : ((-Real.pi : ℂ) * (((m : ℝ) / d : ℝ) : ℂ) ^ 2) =
        (((-Real.pi * ((m : ℝ) / d) ^ 2 : ℝ)) : ℂ) := by
      push_cast; ring
    have h2 : (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) =
        (((2 * Real.pi * ((m : ℝ) / d) * x : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, sub_zero, div_pow, mul_div_assoc']
    ring
  rw [hre]

/-- Exact 1D complex Poisson summation identity for scaled lattice `d ℤ`:
`∑' z : ℤ, exp(-π (d z - x)^2) = (1 / d) * ∑' m : ℤ, exp(-π (m / d)^2) * cexp(2π i (m / d) x)`. -/
theorem complex_poisson_1d_scaled {d x : ℝ} (hd : 0 < d) :
    ((∑' z : ℤ, Real.exp (-Real.pi * (d * (z : ℝ) - x) ^ 2) : ℝ) : ℂ) =
      (1 / (d : ℂ)) * ∑' m : ℤ,
        Complex.exp (-Real.pi * (((m : ℝ) / d : ℝ) : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (((m : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) := by
  let a₀ : ℂ := ((1 / d ^ 2 : ℝ) : ℂ)
  let b₀ : ℂ := ((x / d : ℝ) : ℂ) * Complex.I
  have ha : 0 < a₀.re := by simp only [a₀, Complex.ofReal_re]; positivity
  have hpoi := Complex.tsum_exp_neg_quadratic ha (b := b₀)
  have hsqrt : (1 : ℂ) / a₀ ^ (1 / 2 : ℂ) = (d : ℂ) := by
    have hpos : 0 ≤ (1 / d ^ 2 : ℝ) := by positivity
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    dsimp only [a₀]
    rw [← hhalf, ← Complex.ofReal_cpow hpos]
    have hr : (1 / d ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / d := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_one,
        Real.sqrt_sq hd.le]
    rw [hr, Complex.ofReal_div, Complex.ofReal_one]
    have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd)
    field_simp [hdc]
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd)
  have hlhs : (∑' m : ℤ, Complex.exp (-↑Real.pi * a₀ * (m : ℂ) ^ 2 + 2 * ↑Real.pi * b₀ * (m : ℂ))) =
      ∑' m : ℤ, Complex.exp (-Real.pi * (((m : ℝ) / d : ℝ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (((m : ℝ) / d : ℝ) : ℂ) * (x : ℂ)) := by
    refine tsum_congr fun m => congrArg Complex.exp ?_
    dsimp only [a₀, b₀]
    push_cast
    field_simp [hdc]
  have hrhs : (∑' z : ℤ, Complex.exp (-↑Real.pi / a₀ * ((z : ℂ) + Complex.I * b₀) ^ 2)) =
      ((∑' z : ℤ, Real.exp (-Real.pi * (d * (z : ℝ) - x) ^ 2) : ℝ) : ℂ) := by
    have hterm : ∀ z : ℤ, Complex.exp (-↑Real.pi / a₀ * ((z : ℂ) + Complex.I * b₀) ^ 2) =
        ((Real.exp (-Real.pi * (d * (z : ℝ) - x) ^ 2) : ℝ) : ℂ) := by
      intro z
      rw [Complex.ofReal_exp]
      congr 1
      have hi2 : Complex.I * b₀ = -((x / d : ℝ) : ℂ) := by
        dsimp only [b₀]
        calc Complex.I * (((x / d : ℝ) : ℂ) * Complex.I)
            = ((x / d : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
          _ = ((x / d : ℝ) : ℂ) * (-1) := by rw [Complex.I_mul_I]
          _ = -((x / d : ℝ) : ℂ) := by ring
      rw [hi2]
      dsimp only [a₀]
      push_cast
      field_simp [hdc]
      ring
    simp_rw [hterm]
    exact (Complex.ofReal_tsum (f := fun z : ℤ => Real.exp (-Real.pi * (d * (z : ℝ) - x) ^ 2))).symm
  rw [hlhs, hsqrt, hrhs] at hpoi
  rw [eq_comm, hpoi, one_div, inv_mul_cancel_left₀ hdc]

/-- Explicit product-to-cons equivalence `(ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ)`. -/
private def finSuccIntEquiv (n : Nat) : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  left_inv p := by ext <;> simp
  right_inv z := Fin.cons_self_tail z

/-- Product-of-`tsum`s over `Fin n → ℤ` for absolutely summable complex families:
`Summable (fun z => ‖∏ i, f i (z i)‖)` and `∑' z, ∏ i, f i (z i) = ∏ i, ∑' k, f i k`. -/
theorem summable_norm_and_tsum_pi_fin_int : ∀ {n : Nat} (f : Fin n → ℤ → ℂ),
    (∀ i : Fin n, Summable (fun k : ℤ => ‖f i k‖)) →
    Summable (fun z : Fin n → ℤ => ‖∏ i : Fin n, f i (z i)‖) ∧
      (∑' z : Fin n → ℤ, ∏ i : Fin n, f i (z i)) = ∏ i : Fin n, ∑' k : ℤ, f i k
  | 0, f, _ => by
      have h0 : HasSum (fun _ : Fin 0 → ℤ => (1 : ℝ)) (1 : ℝ) :=
        hasSum_single (0 : Fin 0 → ℤ) (fun z hz => False.elim (hz (Subsingleton.elim z 0)))
      have hnorm : (fun z : Fin 0 → ℤ => ‖∏ i : Fin 0, f i (z i)‖) = fun _ => (1 : ℝ) := by
        funext z; simp
      refine ⟨?_, ?_⟩
      · rw [hnorm]; exact h0.summable
      · simp
  | n + 1, f, hf => by
      have ih := summable_norm_and_tsum_pi_fin_int (fun i : Fin n => f i.succ) (fun i => hf i.succ)
      let e := finSuccIntEquiv n
      have he_eq : ∀ p : ℤ × (Fin n → ℤ),
          (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
        intro p
        rw [Fin.prod_univ_succ]
        simp [e, finSuccIntEquiv]
      have hprod_norm : Summable (fun p : ℤ × (Fin n → ℤ) =>
          ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun p => norm_mul_le (f 0 p.1) (∏ i : Fin n, f i.succ (p.2 i))) ?_
        exact (hf 0).mul_of_nonneg ih.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsum_norm : Summable (fun z : Fin (n + 1) → ℤ => ‖∏ i : Fin (n + 1), f i (z i)‖) := by
        rw [← e.summable_iff]
        have hcomp : ((fun z : Fin (n + 1) → ℤ => ‖∏ i : Fin (n + 1), f i (z i)‖) ∘ e) =
            fun p => ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖ :=
          funext fun p => by simp only [Function.comp_apply, he_eq p]
        rw [hcomp]
        exact hprod_norm
      have htsum : (∑' z : Fin (n + 1) → ℤ, ∏ i : Fin (n + 1), f i (z i)) =
          ∏ i : Fin (n + 1), ∑' k : ℤ, f i k := by
        rw [← e.tsum_eq]
        simp_rw [he_eq]
        have h0_s : Summable (f 0) := (hf 0).of_norm
        have htail_s : Summable (fun q : Fin n → ℤ => ∏ i : Fin n, f i.succ (q i)) := ih.1.of_norm
        have hmul_s : Summable (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
          hprod_norm.of_norm
        rw [← h0_s.tsum_mul_tsum htail_s hmul_s, ih.2, Fin.prod_univ_succ]
      exact ⟨hsum_norm, htsum⟩

/-- Product-of-`tsum`s over `Fin n → ℤ` for nonnegative real families. -/
theorem summable_and_tsum_pi_fin_int_real {n : Nat} (f : Fin n → ℤ → ℝ)
    (hnn : ∀ i k, 0 ≤ f i k) (hf : ∀ i : Fin n, Summable (f i)) :
    Summable (fun z : Fin n → ℤ => ∏ i : Fin n, f i (z i)) ∧
      (∑' z : Fin n → ℤ, ∏ i : Fin n, f i (z i)) = ∏ i : Fin n, ∑' k : ℤ, f i k := by
  have hfc : ∀ i : Fin n, Summable (fun k : ℤ => ‖(f i k : ℂ)‖) := by
    intro i
    simpa [Real.norm_of_nonneg (hnn i _)] using hf i
  have hc := summable_norm_and_tsum_pi_fin_int (fun i k => (f i k : ℂ)) hfc
  refine ⟨?_, ?_⟩
  · have hnorm : (fun z : Fin n → ℤ => ∏ i : Fin n, f i (z i)) =
        fun z : Fin n → ℤ => ‖∏ i : Fin n, (f i (z i) : ℂ)‖ := by
      funext z
      rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.prod_nonneg fun i _ => hnn i (z i)
    rw [hnorm]
    exact hc.1
  · have hinj := Complex.ofReal_injective
    apply hinj
    rw [Complex.ofReal_tsum, Complex.ofReal_prod]
    simpa only [Complex.ofReal_prod, Complex.ofReal_tsum] using hc.2

/-- General axis-aligned orthogonal lattice $\prod_{i=1}^n d_i \mathbb{Z}$ with dual
$\prod_{i=1}^n d_i^{-1} \mathbb{Z}$ (`d i > 0`). -/
noncomputable def scaledIntLattice (n : Nat) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    LatticePair n where
  primal z i := d i * (z i : ℝ)
  dual m i := (m i : ℝ) / d i
  primal_zero := by funext i; simp
  primal_neg z := by funext i; simp [mul_neg]
  primal_add z₁ z₂ := by funext i; simp [mul_add]
  dual_zero := by funext i; simp
  dual_neg m := by funext i; simp [neg_div]
  dual_add m₁ m₂ := by funext i; simp [add_div]
  primal_injective := by
    intro z₁ z₂ h; funext i
    have hi := congrFun h i
    have hdne : d i ≠ 0 := ne_of_gt (hd i)
    have hr : (z₁ i : ℝ) = (z₂ i : ℝ) := mul_left_cancel₀ hdne hi
    exact Int.cast_injective hr
  dual_injective := by
    intro m₁ m₂ h; funext i
    have hi := congrFun h i
    have hdne : d i ≠ 0 := ne_of_gt (hd i)
    have hr : (m₁ i : ℝ) = (m₂ i : ℝ) := div_left_inj' hdne |>.mp hi
    exact Int.cast_injective hr
  pairing_int z m := by
    refine ⟨∑ i : Fin n, z i * m i, ?_⟩
    simp only [dot, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdne : d i ≠ 0 := ne_of_gt (hd i)
    field_simp [hdne]
  summable_primal x := by
    have hprod := summable_and_tsum_pi_fin_int_real
      (fun i z => Real.exp (-Real.pi * (d i * (z : ℝ) - x i) ^ 2))
      (fun _ _ => le_of_lt (Real.exp_pos _))
      (fun i => summable_exp_neg_pi_scaled_sq (d i) (x i) (hd i))
    have heq : (fun z : Fin n → ℤ => rho1 ((fun i => d i * (z i : ℝ)) - x)) =
        fun z : Fin n → ℤ => ∏ i : Fin n, Real.exp (-Real.pi * (d i * (z i : ℝ) - x i) ^ 2) := by
      funext z
      simp only [rho1, normSq, dot, Pi.sub_apply, Real.exp_sum, Finset.mul_sum, neg_mul]
      refine Finset.prod_congr rfl fun i _ => congrArg Real.exp ?_
      ring
    rw [heq]
    exact hprod.1
  summable_dual := by
    have hprod := summable_and_tsum_pi_fin_int_real
      (fun i m => Real.exp (-Real.pi * ((m : ℝ) / d i - 0) ^ 2))
      (fun _ _ => le_of_lt (Real.exp_pos _))
      (fun i => by
        have h1d : Summable (fun m : ℤ => Real.exp (-Real.pi * ((1 / d i) * (m : ℝ) - 0) ^ 2)) :=
          summable_exp_neg_pi_scaled_sq (1 / d i) 0 (div_pos one_pos (hd i))
        refine h1d.congr fun m => ?_
        congr 1; simp [div_eq_mul_inv, mul_comm])
    have heq : (fun m : Fin n → ℤ => rho1 (fun i => (m i : ℝ) / d i)) =
        fun m : Fin n → ℤ => ∏ i : Fin n, Real.exp (-Real.pi * ((m i : ℝ) / d i - 0) ^ 2) := by
      funext m
      simp only [rho1, normSq, dot, Real.exp_sum, Finset.mul_sum, neg_mul, sub_zero]
      refine Finset.prod_congr rfl fun i _ => congrArg Real.exp ?_
      ring
    rw [heq]
    exact hprod.1

/-- Scaled cubic lattice $d\mathbb{Z}^n$ with dual $\frac{1}{d}\mathbb{Z}^n$ (`d > 0`). -/
noncomputable def scaledCubicLattice (n : Nat) (d : ℝ) (hd : 0 < d) : LatticePair n :=
  scaledIntLattice n (fun _ => d) (fun _ => hd)

/-- Unconditional `n`-dimensional Poisson summation for `scaledIntLattice`:
`primalMass L x = (∏ i, 1 / d i) * ∑' m, rho1 (L.dual m) * cos(2π ⟨L.dual m, x⟩)`. -/
private theorem scaledIntLattice_primalMass_eq {n : Nat} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (x : Fin n → ℝ) :
    ((primalMass (scaledIntLattice n d hd) x : ℝ) : ℂ) =
      (∏ i : Fin n, (1 / (d i : ℂ))) *
        ∑' m : Fin n → ℤ,
          ((rho1 ((scaledIntLattice n d hd).dual m) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (dot ((scaledIntLattice n d hd).dual m) x : ℂ)) := by
  have hp : ∀ i : Fin n,
      Summable (fun z : ℤ => Real.exp (-Real.pi * (d i * (z : ℝ) - x i) ^ 2)) :=
    fun i => summable_exp_neg_pi_scaled_sq (d i) (x i) (hd i)
  have hpr := summable_and_tsum_pi_fin_int_real
    (fun i z => Real.exp (-Real.pi * (d i * (z : ℝ) - x i) ^ 2))
    (fun _ _ => le_of_lt (Real.exp_pos _)) hp
  have hpm : primalMass (scaledIntLattice n d hd) x =
      ∏ i : Fin n, ∑' z : ℤ, Real.exp (-Real.pi * (d i * (z : ℝ) - x i) ^ 2) := by
    rw [← hpr.2]
    refine tsum_congr fun z => ?_
    simp only [scaledIntLattice, rho1, normSq, dot, Pi.sub_apply, Real.exp_sum, Finset.mul_sum,
      neg_mul]
    refine Finset.prod_congr rfl fun i _ => congrArg Real.exp ?_
    ring
  let g : Fin n → ℤ → ℂ := fun i m =>
    Complex.exp (-Real.pi * (((m : ℝ) / d i : ℝ) : ℂ) ^ 2 +
      2 * Real.pi * Complex.I * (((m : ℝ) / d i : ℝ) : ℂ) * (x i : ℂ))
  have hg_norm : ∀ i : Fin n, Summable (fun m : ℤ => ‖g i m‖) := by
    intro i
    have hc : 0 < Real.pi / (d i) ^ 2 := div_pos Real.pi_pos (sq_pos_of_pos (hd i))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_exp_neg_mul_sub_sq (y := 0) hc)
    dsimp only [g]
    rw [Complex.norm_exp]
    have hre : ((-Real.pi : ℂ) * (((m : ℝ) / d i : ℝ) : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / d i : ℝ) : ℂ) * (x i : ℂ)).re =
        -(Real.pi / (d i) ^ 2) * ((m : ℝ) - 0) ^ 2 := by
      have h1 : ((-Real.pi : ℂ) * (((m : ℝ) / d i : ℝ) : ℂ) ^ 2) =
          (((-Real.pi * ((m : ℝ) / d i) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      have h2 : (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / d i : ℝ) : ℂ) * (x i : ℂ)) =
          (((2 * Real.pi * ((m : ℝ) / d i) * x i : ℝ)) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, sub_zero, div_pow, mul_div_assoc']
      ring
    rw [hre]
  have hpi := summable_norm_and_tsum_pi_fin_int g hg_norm
  rw [hpm, Complex.ofReal_prod]
  have hcoord : ∀ i : Fin n,
      ((∑' z : ℤ, Real.exp (-Real.pi * (d i * (z : ℝ) - x i) ^ 2) : ℝ) : ℂ) =
        (1 / (d i : ℂ)) * ∑' m : ℤ, g i m :=
    fun i => complex_poisson_1d_scaled (hd i)
  simp_rw [hcoord, Finset.prod_mul_distrib, ← hpi.2]
  congr 1
  refine tsum_congr fun m => ?_
  simp only [g, ← Complex.exp_sum, scaledIntLattice, rho1, normSq, dot, Complex.ofReal_exp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_; ring
  · refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **Unconditional `n`-dimensional Poisson smoothing for `scaledIntLattice`:**
for every `n`, positive scale vector `d`, and `x : Fin n → ℝ`,
`ar05Functional (scaledIntLattice n d hd) x = dualCosExpect (scaledIntLattice n d hd) x`. -/
theorem scaledIntLattice_hasPoissonSmoothing {n : Nat} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    HasPoissonSmoothing (scaledIntLattice n d hd) := by
  intro x
  let L := scaledIntLattice n d hd
  have hmass_c : ∀ y : Fin n → ℝ,
      ((primalMass L y : ℝ) : ℂ) =
        (∏ i : Fin n, (1 / (d i : ℂ))) *
          ∑' m : Fin n → ℤ,
            ((rho1 (L.dual m) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (dot (L.dual m) y : ℂ)) :=
    fun y => scaledIntLattice_primalMass_eq d hd y
  have hsum_dual_c : Summable (fun m : Fin n → ℤ =>
      ((rho1 (L.dual m) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot (L.dual m) x : ℂ))) := by
    refine Summable.of_norm_bounded L.summable_dual (fun m => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (rho1_pos _)),
      show (2 * (Real.pi : ℂ) * Complex.I * (dot (L.dual m) x : ℂ)) =
        (((2 * Real.pi * dot (L.dual m) x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmass_re : primalMass L x =
      (∏ i : Fin n, (1 / d i)) *
        ∑' m : Fin n → ℤ, rho1 (L.dual m) * Real.cos (2 * Real.pi * dot (L.dual m) x) := by
    have hc := congrArg Complex.re (hmass_c x)
    have hprod_r : (∏ i : Fin n, (1 / (d i : ℂ))) = (((∏ i : Fin n, (1 / d i)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Complex.ofReal_re, hprod_r, Complex.re_ofReal_mul, Complex.re_tsum hsum_dual_c] at hc
    rw [hc]
    congr 1
    refine tsum_congr fun m => ?_
    have hmul : ((rho1 (L.dual m) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot (L.dual m) x : ℂ)) =
        ((rho1 (L.dual m) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * dot (L.dual m) x : ℝ) : ℂ) * Complex.I) := by
      congr 2; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
  have hmass0_re : primalMass L 0 = (∏ i : Fin n, (1 / d i)) * dualMass L := by
    have hc := congrArg Complex.re (hmass_c 0)
    have hprod_r : (∏ i : Fin n, (1 / (d i : ℂ))) = (((∏ i : Fin n, (1 / d i)) : ℝ) : ℂ) := by
      push_cast; rfl
    have h0 : ∀ m : Fin n → ℤ, dot (L.dual m) (0 : Fin n → ℝ) = 0 := by
      intro m; simp [dot]
    simp_rw [h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hc
    rw [Complex.ofReal_re, hprod_r, Complex.re_ofReal_mul] at hc
    have hdual_c : (∑' m : Fin n → ℤ, ((rho1 (L.dual m) : ℝ) : ℂ)).re = dualMass L := by
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]; rfl
    rw [hdual_c] at hc
    exact hc
  have hprod_ne : (∏ i : Fin n, (1 / d i)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero one_ne_zero (ne_of_gt (hd i))
  have hdm_ne : dualMass L ≠ 0 := ne_of_gt (dualMass_pos L)
  unfold ar05Functional dualCosExpect dualProb
  rw [hmass_re, hmass0_re, mul_div_mul_left _ _ hprod_ne]
  calc (∑' m : Fin n → ℤ, rho1 (L.dual m) * Real.cos (2 * Real.pi * dot (L.dual m) x)) / dualMass L
      = ∑' m : Fin n → ℤ, (rho1 (L.dual m) * Real.cos (2 * Real.pi * dot (L.dual m) x)) / dualMass L :=
          (tsum_div_const).symm
    _ = ∑' m : Fin n → ℤ, rho1 (L.dual m) / dualMass L * Real.cos (2 * Real.pi * dot (L.dual m) x) :=
          tsum_congr fun m => by ring

/-- **Unconditional `n`-dimensional Poisson smoothing for `scaledCubicLattice`:**
`HasPoissonSmoothing (scaledCubicLattice n d hd)`. -/
theorem scaledCubicLattice_hasPoissonSmoothing {n : Nat} (d : ℝ) (hd : 0 < d) :
    HasPoissonSmoothing (scaledCubicLattice n d hd) :=
  scaledIntLattice_hasPoissonSmoothing (fun _ => d) (fun _ => hd)

/-- **Unconditional scaled Poisson bound (`s = 1/2`) for `scaledIntLattice`:**
`z ↦ exp(-π/4 * ‖L(z) - x‖²)` is summable and bounded by `2^n * ρ₁(L)`. -/
theorem scaledIntLattice_hasScaledPoissonBound {n : Nat} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    HasScaledPoissonBound (scaledIntLattice n d hd) := by
  intro x
  let dHalf : Fin n → ℝ := fun i => d i / 2
  have hdHalf : ∀ i, 0 < dHalf i := fun i => div_pos (hd i) two_pos
  let L := scaledIntLattice n d hd
  let LHalf := scaledIntLattice n dHalf hdHalf
  have hterm_eq : ∀ z : Fin n → ℤ,
      Real.exp (-Real.pi / 4 * normSq (L.primal z - x)) =
        rho1 (LHalf.primal z - (1 / 2 : ℝ) • x) := by
    intro z
    unfold rho1 normSq dot L LHalf scaledIntLattice
    congr 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dHalf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_half : Summable (fun z : Fin n → ℤ =>
      Real.exp (-Real.pi / 4 * normSq (L.primal z - x))) := by
    simp_rw [hterm_eq]
    exact LHalf.summable_primal ((1 / 2 : ℝ) • x)
  refine ⟨hsum_half, ?_⟩
  have hsum_eq : (∑' z : Fin n → ℤ, Real.exp (-Real.pi / 4 * normSq (L.primal z - x))) =
      primalMass LHalf ((1 / 2 : ℝ) • x) := by
    refine tsum_congr hterm_eq
  rw [hsum_eq]
  have hpoiHalf := scaledIntLattice_hasPoissonSmoothing dHalf hdHalf ((1 / 2 : ℝ) • x)
  have hsm_half : primalMass LHalf ((1 / 2 : ℝ) • x) =
      primalMass LHalf 0 * dualCosExpect LHalf ((1 / 2 : ℝ) • x) := by
    rw [← hpoiHalf, ar05Functional, mul_div_cancel₀ _ (ne_of_gt (primalMass_pos LHalf 0))]
  have hcos_le : dualCosExpect LHalf ((1 / 2 : ℝ) • x) ≤ 1 := by
    unfold dualCosExpect
    calc ∑' m : Fin n → ℤ, dualProb LHalf m * Real.cos (2 * Real.pi * dot (LHalf.dual m) ((1 / 2 : ℝ) • x))
        ≤ ∑' m : Fin n → ℤ, dualProb LHalf m := by
          refine Summable.tsum_le_tsum (fun m => ?_) (summable_dualCos LHalf _) (summable_dualProb LHalf)
          exact mul_le_of_le_one_right (le_of_lt (dualProb_pos LHalf m)) (Real.cos_le_one _)
      _ = 1 := tsum_dualProb LHalf
  have hpm_half_le : primalMass LHalf ((1 / 2 : ℝ) • x) ≤ primalMass LHalf 0 := by
    rw [hsm_half]
    exact mul_le_of_le_one_right (le_of_lt (primalMass_pos LHalf 0)) hcos_le
  -- Now compare `primalMass LHalf 0` and `2^n * primalMass L 0` via dual sums.
  have hmass_half_c := scaledIntLattice_primalMass_eq dHalf hdHalf 0
  have hmass_full_c := scaledIntLattice_primalMass_eq d hd 0
  have hpm_half_dual : primalMass LHalf 0 =
      (2 : ℝ) ^ n * (∏ i : Fin n, (1 / d i)) * dualMass LHalf := by
    have hc := congrArg Complex.re hmass_half_c
    have hprod_r : (∏ i : Fin n, (1 / (dHalf i : ℂ))) =
        (((2 : ℝ) ^ n * (∏ i : Fin n, (1 / d i)) : ℝ) : ℂ) := by
      have hterm : ∀ i : Fin n, (1 / (dHalf i : ℂ)) = (2 : ℂ) * (1 / (d i : ℂ)) := by
        intro i; dsimp only [dHalf]
        have hdc : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hd i))
        push_cast; field_simp [hdc]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    have h0 : ∀ m : Fin n → ℤ,
        ((rho1 (LHalf.dual m) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (dot (LHalf.dual m) (0 : Fin n → ℝ) : ℂ)) =
        ((rho1 (LHalf.dual m) : ℝ) : ℂ) := by
      intro m
      have hd0 : dot (LHalf.dual m) (0 : Fin n → ℝ) = 0 := by simp [dot]
      rw [hd0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsum0 : (∑' m : Fin n → ℤ, ((rho1 (LHalf.dual m) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (dot (LHalf.dual m) (0 : Fin n → ℝ) : ℂ))) =
        ∑' m : Fin n → ℤ, ((rho1 (LHalf.dual m) : ℝ) : ℂ) := tsum_congr h0
    rw [hsum0] at hc
    rw [Complex.ofReal_re, hprod_r, Complex.re_ofReal_mul] at hc
    have hdm : (∑' m : Fin n → ℤ, ((rho1 (LHalf.dual m) : ℝ) : ℂ)).re = dualMass LHalf := by
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]; rfl
    rw [hdm] at hc
    simpa [mul_assoc] using hc
  have hpm_full_dual : primalMass L 0 = (∏ i : Fin n, (1 / d i)) * dualMass L := by
    have hc := congrArg Complex.re hmass_full_c
    have hprod_r : (∏ i : Fin n, (1 / (d i : ℂ))) = (((∏ i : Fin n, (1 / d i)) : ℝ) : ℂ) := by
      push_cast; rfl
    have h0 : ∀ m : Fin n → ℤ,
        ((rho1 (L.dual m) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (dot (L.dual m) (0 : Fin n → ℝ) : ℂ)) =
        ((rho1 (L.dual m) : ℝ) : ℂ) := by
      intro m
      have hd0 : dot (L.dual m) (0 : Fin n → ℝ) = 0 := by simp [dot]
      rw [hd0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsum0 : (∑' m : Fin n → ℤ, ((rho1 (L.dual m) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (dot (L.dual m) (0 : Fin n → ℝ) : ℂ))) =
        ∑' m : Fin n → ℤ, ((rho1 (L.dual m) : ℝ) : ℂ) := tsum_congr h0
    rw [hsum0] at hc
    rw [Complex.ofReal_re, hprod_r, Complex.re_ofReal_mul] at hc
    have hdm : (∑' m : Fin n → ℤ, ((rho1 (L.dual m) : ℝ) : ℂ)).re = dualMass L := by
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]; rfl
    rw [hdm] at hc
    exact hc
  have hdm_le : dualMass LHalf ≤ dualMass L := by
    unfold dualMass
    refine Summable.tsum_le_tsum (fun m => ?_) LHalf.summable_dual L.summable_dual
    unfold rho1 normSq dot LHalf L scaledIntLattice
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [dHalf]
    have h1 : ((m i : ℝ) / (d i / 2)) * ((m i : ℝ) / (d i / 2)) =
        4 * (((m i : ℝ) / d i) * ((m i : ℝ) / d i)) := by
      have hdne : d i ≠ 0 := ne_of_gt (hd i)
      field_simp [hdne]
      ring
    rw [h1]
    have hsq : 0 ≤ ((m i : ℝ) / d i) * ((m i : ℝ) / d i) := mul_self_nonneg _
    linarith
  have hcoeff_nn : 0 ≤ (2 : ℝ) ^ n * (∏ i : Fin n, (1 / d i)) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => div_nonneg one_pos.le (hd i).le)
  calc primalMass LHalf ((1 / 2 : ℝ) • x)
      ≤ primalMass LHalf 0 := hpm_half_le
    _ = (2 : ℝ) ^ n * (∏ i : Fin n, (1 / d i)) * dualMass LHalf := hpm_half_dual
    _ ≤ (2 : ℝ) ^ n * (∏ i : Fin n, (1 / d i)) * dualMass L :=
        mul_le_mul_of_nonneg_left hdm_le hcoeff_nn
    _ = (2 : ℝ) ^ n * primalMass L 0 := by rw [hpm_full_dual]; ring

/-- **Unconditional scaled Poisson bound for `scaledCubicLattice`:**
`HasScaledPoissonBound (scaledCubicLattice n d hd)`. -/
theorem scaledCubicLattice_hasScaledPoissonBound {n : Nat} (d : ℝ) (hd : 0 < d) :
    HasScaledPoissonBound (scaledCubicLattice n d hd) :=
  scaledIntLattice_hasScaledPoissonBound (fun _ => d) (fun _ => hd)

/-- Orthogonal rotation of a `LatticePair n` by an orthogonal map `Q : (Fin n → ℝ) ≃ (Fin n → ℝ)`
preserving `dot` and `normSq` (and linear over `ℝ`). -/
structure DotIsometry (n : Nat) : Type where
  -- Forward linear map.
  toFun : (Fin n → ℝ) → (Fin n → ℝ)
  -- Inverse linear map.
  invFun : (Fin n → ℝ) → (Fin n → ℝ)
  -- Left inverse.
  left_inv : Function.LeftInverse invFun toFun
  -- Right inverse.
  right_inv : Function.RightInverse invFun toFun
  -- Additivity of `toFun`.
  map_add : ∀ u v, toFun (u + v) = toFun u + toFun v
  -- Negation equivariance of `toFun`.
  map_neg : ∀ u, toFun (-u) = -toFun u
  -- Zero preservation.
  map_zero : toFun 0 = 0
  -- Dot-product preservation.
  map_dot : ∀ u v, dot (toFun u) (toFun v) = dot u v

/-- Dot-isometry preserves `normSq`. -/
theorem DotIsometry.map_normSq {n : Nat} (Q : DotIsometry n) (v : Fin n → ℝ) :
    normSq (Q.toFun v) = normSq v :=
  Q.map_dot v v

/-- Dot-isometry preserves subtraction. -/
theorem DotIsometry.map_sub {n : Nat} (Q : DotIsometry n) (u v : Fin n → ℝ) :
    Q.toFun (u - v) = Q.toFun u - Q.toFun v := by
  rw [sub_eq_add_neg, Q.map_add, Q.map_neg, ← sub_eq_add_neg]

/-- Rotate a `LatticePair n` by an orthogonal `DotIsometry n`. -/
noncomputable def rotatedLattice {n : Nat} (L : LatticePair n) (Q : DotIsometry n) : LatticePair n where
  primal z := Q.toFun (L.primal z)
  dual m := Q.toFun (L.dual m)
  primal_zero := by rw [L.primal_zero, Q.map_zero]
  primal_neg z := by rw [L.primal_neg, Q.map_neg]
  primal_add z₁ z₂ := by rw [L.primal_add, Q.map_add]
  dual_zero := by rw [L.dual_zero, Q.map_zero]
  dual_neg m := by rw [L.dual_neg, Q.map_neg]
  dual_add m₁ m₂ := by rw [L.dual_add, Q.map_add]
  primal_injective z₁ z₂ h := L.primal_injective (Q.left_inv.injective h)
  dual_injective m₁ m₂ h := L.dual_injective (Q.left_inv.injective h)
  pairing_int z m := by rw [Q.map_dot]; exact L.pairing_int z m
  summable_primal x := by
    have hsub : ∀ z : Fin n → ℤ, rho1 (Q.toFun (L.primal z) - x) =
        rho1 (L.primal z - Q.invFun x) := by
      intro z
      have hx : x = Q.toFun (Q.invFun x) := (Q.right_inv x).symm
      conv_lhs => rw [hx, ← Q.map_sub]
      simp [rho1, Q.map_normSq]
    simp_rw [hsub]
    exact L.summable_primal (Q.invFun x)
  summable_dual := by
    have hdu : ∀ m : Fin n → ℤ, rho1 (Q.toFun (L.dual m)) = rho1 (L.dual m) := fun m => by
      simp [rho1, Q.map_normSq]
    simp_rw [hdu]
    exact L.summable_dual

/-- Orthogonal rotation preserves `HasPoissonSmoothing`. -/
theorem rotatedLattice_hasPoissonSmoothing {n : Nat} (L : LatticePair n) (Q : DotIsometry n)
    (hL : HasPoissonSmoothing L) : HasPoissonSmoothing (rotatedLattice L Q) := by
  intro x
  have hpm : primalMass (rotatedLattice L Q) x = primalMass L (Q.invFun x) := by
    unfold primalMass rotatedLattice
    refine tsum_congr fun z => ?_
    have hx : x = Q.toFun (Q.invFun x) := (Q.right_inv x).symm
    conv_lhs => rw [hx, ← Q.map_sub]
    simp [rho1, Q.map_normSq]
  have hpm0 : primalMass (rotatedLattice L Q) 0 = primalMass L 0 := by
    unfold primalMass rotatedLattice
    refine tsum_congr fun z => ?_
    simp [rho1, Q.map_normSq]
  have hdm : dualMass (rotatedLattice L Q) = dualMass L := by
    unfold dualMass rotatedLattice
    refine tsum_congr fun m => by simp [rho1, Q.map_normSq]
  have hdc : dualCosExpect (rotatedLattice L Q) x = dualCosExpect L (Q.invFun x) := by
    change (∑' m : Fin n → ℤ, rho1 (Q.toFun (L.dual m)) / dualMass (rotatedLattice L Q) *
        Real.cos (2 * Real.pi * dot (Q.toFun (L.dual m)) x)) =
      ∑' m : Fin n → ℤ, rho1 (L.dual m) / dualMass L * Real.cos (2 * Real.pi * dot (L.dual m) (Q.invFun x))
    rw [hdm]
    refine tsum_congr fun m => ?_
    have hdot : dot (Q.toFun (L.dual m)) x = dot (L.dual m) (Q.invFun x) := by
      conv_lhs => rw [← Q.right_inv x]
      exact Q.map_dot _ _
    simp [rho1, Q.map_normSq, hdot]
  unfold ar05Functional
  rw [hpm, hpm0, hdc]
  exact hL (Q.invFun x)

/-- Orthogonal rotation preserves `HasScaledPoissonBound`. -/
theorem rotatedLattice_hasScaledPoissonBound {n : Nat} (L : LatticePair n) (Q : DotIsometry n)
    (hL : HasScaledPoissonBound L) : HasScaledPoissonBound (rotatedLattice L Q) := by
  intro x
  have hterm : ∀ z : Fin n → ℤ,
      Real.exp (-Real.pi / 4 * normSq ((rotatedLattice L Q).primal z - x)) =
        Real.exp (-Real.pi / 4 * normSq (L.primal z - Q.invFun x)) := by
    intro z
    dsimp only [rotatedLattice]
    have hx : x = Q.toFun (Q.invFun x) := (Q.right_inv x).symm
    conv_lhs => rw [hx, ← Q.map_sub, Q.map_normSq]
  have hpm0 : primalMass (rotatedLattice L Q) 0 = primalMass L 0 := by
    unfold primalMass rotatedLattice
    refine tsum_congr fun z => by simp [rho1, Q.map_normSq]
  have hLx := hL (Q.invFun x)
  refine ⟨?_, ?_⟩
  · simp_rw [hterm]; exact hLx.1
  · simp_rw [hterm, hpm0]; exact hLx.2

/-! ### Fundamental Properties of `ar05Functional` -/

/-- `ar05Functional L x` is strictly positive for all `x`. -/
theorem ar05Functional_pos {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) :
    0 < ar05Functional L x :=
  div_pos (primalMass_pos L x) (primalMass_pos L 0)

/-- At `x = 0`, `ar05Functional L 0 = 1`. -/
theorem ar05Functional_zero {n : Nat} (L : LatticePair n) :
    ar05Functional L 0 = 1 :=
  div_self (ne_of_gt (primalMass_pos L 0))

/-- Evenness of `ar05Functional`: `f_L(-x) = f_L(x)`. -/
theorem ar05Functional_even {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) :
    ar05Functional L (-x) = ar05Functional L x := by
  unfold ar05Functional primalMass
  congr 1
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg (Fin n → ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have harg : L.primal (e z) - (-x) = -(L.primal z - x) := by
    dsimp only [e]
    rw [Equiv.neg_apply, L.primal_neg]
    ext i; simp [sub_eq_add_neg, add_comm]
  rw [harg, rho1_neg]

/-- Lattice periodicity of `ar05Functional`: `f_L(x + L(v)) = f_L(x)` for all `v : Fin n → ℤ`. -/
theorem ar05Functional_periodic {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) (v : Fin n → ℤ) :
    ar05Functional L (x + L.primal v) = ar05Functional L x := by
  unfold ar05Functional primalMass
  congr 1
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.addRight v
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have harg : L.primal (e z) - (x + L.primal v) = L.primal z - x := by
    dsimp only [e]
    rw [Equiv.coe_addRight, L.primal_add]
    ext i; simp
  rw [harg]

/-- Subtraction periodicity: `f_L(x - L(v)) = f_L(x)`. -/
theorem ar05Functional_periodic_sub {n : Nat} (L : LatticePair n) (x : Fin n → ℝ) (v : Fin n → ℤ) :
    ar05Functional L (x - L.primal v) = ar05Functional L x := by
  have h := ar05Functional_periodic L (x - L.primal v) v
  have hsum : x - L.primal v + L.primal v = x := sub_add_cancel x (L.primal v)
  rw [hsum] at h
  exact h.symm

/-- Upper bound `f_L(x) ≤ 1` whenever `L` satisfies Poisson smoothing. -/
theorem ar05Functional_le_one {n : Nat} (L : LatticePair n) (hL : HasPoissonSmoothing L)
    (x : Fin n → ℝ) : ar05Functional L x ≤ 1 := by
  rw [hL x]
  unfold dualCosExpect
  calc ∑' m : Fin n → ℤ, dualProb L m * Real.cos (2 * Real.pi * dot (L.dual m) x)
      ≤ ∑' m : Fin n → ℤ, dualProb L m := by
        refine Summable.tsum_le_tsum (fun m => ?_) (summable_dualCos L x) (summable_dualProb L)
        exact mul_le_of_le_one_right (le_of_lt (dualProb_pos L m)) (Real.cos_le_one _)
    _ = 1 := tsum_dualProb L

/-- Range inclusion `f_L(x) ∈ (0, 1]` whenever `L` satisfies Poisson smoothing. -/
theorem ar05Functional_mem_Ioc {n : Nat} (L : LatticePair n) (hL : HasPoissonSmoothing L)
    (x : Fin n → ℝ) : ar05Functional L x ∈ Set.Ioc 0 1 :=
  ⟨ar05Functional_pos L x, ar05Functional_le_one L hL x⟩

/-- **Banaszczyk–Aharonov–Regev closeness lower bound (`ar05Functional_ge_exp_neg_pi_normSq`):**
for ANY lattice pair `L` (even without assuming Poisson summation!) and ANY primal vector `L(z₀)`,
`exp(-π ‖L(z₀) - x‖²) ≤ f_L(x)`.
Proof: shift `x` to `u = L(z₀) - x`, pair `z` and `-z` via `L(-z) = -L(z)`, and use
`exp(t) + exp(-t) ≥ 2`. -/
theorem ar05Functional_ge_exp_neg_pi_normSq {n : Nat} (L : LatticePair n) (x : Fin n → ℝ)
    (z₀ : Fin n → ℤ) :
    Real.exp (-Real.pi * normSq (L.primal z₀ - x)) ≤ ar05Functional L x := by
  let u : Fin n → ℝ := L.primal z₀ - x
  have hper : ar05Functional L x = ar05Functional L u := by
    have heq : u = -(x - L.primal z₀) := by ext i; simp [u]
    rw [heq, ar05Functional_even, ar05Functional_periodic_sub]
  rw [hper]
  have hpm_neg : primalMass L u = ∑' z : Fin n → ℤ, rho1 (L.primal z + u) := by
    unfold primalMass
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.neg (Fin n → ℤ)
    rw [← e.tsum_eq]
    refine tsum_congr fun z => ?_
    have harg : L.primal (e z) - u = -(L.primal z + u) := by
      dsimp only [e]
      rw [Equiv.neg_apply, L.primal_neg]
      ext i; simp; ring
    rw [harg, rho1_neg]
  have hs1 : Summable (fun z : Fin n → ℤ => rho1 (L.primal z - u)) := L.summable_primal u
  have hs2 : Summable (fun z : Fin n → ℤ => rho1 (L.primal z + u)) := by
    have heq : (fun z : Fin n → ℤ => rho1 (L.primal z + u)) =
        fun z : Fin n → ℤ => rho1 (L.primal z - (-u)) := by
      funext z; simp [sub_neg_eq_add]
    rw [heq]
    exact L.summable_primal (-u)
  have hs0 : Summable (fun z : Fin n → ℤ =>
      (2 * Real.exp (-Real.pi * normSq u)) * rho1 (L.primal z)) := by
    have h0 : Summable (fun z : Fin n → ℤ => rho1 (L.primal z)) := by
      simpa [sub_zero] using L.summable_primal 0
    exact h0.mul_left _
  have hsum2 : 2 * primalMass L u =
      ∑' z : Fin n → ℤ, (rho1 (L.primal z - u) + rho1 (L.primal z + u)) := by
    rw [two_mul]
    conv_rhs => rw [hs1.tsum_add hs2]
    rw [← hpm_neg]
    rfl
  have hterm : ∀ z : Fin n → ℤ,
      (2 * Real.exp (-Real.pi * normSq u)) * rho1 (L.primal z) ≤
        rho1 (L.primal z - u) + rho1 (L.primal z + u) := by
    intro z
    let v := L.primal z
    have hsub_eq : rho1 (v - u) =
        Real.exp (-Real.pi * normSq u) * rho1 v * Real.exp (2 * Real.pi * dot v u) := by
      unfold rho1
      rw [← Real.exp_add, ← Real.exp_add, normSq_sub]
      congr 1; ring
    have hadd_eq : rho1 (v + u) =
        Real.exp (-Real.pi * normSq u) * rho1 v * Real.exp (-(2 * Real.pi * dot v u)) := by
      unfold rho1
      rw [← Real.exp_add, ← Real.exp_add, normSq_add]
      congr 1; ring
    rw [hsub_eq, hadd_eq, ← mul_add]
    have hcosh : (2 : ℝ) ≤ Real.exp (2 * Real.pi * dot v u) +
        Real.exp (-(2 * Real.pi * dot v u)) := by
      have h1 : 1 + 2 * Real.pi * dot v u ≤ Real.exp (2 * Real.pi * dot v u) := by
        linarith [Real.add_one_le_exp (2 * Real.pi * dot v u)]
      have h2 : 1 - 2 * Real.pi * dot v u ≤ Real.exp (-(2 * Real.pi * dot v u)) := by
        linarith [Real.add_one_le_exp (-(2 * Real.pi * dot v u))]
      linarith
    have hpos : 0 ≤ Real.exp (-Real.pi * normSq u) * rho1 v :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (rho1_pos _))
    calc (2 * Real.exp (-Real.pi * normSq u)) * rho1 v
        = (Real.exp (-Real.pi * normSq u) * rho1 v) * 2 := by ring
      _ ≤ (Real.exp (-Real.pi * normSq u) * rho1 v) *
            (Real.exp (2 * Real.pi * dot v u) + Real.exp (-(2 * Real.pi * dot v u))) :=
          mul_le_mul_of_nonneg_left hcosh hpos
  have hle_sum : (2 * Real.exp (-Real.pi * normSq u)) * primalMass L 0 ≤ 2 * primalMass L u := by
    rw [hsum2]
    have hpm0 : (2 * Real.exp (-Real.pi * normSq u)) * primalMass L 0 =
        ∑' z : Fin n → ℤ, (2 * Real.exp (-Real.pi * normSq u)) * rho1 (L.primal z) := by
      unfold primalMass
      simp only [sub_zero]
      rw [← tsum_mul_left]
    rw [hpm0]
    exact Summable.tsum_le_tsum hterm hs0 (hs1.add hs2)
  have hpm0_pos : 0 < primalMass L 0 := primalMass_pos L 0
  unfold ar05Functional
  rw [le_div_iff₀ hpm0_pos]
  linarith

/-- Quantitative YES-instance corollary: if some lattice point `L(z₀)` satisfies
`normSq (L.primal z₀ - x) ≤ (1 / 3 : ℝ) ^ 2` (distance `≤ 1/3`), then `2 / 3 < ar05Functional L x`. -/
theorem ar05Functional_near_third_gt_two_thirds {n : Nat} (L : LatticePair n) (x : Fin n → ℝ)
    (z₀ : Fin n → ℤ) (hnear : normSq (L.primal z₀ - x) ≤ (1 / 3 : ℝ) ^ 2) :
    (2 / 3 : ℝ) < ar05Functional L x := by
  have hlb := ar05Functional_ge_exp_neg_pi_normSq L x z₀
  have hpi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have ht_ub : Real.pi * normSq (L.primal z₀ - x) < 0.35 := by
    calc Real.pi * normSq (L.primal z₀ - x)
        ≤ Real.pi * (1 / 3 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnear Real.pi_pos.le
      _ < (3.15 : ℝ) * (1 / 3 : ℝ) ^ 2 := mul_lt_mul_of_pos_right hpi (by positivity)
      _ = 0.35 := by norm_num
  have hhalf : (0.825 : ℝ) < 1 - (Real.pi * normSq (L.primal z₀ - x)) / 2 := by linarith
  have hexp_half : 1 - (Real.pi * normSq (L.primal z₀ - x)) / 2 ≤
      Real.exp (-(Real.pi * normSq (L.primal z₀ - x)) / 2) := by
    linarith [Real.add_one_le_exp (-(Real.pi * normSq (L.primal z₀ - x)) / 2)]
  have hexp_sq : (0.825 : ℝ) ^ 2 < Real.exp (-Real.pi * normSq (L.primal z₀ - x)) := by
    have h1 : (0.825 : ℝ) ^ 2 < (1 - (Real.pi * normSq (L.primal z₀ - x)) / 2) ^ 2 := by
      nlinarith
    have h2 : (1 - (Real.pi * normSq (L.primal z₀ - x)) / 2) ^ 2 ≤
        (Real.exp (-(Real.pi * normSq (L.primal z₀ - x)) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hexp_half 2
    have h3 : (Real.exp (-(Real.pi * normSq (L.primal z₀ - x)) / 2)) ^ 2 =
        Real.exp (-Real.pi * normSq (L.primal z₀ - x)) := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    linarith
  have h23 : (2 / 3 : ℝ) < (0.825 : ℝ) ^ 2 := by norm_num
  linarith

/-- **Banaszczyk far-point exponential tail bound (`ar05Functional_far_le`):**
if `L` satisfies `HasScaledPoissonBound L` and every lattice point is at squared distance `≥ r`
from `x`, then `ar05Functional L x ≤ 2 ^ n * exp(-(3π / 4) * r)`. -/
theorem ar05Functional_far_le {n : Nat} (L : LatticePair n) (hL : HasScaledPoissonBound L)
    (x : Fin n → ℝ) {r : ℝ} (hfar : ∀ z : Fin n → ℤ, r ≤ normSq (L.primal z - x)) :
    ar05Functional L x ≤ (2 : ℝ) ^ n * Real.exp (-(3 * Real.pi / 4) * r) := by
  have hLx := hL x
  have hterm : ∀ z : Fin n → ℤ,
      rho1 (L.primal z - x) ≤
        Real.exp (-(3 * Real.pi / 4) * r) * Real.exp (-Real.pi / 4 * normSq (L.primal z - x)) := by
    intro z
    unfold rho1
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hz := hfar z
    nlinarith [Real.pi_pos]
  have hsum : primalMass L x ≤
      Real.exp (-(3 * Real.pi / 4) * r) *
        ∑' z : Fin n → ℤ, Real.exp (-Real.pi / 4 * normSq (L.primal z - x)) := by
    unfold primalMass
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (L.summable_primal x) (hLx.1.mul_left _)
  have hpm0_pos : 0 < primalMass L 0 := primalMass_pos L 0
  unfold ar05Functional
  rw [div_le_iff₀ hpm0_pos]
  calc primalMass L x
      ≤ Real.exp (-(3 * Real.pi / 4) * r) *
          ∑' z : Fin n → ℤ, Real.exp (-Real.pi / 4 * normSq (L.primal z - x)) := hsum
    _ ≤ Real.exp (-(3 * Real.pi / 4) * r) * ((2 : ℝ) ^ n * primalMass L 0) :=
        mul_le_mul_of_nonneg_left hLx.2 (le_of_lt (Real.exp_pos _))
    _ = (2 : ℝ) ^ n * Real.exp (-(3 * Real.pi / 4) * r) * primalMass L 0 := by ring

/-- **NO-instance exponential decay (`ar05Functional_far_le_quarter_pow`):**
if `L` satisfies `HasScaledPoissonBound L` and `dist(x, L)² ≥ n` (`∀ z, n ≤ normSq (L(z) - x)`),
then `ar05Functional L x ≤ (1 / 4 : ℝ) ^ n` (and hence `≤ 1 / 4` for `n ≥ 1`). -/
theorem ar05Functional_far_le_quarter_pow {n : Nat} (L : LatticePair n)
    (hL : HasScaledPoissonBound L) (x : Fin n → ℝ)
    (hfar : ∀ z : Fin n → ℤ, (n : ℝ) ≤ normSq (L.primal z - x)) :
    ar05Functional L x ≤ (1 / 4 : ℝ) ^ n := by
  have htail := ar05Functional_far_le L hL x hfar
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have harg : (2.355 : ℝ) < 3 * Real.pi / 4 := by linarith
  have hexp_lb : (8 : ℝ) < Real.exp (3 * Real.pi / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2.355 by norm_num) 4
    have hpoly : (8 : ℝ) < ∑ i ∈ Finset.range 4, (2.355 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hexp_mono : Real.exp 2.355 ≤ Real.exp (3 * Real.pi / 4) := Real.exp_le_exp.mpr harg.le
    linarith
  have hone : 2 * Real.exp (-(3 * Real.pi / 4)) ≤ (1 / 4 : ℝ) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (3 * Real.pi / 4))⁻¹ ≤ (8 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hexp_lb.le
    linarith
  have hpow : (2 * Real.exp (-(3 * Real.pi / 4))) ^ n ≤ (1 / 4 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hone n
  have hrew : (2 : ℝ) ^ n * Real.exp (-(3 * Real.pi / 4) * (n : ℝ)) =
      (2 * Real.exp (-(3 * Real.pi / 4))) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hrew] at htail
  exact htail.trans hpow

/-! ## Section 3: Empirical `N`-Sample Cosine Estimator and Hoeffding Concentration -/

/-- Empirical $N$-sample Aharonov–Regev Fourier-smoothing estimator
$\tilde{f}_W(x) := \frac{1}{N} \sum_{i=1}^N \cos(2\pi \langle w_i, x \rangle)$. -/
noncomputable def empiricalSmoothing {n N : Nat} (W : Fin N → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin N, Real.cos (2 * Real.pi * dot (W i) x)) / (N : ℝ)

/-- Every empirical estimator value lies in `[-1, 1]` when `0 < N`. -/
theorem empiricalSmoothing_mem_Icc {n N : Nat} (hN : 0 < N) (W : Fin N → (Fin n → ℝ))
    (x : Fin n → ℝ) : empiricalSmoothing W x ∈ Set.Icc (-1) 1 := by
  unfold empiricalSmoothing
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_ub : (∑ i : Fin N, Real.cos (2 * Real.pi * dot (W i) x)) ≤ (N : ℝ) := by
    calc ∑ i : Fin N, Real.cos (2 * Real.pi * dot (W i) x)
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => Real.cos_le_one _
      _ = (N : ℝ) := by simp
  have hsum_lb : -(N : ℝ) ≤ ∑ i : Fin N, Real.cos (2 * Real.pi * dot (W i) x) := by
    calc -(N : ℝ) = ∑ _i : Fin N, (-1 : ℝ) := by simp
      _ ≤ ∑ i : Fin N, Real.cos (2 * Real.pi * dot (W i) x) :=
          Finset.sum_le_sum fun i _ => Real.neg_one_le_cos _
  exact ⟨(le_div_iff₀ hNr).mpr (by linarith), (div_le_iff₀ hNr).mpr (by linarith)⟩

/-- **Hoeffding Concentration (`hoeffding_empiricalSmoothing`):**
for any `N ≥ 1`, tolerance `δ ≥ 0`, and independent random dual-vector draws
`W : Fin N → Ω → (Fin n → ℝ)` whose cosine observables `cos(2π⟨W_i(ω), x⟩)` are
`iIndepFun` with common expectation `μ_val`,
$$\Pr_{\omega}[|\tilde{f}_{W(\omega)}(x) - \mu_{\text{val}}| \ge \delta] \le 2 \exp(-N\delta^2 / 2).$$ -/
theorem hoeffding_empiricalSmoothing {n N : Nat} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Fin N → Ω → (Fin n → ℝ)) (x : Fin n → ℝ)
    (μ_val : ℝ)
    (hMeas : ∀ i : Fin N, Measurable (fun ω => Real.cos (2 * Real.pi * dot (W i ω) x)))
    (hIndep : iIndepFun (fun i ω => Real.cos (2 * Real.pi * dot (W i ω) x)) μ)
    (hMean : ∀ i : Fin N, μ[fun ω => Real.cos (2 * Real.pi * dot (W i ω) x)] = μ_val)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |empiricalSmoothing (fun i => W i ω) x - μ_val|} ≤
      2 * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
  let X : Fin N → Ω → ℝ := fun i ω => Real.cos (2 * Real.pi * dot (W i ω) x)
  have hIcc : ∀ i : Fin N, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
    ae_of_all μ fun ω => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hSubPos : ∀ i : Fin N, HasSubgaussianMGF (fun ω => X i ω - μ_val) (1 : NNReal) μ := by
    intro i
    have hsg := hasSubgaussianMGF_of_mem_Icc (X := X i) (μ := μ) (a := -1) (b := 1)
      (hMeas i).aemeasurable (hIcc i)
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : NNReal) := by
      ext; norm_num
    rw [hMean i, hc] at hsg
    exact hsg
  have hSubNeg : ∀ i : Fin N, HasSubgaussianMGF (fun ω => μ_val - X i ω) (1 : NNReal) μ := by
    intro i
    have hsg := hasSubgaussianMGF_of_mem_Icc (X := fun ω => -X i ω) (μ := μ) (a := -1) (b := 1)
      (hMeas i).neg.aemeasurable (ae_of_all μ fun ω =>
        ⟨neg_le_neg (Real.cos_le_one _), neg_le.mp (by linarith [Real.neg_one_le_cos (2 * Real.pi * dot (W i ω) x)])⟩)
    have hneg_mean : μ[fun ω => -X i ω] = -μ_val := by
      change (∫ ω, -X i ω ∂μ) = -μ_val
      rw [integral_neg, ← hMean i]
    have hc : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : NNReal) := by
      ext; norm_num
    rw [hneg_mean, hc] at hsg
    convert hsg using 2 with ω
    ring
  have hIndPos : iIndepFun (fun i ω => X i ω - μ_val) μ :=
    hIndep.comp (fun _ y => y - μ_val) (fun _ => measurable_id.sub_const μ_val)
  have hIndNeg : iIndepFun (fun i ω => μ_val - X i ω) μ :=
    hIndep.comp (fun _ y => μ_val - y) (fun _ => measurable_const.sub measurable_id)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hEps : 0 ≤ (N : ℝ) * δ := mul_nonneg hNr.le hδ
  have hTailPos : μ.real {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (X i ω - μ_val)} ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndPos
      (s := (Finset.univ : Finset (Fin N))) (c := fun _ => (1 : NNReal))
      (fun i _ => hSubPos i) hEps
    have hexp_eq : -((N : ℝ) * δ) ^ 2 / (2 * ∑ _i : Fin N, ((1 : NNReal) : ℝ)) =
        -(N : ℝ) * δ ^ 2 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_one, mul_one]
      field_simp [ne_of_gt hNr]
    rw [NNReal.coe_sum, hexp_eq] at h
    exact h
  have hTailNeg : μ.real {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (μ_val - X i ω)} ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndNeg
      (s := (Finset.univ : Finset (Fin N))) (c := fun _ => (1 : NNReal))
      (fun i _ => hSubNeg i) hEps
    have hexp_eq : -((N : ℝ) * δ) ^ 2 / (2 * ∑ _i : Fin N, ((1 : NNReal) : ℝ)) =
        -(N : ℝ) * δ ^ 2 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_one, mul_one]
      field_simp [ne_of_gt hNr]
    rw [NNReal.coe_sum, hexp_eq] at h
    exact h
  have hsub_set : {ω | δ ≤ |empiricalSmoothing (fun i => W i ω) x - μ_val|} ⊆
      {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (X i ω - μ_val)} ∪
        {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (μ_val - X i ω)} := by
    intro ω hω
    change δ ≤ |empiricalSmoothing (fun i => W i ω) x - μ_val| at hω
    have hdiff : empiricalSmoothing (fun i => W i ω) x - μ_val =
        (∑ i : Fin N, (X i ω - μ_val)) / (N : ℝ) := by
      unfold empiricalSmoothing
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [ne_of_gt hNr]
    rw [hdiff, abs_div, abs_of_pos hNr, le_div_iff₀ hNr] at hω
    have hmul : (N : ℝ) * δ ≤ |∑ i : Fin N, (X i ω - μ_val)| := by linarith
    rcases le_abs.mp hmul with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_
      change (N : ℝ) * δ ≤ ∑ i : Fin N, (μ_val - X i ω)
      have hsum_neg : ∑ i : Fin N, (μ_val - X i ω) = -∑ i : Fin N, (X i ω - μ_val) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
  calc μ.real {ω | δ ≤ |empiricalSmoothing (fun i => W i ω) x - μ_val|}
      ≤ μ.real ({ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (X i ω - μ_val)} ∪
          {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (μ_val - X i ω)}) :=
        measureReal_mono hsub_set
    _ ≤ μ.real {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (X i ω - μ_val)} +
          μ.real {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, (μ_val - X i ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(N : ℝ) * δ ^ 2 / 2) + Real.exp (-(N : ℝ) * δ ^ 2 / 2) :=
        add_le_add hTailPos hTailNeg
    _ = 2 * Real.exp (-(N : ℝ) * δ ^ 2 / 2) := by ring

/-! ## Section 4: Falsifier Guard — Single-Point Unsoundness & Smoothed Defense -/

/-- Explicit cheating dual vector `w_cheat = e₀ = (1, 0, ..., 0)` for `L = 4 ℤ^n`. -/
noncomputable def cheatingDualVec (n : Nat) : Fin n → ℝ :=
  fun i => if i.val = 0 then (1 : ℝ) else 0

/-- Explicit NO-instance target `x₀ = (2, 2, ..., 2)` at squared distance `≥ 4n` from `L = 4 ℤ^n`. -/
noncomputable def cheatingTargetPt (n : Nat) : Fin n → ℝ :=
  fun _ => (2 : ℝ)

/-- Choice-free `decide` witness verifying the integer inner product and NO-instance distance gap
for `L = 4 ℤ` at `x₀ = 2` (`|4z - 2| ≥ 2`) and cheating dual coordinate `m₀ = 4` (`w* = 4 / 4 = 1`,
`⟨w*, x₀⟩ = 2 ∈ ℤ`). -/
theorem cheating_phase_rational_decide :
    ((4 : ℤ) * 2 / 4 = (2 : ℤ)) ∧
      (∀ z : Int, z ∈ Finset.Icc (-10 : ℤ) 10 → 4 ≤ (4 * z - 2) * (4 * z - 2)) := by
  decide

/-- **MANDATORY FALSIFIER GUARD (`single_point_check_unsound_cheating_prover`):**
A single-point check $\tilde{f}_W(x_0) \ge \tau$ at fixed $x_0$ is **UNSOUND**.
Specifically, for ANY dimension $n \ge 1$, sample size $N \ge 1$, and threshold $\tau \le 1$,
on the lattice $L = 4\mathbb{Z}^n$ and target $x_0 = (2, 2, \dots, 2)$:
1. $x_0$ is a genuine NO-instance ($\forall z \in \mathbb{Z}^n, \|L(z) - x_0\|_2^2 \ge 4n \ge n$,
   and the true smoothing value satisfies $f_L(x_0) \le 4^{-n} \le 1/4$);
2. The cheating witness $W_{\text{cheat}} = (w^*, \dots, w^*)$ consists purely of dual lattice vectors
   $w^* = (1, 0, \dots, 0) \in L^*$ satisfying $\langle w^*, x_0 \rangle = 2 \in \mathbb{Z}$;
3. Yet the empirical cosine estimator evaluates to $\tilde{f}_{W_{\text{cheat}}}(x_0) = 1 \ge \tau$,
   completely fooling the single-point verifier. -/
theorem single_point_check_unsound_cheating_prover {n N : Nat} (hn : 0 < n) (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≤ 1) :
    let L := scaledCubicLattice n 4 (by norm_num)
    let x₀ := cheatingTargetPt n
    let W_cheat : Fin N → (Fin n → ℝ) := fun _ => cheatingDualVec n
    (∀ i : Fin N, ∃ m : Fin n → ℤ, W_cheat i = L.dual m) ∧
    (∀ z : Fin n → ℤ, (4 * n : ℝ) ≤ normSq (L.primal z - x₀)) ∧
    ar05Functional L x₀ ≤ (1 / 4 : ℝ) ^ n ∧
    dot (cheatingDualVec n) x₀ = ((2 : ℤ) : ℝ) ∧
    empiricalSmoothing W_cheat x₀ = 1 ∧
    τ ≤ empiricalSmoothing W_cheat x₀ := by
  intro L x₀ W_cheat
  have hdual : ∀ i : Fin N, ∃ m : Fin n → ℤ, W_cheat i = L.dual m := by
    intro _
    refine ⟨fun j => if j.val = 0 then (4 : ℤ) else 0, ?_⟩
    funext j
    by_cases hj : j.val = 0
    · simp [W_cheat, cheatingDualVec, L, scaledCubicLattice, scaledIntLattice, hj]
    · simp [W_cheat, cheatingDualVec, L, scaledCubicLattice, scaledIntLattice, hj]
  have hfar4n : ∀ z : Fin n → ℤ, (4 * n : ℝ) ≤ normSq (L.primal z - x₀) := by
    intro z
    have hterm_ge : ∀ j : Fin n, (4 : ℝ) ≤ (L.primal z j - x₀ j) * (L.primal z j - x₀ j) := by
      intro j
      have hzj : L.primal z j - x₀ j = 4 * (z j : ℝ) - 2 := by
        simp [L, scaledCubicLattice, scaledIntLattice, x₀, cheatingTargetPt]
      rw [hzj]
      have hint : (1 : ℤ) ≤ (2 * z j - 1) ^ 2 := by
        have hne : 2 * z j - 1 ≠ 0 := by omega
        have hsq : 0 < (2 * z j - 1) ^ 2 := sq_pos_of_ne_zero hne
        omega
      have hreal : (1 : ℝ) ≤ (2 * (z j : ℝ) - 1) ^ 2 := by exact_mod_cast hint
      nlinarith
    unfold normSq dot
    calc (4 * n : ℝ) = ∑ _j : Fin n, (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ j : Fin n, (L.primal z j - x₀ j) * (L.primal z j - x₀ j) :=
          Finset.sum_le_sum fun j _ => hterm_ge j
  have hfar_n : ∀ z : Fin n → ℤ, (n : ℝ) ≤ normSq (L.primal z - x₀) := fun z => by
    have h4 := hfar4n z
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfar_tail : ar05Functional L x₀ ≤ (1 / 4 : ℝ) ^ n :=
    ar05Functional_far_le_quarter_pow L (scaledCubicLattice_hasScaledPoissonBound 4 (by norm_num))
      x₀ hfar_n
  have hdot : dot (cheatingDualVec n) x₀ = ((2 : ℤ) : ℝ) := by
    dsimp only [x₀]
    unfold dot cheatingDualVec cheatingTargetPt
    let j₀ : Fin n := ⟨0, hn⟩
    have h0 : ∀ j : Fin n, j ≠ j₀ →
        (if j.val = 0 then (1 : ℝ) else 0) * (2 : ℝ) = 0 := by
      intro j hj
      have hne : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hne]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => h0 j hj) (fun h => absurd (Finset.mem_univ j₀) h)]
    simp [j₀]
  have hemp : empiricalSmoothing W_cheat x₀ = 1 := by
    unfold empiricalSmoothing
    have hcos1 : ∀ i : Fin N, Real.cos (2 * Real.pi * dot (W_cheat i) x₀) = 1 := by
      intro i
      change Real.cos (2 * Real.pi * dot (cheatingDualVec n) x₀) = 1
      rw [hdot]
      have harg : 2 * Real.pi * ((2 : ℤ) : ℝ) = (2 : ℕ) * (2 * Real.pi) := by norm_num; ring
      rw [harg, Real.cos_nat_mul_two_pi]
    simp_rw [hcos1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    exact div_self hNr
  refine ⟨hdual, hfar4n, hfar_tail, hdot, hemp, ?_⟩
  linarith

/-- Elementary cosine quadratic bound `1 - cos θ ≤ θ² / 2` for all `θ : ℝ`. -/
theorem one_sub_cos_le_sq_half (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have hsin : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [show 2 * (θ / 2) = θ by ring, hsin] at h
    linarith
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [hcos]
  nlinarith

/-- **Covariance-Bounded Witness Soundness (`ar05_covariance_bounded_witness_sound`):**
for ANY `LatticePair L`, ANY dual witness `W : Fin N → (Fin n → ℝ)` (`0 < N`, `W_i = L*(m_i)`)
passing the poly-time spectral/covariance check `(1/N) ∑ ⟨W_i, u⟩² ≤ B ‖u‖²` for all `u`, and ANY
target `x` within distance `d` of `L` (`∃ z, normSq (L(z) - x) ≤ d²`),
`1 - 2 π² B d² ≤ f̃_W(x)`.
Thus NO cheating prover can ever produce a small empirical value on a YES-instance once the
covariance/neighborhood check is enforced. -/
theorem ar05_covariance_bounded_witness_sound {n N : Nat} (hN : 0 < N) (L : LatticePair n)
    (W : Fin N → (Fin n → ℝ)) (hDual : ∀ i : Fin N, ∃ m : Fin n → ℤ, W i = L.dual m)
    {B d : ℝ} (hB : 0 ≤ B)
    (hCov : ∀ u : Fin n → ℝ, (∑ i : Fin N, (dot (W i) u) ^ 2) / (N : ℝ) ≤ B * normSq u)
    {x : Fin n → ℝ} (hClose : ∃ z₀ : Fin n → ℤ, normSq (L.primal z₀ - x) ≤ d ^ 2) :
    1 - 2 * Real.pi ^ 2 * B * d ^ 2 ≤ empiricalSmoothing W x := by
  rcases hClose with ⟨z₀, hz₀⟩
  let e : Fin n → ℝ := x - L.primal z₀
  have he_norm : normSq e ≤ d ^ 2 := by
    have hneg : e = -(L.primal z₀ - x) := by ext i; simp [e]
    rw [hneg, normSq_neg]
    exact hz₀
  have hcos_shift : ∀ i : Fin N,
      Real.cos (2 * Real.pi * dot (W i) x) = Real.cos (2 * Real.pi * dot (W i) e) := by
    intro i
    rcases hDual i with ⟨m, hm⟩
    rcases L.pairing_int z₀ m with ⟨k, hk⟩
    have hsplit : dot (W i) x = dot (W i) e + (k : ℝ) := by
      have hx : x = e + L.primal z₀ := by ext j; simp [e]
      rw [hx, dot_add_right, hm, dot_comm (L.dual m) (L.primal z₀), hk]
    rw [hsplit, mul_add]
    have hper : 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) := by ring
    rw [hper, Real.cos_add_int_mul_two_pi]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : 1 - empiricalSmoothing W x =
      (∑ i : Fin N, (1 - Real.cos (2 * Real.pi * dot (W i) e))) / (N : ℝ) := by
    unfold empiricalSmoothing
    simp_rw [hcos_shift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hNr]
  have hbound : (∑ i : Fin N, (1 - Real.cos (2 * Real.pi * dot (W i) e))) / (N : ℝ) ≤
      2 * Real.pi ^ 2 * B * d ^ 2 := by
    have h1 : ∑ i : Fin N, (1 - Real.cos (2 * Real.pi * dot (W i) e)) ≤
        ∑ i : Fin N, (2 * Real.pi * dot (W i) e) ^ 2 / 2 :=
      Finset.sum_le_sum fun i _ => one_sub_cos_le_sq_half _
    have h2 : (∑ i : Fin N, (2 * Real.pi * dot (W i) e) ^ 2 / 2) / (N : ℝ) =
        2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := by
      have hterm : ∀ i : Fin N, (2 * Real.pi * dot (W i) e) ^ 2 / 2 =
          2 * Real.pi ^ 2 * (dot (W i) e) ^ 2 := fun i => by ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hcov_e := hCov e
    have hpi2 : 0 ≤ 2 * Real.pi ^ 2 := by positivity
    calc (∑ i : Fin N, (1 - Real.cos (2 * Real.pi * dot (W i) e))) / (N : ℝ)
        ≤ (∑ i : Fin N, (2 * Real.pi * dot (W i) e) ^ 2 / 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right h1 hNr.le
      _ = 2 * Real.pi ^ 2 * ((∑ i : Fin N, (dot (W i) e) ^ 2) / (N : ℝ)) := h2
      _ ≤ 2 * Real.pi ^ 2 * (B * normSq e) := mul_le_mul_of_nonneg_left hcov_e hpi2
      _ ≤ 2 * Real.pi ^ 2 * (B * d ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_norm hB) hpi2
      _ = 2 * Real.pi ^ 2 * B * d ^ 2 := by ring
  linarith

/-- **Gaussian-Perturbation Damping Identity (`gaussian_perturbation_cosine_expectation`):**
for ANY fixed vector `w : Fin n → ℝ`, base point `x₀ : Fin n → ℝ`, and smoothing width `σ > 0`,
averaging `cos(2π ⟨w, x₀ + z⟩)` under isotropic Gaussian noise `z ∼ 𝒩(0, σ² I_n)` yields
$$\frac{1}{(\sqrt{2\pi}\sigma)^n} \int_{\mathbb{R}^n} \exp\!\left(-\frac{\|z\|^2}{2\sigma^2}\right)
\cos(2\pi \langle w, x_0 + z \rangle)\,dz = \exp(-2\pi^2 \sigma^2 \|w\|^2)\cos(2\pi\langle w, x_0\rangle),$$
exponentially suppressing high-frequency cheating vectors `w` and destroying the `= 1` spike
on `cheatingDualVec` (`exp(-2π²) < 1/100` at `σ = 1`). -/
theorem gaussian_perturbation_cosine_expectation {n : Nat} (w x₀ : Fin n → ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    ((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ *
        (∫ z : Fin n → ℝ,
          Real.exp (-normSq z / (2 * σ ^ 2)) * Real.cos (2 * Real.pi * dot w (x₀ + z))) =
      Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * normSq w) * Real.cos (2 * Real.pi * dot w x₀) := by
  let b : ℂ := ((1 / (2 * σ ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  let c : Fin n → ℂ := fun i => 2 * Real.pi * Complex.I * (w i : ℂ)
  have hint_c := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin n) hb c
  have hInt0 : Integrable (fun z : Fin n → ℝ =>
      Complex.exp (-b * ∑ i : Fin n, (z i : ℂ) ^ 2 + ∑ i : Fin n, c i * z i)) :=
    GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin n) hb c
  let ph : ℂ := Complex.exp (2 * Real.pi * Complex.I * (dot w x₀ : ℂ))
  have hInt : Integrable (fun z : Fin n → ℝ =>
      ph * Complex.exp (-b * ∑ i : Fin n, (z i : ℂ) ^ 2 + ∑ i : Fin n, c i * z i)) :=
    hInt0.const_mul ph
  have hmul_c := congrArg (fun v => ph * v) hint_c
  rw [← integral_const_mul] at hmul_c
  have hre_lhs : (∫ z : Fin n → ℝ,
      ph * Complex.exp (-b * ∑ i : Fin n, (z i : ℂ) ^ 2 + ∑ i : Fin n, c i * z i)).re =
      ∫ z : Fin n → ℝ,
        Real.exp (-normSq z / (2 * σ ^ 2)) * Real.cos (2 * Real.pi * dot w (x₀ + z)) := by
    change Complex.reCLM (∫ z : Fin n → ℝ,
        ph * Complex.exp (-b * ∑ i : Fin n, (z i : ℂ) ^ 2 + ∑ i : Fin n, c i * z i)) = _
    rw [← Complex.reCLM.integral_comp_comm hInt]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change (ph * Complex.exp (-b * ∑ i : Fin n, (z i : ℂ) ^ 2 + ∑ i : Fin n, c i * z i)).re = _
    have hprod : ph * Complex.exp (-b * ∑ i : Fin n, (z i : ℂ) ^ 2 + ∑ i : Fin n, c i * z i) =
        ((Real.exp (-normSq z / (2 * σ ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * dot w (x₀ + z) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ph, b, c]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [normSq, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      push_cast
      have hsum_w : (∑ i : Fin n, 2 * (Real.pi : ℂ) * Complex.I * (w i : ℂ) * (z i : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin n, (w i : ℂ) * (z i : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_x : (∑ i : Fin n, (w i : ℂ) * (x₀ i : ℂ)) =
          ((dot w x₀ : ℝ) : ℂ) := by
        unfold dot; push_cast; rfl
      have hsum_sq : (∑ i : Fin n, (z i : ℂ) * (z i : ℂ)) =
          ∑ i : Fin n, (z i : ℂ) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_w, hsum_x, hsum_sq]
      have hne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
      field_simp [hne]
      ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
  have hre_rhs : (ph * ((↑Real.pi / b) ^ (Fintype.card (Fin n) / 2 : ℂ) *
      Complex.exp ((∑ i : Fin n, c i ^ 2) / (4 * b)))).re =
      (Real.sqrt (2 * Real.pi) * σ) ^ n *
        (Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * normSq w) * Real.cos (2 * Real.pi * dot w x₀)) := by
    have hbase : (↑Real.pi / b) ^ (Fintype.card (Fin n) / 2 : ℂ) =
        (((Real.sqrt (2 * Real.pi) * σ) ^ n : ℝ) : ℂ) := by
      rw [Fintype.card_fin]
      have hpi_b : (↑Real.pi / b) = (((2 * Real.pi * σ ^ 2 : ℝ)) : ℂ) := by
        dsimp only [b]; push_cast
        have hne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
        field_simp [hne]
      have h2pis_nn : 0 ≤ 2 * Real.pi * σ ^ 2 := by positivity
      have hcpow : (((2 * Real.pi * σ ^ 2 : ℝ)) : ℂ) ^ ((n : ℂ) / 2) =
          (((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow h2pis_nn]
        push_cast; rfl
      rw [hpi_b, hcpow]
      congr 1
      have hsq : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      calc (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2)
          = (2 * Real.pi * σ ^ 2) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by ring_nf
        _ = ((2 * Real.pi * σ ^ 2) ^ (1 / 2 : ℝ)) ^ (n : ℝ) := Real.rpow_mul h2pis_nn _ _
        _ = (Real.sqrt (2 * Real.pi * σ ^ 2)) ^ (n : ℝ) := by rw [← Real.sqrt_eq_rpow]
        _ = (Real.sqrt (2 * Real.pi) * σ) ^ (n : ℝ) := by rw [hsq]
        _ = (Real.sqrt (2 * Real.pi) * σ) ^ n := Real.rpow_natCast _ _
    have hexp_w : Complex.exp ((∑ i : Fin n, c i ^ 2) / (4 * b)) =
        ((Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * normSq w) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hsum_c : (∑ i : Fin n, c i ^ 2) =
          ((-4 * Real.pi ^ 2 * normSq w : ℝ) : ℂ) := by
        have hterm : ∀ i : Fin n, c i ^ 2 = ((-4 * Real.pi ^ 2 * (w i * w i) : ℝ) : ℂ) := by
          intro i; dsimp only [c]
          push_cast
          calc (2 * (Real.pi : ℂ) * Complex.I * (w i : ℂ)) ^ 2
              = 4 * (Real.pi : ℂ) ^ 2 * (Complex.I * Complex.I) * ((w i : ℂ) * (w i : ℂ)) := by ring
            _ = 4 * (Real.pi : ℂ) ^ 2 * (-1) * ((w i : ℂ) * (w i : ℂ)) := by rw [Complex.I_mul_I]
            _ = -4 * (Real.pi : ℂ) ^ 2 * ((w i : ℂ) * (w i : ℂ)) := by ring
        simp_rw [hterm, ← Complex.ofReal_sum]
        congr 1
        unfold normSq dot
        simp only [Finset.mul_sum, neg_mul]
      rw [hsum_c]
      dsimp only [b]
      push_cast
      have hne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hσ)
      field_simp [hne]
    rw [hbase, hexp_w]
    have hmul_r : (((Real.sqrt (2 * Real.pi) * σ) ^ n : ℝ) : ℂ) *
        ((Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * normSq w) : ℝ) : ℂ) =
        ((((Real.sqrt (2 * Real.pi) * σ) ^ n * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * normSq w) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hmul_r, mul_comm ph, show ph = Complex.exp (((2 * Real.pi * dot w x₀ : ℝ) : ℂ) * Complex.I) by
      dsimp only [ph]; congr 1; push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
    ring
  have hre := congrArg Complex.re hmul_c
  rw [hre_lhs, hre_rhs] at hre
  rw [hre]
  have hnorm_pos : (Real.sqrt (2 * Real.pi) * σ) ^ n ≠ 0 := by positivity
  field_simp [hnorm_pos]

/-- **Neighborhood-Shift Refutation of the Cheating Vector (`neighborhood_shift_refutes_cheating_vector`):**
Even a 2-point neighborhood average with shift `s = (1/2, 0, ..., 0)` sends the cheating prover's
estimate from `1` down to `0 < 1/2`, catching `W_cheat` immediately. -/
theorem neighborhood_shift_refutes_cheating_vector {n N : Nat} (hn : 0 < n) (hN : 0 < N) :
    let x₀ := cheatingTargetPt n
    let W_cheat : Fin N → (Fin n → ℝ) := fun _ => cheatingDualVec n
    let shift : Fin n → ℝ := fun i => if i.val = 0 then (1 / 2 : ℝ) else 0
    empiricalSmoothing W_cheat (x₀ + shift) = -1 ∧
    (empiricalSmoothing W_cheat x₀ + empiricalSmoothing W_cheat (x₀ + shift)) / 2 = 0 := by
  intro x₀ W_cheat shift
  have hdot0 : dot (cheatingDualVec n) x₀ = (2 : ℝ) := by
    dsimp only [x₀]
    unfold dot cheatingDualVec cheatingTargetPt
    let j₀ : Fin n := ⟨0, hn⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by
      have hne : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      simp [hne]) (fun h => absurd (Finset.mem_univ j₀) h)]
    simp [j₀]
  have hdots : dot (cheatingDualVec n) (x₀ + shift) = (5 / 2 : ℝ) := by
    rw [dot_add_right, hdot0]
    have hds : dot (cheatingDualVec n) shift = (1 / 2 : ℝ) := by
      dsimp only [shift]
      unfold dot cheatingDualVec
      let j₀ : Fin n := ⟨0, hn⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by
        have hne : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
        simp [hne]) (fun h => absurd (Finset.mem_univ j₀) h)]
      simp [j₀]
    rw [hds]; norm_num
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hemp0 : empiricalSmoothing W_cheat x₀ = 1 := by
    unfold empiricalSmoothing
    have hcos1 : ∀ i : Fin N, Real.cos (2 * Real.pi * dot (W_cheat i) x₀) = 1 := by
      intro i
      change Real.cos (2 * Real.pi * dot (cheatingDualVec n) x₀) = 1
      rw [hdot0, show 2 * Real.pi * (2 : ℝ) = (2 : ℕ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi]
    simp_rw [hcos1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hNr
  have hemps : empiricalSmoothing W_cheat (x₀ + shift) = -1 := by
    unfold empiricalSmoothing
    have hcos_m1 : ∀ i : Fin N, Real.cos (2 * Real.pi * dot (W_cheat i) (x₀ + shift)) = -1 := by
      intro i
      change Real.cos (2 * Real.pi * dot (cheatingDualVec n) (x₀ + shift)) = -1
      rw [hdots, show 2 * Real.pi * (5 / 2 : ℝ) = Real.pi + (2 : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    simp_rw [hcos_m1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
    rw [neg_div, div_self hNr]
  refine ⟨hemps, ?_⟩
  rw [hemp0, hemps]
  norm_num

end PNP.AR05FourierLatticeSmoothingCore
