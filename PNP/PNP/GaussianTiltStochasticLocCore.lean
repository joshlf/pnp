/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ChenEldanLocalizationMLSICore

/-!
# Gaussian-Tilt Stochastic Localization & `Bakry–Émery '85` Curvature Gain

This module lifts the discrete martingale localization scheme (`LocSplit`) of
`PNP.ChenEldanLocalizationMLSICore` to continuous and discretized Gaussian-tilt stochastic
localization in `ℝ^d`, establishing exact martingale conservation, the vector-valued law of total
covariance, `Bakry–Émery '85` `t I` curvature gain, and concrete finite-support exact/rational
witnesses:

1. **Real-Valued Finite Distributions, Covariance Matrices, & Cauchy–Schwarz Bounds (`Section 1`):**
   - Defines `RealDist α` over `[Fintype α]`, rational-to-real lifting `ofRatDist`, Euclidean inner
     products `vecDot`, squared norms `vecNormSq`, mean vectors `meanVec`, covariance matrices
     `covMat`, directional quadratic forms `quadCov`, and covariance trace `covTrace`.
   - Proves Cauchy–Schwarz (`vecDot_sq_le_mul`), covariance symmetry (`covMat_symm`), quadratic
     nonnegativity (`quadCov_nonneg`), and the exact covariance operator-norm inequality
     `cov_vector_sq_le_opNorm_mul_var`:
     `‖Cov_μ(f, X)‖₂² ≤ C · Var_μ(f)` whenever `vᵀ Cov(μ) v ≤ C ‖v‖₂²`.
2. **Real Localization Splits, Martingale Conservation, & Law of Total Covariance (`Section 2`):**
   - Defines `RealLocSplit α ι` and `liftRatLocSplit : LocSplit α ι → RealLocSplit α ι`, proving
     expectation conservation (`realLocSplit_expect_eq`), mean conservation
     (`realLocSplit_meanVec_eq`), scalar law of total variance (`realLocSplit_variance_decomp`),
     matrix law of total covariance (`realLocSplit_covMat_decomp`:
     `Cov(μ) = 𝔼[Cov(ν_I)] + Cov(𝔼[ν_I])`), directional variance decomposition
     (`realLocSplit_quadCov_decomp`), and trace monotonicity (`realLocSplit_expected_covTrace_le`).
   - Formalizes exact discrete Bayes observation channels (`ObsChannel α ι`, `bayesLocSplit`) and
     multi-step localization filtrations (`StochLocStep`, `stochLocStep_covTrace_le`).
3. **Continuous & Discretized Gaussian-Tilt Stochastic Localization (`Section 3`):**
   - Defines the continuous Gaussian-tilt density factor
     `tiltWeight pts θ t a = exp(⟨θ, x_a⟩ - (t / 2) ‖x_a‖²)` and tilted posterior measure
     `gaussianTilt μ pts θ t : RealDist α` (`ν_t(dx) ∝ exp(⟨θ_t, x⟩ - (t / 2) ‖x‖²) μ(dx)`).
   - Proves exact Bayes martingale conservation `𝔼[ν_t] = μ` unconditionally:
     - via exact Lebesgue Gaussian integration over `ℝ` (`continuous_gaussianTilt1D_conserved`) and
       arbitrary dimension `ℝ^d` (`continuous_gaussianTilt_conserved`),
     - via discrete tilt-normalized observation channels (`discretizedTiltLocSplit`).
4. **`Bakry–Émery '85` `t I` Log-Concave Curvature Gain (`Section 4`):**
   - Defines Bregman `κ`-strong convexity `IsStrongConvexWith V gradV κ` and log-concavity
     `IsLogConcavePotential V gradV := IsStrongConvexWith V gradV 0`.
   - Proves the exact algebraic Bregman tilt identity (`bakryEmery_tilt_bregman_identity`) and
     `Bakry–Émery '85` (`doi:10.1007/bfb0075847`) curvature gain (`bakryEmery_tilt_curvature_gain`):
     tilting any `κ`-convex potential by `-(⟨θ, x⟩ - (t / 2) ‖x‖²)` produces `(κ + t)`-strong
     convexity, giving `t I` curvature for log-concave densities (`κ = 0`, `t ≥ 0`).
   - Packages Poincaré / Brascamp–Lieb covariance bounds (`BakryEmeryPoincareCert`), proving
     directional variance decay `vᵀ Cov(ν_t) v ≤ (1 / t) ‖v‖²` and `tr(Cov(ν_t)) ≤ d / t`.
5. **Concrete Finite-Support Exact/Rational Witnesses (`Section 5`):**
   - **Non-product 4-point isotropic `ℝ²` measure (`witnessFourPtIsoDist`, `witnessFourPtPts`):**
     `(2, 0), (-2/3, 0), (0, 2), (0, -2)` with weights `(3/16, 9/16, 2/16, 2/16)`, verified
     exact zero mean, exact identity covariance `Cov(μ) = I₂` (`covTrace = 2`), strict
     non-productness, and strict Gaussian-tilt covariance trace contraction (`< 2`).
   - **Asymmetric 3-point monotonic variance decay (`witnessThreePtAsymDist`, `witnessThreePtPts`):**
     `[-1, 0, 2]` with weights `[1/3, 1/2, 1/6]`, verified zero mean, unit variance, non-zero
     third-moment asymmetry, strict two-step localization variance decay `1 > 5/12 > 0`, and
     exact exponential Gaussian-tilt variance decay bound `≤ 1 / 5` at `t = 5`.

## References & Prior Art

- Dominique Bakry and Michel Émery (1985), *"Diffusions hypercontractives"*, *Séminaire de
  Probabilités XIX*, Springer Lecture Notes in Mathematics **1123**, pp. 177–206
  (`doi:10.1007/bfb0075847`).
- Ronen Eldan (2013), *"Thin Shell Implies Spectral Gap Up to Polylog via a Stochastic
  Localization Scheme"*, *Geometric and Functional Analysis* **23**(2):532–569
  (`doi:10.1007/s00039-013-0214-y`).
- Yuansi Chen and Ronen Eldan (2022), *"Localization Schemes: A Framework for Proving Mixing
  Bounds for Markov Chains"*, *FOCS 2022*, pp. 110–122 (`doi:10.1109/FOCS54457.2022.00018`).
- Prior Lean 4 convex-geometry and log-concave formalizations credited without duplication:
  https://github.com/google-deepmind/formal-papers (`LogConcavePillars.lean`, `SteinKernel.lean`,
  `KLSConjecture.lean`, `UnadjustedLangevin/Convergence.lean`),
  https://github.com/facebookresearch/atlas-lean (`KLSPoincareCheeger.lean`, `OttoVillani.lean`,
  `KLSConstantWanted.lean`, `IsotropicConstantBoundsWanted.lean`), and
  https://github.com/raresbuhai/sos-lean (`LogConcave/*`).
  Unrefereed 2024–2026 slicing preprints are strictly excluded.
-/

set_option autoImplicit false

namespace PNP.GaussianTiltStochasticLocCore

open scoped BigOperators
open MeasureTheory
open PNP.JVV86SelfReducibleTreeCore
open PNP.ChenEldanLocalizationMLSICore

/-! ## Section 1: Real Finite Distributions, Euclidean Vectors, & Covariance Matrices -/

section RealDistAndCovariance

/-- Real-valued finite probability distribution on `[Fintype α]`. -/
structure RealDist (α : Type) [Fintype α] where
  -- Point mass function `α → ℝ`.
  p : α → ℝ
  -- Nonnegativity of every point mass.
  nonneg : ∀ x : α, 0 ≤ p x
  -- Normalization: point masses sum to `1`.
  sum_one : ∑ x : α, p x = 1

/-- Extensionality for `RealDist α`. -/
@[ext] theorem RealDist.ext {α : Type} [Fintype α] {P Q : RealDist α}
    (h : ∀ x, P.p x = Q.p x) : P = Q := by
  cases P
  cases Q
  simp only [RealDist.mk.injEq]
  exact funext h

/-- Every point mass of a `RealDist α` is at most `1`. -/
theorem RealDist.le_one {α : Type} [Fintype α] (D : RealDist α) (x : α) : D.p x ≤ 1 := by
  have hle : D.p x ≤ ∑ y : α, D.p y :=
    Finset.single_le_sum (fun y _ => D.nonneg y) (Finset.mem_univ x)
  linarith [D.sum_one]

/-- Canonical lift of a rational finite distribution `RatDist α` to `RealDist α`. -/
def ofRatDist {α : Type} [Fintype α] (D : RatDist α) : RealDist α where
  p x := (D.p x : ℝ)
  nonneg x := by exact_mod_cast D.nonneg x
  sum_one := by exact_mod_cast D.sum_one

/-- Real-valued expectation `𝔼_D[f]` under `D : RealDist α`. -/
def realExpect {α : Type} [Fintype α] (D : RealDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, D.p x * f x

/-- Real-valued variance `Var_D(f) = 𝔼_D[(f - 𝔼_D[f])²]`. -/
def realVar {α : Type} [Fintype α] (D : RealDist α) (f : α → ℝ) : ℝ :=
  realExpect D (fun x => (f x - realExpect D f) ^ 2)

/-- Lifting `RatDist α` preserves expectation identically (`realExpect (ofRatDist D) f = expectR D f`). -/
@[simp] theorem realExpect_ofRatDist_eq_expectR {α : Type} [Fintype α]
    (D : RatDist α) (f : α → ℝ) :
    realExpect (ofRatDist D) f = expectR D f := rfl

/-- Expectation of a constant function equals that constant. -/
@[simp] theorem realExpect_const {α : Type} [Fintype α] (D : RealDist α) (c : ℝ) :
    realExpect D (fun _ => c) = c := by
  unfold realExpect
  rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- Expectation is additive. -/
theorem realExpect_add {α : Type} [Fintype α] (D : RealDist α) (f g : α → ℝ) :
    realExpect D (fun x => f x + g x) = realExpect D f + realExpect D g := by
  unfold realExpect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expectation preserves subtraction. -/
theorem realExpect_sub {α : Type} [Fintype α] (D : RealDist α) (f g : α → ℝ) :
    realExpect D (fun x => f x - g x) = realExpect D f - realExpect D g := by
  unfold realExpect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expectation scales by a left constant factor. -/
theorem realExpect_mul_left {α : Type} [Fintype α] (D : RealDist α) (c : ℝ) (f : α → ℝ) :
    realExpect D (fun x => c * f x) = c * realExpect D f := by
  unfold realExpect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Expectation is monotone on pointwise ordered functions. -/
theorem realExpect_mono {α : Type} [Fintype α] (D : RealDist α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : realExpect D f ≤ realExpect D g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (D.nonneg x)

/-- Expectation of a nonnegative function is nonnegative. -/
theorem realExpect_nonneg {α : Type} [Fintype α] (D : RealDist α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ realExpect D f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) (hf x)

/-- Variance is always nonnegative. -/
theorem realVar_nonneg {α : Type} [Fintype α] (D : RealDist α) (f : α → ℝ) :
    0 ≤ realVar D f :=
  realExpect_nonneg D fun _ => sq_nonneg _

/-- Exact algebraic identity `Var_D(f) = 𝔼_D[f²] - (𝔼_D[f])²`. -/
theorem realVar_eq_expect_sq_sub_sq {α : Type} [Fintype α] (D : RealDist α) (f : α → ℝ) :
    realVar D f = realExpect D (fun x => f x ^ 2) - (realExpect D f) ^ 2 := by
  unfold realVar
  have hexp : ∀ x, (f x - realExpect D f) ^ 2 =
      f x ^ 2 + ((-2 * realExpect D f) * f x + (realExpect D f) ^ 2) := fun x => by ring
  simp_rw [hexp]
  rw [realExpect_add, realExpect_add, realExpect_mul_left, realExpect_const]
  ring

/-- Euclidean inner product `⟨u, v⟩ = ∑ k, u k * v k` on `Fin d → ℝ`. -/
def vecDot {d : Nat} (u v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, u k * v k

/-- Squared Euclidean norm `‖u‖₂² = ∑ k, (u k)²` on `Fin d → ℝ`. -/
def vecNormSq {d : Nat} (u : Fin d → ℝ) : ℝ :=
  vecDot u u

/-- Symmetry of `vecDot`. -/
theorem vecDot_comm {d : Nat} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Linearity of `vecDot` in the left argument under subtraction. -/
theorem vecDot_sub_left {d : Nat} (u₁ u₂ v : Fin d → ℝ) :
    vecDot (fun k => u₁ k - u₂ k) v = vecDot u₁ v - vecDot u₂ v := by
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Linearity of `vecDot` in the right argument under subtraction. -/
theorem vecDot_sub_right {d : Nat} (u v₁ v₂ : Fin d → ℝ) :
    vecDot u (fun k => v₁ k - v₂ k) = vecDot u v₁ - vecDot u v₂ := by
  rw [vecDot_comm, vecDot_sub_left, vecDot_comm v₁ u, vecDot_comm v₂ u]

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {d : Nat} (u : Fin d → ℝ) : 0 ≤ vecNormSq u := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)

/-- Explicit sum-of-squares expansion of `vecNormSq`. -/
theorem vecNormSq_eq_sum_sq {d : Nat} (u : Fin d → ℝ) :
    vecNormSq u = ∑ k : Fin d, (u k) ^ 2 := by
  unfold vecNormSq vecDot
  exact Finset.sum_congr rfl fun k _ => (sq (u k)).symm

/-- Euclidean Cauchy–Schwarz inequality `⟨u, v⟩² ≤ ‖u‖₂² · ‖v‖₂²`. -/
theorem vecDot_sq_le_mul {d : Nat} (u v : Fin d → ℝ) :
    (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have hsq : ∀ w : Fin d → ℝ, vecNormSq w = ∑ i : Fin d, w i ^ 2 :=
    fun w => vecNormSq_eq_sum_sq w
  unfold vecDot
  rw [hsq u, hsq v]
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v

/-- Expectation-based Cauchy–Schwarz inequality `(𝔼_D[f g])² ≤ 𝔼_D[f²] · 𝔼_D[g²]`. -/
theorem realExpect_mul_sq_le {α : Type} [Fintype α] (D : RealDist α) (f g : α → ℝ) :
    (realExpect D (fun a => f a * g a)) ^ 2 ≤
      realExpect D (fun a => f a ^ 2) * realExpect D (fun a => g a ^ 2) := by
  unfold realExpect
  have hrew : (∑ a : α, D.p a * (f a * g a)) =
      ∑ a : α, (Real.sqrt (D.p a) * f a) * (Real.sqrt (D.p a) * g a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsq : Real.sqrt (D.p a) * Real.sqrt (D.p a) = D.p a := Real.mul_self_sqrt (D.nonneg a)
    calc
      D.p a * (f a * g a) = (Real.sqrt (D.p a) * Real.sqrt (D.p a)) * (f a * g a) := by rw [hsq]
      _ = (Real.sqrt (D.p a) * f a) * (Real.sqrt (D.p a) * g a) := by ring
  have h1 : (∑ a : α, (Real.sqrt (D.p a) * f a) ^ 2) = ∑ a : α, D.p a * f a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsq : Real.sqrt (D.p a) ^ 2 = D.p a := Real.sq_sqrt (D.nonneg a)
    calc
      (Real.sqrt (D.p a) * f a) ^ 2 = Real.sqrt (D.p a) ^ 2 * f a ^ 2 := by ring
      _ = D.p a * f a ^ 2 := by rw [hsq]
  have h2 : (∑ a : α, (Real.sqrt (D.p a) * g a) ^ 2) = ∑ a : α, D.p a * g a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsq : Real.sqrt (D.p a) ^ 2 = D.p a := Real.sq_sqrt (D.nonneg a)
    calc
      (Real.sqrt (D.p a) * g a) ^ 2 = Real.sqrt (D.p a) ^ 2 * g a ^ 2 := by ring
      _ = D.p a * g a ^ 2 := by rw [hsq]
  rw [hrew, ← h1, ← h2]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (D.p a) * f a) (fun a => Real.sqrt (D.p a) * g a)

/-- Mean vector `𝔼_D[X] ∈ ℝ^d` of `pts : α → Fin d → ℝ` under `D : RealDist α`. -/
def meanVec {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) : Fin d → ℝ :=
  fun k => realExpect D (fun a => pts a k)

/-- `(j, k)` entry of the covariance matrix `Cov_D(X)_{jk} = 𝔼_D[(X_j - μ_j)(X_k - μ_k)]`. -/
def covMat {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (j k : Fin d) : ℝ :=
  realExpect D (fun a => (pts a j - meanVec D pts j) * (pts a k - meanVec D pts k))

/-- Symmetry of the covariance matrix `Cov_D(X)_{jk} = Cov_D(X)_{kj}`. -/
theorem covMat_symm {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (j k : Fin d) :
    covMat D pts j k = covMat D pts k j := by
  unfold covMat realExpect
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Exact second-moment expansion `Cov_D(X)_{jk} = 𝔼_D[X_j X_k] - μ_j μ_k`. -/
theorem covMat_eq_expect_mul_sub {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (j k : Fin d) :
    covMat D pts j k =
      realExpect D (fun a => pts a j * pts a k) - meanVec D pts j * meanVec D pts k := by
  unfold covMat meanVec
  have hexp : ∀ a : α,
      (pts a j - realExpect D (fun b => pts b j)) *
        (pts a k - realExpect D (fun b => pts b k)) =
      pts a j * pts a k +
        ((-realExpect D (fun b => pts b k)) * pts a j +
          ((-realExpect D (fun b => pts b j)) * pts a k +
            realExpect D (fun b => pts b j) * realExpect D (fun b => pts b k))) := fun a => by
    ring
  simp_rw [hexp]
  rw [realExpect_add, realExpect_add, realExpect_add,
      realExpect_mul_left, realExpect_mul_left, realExpect_const]
  ring

/-- Directional quadratic form `vᵀ Cov_D(X) v = Var_D(⟨X, v⟩)`. -/
def quadCov {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  realVar D (fun a => vecDot (pts a) v)

/-- `vᵀ Cov_D(X) v` is nonnegative for every direction `v`. -/
theorem quadCov_nonneg {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (v : Fin d → ℝ) : 0 ≤ quadCov D pts v :=
  realVar_nonneg D _

/-- Expectation of an inner product equals the inner product with the mean vector:
`𝔼_D[⟨X, v⟩] = ⟨𝔼_D[X], v⟩`. -/
theorem realExpect_vecDot {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (v : Fin d → ℝ) :
    realExpect D (fun a => vecDot (pts a) v) = vecDot (meanVec D pts) v := by
  unfold vecDot meanVec realExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Exact bilinear expansion `quadCov D pts v = ∑ j k, v_j v_k Cov_D(X)_{jk}`. -/
theorem quadCov_eq_sum_covMat {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (v : Fin d → ℝ) :
    quadCov D pts v = ∑ j : Fin d, ∑ k : Fin d, v j * v k * covMat D pts j k := by
  unfold quadCov realVar
  rw [realExpect_vecDot]
  have hdiff : ∀ a : α,
      (vecDot (pts a) v - vecDot (meanVec D pts) v) ^ 2 =
        ∑ j : Fin d, ∑ k : Fin d,
          v j * v k * ((pts a j - meanVec D pts j) * (pts a k - meanVec D pts k)) := by
    intro a
    have hlin : vecDot (pts a) v - vecDot (meanVec D pts) v =
        ∑ j : Fin d, v j * (pts a j - meanVec D pts j) := by
      unfold vecDot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  unfold covMat realExpect
  simp_rw [hdiff]
  have hswap1 :
      ∑ a : α, D.p a * ∑ j : Fin d, ∑ k : Fin d,
          v j * v k * ((pts a j - meanVec D pts j) * (pts a k - meanVec D pts k)) =
      ∑ j : Fin d, ∑ a : α, D.p a * ∑ k : Fin d,
          v j * v k * ((pts a j - meanVec D pts j) * (pts a k - meanVec D pts k)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hswap2 :
      ∑ a : α, D.p a * ∑ k : Fin d,
          v j * v k * ((pts a j - meanVec D pts j) * (pts a k - meanVec D pts k)) =
      ∑ k : Fin d, ∑ a : α,
          D.p a * (v j * v k * ((pts a j - meanVec D pts j) * (pts a k - meanVec D pts k))) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Covariance trace `tr(Cov_D(X)) = ∑ k, Cov_D(X)_{kk}`. -/
def covTrace {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, covMat D pts k k

/-- Standard basis vector `e_k` in `ℝ^d`. -/
def stdBasis {d : Nat} (k : Fin d) : Fin d → ℝ :=
  fun j => if j = k then 1 else 0

/-- `quadCov` along basis vector `stdBasis k` equals the diagonal variance `covMat D pts k k`. -/
@[simp] theorem quadCov_stdBasis {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (k : Fin d) :
    quadCov D pts (stdBasis k) = covMat D pts k k := by
  rw [quadCov_eq_sum_covMat]
  have hrow : ∀ j : Fin d,
      (∑ m : Fin d, stdBasis k j * stdBasis k m * covMat D pts j m) =
        if j = k then covMat D pts k k else 0 := fun j => by
    by_cases hj : j = k
    · subst hj
      have hcol : ∀ m : Fin d,
          stdBasis j j * stdBasis j m * covMat D pts j m =
            if m = j then covMat D pts j j else 0 := fun m => by
        by_cases hm : m = j <;> simp [stdBasis, hm]
      simp_rw [hcol, Finset.sum_ite_eq']
      simp
    · simp [stdBasis, hj]
  simp_rw [hrow, Finset.sum_ite_eq']
  simp

/-- Covariance trace equals the sum of basis-direction variances. -/
theorem covTrace_eq_sum_quadCov_basis {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) :
    covTrace D pts = ∑ k : Fin d, quadCov D pts (stdBasis k) := by
  unfold covTrace
  exact Finset.sum_congr rfl fun k _ => (quadCov_stdBasis D pts k).symm

/-- Operator-norm upper bound predicate `‖Cov_D(X)‖_op ≤ C`:
`vᵀ Cov_D(X) v ≤ C · ‖v‖₂²` for every `v : Fin d → ℝ`. -/
def HasCovOpNormLe {α : Type} [Fintype α] {d : Nat} (D : RealDist α)
    (pts : α → Fin d → ℝ) (C : ℝ) : Prop :=
  ∀ v : Fin d → ℝ, quadCov D pts v ≤ C * vecNormSq v

/-- **Covariance-Operator Cauchy–Schwarz Inequality (`cov_vector_sq_le_opNorm_mul_var`):**
For any scalar observable `f : α → ℝ` and vector `pts : α → Fin d → ℝ`, the squared norm of
the covariance vector `v_k := Cov_D(f, X_k)` satisfies `‖v‖₂² ≤ C · Var_D(f)` whenever
`‖Cov_D(X)‖_op ≤ C`. This is the core deterministic engine of `Eldan '13` martingale energy bounds. -/
theorem cov_vector_sq_le_opNorm_mul_var {α : Type} [Fintype α] {d : Nat}
    (D : RealDist α) (pts : α → Fin d → ℝ) (f : α → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hop : HasCovOpNormLe D pts C) :
    let v : Fin d → ℝ := fun k =>
      realExpect D (fun a => (f a - realExpect D f) * (pts a k - meanVec D pts k))
    vecNormSq v ≤ C * realVar D f := by
  intro v
  have hnorm_sq : vecNormSq v =
      realExpect D (fun a => (f a - realExpect D f) * (vecDot (pts a) v - vecDot (meanVec D pts) v)) := by
    rw [vecNormSq_eq_sum_sq]
    have hexp : ∀ a : α,
        (f a - realExpect D f) * (vecDot (pts a) v - vecDot (meanVec D pts) v) =
          ∑ k : Fin d, (f a - realExpect D f) * (pts a k - meanVec D pts k) * v k := fun a => by
      rw [← vecDot_sub_left]
      unfold vecDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h1 :
        realExpect D (fun a => (f a - realExpect D f) * (vecDot (pts a) v - vecDot (meanVec D pts) v)) =
          realExpect D (fun a => ∑ k : Fin d, (f a - realExpect D f) * (pts a k - meanVec D pts k) * v k) := by
      congr 1
      funext a
      exact hexp a
    rw [h1]
    unfold realExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hv : (v k) ^ 2 = v k * v k := sq (v k)
    rw [hv]
    dsimp [v, realExpect]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hcs := realExpect_mul_sq_le D
    (fun a => f a - realExpect D f)
    (fun a => vecDot (pts a) v - vecDot (meanVec D pts) v)
  have hvar_dot :
      realExpect D (fun a => (vecDot (pts a) v - vecDot (meanVec D pts) v) ^ 2) =
        quadCov D pts v := by
    unfold quadCov realVar
    rw [realExpect_vecDot]
  rw [← hnorm_sq, hvar_dot] at hcs
  by_cases hzero : vecNormSq v = 0
  · rw [hzero]
    exact mul_nonneg hC (realVar_nonneg D f)
  · have hpos : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hzero)
    have hquad : quadCov D pts v ≤ C * vecNormSq v := hop v
    have hprod : (vecNormSq v) ^ 2 ≤ realVar D f * (C * vecNormSq v) := by
      have h1 : realVar D f * quadCov D pts v ≤ realVar D f * (C * vecNormSq v) :=
        mul_le_mul_of_nonneg_left hquad (realVar_nonneg D f)
      exact le_trans hcs h1
    have hdiv : vecNormSq v * vecNormSq v ≤ (C * realVar D f) * vecNormSq v := by
      nlinarith
    exact le_of_mul_le_mul_right hdiv hpos

end RealDistAndCovariance

/-! ## Section 2: Real Localization Splits, Martingale Conservation, & Total Covariance -/

section RealLocalization

/-- Convex mixture `realMixDist w K` of real distributions `K : ι → RealDist α`. -/
def realMixDist {ι α : Type} [Fintype ι] [Fintype α]
    (w : RealDist ι) (K : ι → RealDist α) : RealDist α where
  p x := ∑ i : ι, w.p i * (K i).p x
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((K i).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ i : ι, (∑ x : α, w.p i * (K i).p x) = w.p i := fun i => by
      rw [← Finset.mul_sum, (K i).sum_one, mul_one]
    simp_rw [h1]
    exact w.sum_one

/-- Point mass evaluation of `realMixDist`. -/
@[simp] theorem realMixDist_apply {ι α : Type} [Fintype ι] [Fintype α]
    (w : RealDist ι) (K : ι → RealDist α) (x : α) :
    (realMixDist w K).p x = ∑ i : ι, w.p i * (K i).p x := rfl

/-- Real-valued martingale localization split decomposing `base` into conditional branches
`branch i` under mixing distribution `weight` (`𝔼_w[ν_I] = μ`). -/
structure RealLocSplit (α ι : Type) [Fintype α] [Fintype ι] where
  -- Parent finite distribution `μ`.
  base : RealDist α
  -- Mixing law over localization outcomes `ι`.
  weight : RealDist ι
  -- Conditional child distributions `ν_i`.
  branch : ι → RealDist α
  -- Exact martingale conservation `𝔼_w[ν_I] = μ`.
  conserved : realMixDist weight branch = base

/-- Lift any rational `Chen–Eldan` `LocSplit α ι` directly to a `RealLocSplit α ι`. -/
def liftRatLocSplit {α ι : Type} [Fintype α] [Fintype ι] (L : LocSplit α ι) :
    RealLocSplit α ι where
  base := ofRatDist L.base
  weight := ofRatDist L.weight
  branch i := ofRatDist (L.branch i)
  conserved := by
    ext x
    have hq := congrArg (fun D => (D.p x : ℝ)) L.conserved
    simp only [mixDist_apply, Rat.cast_sum, Rat.cast_mul] at hq
    exact hq

/-- Exact martingale expectation conservation under any `RealLocSplit`. -/
theorem realLocSplit_expect_eq {α ι : Type} [Fintype α] [Fintype ι]
    (L : RealLocSplit α ι) (f : α → ℝ) :
    ∑ i : ι, L.weight.p i * realExpect (L.branch i) f = realExpect L.base f := by
  rw [← L.conserved]
  unfold realExpect realMixDist
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- Exact mean-vector conservation `𝔼_w[mean(ν_I)] = mean(μ)` under any `RealLocSplit`. -/
theorem realLocSplit_meanVec_eq {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (L : RealLocSplit α ι) (pts : α → Fin d → ℝ) :
    meanVec L.weight (fun i => meanVec (L.branch i) pts) = meanVec L.base pts := by
  funext k
  exact realLocSplit_expect_eq L (fun a => pts a k)

/-- Exact scalar law of total variance `Var_μ(f) = 𝔼[Var_{ν_I}(f)] + Var(𝔼_{ν_I}[f])`. -/
theorem realLocSplit_variance_decomp {α ι : Type} [Fintype α] [Fintype ι]
    (L : RealLocSplit α ι) (f : α → ℝ) :
    realVar L.base f =
      (∑ i : ι, L.weight.p i * realVar (L.branch i) f) +
      realVar L.weight (fun i => realExpect (L.branch i) f) := by
  rw [realVar_eq_expect_sq_sub_sq, realVar_eq_expect_sq_sub_sq]
  have hterm : ∀ i : ι,
      L.weight.p i * realVar (L.branch i) f =
        L.weight.p i * realExpect (L.branch i) (fun x => f x ^ 2) -
        L.weight.p i * (realExpect (L.branch i) f) ^ 2 := fun i => by
    rw [realVar_eq_expect_sq_sub_sq]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsq := realLocSplit_expect_eq L (fun x => f x ^ 2)
  have hlin := realLocSplit_expect_eq L f
  have hw_lin : realExpect L.weight (fun i => realExpect (L.branch i) f) = realExpect L.base f :=
    hlin
  have hw_sq : realExpect L.weight (fun i => (realExpect (L.branch i) f) ^ 2) =
      ∑ i : ι, L.weight.p i * (realExpect (L.branch i) f) ^ 2 := rfl
  rw [hsq, hw_lin, hw_sq]
  ring

/-- **Vector Law of Total Covariance (`realLocSplit_covMat_decomp`):**
`Cov(μ)_{jk} = 𝔼_w[Cov(ν_I)_{jk}] + Cov_w(𝔼_{ν_I}[X])_{jk}`. -/
theorem realLocSplit_covMat_decomp {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (L : RealLocSplit α ι) (pts : α → Fin d → ℝ) (j k : Fin d) :
    covMat L.base pts j k =
      (∑ i : ι, L.weight.p i * covMat (L.branch i) pts j k) +
      covMat L.weight (fun i => meanVec (L.branch i) pts) j k := by
  rw [covMat_eq_expect_mul_sub, covMat_eq_expect_mul_sub]
  have hterm : ∀ i : ι,
      L.weight.p i * covMat (L.branch i) pts j k =
        L.weight.p i * realExpect (L.branch i) (fun a => pts a j * pts a k) -
        L.weight.p i * (meanVec (L.branch i) pts j * meanVec (L.branch i) pts k) := fun i => by
    rw [covMat_eq_expect_mul_sub]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hprod := realLocSplit_expect_eq L (fun a => pts a j * pts a k)
  have hmj : meanVec L.weight (fun i => meanVec (L.branch i) pts) j = meanVec L.base pts j :=
    congrFun (realLocSplit_meanVec_eq L pts) j
  have hmk : meanVec L.weight (fun i => meanVec (L.branch i) pts) k = meanVec L.base pts k :=
    congrFun (realLocSplit_meanVec_eq L pts) k
  have hcross :
      realExpect L.weight (fun i => meanVec (L.branch i) pts j * meanVec (L.branch i) pts k) =
        ∑ i : ι, L.weight.p i * (meanVec (L.branch i) pts j * meanVec (L.branch i) pts k) := rfl
  rw [hprod, hmj, hmk, hcross]
  ring

/-- **Directional Law of Total Covariance (`realLocSplit_quadCov_decomp`):**
For every `v ∈ ℝ^d`, `vᵀ Cov(μ) v = 𝔼_w[vᵀ Cov(ν_I) v] + Var_w(⟨v, 𝔼_{ν_I}[X]⟩)`. -/
theorem realLocSplit_quadCov_decomp {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (L : RealLocSplit α ι) (pts : α → Fin d → ℝ) (v : Fin d → ℝ) :
    quadCov L.base pts v =
      (∑ i : ι, L.weight.p i * quadCov (L.branch i) pts v) +
      realVar L.weight (fun i => vecDot (meanVec (L.branch i) pts) v) := by
  have hmean : ∀ i : ι,
      realExpect (L.branch i) (fun a => vecDot (pts a) v) =
        vecDot (meanVec (L.branch i) pts) v := fun i => realExpect_vecDot (L.branch i) pts v
  simpa [quadCov, hmean] using realLocSplit_variance_decomp L (fun a => vecDot (pts a) v)

/-- **Trace Law of Total Covariance (`realLocSplit_covTrace_decomp`):**
`tr(Cov(μ)) = 𝔼_w[tr(Cov(ν_I))] + ∑_k Var_w(𝔼_{ν_I}[X_k])`. -/
theorem realLocSplit_covTrace_decomp {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (L : RealLocSplit α ι) (pts : α → Fin d → ℝ) :
    covTrace L.base pts =
      (∑ i : ι, L.weight.p i * covTrace (L.branch i) pts) +
      ∑ k : Fin d, realVar L.weight (fun i => meanVec (L.branch i) pts k) := by
  unfold covTrace
  have h1 : ∑ k : Fin d, covMat L.base pts k k =
      ∑ k : Fin d,
        ((∑ i : ι, L.weight.p i * covMat (L.branch i) pts k k) +
          covMat L.weight (fun i => meanVec (L.branch i) pts) k k) :=
    Finset.sum_congr rfl fun k _ => realLocSplit_covMat_decomp L pts k k
  rw [h1, Finset.sum_add_distrib]
  have h2 :
      (∑ k : Fin d, ∑ i : ι, L.weight.p i * covMat (L.branch i) pts k k) =
        ∑ i : ι, L.weight.p i * ∑ k : Fin d, covMat (L.branch i) pts k k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have h3 :
      (∑ k : Fin d, covMat L.weight (fun i => meanVec (L.branch i) pts) k k) =
        ∑ k : Fin d, realVar L.weight (fun i => meanVec (L.branch i) pts k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold covMat realVar meanVec realExpect
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    ring
  rw [h2, h3]

/-- Expected directional covariance never increases under any `RealLocSplit`. -/
theorem realLocSplit_expected_quadCov_le {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (L : RealLocSplit α ι) (pts : α → Fin d → ℝ) (v : Fin d → ℝ) :
    (∑ i : ι, L.weight.p i * quadCov (L.branch i) pts v) ≤ quadCov L.base pts v := by
  have hd := realLocSplit_quadCov_decomp L pts v
  have hv := realVar_nonneg L.weight (fun i => vecDot (meanVec (L.branch i) pts) v)
  linarith

/-- Expected covariance trace never increases under any `RealLocSplit`. -/
theorem realLocSplit_expected_covTrace_le {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (L : RealLocSplit α ι) (pts : α → Fin d → ℝ) :
    (∑ i : ι, L.weight.p i * covTrace (L.branch i) pts) ≤ covTrace L.base pts := by
  have hd := realLocSplit_covTrace_decomp L pts
  have hv : 0 ≤ ∑ k : Fin d, realVar L.weight (fun i => meanVec (L.branch i) pts k) :=
    Finset.sum_nonneg fun k _ => realVar_nonneg _ _
  linarith

/-- A discrete Bayes observation channel mapping each state `a : α` to a distribution over
observations `i : ι`, inducing a canonical martingale localization split. -/
structure ObsChannel (α ι : Type) [Fintype α] [Fintype ι] where
  -- Conditional observation likelihood `K(a, i)`.
  obs : α → RealDist ι

/-- Marginal distribution of observations `i : ι` under prior `μ` and channel `C`. -/
def bayesMarginal {α ι : Type} [Fintype α] [Fintype ι]
    (μ : RealDist α) (C : ObsChannel α ι) : RealDist ι where
  p i := ∑ a : α, μ.p a * (C.obs a).p i
  nonneg i := Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) ((C.obs a).nonneg i)
  sum_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ a : α, (∑ i : ι, μ.p a * (C.obs a).p i) = μ.p a := fun a => by
      rw [← Finset.mul_sum, (C.obs a).sum_one, mul_one]
    simp_rw [h1]
    exact μ.sum_one

/-- Bayes posterior distribution `ν_i(a) = μ(a) K(a, i) / Z_i` (falling back to `μ` if `Z_i = 0`). -/
noncomputable def bayesPosterior {α ι : Type} [Fintype α] [Fintype ι]
    (μ : RealDist α) (C : ObsChannel α ι) (i : ι) : RealDist α :=
  let zi := (bayesMarginal μ C).p i
  if hpos : 0 < zi then
    { p := fun a => μ.p a * (C.obs a).p i / zi
      nonneg := fun a => div_nonneg (mul_nonneg (μ.nonneg a) ((C.obs a).nonneg i)) (le_of_lt hpos)
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hpos) }
  else
    μ

/-- **Bayes Martingale Localization Split (`bayesLocSplit`):**
Any observation channel `C : ObsChannel α ι` yields an exact `RealLocSplit α ι` with
`𝔼[ν_I] = μ`. -/
noncomputable def bayesLocSplit {α ι : Type} [Fintype α] [Fintype ι]
    (μ : RealDist α) (C : ObsChannel α ι) : RealLocSplit α ι where
  base := μ
  weight := bayesMarginal μ C
  branch := bayesPosterior μ C
  conserved := by
    ext a
    simp only [realMixDist_apply]
    have hterm : ∀ i : ι,
        (bayesMarginal μ C).p i * (bayesPosterior μ C i).p a = μ.p a * (C.obs a).p i := fun i => by
      unfold bayesPosterior
      dsimp only
      by_cases hpos : 0 < (bayesMarginal μ C).p i
      · simp only [hpos, ↓reduceDIte]
        exact mul_div_cancel₀ _ (ne_of_gt hpos)
      · simp only [hpos, ↓reduceDIte]
        have hz : (bayesMarginal μ C).p i = 0 :=
          le_antisymm (not_lt.mp hpos) ((bayesMarginal μ C).nonneg i)
        have hle : μ.p a * (C.obs a).p i ≤ (bayesMarginal μ C).p i :=
          Finset.single_le_sum
            (fun b _ => mul_nonneg (μ.nonneg b) ((C.obs b).nonneg i))
            (Finset.mem_univ a)
        have hnn : 0 ≤ μ.p a * (C.obs a).p i := mul_nonneg (μ.nonneg a) ((C.obs a).nonneg i)
        have hzero : μ.p a * (C.obs a).p i = 0 := le_antisymm (le_trans hle (le_of_eq hz)) hnn
        rw [hz, zero_mul, hzero]
    simp_rw [hterm, ← Finset.mul_sum, (C.obs a).sum_one, mul_one]

/-- A discrete-time martingale stochastic localization step over an indexed tree of measures
`ν : Ω → RealDist α` refined by branch choices `ι`, tracking time parameter `t`. -/
structure StochLocStep (α ι : Type) [Fintype α] [Fintype ι] where
  -- Underlying localization split `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Localization time step `Δt ≥ 0`.
  dt : ℝ
  -- Nonnegativity of `dt`.
  dt_nonneg : 0 ≤ dt

/-- Expected covariance trace after one `StochLocStep` is bounded by parent covariance trace. -/
theorem stochLocStep_covTrace_le {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (S : StochLocStep α ι) (pts : α → Fin d → ℝ) :
    (∑ i : ι, S.split.weight.p i * covTrace (S.split.branch i) pts) ≤
      covTrace S.split.base pts :=
  realLocSplit_expected_covTrace_le S.split pts

end RealLocalization

/-! ## Section 3: Continuous & Discretized Gaussian-Tilt Stochastic Localization -/

section GaussianTilt

/-- Unnormalized Gaussian-tilt factor `exp(⟨θ, x_a⟩ - (t / 2) ‖x_a‖₂²)`. -/
noncomputable def tiltWeight {α : Type} {d : Nat} (pts : α → Fin d → ℝ)
    (θ : Fin d → ℝ) (t : ℝ) (a : α) : ℝ :=
  Real.exp (vecDot θ (pts a) - (t / 2) * vecNormSq (pts a))

/-- `tiltWeight` is strictly positive everywhere. -/
theorem tiltWeight_pos {α : Type} {d : Nat} (pts : α → Fin d → ℝ)
    (θ : Fin d → ℝ) (t : ℝ) (a : α) : 0 < tiltWeight pts θ t a :=
  Real.exp_pos _

/-- Partition function `Z_{μ}(θ, t) = ∑_a μ(a) · exp(⟨θ, x_a⟩ - (t / 2) ‖x_a‖₂²)`. -/
noncomputable def tiltPartition {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (θ : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ a : α, μ.p a * tiltWeight pts θ t a

/-- `tiltPartition` is strictly positive for every probability measure `μ`. -/
theorem tiltPartition_pos {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (θ : Fin d → ℝ) (t : ℝ) :
    0 < tiltPartition μ pts θ t := by
  by_contra hle
  have hnonpos : tiltPartition μ pts θ t ≤ 0 := le_of_not_gt hle
  have hzero_terms : ∀ a : α, μ.p a * tiltWeight pts θ t a = 0 := fun a => by
    have h1 : μ.p a * tiltWeight pts θ t a ≤ tiltPartition μ pts θ t :=
      Finset.single_le_sum
        (fun b _ => mul_nonneg (μ.nonneg b) (le_of_lt (tiltWeight_pos pts θ t b)))
        (Finset.mem_univ a)
    have h2 : 0 ≤ μ.p a * tiltWeight pts θ t a :=
      mul_nonneg (μ.nonneg a) (le_of_lt (tiltWeight_pos pts θ t a))
    linarith
  have hmu_zero : ∀ a : α, μ.p a = 0 := fun a => by
    rcases mul_eq_zero.mp (hzero_terms a) with ha | hw
    · exact ha
    · exact absurd hw (ne_of_gt (tiltWeight_pos pts θ t a))
  have hsum : ∑ a : α, μ.p a = 0 := Finset.sum_eq_zero fun a _ => hmu_zero a
  linarith [μ.sum_one]

/-- **Gaussian-Tilt Stochastic Localization Measure `ν_{θ, t}`:**
`ν_{θ, t}(a) = μ(a) exp(⟨θ, x_a⟩ - (t / 2) ‖x_a‖₂²) / Z_μ(θ, t)`. -/
noncomputable def gaussianTilt {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (θ : Fin d → ℝ) (t : ℝ) : RealDist α where
  p a := μ.p a * tiltWeight pts θ t a / tiltPartition μ pts θ t
  nonneg a := div_nonneg (mul_nonneg (μ.nonneg a) (le_of_lt (tiltWeight_pos pts θ t a)))
    (le_of_lt (tiltPartition_pos μ pts θ t))
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (tiltPartition_pos μ pts θ t))

/-- Evaluation of point mass of `gaussianTilt`. -/
@[simp] theorem gaussianTilt_apply {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (θ : Fin d → ℝ) (t : ℝ) (a : α) :
    (gaussianTilt μ pts θ t).p a =
      μ.p a * tiltWeight pts θ t a / tiltPartition μ pts θ t := rfl

/-- At `θ = 0` and `t = 0`, `gaussianTilt` recovers `μ` identically. -/
@[simp] theorem gaussianTilt_zero_zero {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) :
    gaussianTilt μ pts (fun _ => 0) 0 = μ := by
  ext a
  have hw : ∀ b : α, tiltWeight pts (fun _ => 0) 0 b = 1 := fun b => by
    simp [tiltWeight, vecDot]
  have hz : tiltPartition μ pts (fun _ => 0) 0 = 1 := by
    unfold tiltPartition
    simp [hw, μ.sum_one]
  simp [gaussianTilt_apply, hw, hz]

/-- Semigroup / additive tilt composition: tilting `ν_{θ₁, t₁}` by `(θ₂, t₂)` equals
tilting `μ` by `(θ₁ + θ₂, t₁ + t₂)`. -/
theorem gaussianTilt_compose {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) (t₁ t₂ : ℝ) :
    gaussianTilt (gaussianTilt μ pts θ₁ t₁) pts θ₂ t₂ =
      gaussianTilt μ pts (fun k => θ₁ k + θ₂ k) (t₁ + t₂) := by
  ext a
  have hw_add : ∀ b : α,
      tiltWeight pts θ₁ t₁ b * tiltWeight pts θ₂ t₂ b =
        tiltWeight pts (fun k => θ₁ k + θ₂ k) (t₁ + t₂) b := fun b => by
    unfold tiltWeight
    rw [← Real.exp_add]
    congr 1
    have hdot : vecDot θ₁ (pts b) + vecDot θ₂ (pts b) =
        vecDot (fun k => θ₁ k + θ₂ k) (pts b) := by
      unfold vecDot
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hz1_pos : 0 < tiltPartition μ pts θ₁ t₁ := tiltPartition_pos μ pts θ₁ t₁
  have hz1_ne : tiltPartition μ pts θ₁ t₁ ≠ 0 := ne_of_gt hz1_pos
  have hpart :
      tiltPartition (gaussianTilt μ pts θ₁ t₁) pts θ₂ t₂ =
        tiltPartition μ pts (fun k => θ₁ k + θ₂ k) (t₁ + t₂) /
          tiltPartition μ pts θ₁ t₁ := by
    have hnum :
        (∑ b : α, (gaussianTilt μ pts θ₁ t₁).p b * tiltWeight pts θ₂ t₂ b) =
          tiltPartition μ pts (fun k => θ₁ k + θ₂ k) (t₁ + t₂) /
            tiltPartition μ pts θ₁ t₁ := by
      unfold tiltPartition
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [gaussianTilt_apply]
      calc
        μ.p b * tiltWeight pts θ₁ t₁ b / tiltPartition μ pts θ₁ t₁ * tiltWeight pts θ₂ t₂ b
            = μ.p b * (tiltWeight pts θ₁ t₁ b * tiltWeight pts θ₂ t₂ b) /
                tiltPartition μ pts θ₁ t₁ := by ring
        _ = μ.p b * tiltWeight pts (fun k => θ₁ k + θ₂ k) (t₁ + t₂) b /
              tiltPartition μ pts θ₁ t₁ := by rw [hw_add b]
    exact hnum
  simp only [gaussianTilt_apply, hpart]
  rw [← hw_add a]
  field_simp [hz1_ne]

/-- **1D Continuous Gaussian Density Factor `γ_t(θ)`:**
`gaussianDensity1D t θ = (1 / √(2 * π * t)) * exp(-θ² / (2 * t))`. -/
noncomputable def gaussianDensity1D (t θ : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-θ ^ 2 / (2 * t))

/-- Exact normalizing identity `∫ θ : ℝ, tiltWeight1D(x, θ, t) · γ_t(θ) = 1` for all `t > 0`
and `x : ℝ`, proved from Mathlib's `integral_gaussian` and Lebesgue translation invariance. -/
theorem integral_tiltWeight1D_mul_gaussianDensity1D (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ θ : ℝ, Real.exp (θ * x - (t / 2) * x ^ 2) * gaussianDensity1D t θ) = 1 := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hrew : ∀ θ : ℝ,
      Real.exp (θ * x - (t / 2) * x ^ 2) * gaussianDensity1D t θ =
        (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(1 / (2 * t)) * (θ - t * x) ^ 2) := by
    intro θ
    unfold gaussianDensity1D
    have hexp_eq :
        (θ * x - (t / 2) * x ^ 2) + (-θ ^ 2 / (2 * t)) = -(1 / (2 * t)) * (θ - t * x) ^ 2 := by
      field_simp [ht_ne]
      ring
    calc
      Real.exp (θ * x - (t / 2) * x ^ 2) *
          ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-θ ^ 2 / (2 * t)))
          = (1 / Real.sqrt (2 * Real.pi * t)) *
              (Real.exp (θ * x - (t / 2) * x ^ 2) * Real.exp (-θ ^ 2 / (2 * t))) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp ((θ * x - (t / 2) * x ^ 2) + (-θ ^ 2 / (2 * t))) := by rw [← Real.exp_add]
      _ = (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp (-(1 / (2 * t)) * (θ - t * x) ^ 2) := by rw [hexp_eq]
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun u => Real.exp (-(1 / (2 * t)) * u ^ 2)) (t * x),
      integral_gaussian]
  have hpi : Real.pi / (1 / (2 * t)) = 2 * Real.pi * t := by field_simp [ht_ne]
  rw [hpi, one_div_mul_cancel (ne_of_gt hsqrt_pos)]

/-- Integrability of `θ ↦ exp(θ * x - (t / 2) * x²) * γ_t(θ)` for `t > 0`. -/
theorem integrable_tiltWeight1D_mul_gaussianDensity1D (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun θ : ℝ => Real.exp (θ * x - (t / 2) * x ^ 2) * gaussianDensity1D t θ) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hrew : (fun θ : ℝ => Real.exp (θ * x - (t / 2) * x ^ 2) * gaussianDensity1D t θ) =
      fun θ => (1 / Real.sqrt (2 * Real.pi * t)) *
        Real.exp (-(1 / (2 * t)) * (θ - t * x) ^ 2) := by
    funext θ
    unfold gaussianDensity1D
    have hexp_eq :
        (θ * x - (t / 2) * x ^ 2) + (-θ ^ 2 / (2 * t)) = -(1 / (2 * t)) * (θ - t * x) ^ 2 := by
      field_simp [ht_ne]
      ring
    calc
      Real.exp (θ * x - (t / 2) * x ^ 2) *
          ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-θ ^ 2 / (2 * t)))
          = (1 / Real.sqrt (2 * Real.pi * t)) *
              (Real.exp (θ * x - (t / 2) * x ^ 2) * Real.exp (-θ ^ 2 / (2 * t))) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp ((θ * x - (t / 2) * x ^ 2) + (-θ ^ 2 / (2 * t))) := by rw [← Real.exp_add]
      _ = (1 / Real.sqrt (2 * Real.pi * t)) *
            Real.exp (-(1 / (2 * t)) * (θ - t * x) ^ 2) := by rw [hexp_eq]
  rw [hrew]
  refine Integrable.const_mul ?_ _
  have hint : Integrable (fun u : ℝ => Real.exp (-(1 / (2 * t)) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * t))
  exact hint.comp_sub_right (t * x)

/-- **Exact Continuous 1D Gaussian-Tilt Martingale Conservation (`continuous_gaussianTilt1D_conserved`):**
For any `μ : RealDist α`, `pts : α → Fin 1 → ℝ`, and `t > 0`, integrating the Gaussian-tilted
posterior `(gaussianTilt μ pts (fun _ => θ) t).p a` against the observation marginal density
`p_t(θ) = tiltPartition μ pts (fun _ => θ) t · gaussianDensity1D t θ` recovers `μ.p a`
**identically** (`𝔼_θ[ν_{θ, t}] = μ`). -/
theorem continuous_gaussianTilt1D_conserved {α : Type} [Fintype α]
    (μ : RealDist α) (pts : α → Fin 1 → ℝ) {t : ℝ} (ht : 0 < t) (a : α) :
    (∫ θ : ℝ, (gaussianTilt μ pts (fun _ => θ) t).p a *
      (tiltPartition μ pts (fun _ => θ) t * gaussianDensity1D t θ)) = μ.p a := by
  have hcancel : ∀ θ : ℝ,
      (gaussianTilt μ pts (fun _ => θ) t).p a *
          (tiltPartition μ pts (fun _ => θ) t * gaussianDensity1D t θ) =
        μ.p a * (Real.exp (θ * pts a 0 - (t / 2) * (pts a 0) ^ 2) * gaussianDensity1D t θ) := by
    intro θ
    have hz_ne : tiltPartition μ pts (fun _ => θ) t ≠ 0 :=
      ne_of_gt (tiltPartition_pos μ pts (fun _ => θ) t)
    have htw : tiltWeight pts (fun _ => θ) t a =
        Real.exp (θ * pts a 0 - (t / 2) * (pts a 0) ^ 2) := by
      unfold tiltWeight vecNormSq vecDot
      simp [sq]
    simp only [gaussianTilt_apply, htw]
    field_simp [hz_ne]
  simp_rw [hcancel]
  rw [MeasureTheory.integral_const_mul,
      integral_tiltWeight1D_mul_gaussianDensity1D (pts a 0) ht, mul_one]

/-- Iterated Lebesgue integral over `ℝ^d` (`Fin d → ℝ`). -/
noncomputable def lebesgueRnIntegral : (d : Nat) → ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f => f (Fin.elim0)
  | _ + 1, f => ∫ u : ℝ, lebesgueRnIntegral _ (fun v => f (Fin.cons u v))

/-- Product Gaussian density `(2 π t)^{-d/2} exp(-‖θ‖₂² / (2 t))` on `ℝ^d`. -/
noncomputable def gaussianDensityRn (d : Nat) (t : ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, gaussianDensity1D t (θ k)

/-- Exact `ℝ^d` product Gaussian normalization `∫_{ℝ^d} tiltWeight(x, θ, t) γ_t(θ) dθ = 1`
for all `d : Nat` and `t > 0`. -/
theorem lebesgueRnIntegral_tiltWeight_mul_gaussian {d : Nat} (x : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    lebesgueRnIntegral d
      (fun θ => Real.exp (vecDot θ x - (t / 2) * vecNormSq x) * gaussianDensityRn d t θ) = 1 := by
  induction d with
  | zero =>
      simp [lebesgueRnIntegral, gaussianDensityRn, vecDot, vecNormSq]
  | succ d ih =>
      simp only [lebesgueRnIntegral]
      have hfactor : ∀ (u : ℝ) (v : Fin d → ℝ),
          Real.exp (vecDot (Fin.cons u v) x - (t / 2) * vecNormSq x) *
              gaussianDensityRn (d + 1) t (Fin.cons u v) =
            (Real.exp (u * x 0 - (t / 2) * (x 0) ^ 2) * gaussianDensity1D t u) *
              (Real.exp (vecDot v (Fin.tail x) - (t / 2) * vecNormSq (Fin.tail x)) *
                gaussianDensityRn d t v) := by
        intro u v
        have hdot : vecDot (Fin.cons u v) x = u * x 0 + vecDot v (Fin.tail x) := by
          unfold vecDot
          rw [Fin.sum_univ_succ]
          rfl
        have hnorm : vecNormSq x = (x 0) ^ 2 + vecNormSq (Fin.tail x) := by
          unfold vecNormSq vecDot
          rw [Fin.sum_univ_succ, sq]
          rfl
        have hdens : gaussianDensityRn (d + 1) t (Fin.cons u v) =
            gaussianDensity1D t u * gaussianDensityRn d t v := by
          unfold gaussianDensityRn
          rw [Fin.prod_univ_succ]
          rfl
        rw [hdot, hnorm, hdens]
        have hexp :
            (u * x 0 + vecDot v (Fin.tail x) - (t / 2) * ((x 0) ^ 2 + vecNormSq (Fin.tail x))) =
              (u * x 0 - (t / 2) * (x 0) ^ 2) +
                (vecDot v (Fin.tail x) - (t / 2) * vecNormSq (Fin.tail x)) := by ring
        rw [hexp, Real.exp_add]
        ring
      have hlin : ∀ u : ℝ,
          lebesgueRnIntegral d
            (fun v => Real.exp (vecDot (Fin.cons u v) x - (t / 2) * vecNormSq x) *
              gaussianDensityRn (d + 1) t (Fin.cons u v)) =
            (Real.exp (u * x 0 - (t / 2) * (x 0) ^ 2) * gaussianDensity1D t u) * 1 := by
        intro u
        have hpull : ∀ (c : ℝ) (g : (Fin d → ℝ) → ℝ),
            lebesgueRnIntegral d (fun v => c * g v) = c * lebesgueRnIntegral d g := by
          clear * -
          intro c
          induction d with
          | zero => intro g; simp [lebesgueRnIntegral]
          | succ m ihm =>
              intro g
              simp only [lebesgueRnIntegral, ihm]
              rw [MeasureTheory.integral_const_mul]
        have hfun : (fun v => Real.exp (vecDot (Fin.cons u v) x - (t / 2) * vecNormSq x) *
            gaussianDensityRn (d + 1) t (Fin.cons u v)) =
            fun v => (Real.exp (u * x 0 - (t / 2) * (x 0) ^ 2) * gaussianDensity1D t u) *
              (Real.exp (vecDot v (Fin.tail x) - (t / 2) * vecNormSq (Fin.tail x)) *
                gaussianDensityRn d t v) := funext fun v => hfactor u v
        rw [hfun, hpull, ih (Fin.tail x)]
      simp_rw [hlin, mul_one]
      exact integral_tiltWeight1D_mul_gaussianDensity1D (x 0) ht

/-- **Exact `ℝ^d` Continuous Gaussian-Tilt Martingale Conservation (`continuous_gaussianTilt_conserved`):**
In arbitrary dimension `d : Nat`, integrating the tilted measure `(gaussianTilt μ pts θ t).p a`
against the exact marginal Gaussian-mixture density `Z_μ(θ, t) · γ_t(θ)` over `ℝ^d` recovers
`μ.p a` identically (`𝔼_θ[ν_{θ, t}] = μ`). -/
theorem continuous_gaussianTilt_conserved {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) {t : ℝ} (ht : 0 < t) (a : α) :
    lebesgueRnIntegral d (fun θ =>
      (gaussianTilt μ pts θ t).p a *
        (tiltPartition μ pts θ t * gaussianDensityRn d t θ)) = μ.p a := by
  have hcancel : (fun θ : Fin d → ℝ =>
      (gaussianTilt μ pts θ t).p a * (tiltPartition μ pts θ t * gaussianDensityRn d t θ)) =
      fun θ => μ.p a *
        (Real.exp (vecDot θ (pts a) - (t / 2) * vecNormSq (pts a)) * gaussianDensityRn d t θ) := by
    funext θ
    have hz_ne : tiltPartition μ pts θ t ≠ 0 := ne_of_gt (tiltPartition_pos μ pts θ t)
    simp only [gaussianTilt_apply, tiltWeight]
    field_simp [hz_ne]
  have hpull : ∀ (c : ℝ) (g : (Fin d → ℝ) → ℝ),
      lebesgueRnIntegral d (fun θ => c * g θ) = c * lebesgueRnIntegral d g := by
    clear * -
    intro c
    induction d with
    | zero => intro g; simp [lebesgueRnIntegral]
    | succ m ihm =>
        intro g
        simp only [lebesgueRnIntegral, ihm]
        rw [MeasureTheory.integral_const_mul]
  rw [hcancel, hpull, lebesgueRnIntegral_tiltWeight_mul_gaussian (pts a) ht, mul_one]

/-- Discretized Gaussian-tilt channel normalized against any finite quadrature weights `γ : RealDist ι`
and sample drifts `θ : ι → Fin d → ℝ`: whenever `mgf(a) = ∑ i, γ.p i · tiltWeight(x_a, θ_i, t) > 0`,
rescaling gives an exact `ObsChannel` whose posterior equals `gaussianTilt` whenever `mgf ≡ 1`. -/
noncomputable def discretizedTiltChannel {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (pts : α → Fin d → ℝ) (γ : RealDist ι) (θ : ι → Fin d → ℝ) (t : ℝ) :
    ObsChannel α ι where
  obs a :=
    let mgf := ∑ i : ι, γ.p i * tiltWeight pts (θ i) t a
    { p := fun i => γ.p i * tiltWeight pts (θ i) t a / mgf
      nonneg := fun i => by
        have hm : 0 < mgf := by
          by_contra hle
          have hnonpos : mgf ≤ 0 := le_of_not_gt hle
          have hzero : ∀ j : ι, γ.p j = 0 := fun j => by
            have hj : γ.p j * tiltWeight pts (θ j) t a ≤ mgf :=
              Finset.single_le_sum
                (fun k _ => mul_nonneg (γ.nonneg k) (le_of_lt (tiltWeight_pos pts (θ k) t a)))
                (Finset.mem_univ j)
            have hnn : 0 ≤ γ.p j * tiltWeight pts (θ j) t a :=
              mul_nonneg (γ.nonneg j) (le_of_lt (tiltWeight_pos pts (θ j) t a))
            rcases mul_eq_zero.mp (by linarith : γ.p j * tiltWeight pts (θ j) t a = 0) with hj0 | hw0
            · exact hj0
            · exact absurd hw0 (ne_of_gt (tiltWeight_pos pts (θ j) t a))
          have hsum : ∑ j : ι, γ.p j = 0 := Finset.sum_eq_zero fun j _ => hzero j
          linarith [γ.sum_one]
        exact div_nonneg (mul_nonneg (γ.nonneg i) (le_of_lt (tiltWeight_pos pts (θ i) t a)))
          (le_of_lt hm)
      sum_one := by
        have hm : 0 < mgf := by
          by_contra hle
          have hnonpos : mgf ≤ 0 := le_of_not_gt hle
          have hzero : ∀ j : ι, γ.p j = 0 := fun j => by
            have hj : γ.p j * tiltWeight pts (θ j) t a ≤ mgf :=
              Finset.single_le_sum
                (fun k _ => mul_nonneg (γ.nonneg k) (le_of_lt (tiltWeight_pos pts (θ k) t a)))
                (Finset.mem_univ j)
            have hnn : 0 ≤ γ.p j * tiltWeight pts (θ j) t a :=
              mul_nonneg (γ.nonneg j) (le_of_lt (tiltWeight_pos pts (θ j) t a))
            rcases mul_eq_zero.mp (by linarith : γ.p j * tiltWeight pts (θ j) t a = 0) with hj0 | hw0
            · exact hj0
            · exact absurd hw0 (ne_of_gt (tiltWeight_pos pts (θ j) t a))
          have hsum : ∑ j : ι, γ.p j = 0 := Finset.sum_eq_zero fun j _ => hzero j
          linarith [γ.sum_one]
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hm) }

/-- When a discrete quadrature law `(γ, θ)` exactly integrates the tilt MGF (`mgf a = 1`),
the Bayes posterior of `discretizedTiltChannel` equals `gaussianTilt` and conserves `μ` exactly. -/
theorem discretizedTiltChannel_posterior_eq {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (γ : RealDist ι) (θ : ι → Fin d → ℝ) (t : ℝ)
    (hnorm : ∀ a : α, ∑ i : ι, γ.p i * tiltWeight pts (θ i) t a = 1)
    {i : ι} (hi : 0 < γ.p i) :
    bayesPosterior μ (discretizedTiltChannel pts γ θ t) i = gaussianTilt μ pts (θ i) t := by
  ext a
  have hmarg : (bayesMarginal μ (discretizedTiltChannel pts γ θ t)).p i =
      γ.p i * tiltPartition μ pts (θ i) t := by
    unfold bayesMarginal discretizedTiltChannel tiltPartition
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hnorm b, div_one]
    ring
  have hz_pos : 0 < (bayesMarginal μ (discretizedTiltChannel pts γ θ t)).p i := by
    rw [hmarg]
    exact mul_pos hi (tiltPartition_pos μ pts (θ i) t)
  have hbp : (bayesPosterior μ (discretizedTiltChannel pts γ θ t) i).p a =
      μ.p a * (discretizedTiltChannel pts γ θ t |>.obs a).p i /
        (bayesMarginal μ (discretizedTiltChannel pts γ θ t)).p i := by
    unfold bayesPosterior
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hz_pos)]
  rw [hbp, hmarg]
  simp only [discretizedTiltChannel, hnorm a, div_one, gaussianTilt_apply]
  have hgi : γ.p i ≠ 0 := ne_of_gt hi
  have htp : tiltPartition μ pts (θ i) t ≠ 0 := ne_of_gt (tiltPartition_pos μ pts (θ i) t)
  field_simp [hgi, htp]

end GaussianTilt

/-! ## Section 4: `Bakry–Émery '85` `t I` Log-Concave Curvature Gain & Poincaré Decay -/

section BakryEmeryCurvature

/-- Bregman `κ`-strong convexity of a potential `V : (Fin d → ℝ) → ℝ` with gradient map `gradV`:
`V(y) - V(x) - ⟨∇V(x), y - x⟩ ≥ (κ / 2) ‖y - x‖₂²` for all `x, y ∈ ℝ^d`. -/
def IsStrongConvexWith {d : Nat} (V : (Fin d → ℝ) → ℝ)
    (gradV : (Fin d → ℝ) → Fin d → ℝ) (κ : ℝ) : Prop :=
  ∀ x y : Fin d → ℝ,
    (κ / 2) * vecNormSq (fun k => y k - x k) ≤
      V y - V x - vecDot (gradV x) (fun k => y k - x k)

/-- Log-concavity (`κ = 0` convexity) of a potential `V` with density `∝ exp(-V)`. -/
def IsLogConcavePotential {d : Nat} (V : (Fin d → ℝ) → ℝ)
    (gradV : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  IsStrongConvexWith V gradV 0

/-- Gaussian-tilted potential `V_{θ, t}(x) = V(x) - ⟨θ, x⟩ + (t / 2) ‖x‖₂²` corresponding to
`ν_t(dx) ∝ exp(⟨θ, x⟩ - (t / 2) ‖x‖₂²) μ(dx)`. -/
noncomputable def tiltedPotential {d : Nat} (V : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  V x - vecDot θ x + (t / 2) * vecNormSq x

/-- Gradient `∇V_{θ, t}(x) = ∇V(x) - θ + t · x` of the Gaussian-tilted potential. -/
noncomputable def tiltedGrad {d : Nat} (gradV : (Fin d → ℝ) → Fin d → ℝ)
    (θ : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => gradV x k - θ k + t * x k

/-- **Exact Bregman Tilt Identity (`bakryEmery_tilt_bregman_identity`):**
Tilting a potential `V` by `-⟨θ, x⟩ + (t / 2) ‖x‖₂²` adds exact quadratic Bregman curvature
`(t / 2) ‖y - x‖₂²` regardless of `θ`. -/
theorem bakryEmery_tilt_bregman_identity {d : Nat} (V : (Fin d → ℝ) → ℝ)
    (gradV : (Fin d → ℝ) → Fin d → ℝ) (θ : Fin d → ℝ) (t : ℝ) (x y : Fin d → ℝ) :
    tiltedPotential V θ t y - tiltedPotential V θ t x -
        vecDot (tiltedGrad gradV θ t x) (fun k => y k - x k) =
      (V y - V x - vecDot (gradV x) (fun k => y k - x k)) +
        (t / 2) * vecNormSq (fun k => y k - x k) := by
  unfold tiltedPotential tiltedGrad vecNormSq vecDot
  have hsum :
      (∑ k : Fin d,
        (- (θ k * y k) + θ k * x k + (t / 2) * (y k * y k) - (t / 2) * (x k * x k) -
          (gradV x k - θ k + t * x k) * (y k - x k))) =
      ∑ k : Fin d, (-(gradV x k * (y k - x k)) + (t / 2) * ((y k - x k) * (y k - x k))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum
  linarith

/-- **`Bakry–Émery '85` (`doi:10.1007/bfb0075847`) `t I` Curvature Gain (`bakryEmery_tilt_curvature_gain`):**
If `V` is `κ`-strongly convex (in particular `κ = 0` for log-concave potentials) and `t ≥ 0`, then
the Gaussian-tilted potential `V_{θ, t}` is `(κ + t)`-strongly convex for every drift `θ`. -/
theorem bakryEmery_tilt_curvature_gain {d : Nat} {V : (Fin d → ℝ) → ℝ}
    {gradV : (Fin d → ℝ) → Fin d → ℝ} {κ : ℝ} (hV : IsStrongConvexWith V gradV κ)
    (θ : Fin d → ℝ) (t : ℝ) :
    IsStrongConvexWith (tiltedPotential V θ t) (tiltedGrad gradV θ t) (κ + t) := by
  intro x y
  rw [bakryEmery_tilt_bregman_identity]
  have hx := hV x y
  nlinarith [vecNormSq_nonneg (fun k => y k - x k)]

/-- Specialization of `bakryEmery_tilt_curvature_gain` to log-concave potentials (`κ = 0`):
Gaussian-tilt localization automatically gains `t I` strong convexity at time `t`. -/
theorem bakryEmery_logConcave_tI_gain {d : Nat} {V : (Fin d → ℝ) → ℝ}
    {gradV : (Fin d → ℝ) → Fin d → ℝ} (hV : IsLogConcavePotential V gradV)
    (θ : Fin d → ℝ) (t : ℝ) :
    IsStrongConvexWith (tiltedPotential V θ t) (tiltedGrad gradV θ t) t := by
  simpa using bakryEmery_tilt_curvature_gain hV θ t

/-- Bakry–Émery Poincaré / Brascamp–Lieb covariance certificate tying strong-convexity curvature
`λ > 0` of a measure `(D, pts)` to its operator-norm covariance bound `‖Cov_D(X)‖_op ≤ 1 / λ`. -/
structure BakryEmeryCovarianceCert {α : Type} [Fintype α] {d : Nat}
    (D : RealDist α) (pts : α → Fin d → ℝ) (lam : ℝ) where
  -- Strict curvature lower bound `λ > 0`.
  lam_pos : 0 < lam
  -- Operator-norm bound `vᵀ Cov_D(X) v ≤ (1 / λ) ‖v‖₂²` implied by Poincaré / Brascamp–Lieb.
  cov_op_le : HasCovOpNormLe D pts (1 / lam)

/-- Under a `Bakry–Émery` `(κ + t)`-curvature certificate, covariance trace satisfies
`tr(Cov) ≤ d / (κ + t)`. -/
theorem bakryEmery_covTrace_le {α : Type} [Fintype α] {d : Nat}
    {D : RealDist α} {pts : α → Fin d → ℝ} {lam : ℝ}
    (cert : BakryEmeryCovarianceCert D pts lam) :
    covTrace D pts ≤ (d : ℝ) / lam := by
  rw [covTrace_eq_sum_quadCov_basis]
  calc
    ∑ k : Fin d, quadCov D pts (stdBasis k)
        ≤ ∑ k : Fin d, (1 / lam) * vecNormSq (stdBasis k) :=
          Finset.sum_le_sum fun k _ => cert.cov_op_le (stdBasis k)
    _ = ∑ _k : Fin d, (1 / lam) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : vecNormSq (stdBasis k) = 1 := by
            rw [vecNormSq_eq_sum_sq]
            have hite : ∀ j : Fin d, (stdBasis k j) ^ 2 = if j = k then (1 : ℝ) else 0 := fun j => by
              by_cases hj : j = k <;> simp [stdBasis, hj]
            simp_rw [hite, Finset.sum_ite_eq']
            simp
          rw [h1, mul_one]
    _ = (d : ℝ) / lam := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring

end BakryEmeryCurvature

/-! ## Section 5: Concrete Finite-Support Exact/Rational Witnesses -/

section ConcreteWitnesses

/-- **Witness 1: Non-Product 4-Point Isotropic `ℝ²` Measure (`witnessFourPtIsoDist`):**
Supported on the 4 cross points `(2, 0), (-2/3, 0), (0, 2), (0, -2)` with exact rational weights
`(3/16, 9/16, 2/16, 2/16)`. Has non-constant norms (`4` vs `4/9`), exact mean `0`, and exact
covariance `Cov = I₂`, yet is strictly non-product (`Pr[X_0 = 2, X_1 = 2] = 0 ≠ 3/128`). -/
def witnessFourPtIsoDist : RatDist (Fin 4) where
  p i := match i.1 with
    | 0 => 3 / 16
    | 1 => 9 / 16
    | 2 => 1 / 8
    | _ => 1 / 8
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_four]
    norm_num

/-- Support points in `ℚ²` for the non-product 4-point isotropic `ℝ²` measure. -/
def witnessFourPtPtsQ (i : Fin 4) (k : Fin 2) : ℚ :=
  match i.1, k.1 with
  | 0, 0 => 2
  | 1, 0 => -(2 / 3)
  | 2, 1 => 2
  | 3, 1 => -2
  | _, _ => 0

/-- Support points in `ℝ²` for the non-product 4-point isotropic measure. -/
def witnessFourPtPts (i : Fin 4) (k : Fin 2) : ℝ :=
  (witnessFourPtPtsQ i k : ℝ)

/-- Verification of exact mean `0`, exact identity covariance `I₂` (`covTrace = 2`), and strict
non-productness of `witnessFourPtIsoDist`. -/
theorem witnessFourPt_isotropic_nonproduct :
    (∀ k : Fin 2, meanVec (ofRatDist witnessFourPtIsoDist) witnessFourPtPts k = 0) ∧
    (∀ j k : Fin 2, covMat (ofRatDist witnessFourPtIsoDist) witnessFourPtPts j k =
      if j = k then 1 else 0) ∧
    covTrace (ofRatDist witnessFourPtIsoDist) witnessFourPtPts = 2 ∧
    (probEvent witnessFourPtIsoDist (fun i => decide (witnessFourPtPtsQ i 0 = 2 ∧
        witnessFourPtPtsQ i 1 = 2)) = 0 ∧
      probEvent witnessFourPtIsoDist (fun i => decide (witnessFourPtPtsQ i 0 = 2)) *
        probEvent witnessFourPtIsoDist (fun i => decide (witnessFourPtPtsQ i 1 = 2)) = 3 / 128) := by
  have hmean : ∀ k : Fin 2, meanVec (ofRatDist witnessFourPtIsoDist) witnessFourPtPts k = 0 := by
    intro k
    fin_cases k <;>
    · unfold meanVec realExpect ofRatDist witnessFourPtIsoDist witnessFourPtPts witnessFourPtPtsQ
      rw [Fin.sum_univ_four]
      norm_num
  have hcov : ∀ j k : Fin 2, covMat (ofRatDist witnessFourPtIsoDist) witnessFourPtPts j k =
      if j = k then 1 else 0 := by
    intro j k
    rw [covMat_eq_expect_mul_sub, hmean j, hmean k]
    fin_cases j <;> fin_cases k <;>
    · unfold realExpect ofRatDist witnessFourPtIsoDist witnessFourPtPts witnessFourPtPtsQ
      rw [Fin.sum_univ_four]
      norm_num
  have htr : covTrace (ofRatDist witnessFourPtIsoDist) witnessFourPtPts = 2 := by
    unfold covTrace
    rw [Fin.sum_univ_two, hcov 0 0, hcov 1 1]
    norm_num
  have hnp1 : probEvent witnessFourPtIsoDist
      (fun i => decide (witnessFourPtPtsQ i 0 = 2 ∧ witnessFourPtPtsQ i 1 = 2)) = 0 := by
    simp [probEvent, witnessFourPtIsoDist, witnessFourPtPtsQ, Fin.sum_univ_four]
  have hnp2 : probEvent witnessFourPtIsoDist (fun i => decide (witnessFourPtPtsQ i 0 = 2)) *
      probEvent witnessFourPtIsoDist (fun i => decide (witnessFourPtPtsQ i 1 = 2)) = 3 / 128 := by
    simp [probEvent, witnessFourPtIsoDist, witnessFourPtPtsQ, Fin.sum_univ_four]
    norm_num
  exact ⟨hmean, hcov, htr, hnp1, hnp2⟩

/-- Exact Gaussian-tilt posterior variance reduction on the 4-point isotropic `ℝ²` measure at
drift `θ = (0, 0)`, `t = 1`: points `(0)` (`‖x‖² = 4`), `(2)` (`4`), `(3)` (`4`) decay by
`exp(-2)` relative to point `(1)` (`‖x‖² = 4/9`, `exp(-2/9)`), strictly contracting
`covTrace` below `2` (`covTrace < 2`). -/
theorem witnessFourPt_gaussianTilt_covTrace_lt_two :
    covTrace (gaussianTilt (ofRatDist witnessFourPtIsoDist) witnessFourPtPts (fun _ => 0) 1)
      witnessFourPtPts < 2 := by
  let ν := gaussianTilt (ofRatDist witnessFourPtIsoDist) witnessFourPtPts (fun _ => 0) 1
  have htr : covTrace ν witnessFourPtPts ≤
      realExpect ν (fun i => vecNormSq (witnessFourPtPts i)) := by
    have hterm : ∀ k : Fin 2, covMat ν witnessFourPtPts k k ≤
        realExpect ν (fun i => witnessFourPtPts i k * witnessFourPtPts i k) := fun k => by
      rw [covMat_eq_expect_mul_sub]
      nlinarith [sq_nonneg (meanVec ν witnessFourPtPts k)]
    have hsum_le : covTrace ν witnessFourPtPts ≤
        ∑ k : Fin 2, realExpect ν (fun i => witnessFourPtPts i k * witnessFourPtPts i k) :=
      Finset.sum_le_sum fun k _ => hterm k
    have hswap :
        (∑ k : Fin 2, realExpect ν (fun i => witnessFourPtPts i k * witnessFourPtPts i k)) =
          realExpect ν (fun i => vecNormSq (witnessFourPtPts i)) := by
      unfold realExpect vecNormSq vecDot
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    linarith
  have hnorm_swap : realExpect ν (fun i => vecNormSq (witnessFourPtPts i)) =
      4 - (32 / 9 : ℝ) * ν.p 1 := by
    unfold realExpect vecNormSq vecDot witnessFourPtPts witnessFourPtPtsQ
    have hsum1 : ∑ i : Fin 4, ν.p i = 1 := ν.sum_one
    rw [Fin.sum_univ_four] at hsum1 ⊢
    simp only [Fin.sum_univ_two]
    norm_num
    linarith
  -- Compare `exp(-2/9)` vs `exp(-2)`: since `exp(1) > 2.7`, `exp(-2) < 1/7` while `exp(-2/9) > 7/9`
  have hexp_1 : (7 / 9 : ℝ) ≤ Real.exp (-(2 / 9 : ℝ)) := by
    have h := Real.add_one_le_exp (-(2 / 9 : ℝ))
    linarith
  have hexp_2 : Real.exp (-(2 : ℝ)) < (1 / 7 : ℝ) := by
    have he := Real.exp_one_gt_d9
    have he2 : (7.3 : ℝ) < Real.exp (2 : ℝ) := by
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith
    have hinv : Real.exp (-2 : ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hinv]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hw0 : tiltWeight witnessFourPtPts (fun _ => 0) 1 0 = Real.exp (-2) := by
    simp only [tiltWeight, vecDot, vecNormSq, witnessFourPtPts, witnessFourPtPtsQ, Fin.sum_univ_two]
    norm_num
  have hw1 : tiltWeight witnessFourPtPts (fun _ => 0) 1 1 = Real.exp (-(2 / 9)) := by
    simp only [tiltWeight, vecDot, vecNormSq, witnessFourPtPts, witnessFourPtPtsQ, Fin.sum_univ_two]
    norm_num
  have hw2 : tiltWeight witnessFourPtPts (fun _ => 0) 1 2 = Real.exp (-2) := by
    simp only [tiltWeight, vecDot, vecNormSq, witnessFourPtPts, witnessFourPtPtsQ, Fin.sum_univ_two]
    norm_num
  have hw3 : tiltWeight witnessFourPtPts (fun _ => 0) 1 3 = Real.exp (-2) := by
    simp only [tiltWeight, vecDot, vecNormSq, witnessFourPtPts, witnessFourPtPtsQ, Fin.sum_univ_two]
    norm_num
  have hz_le : tiltPartition (ofRatDist witnessFourPtIsoDist) witnessFourPtPts (fun _ => 0) 1 ≤
      (9 / 16 : ℝ) * Real.exp (-(2 / 9)) + (7 / 16 : ℝ) * (1 / 7 : ℝ) := by
    unfold tiltPartition ofRatDist witnessFourPtIsoDist
    rw [Fin.sum_univ_four]
    rw [hw0, hw1, hw2, hw3]
    norm_num
    nlinarith
  have hp1_ge : (9 / 16 : ℝ) * Real.exp (-(2 / 9)) /
      ((9 / 16 : ℝ) * Real.exp (-(2 / 9)) + 1 / 16) ≤ ν.p 1 := by
    have hz_pos := tiltPartition_pos (ofRatDist witnessFourPtIsoDist) witnessFourPtPts (fun _ => 0) 1
    have hden_pos : (0 : ℝ) < (9 / 16 : ℝ) * Real.exp (-(2 / 9)) + 1 / 16 := by positivity
    have hp1_eq : ν.p 1 = (9 / 16 : ℝ) * Real.exp (-(2 / 9)) /
        tiltPartition (ofRatDist witnessFourPtIsoDist) witnessFourPtPts (fun _ => 0) 1 := by
      simp only [ν, gaussianTilt_apply, ofRatDist, witnessFourPtIsoDist, hw1]
      norm_num
    rw [hp1_eq]
    have hnum_nn : 0 ≤ (9 / 16 : ℝ) * Real.exp (-(2 / 9)) := by positivity
    have hz_le' : tiltPartition (ofRatDist witnessFourPtIsoDist) witnessFourPtPts (fun _ => 0) 1 ≤
        (9 / 16 : ℝ) * Real.exp (-(2 / 9)) + 1 / 16 := by linarith
    exact div_le_div_of_nonneg_left hnum_nn hz_pos hz_le'
  have hp1_num : (7 / 8 : ℝ) ≤ ν.p 1 := by
    have hnum_ge : (7 / 8 : ℝ) * ((9 / 16 : ℝ) * Real.exp (-(2 / 9)) + 1 / 16) ≤
        (9 / 16 : ℝ) * Real.exp (-(2 / 9)) := by linarith
    have hden_pos : (0 : ℝ) < (9 / 16 : ℝ) * Real.exp (-(2 / 9)) + 1 / 16 := by positivity
    have hfrac : (7 / 8 : ℝ) ≤ (9 / 16 : ℝ) * Real.exp (-(2 / 9)) /
        ((9 / 16 : ℝ) * Real.exp (-(2 / 9)) + 1 / 16) := (le_div_iff₀ hden_pos).mpr hnum_ge
    linarith
  linarith

/-- **Witness 2: Asymmetric 3-Point Isotropic Measure (`witnessThreePtAsymDist`):**
Supported on `[-1, 0, 2]` with weights `[1/3, 1/2, 1/6]`:
exact zero mean (`0`), exact unit variance (`1`), nonzero third moment (`E[X³] = 1 ≠ 0`), and
strictly decreasing variance along a multi-step martingale localization chain. -/
def witnessThreePtAsymDist : RatDist (Fin 3) where
  p i := match i.1 with
    | 0 => 1 / 3
    | 1 => 1 / 2
    | _ => 1 / 6
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_three]
    norm_num

/-- Support values `[-1, 0, 2]` in `ℚ` for the asymmetric 3-point witness. -/
def witnessThreePtValQ (i : Fin 3) : ℚ :=
  match i.1 with
  | 0 => -1
  | 1 => 0
  | _ => 2

/-- Support values `[-1, 0, 2]` in `ℝ` for the asymmetric 3-point witness. -/
def witnessThreePtVal (i : Fin 3) : ℝ :=
  (witnessThreePtValQ i : ℝ)

/-- Stage-1 localization split of `witnessThreePtAsymDist` separating `{2}` from `{-1, 0}`:
branch `0` has support `{-1, 0}` (`p = 5/6`, conditional variance `6/25`), branch `1` is Dirac `{2}`
(`p = 1/6`, variance `0`), yielding expected variance `(5/6)(6/25) = 1/5 = 0.2`. -/
def witnessThreePtStage1Split : LocSplit (Fin 3) Bool where
  base := witnessThreePtAsymDist
  weight :=
    { p b := if b then 5 / 6 else 1 / 6
      nonneg b := by cases b <;> norm_num
      sum_one := by rw [Fintype.sum_bool]; norm_num }
  branch b :=
    if b then
      { p i := match i.1 with | 0 => 2 / 5 | 1 => 3 / 5 | _ => 0
        nonneg i := by fin_cases i <;> norm_num
        sum_one := by rw [Fin.sum_univ_three]; norm_num }
    else
      diracDist 2
  conserved := by
    ext i
    simp only [mixDist_apply, Fintype.sum_bool]
    fin_cases i <;> norm_num [witnessThreePtAsymDist, diracDist]

/-- Stage-2 refinement of Stage-1 branch `true` into `{ -1 }` (`2/5`) and `{ 0 }` (`3/5`),
reducing conditional variance strictly from `6/25` down to `0` (`E[Var] = 0`). -/
def witnessThreePtStage2Split : LocSplit (Fin 3) (Fin 3) where
  base := witnessThreePtAsymDist
  weight := witnessThreePtAsymDist
  branch i := diracDist i
  conserved := by
    ext j
    simp only [mixDist_apply, Fin.sum_univ_three]
    fin_cases j <;> norm_num [witnessThreePtAsymDist, diracDist]

/-- Exact mean `0`, unit variance `1`, skewness `E[X³] = 1 ≠ 0`, and strict monotonic variance
decay (`1 > 1/5 > 0`) along the 3-point asymmetric localization chain. -/
theorem witnessThreePt_asym_monotonic_variance_decay :
    expect witnessThreePtAsymDist witnessThreePtValQ = 0 ∧
    variance witnessThreePtAsymDist witnessThreePtValQ = 1 ∧
    expect witnessThreePtAsymDist (fun i => witnessThreePtValQ i ^ 3) = 1 ∧
    (∑ b : Bool, witnessThreePtStage1Split.weight.p b *
      variance (witnessThreePtStage1Split.branch b) witnessThreePtValQ = 1 / 5) ∧
    (∑ i : Fin 3, witnessThreePtStage2Split.weight.p i *
      variance (witnessThreePtStage2Split.branch i) witnessThreePtValQ = 0) ∧
    (0 : ℚ) < 1 / 5 ∧ (1 / 5 : ℚ) < 1 := by
  have hmean : expect witnessThreePtAsymDist witnessThreePtValQ = 0 := by
    simp [expect, witnessThreePtAsymDist, witnessThreePtValQ, Fin.sum_univ_three]
    norm_num
  have hvar : variance witnessThreePtAsymDist witnessThreePtValQ = 1 := by
    simp [variance, expect, witnessThreePtAsymDist, witnessThreePtValQ, Fin.sum_univ_three]
    norm_num
  have hskew : expect witnessThreePtAsymDist (fun i => witnessThreePtValQ i ^ 3) = 1 := by
    simp [expect, witnessThreePtAsymDist, witnessThreePtValQ, Fin.sum_univ_three]
    norm_num
  have hst1 : (∑ b : Bool, witnessThreePtStage1Split.weight.p b *
      variance (witnessThreePtStage1Split.branch b) witnessThreePtValQ) = 1 / 5 := by
    simp [witnessThreePtStage1Split, variance, expect, diracDist,
      witnessThreePtValQ, Fin.sum_univ_three]
    norm_num
  have hst2 : (∑ i : Fin 3, witnessThreePtStage2Split.weight.p i *
      variance (witnessThreePtStage2Split.branch i) witnessThreePtValQ) = 0 := by
    simp [witnessThreePtStage2Split, variance, expect, diracDist, witnessThreePtAsymDist,
      witnessThreePtValQ]
  exact ⟨hmean, hvar, hskew, hst1, hst2, by norm_num, by norm_num⟩

/-- Gaussian-tilt concrete variance decay witness on the asymmetric 3-point measure at `t = 5`,
`θ = 0`: tilting by `exp(-5 x² / 2)` concentrates mass on `x = 0` (`weight = 1`), shrinking
variance unconditionally below `1 / 5 = 0.2`. -/
theorem witnessThreePt_gaussianTilt_t5_variance_le :
    let pts : Fin 3 → Fin 1 → ℝ := fun i _ => witnessThreePtVal i
    realVar (gaussianTilt (ofRatDist witnessThreePtAsymDist) pts (fun _ => 0) 5)
      witnessThreePtVal ≤ 1 / 5 := by
  intro pts
  let ν := gaussianTilt (ofRatDist witnessThreePtAsymDist) pts (fun _ => 0) 5
  have hvar_le : realVar ν witnessThreePtVal ≤
      realExpect ν (fun i => witnessThreePtVal i ^ 2) := by
    rw [realVar_eq_expect_sq_sub_sq]
    nlinarith [sq_nonneg (realExpect ν witnessThreePtVal)]
  have hexp_sq : realExpect ν (fun i => witnessThreePtVal i ^ 2) =
      ν.p 0 + 4 * ν.p 2 := by
    unfold realExpect witnessThreePtVal witnessThreePtValQ
    rw [Fin.sum_univ_three]
    norm_num
    ring
  have hw0 : tiltWeight pts (fun _ => 0) 5 0 = Real.exp (-(5 / 2)) := by
    simp only [tiltWeight, pts, vecDot, vecNormSq, witnessThreePtVal, witnessThreePtValQ,
      Fin.sum_univ_one]
    norm_num
  have hw1 : tiltWeight pts (fun _ => 0) 5 1 = 1 := by
    simp only [tiltWeight, pts, vecDot, vecNormSq, witnessThreePtVal, witnessThreePtValQ,
      Fin.sum_univ_one]
    norm_num
  have hw2 : tiltWeight pts (fun _ => 0) 5 2 = Real.exp (-10) := by
    simp only [tiltWeight, pts, vecDot, vecNormSq, witnessThreePtVal, witnessThreePtValQ,
      Fin.sum_univ_one]
    norm_num
  have hexp_1 : Real.exp (-(5 / 2 : ℝ)) < 1 / 10 := by
    have he := Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hehalf : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have he52 : (10.5 : ℝ) < Real.exp (5 / 2 : ℝ) := by
      have hadd : Real.exp (5 / 2 : ℝ) = Real.exp 2 * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [hadd]; nlinarith
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hexp_10 : Real.exp (-(10 : ℝ)) < 1 / 100 := by
    have he := Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have he4 : (49 : ℝ) < Real.exp 4 := by
      have hsq : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have he8 : (2401 : ℝ) < Real.exp 8 := by
      have hsq : Real.exp (8 : ℝ) = Real.exp 4 * Real.exp 4 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have he10 : (16807 : ℝ) < Real.exp 10 := by
      have hadd : Real.exp (10 : ℝ) = Real.exp 8 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      rw [hadd]; nlinarith
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  have hz_ge : (1 / 2 : ℝ) ≤ tiltPartition (ofRatDist witnessThreePtAsymDist) pts (fun _ => 0) 5 := by
    unfold tiltPartition ofRatDist witnessThreePtAsymDist
    rw [Fin.sum_univ_three, hw0, hw1, hw2]
    have h0 : 0 < Real.exp (-(5 / 2 : ℝ)) := Real.exp_pos _
    have h2 : 0 < Real.exp (-(10 : ℝ)) := Real.exp_pos _
    norm_num
    linarith
  have hp0_le : ν.p 0 ≤ (1 / 3 : ℝ) * (1 / 10) / (1 / 2) := by
    have hnum : (ofRatDist witnessThreePtAsymDist).p 0 * tiltWeight pts (fun _ => 0) 5 0 ≤
        (1 / 3 : ℝ) * (1 / 10) := by
      simp only [ofRatDist, witnessThreePtAsymDist, hw0]
      norm_num
      linarith
    exact div_le_div₀ (by positivity) hnum (by norm_num) hz_ge
  have hp2_le : ν.p 2 ≤ (1 / 6 : ℝ) * (1 / 100) / (1 / 2) := by
    have hnum : (ofRatDist witnessThreePtAsymDist).p 2 * tiltWeight pts (fun _ => 0) 5 2 ≤
        (1 / 6 : ℝ) * (1 / 100) := by
      simp only [ofRatDist, witnessThreePtAsymDist, hw2]
      norm_num
      linarith
    exact div_le_div₀ (by positivity) hnum (by norm_num) hz_ge
  linarith

end ConcreteWitnesses

end PNP.GaussianTiltStochasticLocCore
