/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KornerHypergraphEntropyCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Costa '83 Dirty Paper Coding and Gaussian Broadcast Superposition Core

Formalizes Max Costa's "Writing on Dirty Paper" theorem (*IEEE Trans. Inform. Theory*, 1983,
`doi:10.1109/TIT.1983.1056659`) over the additive Gaussian channel `Y = X + S + Z` with input
power constraint `E[X²] ≤ P`, Gaussian noise `Z ~ N(0, N)`, and non-causally known Gaussian
interference `S ~ N(0, Q)` of arbitrary power `Q ≥ 0`, together with the Bergmans (1974) scalar
Gaussian broadcast superposition strict-dominance theorem (`doi:10.1109/TIT.1974.1055184`):

1. **Gaussian Differential Entropy, KL Divergence, and Exact EPI (`Section 1`):**
   - Closed-form 1D and 2D Gaussian differential entropies (`gaussDiffEntropy`, `gaussDiffEntropy2`),
     exact Gaussian KL divergence nonnegativity and strict positivity (`gaussKL_nonneg`,
     `gaussKL_eq_zero_iff`), exact entropy-power additivity (`gauss_epi_exact`), and AWGN capacity
     `C_AWGN(P, N) = (1 / 2) log₂(1 + P / N)`.
2. **Costa '83 Auxiliary Inflation `U = X + α S` & Complete Interference Cancellation (`Section 2`):**
   - Exact `2 × 2` covariance determinants `det Σ_{US} = P Q` and
     `det Σ_{UY} = P Q (1 - α)² + N (P + α² Q)`.
   - Exact completing-the-square identity (`costaDenom_eq_complete_square`) and exact calculus
     derivative (`costaDenom_hasDerivAt`) showing `α* = P / (P + N)` uniquely minimizes the
     effective denominator and cancels the interference power `Q` identically:
     `costaRate P Q N (P / (P + N)) = (1 / 2) log₂(1 + P / N)` for every `Q ≥ 0`.
   - Global optimality (`costaRate_le_awgnCapacity`), strict uniqueness (`costaRate_lt_awgnCapacity_of_ne`),
     and the genie-aided / correlated-input converse (`costa_correlated_input_converse`) showing
     that even correlating `X` with `S` or revealing `S` to the receiver cannot exceed `C_AWGN(P, N)`.
3. **Wiener MMSE Equivalence and Suboptimal `α = 0` / `α = 1` Regimes (`Section 3`):**
   - Exact identification of `α* = P / (P + N)` as the scalar Wiener MMSE estimator minimizing
     `E[(X - α (X + Z))²] = (1 - α)² P + α² N`.
   - Exact evaluations at `α = 0` (treating interference as noise, vanishing as `Q → ∞`) and
     `α = 1` (naive pre-subtraction, becoming strictly negative whenever `P < N` and
     `Q > P (P + N) / (N - P)`).
4. **Bergmans '74 Scalar Gaussian Broadcast Superposition vs. Time-Sharing (`Section 4`):**
   - Unconditional proof via weighted AM–GM and the mean-value theorem that for all `P > 0`,
     `0 < N₁ < N₂`, and every interior time-sharing weight `λ ∈ (0, 1)`, superposition coding
     strictly dominates time-sharing (`bergmans74_superposition_beats_timesharing`).
5. **Exact Rational and Algebraic Witnesses (`Section 5`):**
   - Exact `Q`-invariant integer-bit witnesses (`P = 3, N = 1 → 1 bit`; `P = 15, N = 1 → 2 bits`),
     the low-SNR negative-`α = 1` separation witness (`P = 1, N = 2, Q = 100`:
     `R(1) < 0 < R(0) < R(1/3) = (1/2) log₂(3/2)`), and exact rational Bergmans witnesses.

## References
- M. H. M. Costa (1983), *Writing on dirty paper*, *IEEE Trans. Inform. Theory* 29(3):439–441,
  `doi:10.1109/TIT.1983.1056659`.
- P. P. Bergmans (1974), *A simple converse for broadcast channels with additive white Gaussian
  noise*, *IEEE Trans. Inform. Theory* 20(2):279–280, `doi:10.1109/TIT.1974.1055184`.
- A. El Gamal and Y.-H. Kim (2011), *Network Information Theory*, Cambridge University Press,
  `doi:10.1017/CBO9781139030687`.
-/

set_option autoImplicit false

namespace PNP.Costa83DirtyPaperGaussianCore

/-! ## Section 1: Gaussian Differential Entropy, KL Divergence, and AWGN Capacity -/

section GaussianEntropyCalculus

/-- Differential entropy `(1 / 2) log₂(2 π e v)` (in bits) of a zero-mean 1D Gaussian with
variance `v > 0`. -/
noncomputable def gaussDiffEntropy (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * v)

/-- Differential entropy `(1 / 2) log₂((2 π e)² d)` (in bits) of a 2D Gaussian with covariance
determinant `d > 0`. -/
noncomputable def gaussDiffEntropy2 (d : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ((2 * Real.pi * Real.exp 1) ^ 2 * d)

/-- Base-2 Kullback–Leibler divergence `D_KL(N(0, v₁) || N(0, v₂))` between two centered 1D
Gaussians of positive variances `v₁, v₂`. -/
noncomputable def gaussKL (v₁ v₂ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) * (v₁ / v₂ - 1 - Real.log (v₁ / v₂))

/-- Interference-free AWGN channel capacity `C_AWGN(P, N) = (1 / 2) log₂(1 + P / N)`. -/
noncomputable def awgnCapacity (P N : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + P / N)

/-- The Gaussian entropy constant `2 π e` is strictly positive. -/
theorem two_pi_exp_pos : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by
  positivity

/-- Nonnegativity of Gaussian KL divergence: `0 ≤ D_KL(N(0, v₁) || N(0, v₂))` for `v₁, v₂ > 0`. -/
theorem gaussKL_nonneg {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 ≤ gaussKL v₁ v₂ := by
  unfold gaussKL
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hratio : 0 < v₁ / v₂ := div_pos hv₁ hv₂
  have hlog : Real.log (v₁ / v₂) ≤ v₁ / v₂ - 1 := by
    have h := Real.add_one_le_exp (Real.log (v₁ / v₂))
    rw [Real.exp_log hratio] at h
    linarith
  exact mul_nonneg (by positivity) (by linarith)

/-- Strict positivity of Gaussian KL divergence: `D_KL(N(0, v₁) || N(0, v₂)) = 0 ↔ v₁ = v₂`. -/
theorem gaussKL_eq_zero_iff {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    gaussKL v₁ v₂ = 0 ↔ v₁ = v₂ := by
  unfold gaussKL
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : (1 / (2 * Real.log 2)) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hc]
  constructor
  · intro h
    by_contra hne
    have hratio : 0 < v₁ / v₂ := div_pos hv₁ hv₂
    have hne1 : v₁ / v₂ ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hv₂.ne').mp h1)
    have hlogne : Real.log (v₁ / v₂) ≠ 0 := by
      intro h0
      have := congrArg Real.exp h0
      rw [Real.exp_log hratio, Real.exp_zero] at this
      exact hne1 this
    have hexp := Real.add_one_lt_exp hlogne
    rw [Real.exp_log hratio] at hexp
    linarith
  · intro heq
    subst heq
    rw [div_self hv₁.ne', Real.log_one]
    ring

/-- **Exact Gaussian Entropy Power Identity (`gauss_epi_exact`):**
For independent Gaussians of variances `v₁, v₂ > 0`, `2^(2 h(X + Z)) = 2^(2 h(X)) + 2^(2 h(Z))`. -/
theorem gauss_epi_exact {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (2 : ℝ) ^ (2 * gaussDiffEntropy (v₁ + v₂)) =
      (2 : ℝ) ^ (2 * gaussDiffEntropy v₁) + (2 : ℝ) ^ (2 * gaussDiffEntropy v₂) := by
  have hc := two_pi_exp_pos
  have hpow : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (2 * gaussDiffEntropy v) = 2 * Real.pi * Real.exp 1 * v := by
    intro v hv
    unfold gaussDiffEntropy
    have hmul : 2 * ((1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * v)) =
        Real.logb 2 (2 * Real.pi * Real.exp 1 * v) := by ring
    rw [hmul, Real.rpow_logb zero_lt_two (by norm_num) (mul_pos hc hv)]
  rw [hpow (v₁ + v₂) (add_pos hv₁ hv₂), hpow v₁ hv₁, hpow v₂ hv₂]
  ring

/-- Mutual information of a 2D jointly Gaussian pair with marginal variances `v₁, v₂ > 0` and
covariance determinant `d > 0` equals `(1 / 2) log₂(v₁ v₂ / d)`. -/
theorem gaussMutualInfo_eq_logb_det {v₁ v₂ d : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hd : 0 < d) :
    gaussDiffEntropy v₁ + gaussDiffEntropy v₂ - gaussDiffEntropy2 d =
      (1 / 2 : ℝ) * Real.logb 2 (v₁ * v₂ / d) := by
  unfold gaussDiffEntropy gaussDiffEntropy2
  have hc := two_pi_exp_pos
  have h1 : Real.logb 2 (2 * Real.pi * Real.exp 1 * v₁) =
      Real.logb 2 (2 * Real.pi * Real.exp 1) + Real.logb 2 v₁ :=
    Real.logb_mul hc.ne' hv₁.ne'
  have h2 : Real.logb 2 (2 * Real.pi * Real.exp 1 * v₂) =
      Real.logb 2 (2 * Real.pi * Real.exp 1) + Real.logb 2 v₂ :=
    Real.logb_mul hc.ne' hv₂.ne'
  have h3 : Real.logb 2 ((2 * Real.pi * Real.exp 1) ^ 2 * d) =
      2 * Real.logb 2 (2 * Real.pi * Real.exp 1) + Real.logb 2 d := by
    rw [Real.logb_mul (pow_pos hc 2).ne' hd.ne', Real.logb_pow]
    push_cast; ring
  have h4 : Real.logb 2 (v₁ * v₂ / d) = Real.logb 2 v₁ + Real.logb 2 v₂ - Real.logb 2 d := by
    rw [Real.logb_div (mul_pos hv₁ hv₂).ne' hd.ne', Real.logb_mul hv₁.ne' hv₂.ne']
  rw [h1, h2, h3, h4]
  ring

/-- AWGN capacity equals the Gaussian differential-entropy difference `h(X + Z) - h(Z)`. -/
theorem awgnCapacity_eq_diffEntropy {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    awgnCapacity P N = gaussDiffEntropy (P + N) - gaussDiffEntropy N := by
  unfold awgnCapacity gaussDiffEntropy
  have hc := two_pi_exp_pos
  have hPN : 0 < P + N := by linarith
  rw [Real.logb_mul hc.ne' hPN.ne', Real.logb_mul hc.ne' hN.ne']
  have hfrac : 1 + P / N = (P + N) / N := by field_simp [hN.ne']; ring
  rw [hfrac, Real.logb_div hPN.ne' hN.ne']
  ring

/-- AWGN capacity is nonnegative for `P ≥ 0, N > 0`. -/
theorem awgnCapacity_nonneg {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N) :
    0 ≤ awgnCapacity P N := by
  unfold awgnCapacity
  have hge1 : 1 ≤ 1 + P / N := by
    have : 0 ≤ P / N := div_nonneg hP hN.le
    linarith
  exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two hge1)

/-- AWGN capacity is strictly positive for `P > 0, N > 0`. -/
theorem awgnCapacity_pos {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    0 < awgnCapacity P N := by
  unfold awgnCapacity
  have hgt1 : 1 < 1 + P / N := by
    have : 0 < P / N := div_pos hP hN
    linarith
  exact mul_pos (by norm_num) (Real.logb_pos one_lt_two hgt1)

end GaussianEntropyCalculus

/-! ## Section 2: Costa '83 Dirty Paper Coding and Complete Interference Cancellation -/

section CostaDirtyPaper

/-- Variance `Var(U) = P + α² Q` of the Costa auxiliary variable `U = X + α S`. -/
def costaVarU (P Q α : ℝ) : ℝ := P + α ^ 2 * Q

/-- Variance `Var(Y) = P + Q + N` of the channel output `Y = X + S + Z`. -/
def costaVarY (P Q N : ℝ) : ℝ := P + Q + N

/-- Covariance `Cov(U, S) = α Q` between `U = X + α S` and `S`. -/
def costaCovUS (Q α : ℝ) : ℝ := α * Q

/-- Covariance `Cov(U, Y) = P + α Q` between `U = X + α S` and `Y = X + S + Z`. -/
def costaCovUY (P Q α : ℝ) : ℝ := P + α * Q

/-- `2 × 2` covariance determinant `det Σ_{US} = Var(U) Var(S) - Cov(U, S)²`. -/
def costaDetUS (P Q α : ℝ) : ℝ := costaVarU P Q α * Q - (costaCovUS Q α) ^ 2

/-- `2 × 2` covariance determinant `det Σ_{UY} = Var(U) Var(Y) - Cov(U, Y)²`. -/
def costaDetUY (P Q N α : ℝ) : ℝ := costaVarU P Q α * costaVarY P Q N - (costaCovUY P Q α) ^ 2

/-- Expanded Costa denominator `D(α) = P Q (1 - α)² + N (P + α² Q)`. -/
def costaDenom (P Q N α : ℝ) : ℝ := P * Q * (1 - α) ^ 2 + N * (P + α ^ 2 * Q)

/-- Exact optimal Costa inflation parameter `α* = P / (P + N)`. -/
noncomputable def costaAlphaStar (P N : ℝ) : ℝ := P / (P + N)

/-- Mutual information `I(U; S) = (1 / 2) log₂((P + α² Q) / P)` for `U = X + α S`. -/
noncomputable def costaInfoUS (P Q α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ((P + α ^ 2 * Q) / P)

/-- Mutual information `I(U; Y) = (1 / 2) log₂((P + α² Q)(P + Q + N) / D(α))`. -/
noncomputable def costaInfoUY (P Q N α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ((P + α ^ 2 * Q) * (P + Q + N) / costaDenom P Q N α)

/-- Costa's Gel'fand–Pinsker achievable rate `R(α) = I(U; Y) - I(U; S)`. -/
noncomputable def costaRate (P Q N α : ℝ) : ℝ :=
  costaInfoUY P Q N α - costaInfoUS P Q α

/-- Exact covariance determinant identity `det Σ_{US} = P Q`. -/
theorem costaDetUS_eq (P Q α : ℝ) : costaDetUS P Q α = P * Q := by
  unfold costaDetUS costaVarU costaCovUS
  ring

/-- Exact covariance determinant identity `det Σ_{UY} = P Q (1 - α)² + N (P + α² Q)`. -/
theorem costaDetUY_eq (P Q N α : ℝ) : costaDetUY P Q N α = costaDenom P Q N α := by
  unfold costaDetUY costaVarU costaVarY costaCovUY costaDenom
  ring

/-- Positivity of `costaVarU`: `0 < P + α² Q` whenever `0 < P` and `0 ≤ Q`. -/
theorem costaVarU_pos {P Q : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (α : ℝ) :
    0 < costaVarU P Q α := by
  unfold costaVarU
  have : 0 ≤ α ^ 2 * Q := mul_nonneg (sq_nonneg α) hQ
  linarith

/-- Positivity of `costaDenom`: `D(α) > 0` for all `α ∈ ℝ` when `P > 0, Q ≥ 0, N > 0`. -/
theorem costaDenom_pos {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) (α : ℝ) :
    0 < costaDenom P Q N α := by
  unfold costaDenom
  have h1 : 0 ≤ P * Q * (1 - α) ^ 2 := mul_nonneg (mul_nonneg hP.le hQ) (sq_nonneg _)
  have h2 : 0 < N * (P + α ^ 2 * Q) := mul_pos hN (costaVarU_pos hP hQ α)
  linarith

/-- `costaInfoUS` agrees with the 2D Gaussian mutual information `h(U) + h(S) - h(U, S)`. -/
theorem costaInfoUS_eq_gaussMutualInfo {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (α : ℝ) :
    costaInfoUS P Q α =
      gaussDiffEntropy (costaVarU P Q α) + gaussDiffEntropy Q -
        gaussDiffEntropy2 (costaDetUS P Q α) := by
  rw [costaDetUS_eq,
    gaussMutualInfo_eq_logb_det (costaVarU_pos hP hQ.le α) hQ (mul_pos hP hQ)]
  unfold costaInfoUS costaVarU
  have hfrac : (P + α ^ 2 * Q) * Q / (P * Q) = (P + α ^ 2 * Q) / P := by
    field_simp [hP.ne', hQ.ne']
  rw [hfrac]

/-- `costaInfoUY` agrees with the 2D Gaussian mutual information `h(U) + h(Y) - h(U, Y)`. -/
theorem costaInfoUY_eq_gaussMutualInfo {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) (α : ℝ) :
    costaInfoUY P Q N α =
      gaussDiffEntropy (costaVarU P Q α) + gaussDiffEntropy (costaVarY P Q N) -
        gaussDiffEntropy2 (costaDetUY P Q N α) := by
  rw [costaDetUY_eq,
    gaussMutualInfo_eq_logb_det (costaVarU_pos hP hQ α) (by unfold costaVarY; linarith)
      (costaDenom_pos hP hQ hN α)]
  rfl

/-- **Exact Closed-Form Rate Cancellation (`costaRate_eq_closed_form`):**
In `R(α) = I(U; Y) - I(U; S)`, the factor `P + α² Q` cancels identically, leaving
`R(α) = (1 / 2) log₂(P (P + Q + N) / D(α))`. -/
theorem costaRate_eq_closed_form {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) (α : ℝ) :
    costaRate P Q N α = (1 / 2 : ℝ) * Real.logb 2 (P * (P + Q + N) / costaDenom P Q N α) := by
  unfold costaRate costaInfoUY costaInfoUS
  have hU : 0 < P + α ^ 2 * Q := costaVarU_pos hP hQ α
  have hY : 0 < P + Q + N := by linarith
  have hD : 0 < costaDenom P Q N α := costaDenom_pos hP hQ hN α
  have hdiv1 : Real.logb 2 ((P + α ^ 2 * Q) * (P + Q + N) / costaDenom P Q N α) =
      Real.logb 2 (P + α ^ 2 * Q) + Real.logb 2 (P + Q + N) -
        Real.logb 2 (costaDenom P Q N α) := by
    rw [Real.logb_div (mul_pos hU hY).ne' hD.ne', Real.logb_mul hU.ne' hY.ne']
  have hdiv2 : Real.logb 2 ((P + α ^ 2 * Q) / P) =
      Real.logb 2 (P + α ^ 2 * Q) - Real.logb 2 P :=
    Real.logb_div hU.ne' hP.ne'
  have hdiv3 : Real.logb 2 (P * (P + Q + N) / costaDenom P Q N α) =
      Real.logb 2 P + Real.logb 2 (P + Q + N) - Real.logb 2 (costaDenom P Q N α) := by
    rw [Real.logb_div (mul_pos hP hY).ne' hD.ne', Real.logb_mul hP.ne' hY.ne']
  rw [hdiv1, hdiv2, hdiv3]
  ring

/-- **Exact Completing-the-Square Identity (`costaDenom_eq_complete_square`):**
For `P + N ≠ 0`, `D(α) = P N (P + Q + N) / (P + N) + Q (P + N) (α - P / (P + N))²`. -/
theorem costaDenom_eq_complete_square {P Q N : ℝ} (hPN : P + N ≠ 0) (α : ℝ) :
    costaDenom P Q N α =
      P * N * (P + Q + N) / (P + N) + Q * (P + N) * (α - costaAlphaStar P N) ^ 2 := by
  unfold costaDenom costaAlphaStar
  field_simp [hPN]
  ring

/-- Exact derivative of Costa's denominator: `dD/dα = 2 Q (P + N) (α - α*)`. -/
theorem costaDenom_hasDerivAt {P Q N : ℝ} (hPN : P + N ≠ 0) (α : ℝ) :
    HasDerivAt (costaDenom P Q N) (2 * Q * (P + N) * (α - costaAlphaStar P N)) α := by
  have hfun : costaDenom P Q N = fun t =>
      P * N * (P + Q + N) / (P + N) + Q * (P + N) * (t - costaAlphaStar P N) ^ 2 := by
    funext t
    exact costaDenom_eq_complete_square hPN t
  rw [hfun]
  have hsub : HasDerivAt (fun t : ℝ => t - costaAlphaStar P N) 1 α :=
    (hasDerivAt_id α).sub_const (costaAlphaStar P N)
  have hsq : HasDerivAt (fun t : ℝ => (t - costaAlphaStar P N) ^ 2)
      (2 * (α - costaAlphaStar P N) ^ (2 - 1) * 1) α := hsub.pow 2
  have hmul := hsq.const_mul (Q * (P + N))
  have hadd := hmul.const_add (P * N * (P + Q + N) / (P + N))
  convert hadd using 1
  ring

/-- First-order stationarity characterization: for `Q > 0`, `dD/dα = 0` iff `α = α*`. -/
theorem costaDenom_deriv_eq_zero_iff {P Q N : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) (α : ℝ) :
    2 * Q * (P + N) * (α - costaAlphaStar P N) = 0 ↔ α = costaAlphaStar P N := by
  have hpos : 0 < 2 * Q * (P + N) := by positivity
  constructor
  · intro h
    have hsub : α - costaAlphaStar P N = 0 := (mul_eq_zero.mp h).resolve_left hpos.ne'
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- **Costa (1983) Dirty Paper Coding Exact `Q`-Invariance Theorem
(`costa_dirty_paper_exact_invariance`):**
At the optimal inflation parameter `α* = P / (P + N)`, the non-causal Gaussian interference `S`
of arbitrary power `Q ≥ 0` is completely cancelled:
`R(α*) = (1 / 2) log₂(1 + P / N) = C_AWGN(P, N)`. -/
theorem costa_dirty_paper_exact_invariance {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) :
    costaRate P Q N (costaAlphaStar P N) = awgnCapacity P N := by
  have hPN : P + N ≠ 0 := by linarith
  have hY : P + Q + N ≠ 0 := by linarith
  rw [costaRate_eq_closed_form hP hQ hN, costaDenom_eq_complete_square hPN]
  simp only [sub_self, sq, mul_zero, add_zero]
  unfold awgnCapacity
  have hfrac : P * (P + Q + N) / (P * N * (P + Q + N) / (P + N)) = 1 + P / N := by
    field_simp [hP.ne', hN.ne', hPN, hY]
    ring
  rw [hfrac]

/-- **Global Optimality of `α* = P / (P + N)` (`costaRate_le_awgnCapacity`):**
For every real inflation parameter `α ∈ ℝ`, `R(α) ≤ (1 / 2) log₂(1 + P / N)`. -/
theorem costaRate_le_awgnCapacity {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) (α : ℝ) :
    costaRate P Q N α ≤ awgnCapacity P N := by
  have hPN : 0 < P + N := by linarith
  have hY : 0 < P + Q + N := by linarith
  rw [costaRate_eq_closed_form hP hQ hN, ← costa_dirty_paper_exact_invariance hP hQ hN,
    costaRate_eq_closed_form hP hQ hN]
  have hDstar_pos : 0 < costaDenom P Q N (costaAlphaStar P N) := costaDenom_pos hP hQ hN _
  have hD_ge : costaDenom P Q N (costaAlphaStar P N) ≤ costaDenom P Q N α := by
    rw [costaDenom_eq_complete_square hPN.ne' (costaAlphaStar P N),
      costaDenom_eq_complete_square hPN.ne' α]
    simp only [sub_self, sq, mul_zero, add_zero]
    have hnn : 0 ≤ Q * (P + N) * (α - costaAlphaStar P N) ^ 2 :=
      mul_nonneg (mul_nonneg hQ hPN.le) (sq_nonneg _)
    linarith
  have hratio_le : P * (P + Q + N) / costaDenom P Q N α ≤
      P * (P + Q + N) / costaDenom P Q N (costaAlphaStar P N) :=
    div_le_div_of_nonneg_left (mul_pos hP hY).le hDstar_pos hD_ge
  have hratio_pos : 0 < P * (P + Q + N) / costaDenom P Q N α :=
    div_pos (mul_pos hP hY) (costaDenom_pos hP hQ hN α)
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hratio_pos hratio_le)
    (by norm_num)

/-- **Strict Uniqueness of `α*` (`costaRate_lt_awgnCapacity_of_ne`):**
Whenever `Q > 0` and `α ≠ P / (P + N)`, the achievable rate is strictly below `C_AWGN(P, N)`. -/
theorem costaRate_lt_awgnCapacity_of_ne {P Q N : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N)
    {α : ℝ} (hne : α ≠ costaAlphaStar P N) :
    costaRate P Q N α < awgnCapacity P N := by
  have hPN : 0 < P + N := by linarith
  have hY : 0 < P + Q + N := by linarith
  rw [costaRate_eq_closed_form hP hQ.le hN, ← costa_dirty_paper_exact_invariance hP hQ.le hN,
    costaRate_eq_closed_form hP hQ.le hN]
  have hDstar_pos : 0 < costaDenom P Q N (costaAlphaStar P N) := costaDenom_pos hP hQ.le hN _
  have hD_gt : costaDenom P Q N (costaAlphaStar P N) < costaDenom P Q N α := by
    rw [costaDenom_eq_complete_square hPN.ne' (costaAlphaStar P N),
      costaDenom_eq_complete_square hPN.ne' α]
    simp only [sub_self, sq, mul_zero, add_zero]
    have hsq : 0 < (α - costaAlphaStar P N) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos : 0 < Q * (P + N) * (α - costaAlphaStar P N) ^ 2 :=
      mul_pos (mul_pos hQ hPN) hsq
    linarith
  have hratio_lt : P * (P + Q + N) / costaDenom P Q N α <
      P * (P + Q + N) / costaDenom P Q N (costaAlphaStar P N) :=
    div_lt_div_of_pos_left (mul_pos hP hY) hDstar_pos hD_gt
  have hratio_pos : 0 < P * (P + Q + N) / costaDenom P Q N α :=
    div_pos (mul_pos hP hY) (costaDenom_pos hP hQ.le hN α)
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two hratio_pos hratio_lt) (by norm_num)

/-- **Genie-Aided / Correlated-Input Converse (`costa_correlated_input_converse`):**
Even if `X` (variance `vX ≤ P`) is allowed to correlate with `S` (covariance `ρ` satisfying
Cauchy–Schwarz `ρ² ≤ vX * Q`) AND the receiver is given `S` as genie side information, the
conditional mutual information `I(X; Y | S) = (1 / 2) log₂(1 + (vX - ρ² / Q) / N)` cannot exceed
the interference-free capacity `C_AWGN(P, N)`. -/
theorem costa_correlated_input_converse {P Q N vX ρ : ℝ}
    (hQ : 0 < Q) (hN : 0 < N) (hvXP : vX ≤ P)
    (hcs : ρ ^ 2 ≤ vX * Q) :
    awgnCapacity (vX - ρ ^ 2 / Q) N ≤ awgnCapacity P N := by
  unfold awgnCapacity
  have hcond_nn : 0 ≤ vX - ρ ^ 2 / Q := by
    have : ρ ^ 2 / Q ≤ vX := (div_le_iff₀ hQ).mpr hcs
    linarith
  have hcond_le : vX - ρ ^ 2 / Q ≤ P := by
    have : 0 ≤ ρ ^ 2 / Q := div_nonneg (sq_nonneg ρ) hQ.le
    linarith
  have hpos : 0 < 1 + (vX - ρ ^ 2 / Q) / N := by
    have : 0 ≤ (vX - ρ ^ 2 / Q) / N := div_nonneg hcond_nn hN.le
    linarith
  have hle : 1 + (vX - ρ ^ 2 / Q) / N ≤ 1 + P / N := by
    have : (vX - ρ ^ 2 / Q) / N ≤ P / N := div_le_div_of_nonneg_right hcond_le hN.le
    linarith
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hpos hle) (by norm_num)

end CostaDirtyPaper

/-! ## Section 3: Wiener MMSE Interpretation and Suboptimal `α = 0` / `α = 1` Regimes -/

section WienerMMSEAndSuboptimalRegimes

/-- Scalar linear MSE `E[(X - α (X + Z))²] = (1 - α)² P + α² N` for independent `X ~ N(0, P)`
and `Z ~ N(0, N)`. -/
def wienerMSE (P N α : ℝ) : ℝ := (1 - α) ^ 2 * P + α ^ 2 * N

/-- Exact completing-the-square identity for the scalar Wiener MSE, proving `α* = P / (P + N)`
is the exact MMSE estimator coefficient with minimum MSE `P N / (P + N)`. -/
theorem wienerMSE_eq_complete_square {P N : ℝ} (hPN : P + N ≠ 0) (α : ℝ) :
    wienerMSE P N α = P * N / (P + N) + (P + N) * (α - costaAlphaStar P N) ^ 2 := by
  unfold wienerMSE costaAlphaStar
  field_simp [hPN]
  ring

/-- Global optimality of `α* = P / (P + N)` for scalar Wiener MMSE estimation. -/
theorem wienerMSE_ge_opt {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (α : ℝ) :
    wienerMSE P N (costaAlphaStar P N) ≤ wienerMSE P N α := by
  have hPN : 0 < P + N := by linarith
  rw [wienerMSE_eq_complete_square hPN.ne' (costaAlphaStar P N),
    wienerMSE_eq_complete_square hPN.ne' α]
  simp only [sub_self, sq, mul_zero, add_zero]
  have hnn : 0 ≤ (P + N) * (α - costaAlphaStar P N) ^ 2 := mul_nonneg hPN.le (sq_nonneg _)
  linarith

/-- **MMSE–Capacity Identity (`costa_mmse_capacity_identity`):**
`(1 / 2) log₂(P / MMSE(α*)) = (1 / 2) log₂(1 + P / N) = C_AWGN(P, N)`. -/
theorem costa_mmse_capacity_identity {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    (1 / 2 : ℝ) * Real.logb 2 (P / wienerMSE P N (costaAlphaStar P N)) = awgnCapacity P N := by
  have hPN : P + N ≠ 0 := by linarith
  rw [wienerMSE_eq_complete_square hPN]
  simp only [sub_self, sq, mul_zero, add_zero]
  unfold awgnCapacity
  have hfrac : P / (P * N / (P + N)) = 1 + P / N := by
    field_simp [hP.ne', hN.ne', hPN]
    ring
  rw [hfrac]

/-- Exact rate at `α = 0` (treating interference `S` as noise): `R(0) = C_AWGN(P, Q + N)`. -/
theorem costaRate_zero {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) :
    costaRate P Q N 0 = awgnCapacity P (Q + N) := by
  rw [costaRate_eq_closed_form hP hQ hN]
  unfold costaDenom awgnCapacity
  have hQN : Q + N ≠ 0 := by linarith
  have hfrac : P * (P + Q + N) / (P * Q * (1 - 0) ^ 2 + N * (P + 0 ^ 2 * Q)) =
      1 + P / (Q + N) := by
    field_simp [hP.ne', hQN]
    ring
  rw [hfrac]

/-- Treating interference as noise (`α = 0`) is strictly suboptimal whenever `Q > 0`. -/
theorem costaRate_zero_lt_opt {P Q N : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hN : 0 < N) :
    costaRate P Q N 0 < awgnCapacity P N :=
  costaRate_lt_awgnCapacity_of_ne hP hQ hN (by
    unfold costaAlphaStar
    exact (div_pos hP (by linarith : 0 < P + N)).ne)

/-- For any target `ε > 0`, `R(0)` vanishes below `ε` for sufficiently large interference power `Q`,
whereas `R(α*) = C_AWGN(P, N)` remains unchanged. -/
theorem costaRate_zero_vanishes {P N ε : ℝ} (hP : 0 < P) (hN : 0 < N) (hε : 0 < ε) :
    ∃ Q : ℝ, 0 < Q ∧ costaRate P Q N 0 < ε ∧
      costaRate P Q N (costaAlphaStar P N) = awgnCapacity P N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Q := P / (2 * ε * Real.log 2) + 1
  have hQ : 0 < Q := by positivity
  refine ⟨Q, hQ, ?_, costa_dirty_paper_exact_invariance hP hQ.le hN⟩
  rw [costaRate_zero hP hQ.le hN]
  unfold awgnCapacity
  have hQN : 0 < Q + N := by linarith
  have hln : Real.log (1 + P / (Q + N)) ≤ P / (Q + N) := by
    have h := Real.add_one_le_exp (Real.log (1 + P / (Q + N)))
    have hpos : 0 < 1 + P / (Q + N) := by positivity
    rw [Real.exp_log hpos] at h
    linarith
  have hlogb : Real.logb 2 (1 + P / (Q + N)) ≤ (P / (Q + N)) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hln hlog2.le
  have hQgt : P / (2 * ε * Real.log 2) < Q + N := by
    dsimp only [Q]; linarith
  have hlt : (P / (Q + N)) / Real.log 2 < 2 * ε := by
    rw [div_lt_iff₀ hlog2, div_lt_iff₀ hQN]
    have h1 : P < (Q + N) * (2 * ε * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hQgt
    linarith
  linarith

/-- Exact closed form at `α = 1` (naive full pre-subtraction `U = X + S`). -/
theorem costaRate_one {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) :
    costaRate P Q N 1 = (1 / 2 : ℝ) * Real.logb 2 (P * (P + Q + N) / (N * (P + Q))) := by
  rw [costaRate_eq_closed_form hP hQ hN]
  unfold costaDenom
  ring_nf

/-- **Negative-Rate Trap for Naive Pre-Subtraction (`costaRate_one_neg_iff`):**
At `α = 1`, `R(1) < 0` if and only if `P (P + Q + N) < N (P + Q)`. In particular, in any
low-SNR regime `P < N`, sufficiently strong interference `Q > P (P + N) / (N - P)` drives `R(1)`
strictly negative while `R(α*) = C_AWGN(P, N) > 0`. -/
theorem costaRate_one_neg_iff {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N) :
    costaRate P Q N 1 < 0 ↔ P * (P + Q + N) < N * (P + Q) := by
  rw [costaRate_one hP hQ hN]
  have hnum : 0 < P * (P + Q + N) := mul_pos hP (by linarith)
  have hden : 0 < N * (P + Q) := mul_pos hN (by linarith)
  have hratio : 0 < P * (P + Q + N) / (N * (P + Q)) := div_pos hnum hden
  constructor
  · intro hlt
    have hlog : Real.logb 2 (P * (P + Q + N) / (N * (P + Q))) < 0 := by linarith
    have hlt1 : P * (P + Q + N) / (N * (P + Q)) < 1 := by
      by_contra hge
      push Not at hge
      have := Real.logb_nonneg one_lt_two hge
      linarith
    exact (div_lt_one hden).mp hlt1
  · intro hlt
    have hlt1 : P * (P + Q + N) / (N * (P + Q)) < 1 := (div_lt_one hden).mpr hlt
    have hlog : Real.logb 2 (P * (P + Q + N) / (N * (P + Q))) < 0 :=
      Real.logb_neg one_lt_two hratio hlt1
    linarith

/-- Explicit low-SNR threshold forcing `R(1) < 0`: if `P < N` and `P (P + N) / (N - P) < Q`, then
`costaRate P Q N 1 < 0`. -/
theorem costaRate_one_neg_of_low_snr {P Q N : ℝ} (hP : 0 < P) (hQ : 0 ≤ Q) (hN : 0 < N)
    (hlow : P < N) (hQbig : P * (P + N) / (N - P) < Q) :
    costaRate P Q N 1 < 0 := by
  rw [costaRate_one_neg_iff hP hQ hN]
  have hsub : 0 < N - P := by linarith
  have hmul : P * (P + N) < Q * (N - P) := (div_lt_iff₀ hsub).mp hQbig
  nlinarith

end WienerMMSEAndSuboptimalRegimes

/-! ## Section 4: Bergmans '74 Scalar Gaussian Broadcast Superposition vs. Time-Sharing -/

section Bergmans74GaussianBroadcast

/-- Receiver-1 superposition rate `R₁(β) = (1 / 2) log₂(1 + β P / N₁)` for power split `β`. -/
noncomputable def gaussBCRate1 (P N₁ β : ℝ) : ℝ := awgnCapacity (β * P) N₁

/-- Receiver-2 superposition rate `R₂(β) = (1 / 2) log₂(1 + (1 - β) P / (β P + N₂))` treating
receiver 1's signal as noise. -/
noncomputable def gaussBCRate2 (P N₂ β : ℝ) : ℝ := awgnCapacity ((1 - β) * P) (β * P + N₂)

-- Auxiliary function `g(x) = x^(1 - λ) (P + x)^λ - x` controlling the Gaussian broadcast gain.
private noncomputable def bergmansGainFn (P lam x : ℝ) : ℝ :=
  x ^ (1 - lam) * (P + x) ^ lam - x

/-- Derivative of `bergmansGainFn` on `x > 0` is strictly positive for `P > 0` and `λ ∈ (0, 1)`. -/
private lemma bergmansGainFn_deriv_pos {P lam x : ℝ} (hP : 0 < P)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hx : 0 < x) :
    HasDerivAt (bergmansGainFn P lam)
      ((1 - lam) * ((P + x) / x) ^ lam + lam * (x / (P + x)) ^ (1 - lam) - 1) x ∧
    0 < (1 - lam) * ((P + x) / x) ^ lam + lam * (x / (P + x)) ^ (1 - lam) - 1 := by
  have hPx : 0 < P + x := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - lam)) ((1 - lam) * x ^ (1 - lam - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ => (P + t) ^ lam) (lam * (P + x) ^ (lam - 1)) x := by
    have hadd : HasDerivAt (fun t : ℝ => P + t) 1 x := (hasDerivAt_id x).const_add P
    have hpow := hadd.rpow_const (p := lam) (Or.inl hPx.ne')
    simpa [mul_one] using hpow
  have hprod := (h1.mul h2).sub (hasDerivAt_id x)
  have hderiv_eq :
      (1 - lam) * x ^ (1 - lam - 1) * (P + x) ^ lam +
        x ^ (1 - lam) * (lam * (P + x) ^ (lam - 1)) - 1 =
      (1 - lam) * ((P + x) / x) ^ lam + lam * (x / (P + x)) ^ (1 - lam) - 1 := by
    have ha : x ^ (1 - lam - 1) * (P + x) ^ lam = ((P + x) / x) ^ lam := by
      have hexp : 1 - lam - 1 = -lam := by ring
      rw [hexp, Real.rpow_neg hx.le, Real.div_rpow hPx.le hx.le]
      ring
    have hb : x ^ (1 - lam) * (P + x) ^ (lam - 1) = (x / (P + x)) ^ (1 - lam) := by
      have hexp : lam - 1 = -(1 - lam) := by ring
      rw [hexp, Real.rpow_neg hPx.le, Real.div_rpow hx.le hPx.le]
      ring
    have hre : x ^ (1 - lam) * (lam * (P + x) ^ (lam - 1)) =
        lam * (x ^ (1 - lam) * (P + x) ^ (lam - 1)) := by ring
    have hre2 : (1 - lam) * x ^ (1 - lam - 1) * (P + x) ^ lam =
        (1 - lam) * (x ^ (1 - lam - 1) * (P + x) ^ lam) := by ring
    rw [hre2, hre, ha, hb]
  refine ⟨by rw [← hderiv_eq]; exact hprod, ?_⟩
  -- Elementary strict weighted AM-GM via exp(a) > 1 + a for a ≠ 0
  set t := (P + x) / x
  have ht1 : 1 < t := by
    dsimp only [t]
    rw [one_lt_div hx]
    linarith
  have ht0 : 0 < t := by linarith
  set u := Real.log t
  have hu : 0 < u := Real.log_pos ht1
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have he1 : 1 + lam * u < Real.exp (lam * u) := by
    have h := Real.add_one_lt_exp (mul_pos hlam0 hu).ne'
    linarith
  have he2 : 1 - (1 - lam) * u < Real.exp (-(1 - lam) * u) := by
    have hne : -(1 - lam) * u ≠ 0 := by
      have := mul_pos h1lam hu; linarith
    have h := Real.add_one_lt_exp hne
    linarith
  have hcomb : 1 < (1 - lam) * Real.exp (lam * u) + lam * Real.exp (-(1 - lam) * u) := by
    have hm1 := mul_lt_mul_of_pos_left he1 h1lam
    have hm2 := mul_lt_mul_of_pos_left he2 hlam0
    linarith
  have hpow1 : Real.exp (lam * u) = t ^ lam := by
    rw [Real.rpow_def_of_pos ht0, mul_comm]
  have hpow2 : Real.exp (-(1 - lam) * u) = (x / (P + x)) ^ (1 - lam) := by
    have hinv : x / (P + x) = t⁻¹ := by dsimp only [t]; field_simp [hx.ne', hPx.ne']
    rw [hinv, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, Real.rpow_def_of_pos ht0, mul_comm]
  rw [hpow1, hpow2] at hcomb
  linarith

/-- **Bergmans (1974) Gaussian Broadcast Superposition Strict Dominance
(`bergmans74_superposition_beats_timesharing`):**
For any transmit power `P > 0`, degraded noise variances `0 < N₁ < N₂`, and interior time-sharing
parameter `λ ∈ (0, 1)`, there exists a superposition power split `β ∈ (0, 1)` matching the weak
receiver's time-sharing rate `R₂(β) = (1 - λ) C_AWGN(P, N₂)` while strictly exceeding the strong
receiver's time-sharing rate `R₁(β) > λ C_AWGN(P, N₁)`. -/
theorem bergmans74_superposition_beats_timesharing {P N₁ N₂ lam : ℝ}
    (hP : 0 < P) (hN₁ : 0 < N₁) (hN12 : N₁ < N₂) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      gaussBCRate2 P N₂ β = (1 - lam) * awgnCapacity P N₂ ∧
      lam * awgnCapacity P N₁ < gaussBCRate1 P N₁ β := by
  have hN₂ : 0 < N₂ := by linarith
  have hPN₁ : 0 < P + N₁ := by linarith
  have hPN₂ : 0 < P + N₂ := by linarith
  let β : ℝ := (N₂ ^ (1 - lam) * (P + N₂) ^ lam - N₂) / P
  -- Step 1: 0 < β < 1 because N₂ < N₂^(1-λ) (P + N₂)^λ < P + N₂
  have hgm_gt : N₂ < N₂ ^ (1 - lam) * (P + N₂) ^ lam := by
    have hlt : N₂ ^ lam < (P + N₂) ^ lam := Real.rpow_lt_rpow hN₂.le (by linarith) hlam0
    have hmul := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hN₂ (1 - lam))
    rw [← Real.rpow_add hN₂, sub_add_cancel, Real.rpow_one] at hmul
    exact hmul
  have hgm_lt : N₂ ^ (1 - lam) * (P + N₂) ^ lam < P + N₂ := by
    have hlt : N₂ ^ (1 - lam) < (P + N₂) ^ (1 - lam) :=
      Real.rpow_lt_rpow hN₂.le (by linarith) (sub_pos.mpr hlam1)
    have hmul := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hPN₂ lam)
    rw [← Real.rpow_add hPN₂, sub_add_cancel, Real.rpow_one] at hmul
    exact hmul
  have hβ0 : 0 < β := div_pos (by linarith) hP
  have hβ1 : β < 1 := (div_lt_one hP).mpr (by linarith)
  have hβP : β * P + N₂ = N₂ ^ (1 - lam) * (P + N₂) ^ lam := by
    dsimp only [β]; field_simp [hP.ne']; ring
  -- Step 2: R₂(β) = (1 - λ) C_AWGN(P, N₂)
  have hR2 : gaussBCRate2 P N₂ β = (1 - lam) * awgnCapacity P N₂ := by
    unfold gaussBCRate2 awgnCapacity
    have hden_pos : 0 < β * P + N₂ := by rw [hβP]; positivity
    have h1 : 1 + (1 - β) * P / (β * P + N₂) = (P + N₂) / (β * P + N₂) := by
      field_simp [hden_pos.ne']; ring
    have h2 : (P + N₂) / (β * P + N₂) = ((P + N₂) / N₂) ^ (1 - lam) := by
      rw [hβP, Real.div_rpow hPN₂.le hN₂.le]
      have hsplit : (P + N₂) ^ (1 - lam) * (P + N₂) ^ lam = P + N₂ := by
        rw [← Real.rpow_add hPN₂, sub_add_cancel, Real.rpow_one]
      have hne1 : N₂ ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hN₂ _).ne'
      have hne2 : (P + N₂) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hPN₂ _).ne'
      rw [div_eq_div_iff (mul_ne_zero hne1 hne2) hne1]
      calc (P + N₂) * N₂ ^ (1 - lam)
          = ((P + N₂) ^ (1 - lam) * (P + N₂) ^ lam) * N₂ ^ (1 - lam) := by rw [hsplit]
        _ = (P + N₂) ^ (1 - lam) * (N₂ ^ (1 - lam) * (P + N₂) ^ lam) := by ring
    have h3 : 1 + P / N₂ = (P + N₂) / N₂ := by field_simp [hN₂.ne']; ring
    rw [h1, h2, h3, Real.logb_rpow_eq_mul_logb_of_pos (div_pos hPN₂ hN₂)]
    ring
  -- Step 3: Strict monotonicity of bergmansGainFn on (0, ∞) via MVT gives R₁(β) > λ C_AWGN(P, N₁)
  have hgain_lt : bergmansGainFn P lam N₁ < bergmansGainFn P lam N₂ := by
    have hmono : StrictMonoOn (bergmansGainFn P lam) (Set.Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun x hx => (bergmansGainFn_deriv_pos hP hlam0 hlam1 hx).1.continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Ioi] at hx
          have hd := bergmansGainFn_deriv_pos hP hlam0 hlam1 hx
          rw [hd.1.deriv]
          exact hd.2)
    exact hmono hN₁ hN₂ hN12
  have hR1 : lam * awgnCapacity P N₁ < gaussBCRate1 P N₁ β := by
    unfold gaussBCRate1 awgnCapacity
    have hpow_lt : (1 + P / N₁) ^ lam < 1 + β * P / N₁ := by
      have h1 : 1 + P / N₁ = (P + N₁) / N₁ := by field_simp [hN₁.ne']; ring
      have h2 : 1 + β * P / N₁ = (β * P + N₁) / N₁ := by field_simp [hN₁.ne']; ring
      rw [h1, h2, Real.div_rpow hPN₁.le hN₁.le]
      have hnum_lt : N₁ ^ (1 - lam) * (P + N₁) ^ lam < β * P + N₁ := by
        unfold bergmansGainFn at hgain_lt
        have hβP' : β * P = N₂ ^ (1 - lam) * (P + N₂) ^ lam - N₂ := by
          dsimp only [β]; field_simp [hP.ne']
        linarith
      have hsplit : N₁ ^ (1 - lam) * N₁ ^ lam = N₁ := by
        rw [← Real.rpow_add hN₁, sub_add_cancel, Real.rpow_one]
      have hne1 : N₁ ^ lam ≠ 0 := (Real.rpow_pos_of_pos hN₁ _).ne'
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hN₁ lam) hN₁]
      calc (P + N₁) ^ lam * N₁
          = (P + N₁) ^ lam * (N₁ ^ (1 - lam) * N₁ ^ lam) := by rw [hsplit]
        _ = (N₁ ^ (1 - lam) * (P + N₁) ^ lam) * N₁ ^ lam := by ring
        _ < (β * P + N₁) * N₁ ^ lam :=
            mul_lt_mul_of_pos_right hnum_lt (Real.rpow_pos_of_pos hN₁ lam)
    have hlog := Real.logb_lt_logb one_lt_two
      (Real.rpow_pos_of_pos (by positivity) lam) hpow_lt
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog
    linarith
  exact ⟨β, hβ0, hβ1, hR2, hR1⟩

end Bergmans74GaussianBroadcast

/-! ## Section 5: Concrete Algebraic and Rational Witnesses -/

section ConcreteWitnesses

/-- **Exact 1-Bit `Q`-Invariant Witness (`witness_costa_exact_one_bit`):**
At `P = 3, N = 1`, the optimal inflation `α* = 3 / 4` achieves `R(3 / 4) = 1` bit identically
for every interference power `Q ≥ 0`. -/
theorem witness_costa_exact_one_bit (Q : ℝ) (hQ : 0 ≤ Q) :
    costaAlphaStar 3 1 = 3 / 4 ∧ costaRate 3 Q 1 (3 / 4) = 1 := by
  have hα : costaAlphaStar 3 1 = 3 / 4 := by unfold costaAlphaStar; norm_num
  refine ⟨hα, ?_⟩
  rw [← hα, costa_dirty_paper_exact_invariance (by norm_num) hQ (by norm_num)]
  unfold awgnCapacity
  have h4 : (1 : ℝ) + 3 / 1 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- **Exact 2-Bit `Q`-Invariant Witness (`witness_costa_exact_two_bits`):**
At `P = 15, N = 1`, the optimal inflation `α* = 15 / 16` achieves `R(15 / 16) = 2` bits
identically for every interference power `Q ≥ 0`. -/
theorem witness_costa_exact_two_bits (Q : ℝ) (hQ : 0 ≤ Q) :
    costaAlphaStar 15 1 = 15 / 16 ∧ costaRate 15 Q 1 (15 / 16) = 2 := by
  have hα : costaAlphaStar 15 1 = 15 / 16 := by unfold costaAlphaStar; norm_num
  refine ⟨hα, ?_⟩
  rw [← hα, costa_dirty_paper_exact_invariance (by norm_num) hQ (by norm_num)]
  unfold awgnCapacity
  have h16 : (1 : ℝ) + 15 / 1 = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- **Low-SNR Three-Regime Witness (`witness_costa_low_snr_separation`):**
At `P = 1, N = 2, Q = 100`:
- `α* = 1 / 3` achieves `R(1 / 3) = (1 / 2) log₂(3 / 2) > 0` (`D(1/3) = 206 / 3`);
- `α = 0` achieves `0 < R(0) = (1 / 2) log₂(103 / 102) < R(1 / 3)` (`D(0) = 102`);
- `α = 1` suffers a strictly negative rate `R(1) = (1 / 2) log₂(103 / 202) < 0` (`D(1) = 202`). -/
theorem witness_costa_low_snr_separation :
    costaAlphaStar 1 2 = 1 / 3 ∧
    costaDenom 1 100 2 (1 / 3) = 206 / 3 ∧
    costaDenom 1 100 2 0 = 102 ∧
    costaDenom 1 100 2 1 = 202 ∧
    costaRate 1 100 2 1 < 0 ∧
    0 < costaRate 1 100 2 0 ∧
    costaRate 1 100 2 0 < costaRate 1 100 2 (1 / 3) ∧
    costaRate 1 100 2 (1 / 3) = (1 / 2 : ℝ) * Real.logb 2 (3 / 2) := by
  have hα : costaAlphaStar 1 2 = 1 / 3 := by unfold costaAlphaStar; norm_num
  have hDstar : costaDenom 1 100 2 (1 / 3) = 206 / 3 := by unfold costaDenom; norm_num
  have hD0 : costaDenom 1 100 2 0 = 102 := by unfold costaDenom; norm_num
  have hD1 : costaDenom 1 100 2 1 = 202 := by unfold costaDenom; norm_num
  have hR1 : costaRate 1 100 2 1 < 0 := by
    rw [costaRate_one_neg_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hR0_pos : 0 < costaRate 1 100 2 0 := by
    rw [costaRate_zero (by norm_num) (by norm_num) (by norm_num)]
    exact awgnCapacity_pos (by norm_num) (by norm_num)
  have hRstar : costaRate 1 100 2 (1 / 3) = (1 / 2 : ℝ) * Real.logb 2 (3 / 2) := by
    rw [← hα, costa_dirty_paper_exact_invariance (by norm_num) (by norm_num) (by norm_num)]
    unfold awgnCapacity
    norm_num
  have hR0_lt : costaRate 1 100 2 0 < costaRate 1 100 2 (1 / 3) := by
    rw [← hα, costa_dirty_paper_exact_invariance (by norm_num) (by norm_num) (by norm_num)]
    exact costaRate_zero_lt_opt (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hα, hDstar, hD0, hD1, hR1, hR0_pos, hR0_lt, hRstar⟩

/-- **Exact Rational Bergmans '74 Witness (`witness_bergmans74_concrete`):**
At `P = 3, N₁ = 1, N₂ = 4`, the split `β = 1 / 3` achieves exact superposition rates
`R₁ = 1 / 2` bit and `R₂ = (1 / 2) log₂(7 / 5)` bits, strictly exceeding the time-sharing sum
bound along the `λ = 1 / 2` ray (`R₁ = (1 / 2) C₁` while `R₂ > (1 / 2) C₂` because
`7 / 5 = 49 / 35 > √(7 / 4)` since `(7 / 5)² = 49 / 25 > 7 / 4`). -/
theorem witness_bergmans74_concrete :
    gaussBCRate1 3 1 (1 / 3) = 1 / 2 ∧
    gaussBCRate2 3 4 (1 / 3) = (1 / 2 : ℝ) * Real.logb 2 (7 / 5) ∧
    (1 / 2 : ℝ) * awgnCapacity 3 1 = 1 / 2 ∧
    (1 / 2 : ℝ) * awgnCapacity 3 4 < gaussBCRate2 3 4 (1 / 3) := by
  have hR1 : gaussBCRate1 3 1 (1 / 3) = 1 / 2 := by
    unfold gaussBCRate1 awgnCapacity
    have h2 : (1 : ℝ) + 1 / 3 * 3 / 1 = 2 := by norm_num
    rw [h2, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hR2 : gaussBCRate2 3 4 (1 / 3) = (1 / 2 : ℝ) * Real.logb 2 (7 / 5) := by
    unfold gaussBCRate2 awgnCapacity
    have h75 : (1 : ℝ) + (1 - 1 / 3) * 3 / (1 / 3 * 3 + 4) = 7 / 5 := by norm_num
    rw [h75]
  have hC1 : (1 / 2 : ℝ) * awgnCapacity 3 1 = 1 / 2 := by
    unfold awgnCapacity
    have h4 : (1 : ℝ) + 3 / 1 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hlt : (1 / 2 : ℝ) * awgnCapacity 3 4 < gaussBCRate2 3 4 (1 / 3) := by
    rw [hR2]
    unfold awgnCapacity
    have h74 : (1 : ℝ) + 3 / 4 = 7 / 4 := by norm_num
    rw [h74]
    have hsq : (7 / 4 : ℝ) < (7 / 5 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 7 / 4) hsq
    rw [Real.logb_pow] at hlog
    push_cast at hlog
    linarith
  exact ⟨hR1, hR2, hC1, hlt⟩

end ConcreteWitnesses

end PNP.Costa83DirtyPaperGaussianCore
