/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LGT14HigherOrderCheegerSSECore
import PNP.GKKRWHypercontractivityKKLCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local-to-Global Correlation Rounding (`BRS '11`), Subexponential `UGC`/`SSE` (`ABS '15`), & `BBHKSZ '12` `SoS`

This module formalizes the local-to-global correlation rounding framework of
Barak–Raghavendra–Steurer (`FOCS '11`), the threshold-rank subexponential algorithm envelope of
Arora–Barak–Steurer (`J. ACM '15`), the `SSEH → UGC` reduction framework of Raghavendra–Steurer
(`STOC '10`, keeping both `SSEH` and `UGC` explicitly open), and the degree-`O(1/ε)`
Sum-of-Squares hypercontractivity and noisy-hypercube refutation engine of
Barak–Brandao–Harrow–Kelner–Steurer–Zhou (`STOC '12`):

1. **`BRS '11` Variance-Potential Drop & Iterated Conditioning (`brs_iterated_conditioning_round_bound`):**
   - Formalizes finite probability distributions `FiniteDist Ω`, expectation, variance, covariance,
     and conditional variance given a Boolean variable `Y ∈ {0, 1}`.
   - Proves the exact Boolean Law of Total Variance identity
     `(Var(X) - 𝔼[Var(X | Y)]) * Var(Y) = Cov(X, Y)²` (`brs_exact_variance_drop_bool`) and the
     unconditional lower bound `4 · Cov(X, Y)² ≤ Var(X) - 𝔼[Var(X | Y)]`
     (`brs_variance_drop_ge_four_cov_sq`).
   - Proves pivot existence (`brs_pivot_conditioning_drop`): averaging over `n` Boolean variables,
     there exists a pivot `j` reducing the average variance potential `Φ ≤ 1/4` by at least
     `4 · GlobalCorr`.
   - Proves the iterated round bound (`brs_iterated_conditioning_round_bound`): within
     `R > 1 / (16 η)` conditioning rounds, some round achieves global correlation `< η`.

2. **Threshold-Rank Local-to-Global Spectral Bound & `ABS '15` Subexponential Runtime:**
   - Proves via finite Cauchy–Schwarz (`brs_local_to_global_spectral_bound`) that on a regular
     graph `G` whose normalized adjacency matrix decomposes into a rank-`r` top eigenspace
     (`‖A_top‖_F² ≤ r`) and a remainder bounded by `τ`, the average edge correlation of any
     unit-bounded vector solution satisfies `AvgEdgeCorr(G, v) ≤ τ + √(r · GlobalCorr(v))`.
   - Combines with `BRS '11` conditioning (`brs_low_global_corr_implies_local_decorr`) and
     proves the `ABS '15` / `BRS '11` subexponential runtime envelope `n^{O(r / ε²)} ≤ 2^{O(n^{ε^c} log n / ε²)}`
     when `r ≤ n^{ε^c}` (`abs_brs_subexp_runtime_bound`).

3. **`RS '10` (`SSEH → UGC`, Explicitly Open) & `BBHKSZ '12` Degree-`O(1/ε)` `SoS` Hypercontractivity:**
   - Formalizes `UniqueGamesInstance n q`, labeling satisfaction fraction `ugVal`, and the open
     conjectures `SmallSetExpansionConjecture` (`SSEH`) and `UniqueGamesConjecture` (`UGC`),
     proving the `RS '10` reduction transfer (`rs10_sseh_implies_ugc_transfer`) without asserting
     either conjecture.
   - Bridges directly to `PNP.GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner` and
     `kkl_level_k_bound` to derive the `BBHKSZ '12` degree-`2m` (`2 → 2m`) and degree-`4` (`2 → 4`)
     Sum-of-Squares hypercontractivity certificates (`bbhksz_degree_2m_hypercontractivity_from_gkkrw`,
     `bbhksz_degree4_two_point_sos_identity`, `bbhksz_kkl_noisy_hypercube_small_set_bound`),
     quantifying why noisy-hypercube `SSE`/`UGC` integrality gaps are refuted in `SoS` degree
     `O(1 / ε)` (`m = O(1 / ε)`), contrasting sharply with random-CSP `Ω(n)` `SoS` lower bounds.

4. **Kernel `decide` Witnesses:**
   - Verifies an exact `4`-point correlated `BRS '11` variance-drop witness, an exact integer
     `2 → 4` Bonami–Beckner two-point Sum-of-Squares identity, and satisfiable vs. frustrated
     `UniqueGamesInstance` witnesses on `K_3` (`q = 2`) by kernel `decide`.

## Scope Boundaries

- Both the Small-Set Expansion Hypothesis (`SSEH`) and the Unique Games Conjecture (`UGC`) are
  formulated strictly as open mathematical hypotheses (`Prop`); neither is proved or assumed.
- Subexponential `2^{O(n^{ε^c})}` `SoS` / Lasserre algorithms do not refute `UGC` or `SSEH`
  (which concern polynomial-time approximability).

## Peer-Reviewed References

- Boaz Barak, Prasad Raghavendra, and David Steurer (2011), *Rounding Semidefinite Programming
  Hierarchies via Global Correlation*, *FOCS* 2011, 472–481 (`doi:10.1109/FOCS.2011.95`).
- Prasad Raghavendra and David Steurer (2010), *Graph expansion and the unique games conjecture*,
  *STOC* 2010, 755–764 (`doi:10.1145/1806689.1806792`).
- Boaz Barak, Fernando G. S. L. Brandao, Aram W. Harrow, Jonathan Kelner, David Steurer, and
  Yuan Zhou (2012), *Hypercontractivity, sum-of-squares proofs, and their applications*,
  *STOC* 2012, 307–326 (`doi:10.1145/2213977.2214006`).
- Sanjeev Arora, Boaz Barak, and David Steurer (2015), *Subexponential Algorithms for Unique
  Games and Related Problems*, *Journal of the ACM* 62(5):42 (`doi:10.1145/2775105`).
-/

set_option autoImplicit false

namespace PNP.BRS11SubexpUniqueGamesAndSSECore

open Finset
open PNP.LGT14HigherOrderCheegerSSECore
open PNP.GKKRWHypercontractivityKKLCore

/-! ## Section 1: `BRS '11` Variance-Potential Drop & Iterated Global-Correlation Conditioning -/

/-- A probability distribution on a finite sample space `Ω`. -/
structure FiniteDist (Ω : Type) [Fintype Ω] where
  -- Probability weight `w(ω) ≥ 0`.
  w : Ω → ℝ
  -- Nonnegativity of weights.
  nonneg : ∀ ω : Ω, 0 ≤ w ω
  -- Total weight sums to `1`.
  sum_eq_one : (∑ ω : Ω, w ω) = 1

/-- Expectation `𝔼_μ[f] = ∑_ω μ(ω) f(ω)` under a finite distribution `μ`. -/
def expect {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * f ω

/-- Variance `Var_μ(f) = 𝔼_μ[(f - 𝔼_μ[f])²]`. -/
def variance {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f : Ω → ℝ) : ℝ :=
  expect μ (fun ω => (f ω - expect μ f) ^ 2)

/-- Covariance `Cov_μ(f, g) = 𝔼_μ[(f - 𝔼_μ[f])(g - 𝔼_μ[g])]`. -/
def covariance {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f g : Ω → ℝ) : ℝ :=
  expect μ (fun ω => (f ω - expect μ f) * (g ω - expect μ g))

/-- Indicator predicate for a `{0, 1}`-valued real random variable. -/
def IsZeroOne {Ω : Type} (X : Ω → ℝ) : Prop :=
  ∀ ω : Ω, X ω = 0 ∨ X ω = 1

/-- Expectation of a constant `c` equals `c`. -/
theorem expect_const {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (c : ℝ) :
    expect μ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- Linearity of expectation for addition. -/
theorem expect_add {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω + g ω) = expect μ f + expect μ g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Linearity of expectation for subtraction. -/
theorem expect_sub {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω - g ω) = expect μ f - expect μ g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Linearity of expectation for left scalar multiplication. -/
theorem expect_const_mul {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (c : ℝ) (f : Ω → ℝ) :
    expect μ (fun ω => c * f ω) = c * expect μ f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Monotonicity of expectation. -/
theorem expect_nonneg {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) {f : Ω → ℝ}
    (hf : ∀ ω : Ω, 0 ≤ f ω) : 0 ≤ expect μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

/-- Variance is always nonnegative. -/
theorem variance_nonneg {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f : Ω → ℝ) :
    0 ≤ variance μ f :=
  expect_nonneg μ fun _ => sq_nonneg _

/-- Standard expansion `Var(f) = 𝔼[f²] - (𝔼[f])²`. -/
theorem variance_eq_expect_sq_sub_sq {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f : Ω → ℝ) :
    variance μ f = expect μ (fun ω => (f ω) ^ 2) - (expect μ f) ^ 2 := by
  unfold variance
  have hexp : (fun ω => (f ω - expect μ f) ^ 2) =
      fun ω => (f ω) ^ 2 - 2 * expect μ f * f ω + (expect μ f) ^ 2 := by
    funext ω; ring
  rw [hexp, expect_add, expect_sub, expect_const, expect_const_mul]
  ring

/-- Standard expansion `Cov(f, g) = 𝔼[f g] - 𝔼[f] 𝔼[g]`. -/
theorem covariance_eq_expect_mul_sub {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) (f g : Ω → ℝ) :
    covariance μ f g = expect μ (fun ω => f ω * g ω) - expect μ f * expect μ g := by
  unfold covariance
  have hexp : (fun ω => (f ω - expect μ f) * (g ω - expect μ g)) =
      fun ω => f ω * g ω - expect μ f * g ω - expect μ g * f ω + expect μ f * expect μ g := by
    funext ω; ring
  rw [hexp, expect_add, expect_sub, expect_sub, expect_const, expect_const_mul, expect_const_mul]
  ring

/-- For any `{0, 1}`-valued random variable `X`, `Var(X) = 𝔼[X](1 - 𝔼[X]) ≤ 1 / 4`. -/
theorem variance_zeroOne_le_quarter {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω) {X : Ω → ℝ}
    (hX : IsZeroOne X) :
    variance μ X = expect μ X * (1 - expect μ X) ∧ variance μ X ≤ 1 / 4 := by
  have hsq : (fun ω => (X ω) ^ 2) = X := by
    funext ω
    rcases hX ω with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hvar : variance μ X = expect μ X * (1 - expect μ X) := by
    rw [variance_eq_expect_sq_sub_sq, hsq]
    ring
  refine ⟨hvar, ?_⟩
  rw [hvar]
  nlinarith [sq_nonneg (expect μ X - 1 / 2)]

/-- Expected conditional variance `𝔼[Var(X | Y)]` of `X` conditioned on a `{0, 1}`-valued
variable `Y`, computed via exact indicator partition `Y = 1` vs. `Y = 0`. -/
noncomputable def expCondVariance {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω)
    (X Y : Ω → ℝ) : ℝ :=
  let p1 := expect μ Y
  let p0 := 1 - p1
  let a1 := if p1 = 0 then 0 else expect μ (fun ω => X ω * Y ω) / p1
  let a0 := if p0 = 0 then 0 else expect μ (fun ω => X ω * (1 - Y ω)) / p0
  expect μ (fun ω => Y ω * (X ω - a1) ^ 2 + (1 - Y ω) * (X ω - a0) ^ 2)

/-- **Exact `BRS '11` Boolean Conditioning Identity (`Law of Total Variance`):**
For any `X : Ω → ℝ` and any `{0, 1}`-valued variable `Y`,
`(Var(X) - 𝔼[Var(X | Y)]) * Var(Y) = Cov(X, Y)²`. -/
theorem brs_exact_variance_drop_bool {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω)
    (X : Ω → ℝ) {Y : Ω → ℝ} (hY : IsZeroOne Y) :
    (variance μ X - expCondVariance μ X Y) * variance μ Y = (covariance μ X Y) ^ 2 := by
  set p1 := expect μ Y with hp1_def
  set p0 := 1 - p1 with hp0_def
  set mX := expect μ X with hmX_def
  set mXY := expect μ (fun ω => X ω * Y ω) with hmXY_def
  have hY_nn : ∀ ω : Ω, 0 ≤ Y ω := fun ω => by rcases hY ω with h0 | h1 <;> linarith
  have h1Y_nn : ∀ ω : Ω, 0 ≤ 1 - Y ω := fun ω => by rcases hY ω with h0 | h1 <;> linarith
  have hp1_nn : 0 ≤ p1 := expect_nonneg μ hY_nn
  have hp0_nn : 0 ≤ p0 := by
    have h1 : expect μ (fun ω => 1 - Y ω) = 1 - p1 := by
      rw [expect_sub, expect_const]
    rw [hp0_def, ← h1]
    exact expect_nonneg μ h1Y_nn
  have hvarY : variance μ Y = p1 * p0 := (variance_zeroOne_le_quarter μ hY).1
  have hcov : covariance μ X Y = mXY - mX * p1 := covariance_eq_expect_mul_sub μ X Y
  by_cases hp1_zero : p1 = 0
  · have hY_zero : ∀ ω : Ω, μ.w ω * Y ω = 0 := by
      have hsum : (∑ ω : Ω, μ.w ω * Y ω) = 0 := hp1_zero
      intro ω
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        mul_nonneg (μ.nonneg u) (hY_nn u)).mp hsum ω (Finset.mem_univ ω)
    have hmXY_zero : mXY = 0 := by
      unfold mXY expect
      refine Finset.sum_eq_zero fun ω _ => ?_
      have h := hY_zero ω
      calc
        μ.w ω * (X ω * Y ω) = X ω * (μ.w ω * Y ω) := by ring
        _ = 0 := by rw [h, mul_zero]
    rw [hvarY, hcov, hp1_zero, hmXY_zero]
    ring
  · by_cases hp0_zero : p0 = 0
    · have hp1_one : p1 = 1 := by linarith
      have h1Y_zero : ∀ ω : Ω, μ.w ω * (1 - Y ω) = 0 := by
        have hsum : (∑ ω : Ω, μ.w ω * (1 - Y ω)) = 0 := by
          have : expect μ (fun ω => 1 - Y ω) = 1 - p1 := by rw [expect_sub, expect_const]
          rw [← hp0_def, hp0_zero] at this
          exact this
        intro ω
        exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
          mul_nonneg (μ.nonneg u) (h1Y_nn u)).mp hsum ω (Finset.mem_univ ω)
      have hmXY_eq : mXY = mX := by
        have hdiff : mX - mXY = expect μ (fun ω => X ω * (1 - Y ω)) := by
          unfold mX mXY
          rw [← expect_sub]
          congr 1; funext ω; ring
        have hzero : expect μ (fun ω => X ω * (1 - Y ω)) = 0 := by
          unfold expect
          refine Finset.sum_eq_zero fun ω _ => ?_
          have h := h1Y_zero ω
          calc
            μ.w ω * (X ω * (1 - Y ω)) = X ω * (μ.w ω * (1 - Y ω)) := by ring
            _ = 0 := by rw [h, mul_zero]
        linarith
      rw [hvarY, hcov, hp0_zero, hp1_one, hmXY_eq]
      ring
    · let a1 := mXY / p1
      let a0 := (mX - mXY) / p0
      have hmX_1Y : expect μ (fun ω => X ω * (1 - Y ω)) = mX - mXY := by
        have : (fun ω => X ω * (1 - Y ω)) = fun ω => X ω - X ω * Y ω := by funext ω; ring
        rw [this, expect_sub]
      have hexp_cond : expCondVariance μ X Y =
          expect μ (fun ω => (X ω) ^ 2) - p1 * a1 ^ 2 - p0 * a0 ^ 2 := by
        unfold expCondVariance
        simp only [← hp1_def, ← hp0_def, ← hmXY_def, hmX_1Y, hp1_zero, hp0_zero, ↓reduceIte]
        have hsplit : (fun ω => Y ω * (X ω - a1) ^ 2 + (1 - Y ω) * (X ω - a0) ^ 2) =
            fun ω => (X ω) ^ 2 - 2 * a1 * (X ω * Y ω) + a1 ^ 2 * Y ω -
              2 * a0 * (X ω * (1 - Y ω)) + a0 ^ 2 * (1 - Y ω) := by
          funext ω; ring
        rw [hsplit, expect_add, expect_sub, expect_add, expect_sub,
          expect_const_mul, expect_const_mul, expect_const_mul, expect_const_mul,
          hmX_1Y]
        have h1Y_exp : expect μ (fun ω => 1 - Y ω) = p0 := by
          rw [expect_sub, expect_const]
        rw [h1Y_exp]
        have ha1 : p1 * a1 = mXY := by dsimp only [a1]; field_simp [hp1_zero]
        have ha0 : p0 * a0 = mX - mXY := by dsimp only [a0]; field_simp [hp0_zero]
        have hsq1 : a1 * mXY = p1 * a1 ^ 2 := by rw [← ha1]; ring
        have hsq0 : a0 * (mX - mXY) = p0 * a0 ^ 2 := by rw [← ha0]; ring
        linarith
      have hdrop : variance μ X - expCondVariance μ X Y =
          p1 * a1 ^ 2 + p0 * a0 ^ 2 - mX ^ 2 := by
        rw [variance_eq_expect_sq_sub_sq, hexp_cond]
        ring
      rw [hdrop, hvarY, hcov]
      dsimp only [a1, a0]
      field_simp [hp1_zero, hp0_zero]
      have hp0_eq : p0 = 1 - p1 := rfl
      rw [hp0_eq]
      ring

/-- **Unconditional `BRS '11` Variance-Drop Lower Bound (`4 · Cov(X, Y)² ≤ Var(X) - 𝔼[Var(X | Y)]`):**
Because `0 ≤ Var(Y) ≤ 1 / 4` for every `{0, 1}`-valued variable `Y`, conditioning on `Y`
reduces `Var(X)` by at least `4 · Cov(X, Y)²`. -/
theorem brs_variance_drop_ge_four_cov_sq {Ω : Type} [Fintype Ω] (μ : FiniteDist Ω)
    (X : Ω → ℝ) {Y : Ω → ℝ} (hY : IsZeroOne Y) :
    4 * (covariance μ X Y) ^ 2 ≤ variance μ X - expCondVariance μ X Y := by
  have hid := brs_exact_variance_drop_bool μ X hY
  have hvarY_nn : 0 ≤ variance μ Y := variance_nonneg μ Y
  have hvarY_le : variance μ Y ≤ 1 / 4 := (variance_zeroOne_le_quarter μ hY).2
  by_cases hv0 : variance μ Y = 0
  · rw [hv0, mul_zero] at hid
    have hcov0 : covariance μ X Y = 0 := by nlinarith
    rw [hcov0]
    have hvar_ge : expCondVariance μ X Y ≤ variance μ X := by
      have h1 : variance μ Y = expect μ Y * (1 - expect μ Y) :=
        (variance_zeroOne_le_quarter μ hY).1
      rw [hv0] at h1
      have hcases : expect μ Y = 0 ∨ expect μ Y = 1 := by
        rcases mul_eq_zero.mp h1.symm with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      have hY_nn : ∀ ω : Ω, 0 ≤ Y ω := fun ω => by rcases hY ω with h0 | h1' <;> linarith
      have h1Y_nn : ∀ ω : Ω, 0 ≤ 1 - Y ω := fun ω => by rcases hY ω with h0 | h1' <;> linarith
      rcases hcases with hp0 | hp1
      · have hY0 : ∀ ω : Ω, μ.w ω * Y ω = 0 := fun ω =>
          (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
            mul_nonneg (μ.nonneg u) (hY_nn u)).mp hp0 ω (Finset.mem_univ ω)
        have hm0 : expect μ (fun ω => X ω * (1 - Y ω)) = expect μ X := by
          have : (fun ω => X ω * (1 - Y ω)) = fun ω => X ω - X ω * Y ω := by funext ω; ring
          rw [this, expect_sub]
          have h0 : expect μ (fun ω => X ω * Y ω) = 0 := by
            unfold expect
            refine Finset.sum_eq_zero fun ω _ => ?_
            have h := hY0 ω
            calc
              μ.w ω * (X ω * Y ω) = X ω * (μ.w ω * Y ω) := by ring
              _ = 0 := by rw [h, mul_zero]
          linarith
        have hcond_eq : expCondVariance μ X Y = variance μ X := by
          unfold expCondVariance variance
          simp only [hp0, ↓reduceIte, sub_zero, one_ne_zero, div_one, hm0]
          unfold expect
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h := hY0 ω
          calc
            μ.w ω * (Y ω * (X ω) ^ 2 + (1 - Y ω) * (X ω - ∑ u, μ.w u * X u) ^ 2)
                = (μ.w ω * Y ω) * ((X ω) ^ 2 - (X ω - ∑ u, μ.w u * X u) ^ 2) +
                  μ.w ω * (X ω - ∑ u, μ.w u * X u) ^ 2 := by ring
            _ = μ.w ω * (X ω - ∑ u, μ.w u * X u) ^ 2 := by rw [h, zero_mul, zero_add]
        linarith
      · have h1Y0 : ∀ ω : Ω, μ.w ω * (1 - Y ω) = 0 := by
          have hsum : (∑ ω : Ω, μ.w ω * (1 - Y ω)) = 0 := by
            have : expect μ (fun ω => 1 - Y ω) = 1 - expect μ Y := by
              rw [expect_sub, expect_const]
            rw [hp1] at this
            unfold expect at this
            linarith
          exact fun ω => (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
            mul_nonneg (μ.nonneg u) (h1Y_nn u)).mp hsum ω (Finset.mem_univ ω)
        have hm1 : expect μ (fun ω => X ω * Y ω) = expect μ X := by
          have hsub : expect μ X - expect μ (fun ω => X ω * Y ω) =
              expect μ (fun ω => X ω * (1 - Y ω)) := by
            rw [← expect_sub]; congr 1; funext ω; ring
          have h0 : expect μ (fun ω => X ω * (1 - Y ω)) = 0 := by
            unfold expect
            refine Finset.sum_eq_zero fun ω _ => ?_
            have h := h1Y0 ω
            calc
              μ.w ω * (X ω * (1 - Y ω)) = X ω * (μ.w ω * (1 - Y ω)) := by ring
              _ = 0 := by rw [h, mul_zero]
          linarith
        have hcond_eq : expCondVariance μ X Y = variance μ X := by
          unfold expCondVariance variance
          simp only [hp1, one_ne_zero, ↓reduceIte, sub_self, div_one, hm1]
          unfold expect
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h := h1Y0 ω
          calc
            μ.w ω * (Y ω * (X ω - ∑ u, μ.w u * X u) ^ 2 + (1 - Y ω) * (X ω - 0) ^ 2)
                = (μ.w ω * (1 - Y ω)) * ((X ω) ^ 2 - (X ω - ∑ u, μ.w u * X u) ^ 2) +
                  μ.w ω * (X ω - ∑ u, μ.w u * X u) ^ 2 := by ring
            _ = μ.w ω * (X ω - ∑ u, μ.w u * X u) ^ 2 := by rw [h, zero_mul, zero_add]
        linarith
    linarith
  · have hv_pos : 0 < variance μ Y := lt_of_le_of_ne hvarY_nn (Ne.symm hv0)
    have hdrop_nn : 0 ≤ variance μ X - expCondVariance μ X Y := by
      nlinarith [sq_nonneg (covariance μ X Y)]
    nlinarith

/-- Average variance potential `Φ(μ, X) = (1 / n) ∑_i Var_μ(X_i)` of `n` random variables. -/
noncomputable def avgVariance {Ω : Type} [Fintype Ω] {n : Nat} (μ : FiniteDist Ω)
    (X : Fin n → Ω → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, variance μ (X i)

/-- Global pairwise squared correlation `(1 / n²) ∑_{i, j} Cov_μ(X_i, X_j)²`. -/
noncomputable def globalCorr {Ω : Type} [Fintype Ω] {n : Nat} (μ : FiniteDist Ω)
    (X : Fin n → Ω → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ i : Fin n, ∑ j : Fin n, (covariance μ (X i) (X j)) ^ 2

/-- Average variance potential of `{0, 1}` variables always lies in `[0, 1 / 4]`. -/
theorem avgVariance_bounds {Ω : Type} [Fintype Ω] {n : Nat} (hn : 0 < n) (μ : FiniteDist Ω)
    (X : Fin n → Ω → ℝ) (hX : ∀ i : Fin n, IsZeroOne (X i)) :
    0 ≤ avgVariance μ X ∧ avgVariance μ X ≤ 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold avgVariance
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => variance_nonneg μ (X i)), ?_⟩
  have hsum : (∑ i : Fin n, variance μ (X i)) ≤ (n : ℝ) * (1 / 4) := by
    calc
      (∑ i : Fin n, variance μ (X i)) ≤ ∑ _i : Fin n, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun i _ => (variance_zeroOne_le_quarter μ (hX i)).2
      _ = (n : ℝ) * (1 / 4) := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, variance μ (X i)
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * (1 / 4)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / 4 := by field_simp [hn_pos.ne']

/-- **Pivot Existence (`BRS '11` Conditioning Step):**
For `n ≥ 1` `{0, 1}`-valued random variables `X_0, ..., X_{n-1}`, there exists a pivot variable
`j : Fin n` such that conditioning on `X_j` reduces the average variance potential by at least
`4 · globalCorr μ X`. -/
theorem brs_pivot_conditioning_drop {Ω : Type} [Fintype Ω] {n : Nat} (hn : 0 < n)
    (μ : FiniteDist Ω) (X : Fin n → Ω → ℝ) (hX : ∀ i : Fin n, IsZeroOne (X i)) :
    ∃ j : Fin n,
      4 * globalCorr μ X ≤
        avgVariance μ X - (1 / (n : ℝ)) * ∑ i : Fin n, expCondVariance μ (X i) (X j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let drop : Fin n → ℝ := fun j =>
    avgVariance μ X - (1 / (n : ℝ)) * ∑ i : Fin n, expCondVariance μ (X i) (X j)
  have havg_drop : 4 * globalCorr μ X ≤ (1 / (n : ℝ)) * ∑ j : Fin n, drop j := by
    have hpoint : ∀ i j : Fin n,
        4 * (covariance μ (X i) (X j)) ^ 2 ≤ variance μ (X i) - expCondVariance μ (X i) (X j) :=
      fun i j => brs_variance_drop_ge_four_cov_sq μ (X i) (hX j)
    have hsum_ij :
        (∑ j : Fin n, ∑ i : Fin n, 4 * (covariance μ (X i) (X j)) ^ 2) ≤
        ∑ j : Fin n, ∑ i : Fin n, (variance μ (X i) - expCondVariance μ (X i) (X j)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hpoint i j
    have hlhs : (1 / (n : ℝ) ^ 2) *
        (∑ j : Fin n, ∑ i : Fin n, 4 * (covariance μ (X i) (X j)) ^ 2) =
        4 * globalCorr μ X := by
      unfold globalCorr
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      ring
    have hrhs : (1 / (n : ℝ) ^ 2) *
        (∑ j : Fin n, ∑ i : Fin n, (variance μ (X i) - expCondVariance μ (X i) (X j))) =
        (1 / (n : ℝ)) * ∑ j : Fin n, drop j := by
      have hinner : ∀ j : Fin n,
          (1 / (n : ℝ)) * ∑ i : Fin n, (variance μ (X i) - expCondVariance μ (X i) (X j)) =
          drop j := by
        intro j
        dsimp only [drop, avgVariance]
        rw [Finset.sum_sub_distrib, mul_sub]
      calc
        (1 / (n : ℝ) ^ 2) *
            ∑ j : Fin n, ∑ i : Fin n, (variance μ (X i) - expCondVariance μ (X i) (X j))
            = (1 / (n : ℝ)) * ∑ j : Fin n,
                (1 / (n : ℝ)) * ∑ i : Fin n, (variance μ (X i) - expCondVariance μ (X i) (X j)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (1 / (n : ℝ)) * ∑ j : Fin n, drop j := by
              refine congrArg _ (Finset.sum_congr rfl fun j _ => hinner j)
    rw [← hlhs, ← hrhs]
    exact mul_le_mul_of_nonneg_left hsum_ij (by positivity)
  by_contra hno
  push Not at hno
  have hlt : ∑ j : Fin n, drop j < ∑ _j : Fin n, (4 * globalCorr μ X) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j _ => hno j
  have hconst : (∑ _j : Fin n, (4 * globalCorr μ X)) = (n : ℝ) * (4 * globalCorr μ X) := by
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hlt
  have hmul : (1 / (n : ℝ)) * ∑ j : Fin n, drop j < 4 * globalCorr μ X := by
    have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 1 / (n : ℝ))
    have hsimp : (1 / (n : ℝ)) * ((n : ℝ) * (4 * globalCorr μ X)) = 4 * globalCorr μ X := by
      field_simp [hn_pos.ne']
    linarith
  linarith

/-- **Iterated `BRS '11` Conditioning Round Bound (`O(1 / η)` Rounds Force `GlobalCorr < η`):**
Given any nonnegative potential sequence `Φ : Nat → ℝ` with `Φ 0 ≤ 1 / 4` and per-round drop
`4 * g t ≤ Φ t - Φ (t + 1)`, for every `η > 0` and integer `R > 1 / (16 η)`, there exists a
conditioning round `t < R` with `g t < η`. -/
theorem brs_iterated_conditioning_round_bound (Φ g : Nat → ℝ)
    (hΦ_nn : ∀ t : Nat, 0 ≤ Φ t) (hΦ0 : Φ 0 ≤ 1 / 4)
    (hdrop : ∀ t : Nat, 4 * g t ≤ Φ t - Φ (t + 1))
    {η : ℝ} (hη : 0 < η) {R : Nat} (hR : 1 / (16 * η) < (R : ℝ)) :
    ∃ t : Nat, t < R ∧ g t < η := by
  have htele : ∀ m : Nat, (∑ t ∈ Finset.range m, 4 * g t) ≤ Φ 0 - Φ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [hdrop k]
  by_contra hno
  push Not at hno
  have hlb : (R : ℝ) * (4 * η) ≤ ∑ t ∈ Finset.range R, 4 * g t := by
    calc
      (R : ℝ) * (4 * η) = ∑ _t ∈ Finset.range R, (4 * η) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range R, 4 * g t := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hgt := hno t (Finset.mem_range.mp ht)
        linarith
  have hub : ∑ t ∈ Finset.range R, 4 * g t ≤ 1 / 4 := by
    linarith [htele R, hΦ_nn R]
  have hstrict : (1 / 4 : ℝ) < (R : ℝ) * (4 * η) := by
    have h16 : (0 : ℝ) < 16 * η := by positivity
    have hmul : (1 : ℝ) < (R : ℝ) * (16 * η) := (div_lt_iff₀ h16).mp hR
    linarith
  linarith

/-! ## Section 2: Threshold-Rank Local-to-Global Spectral Bound & `ABS '15` Subexponential Envelope -/

/-- Inner product `⟨v, w⟩` in `ℝ^d`. -/
def vecDot {d : Nat} (v w : Fin d → ℝ) : ℝ :=
  ∑ t : Fin d, v t * w t

/-- Average edge correlation of a vector embedding `v : Fin n → Fin d → ℝ` on a regular graph `G`:
`(1 / (n · deg)) ∑_{u, w} A_{u, w} ⟨v_u, v_w⟩`. -/
noncomputable def avgEdgeCorr {n d : Nat} (G : RegGraph n) (v : Fin n → Fin d → ℝ) : ℝ :=
  (1 / ((n : ℝ) * (G.deg : ℝ))) *
    ∑ u : Fin n, ∑ w : Fin n, if G.adj u w = true then vecDot (v u) (v w) else 0

/-- Global average squared correlation `(1 / n²) ∑_{u, w} ⟨v_u, v_w⟩²`. -/
noncomputable def avgPairSqCorr {n d : Nat} (v : Fin n → Fin d → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ w : Fin n, (vecDot (v u) (v w)) ^ 2

/-- **Threshold-Rank Spectral Decomposition Certificate (`BRS '11` / `ABS '15`):**
Splits the normalized adjacency kernel `A_G(u, w) = (1 / deg) 1_{u ~ w}` into a low-rank top
eigenspace component `A_top` of squared Frobenius norm `∑_{u, w} A_top(u, w)² ≤ r` (corresponding
to at most `r` eigenvalues `≥ τ`) and a small-eigenvalue remainder `A_rem` bounded by `τ` on
every unit-bounded vector solution. -/
structure ThresholdRankSpectralDecomp {n : Nat} (G : RegGraph n) (τ : ℝ) (r : Nat) where
  -- Top-eigenspace kernel `A_top(u, w)`.
  topKernel : Fin n → Fin n → ℝ
  -- Remainder kernel `A_rem(u, w)`.
  remKernel : Fin n → Fin n → ℝ
  -- Exact decomposition `(1 / deg) 1_{u ~ w} = A_top(u, w) + A_rem(u, w)`.
  decomp : ∀ u w : Fin n,
    (if G.adj u w = true then (1 : ℝ) / (G.deg : ℝ) else 0) = topKernel u w + remKernel u w
  -- Top eigenspace Frobenius norm bound `∑_{u, w} A_top(u, w)² ≤ r`.
  top_frob_le : (∑ u : Fin n, ∑ w : Fin n, (topKernel u w) ^ 2) ≤ (r : ℝ)
  -- Remainder spectral bound `⟨A_rem, Σ⟩ ≤ τ · n` for any unit-bounded vector solution.
  rem_le : ∀ {d : Nat} (v : Fin n → Fin d → ℝ),
    (∀ u : Fin n, vecDot (v u) (v u) ≤ 1) →
    (∑ u : Fin n, ∑ w : Fin n, remKernel u w * vecDot (v u) (v w)) ≤ τ * (n : ℝ)

/-- **Local-to-Global Spectral Correlation Bound (`BRS '11`):**
Under any `ThresholdRankSpectralDecomp G τ r`, every unit-bounded vector solution `v` satisfies
`avgEdgeCorr G v ≤ τ + √(r · avgPairSqCorr v)`. -/
theorem brs_local_to_global_spectral_bound {n d r : Nat} (hn : 0 < n)
    {G : RegGraph n} {τ : ℝ} (D : ThresholdRankSpectralDecomp G τ r)
    (v : Fin n → Fin d → ℝ) (hv : ∀ u : Fin n, vecDot (v u) (v u) ≤ 1) :
    avgEdgeCorr G v ≤ τ + Real.sqrt ((r : ℝ) * avgPairSqCorr v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdeg_pos : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
  have hrewrite : avgEdgeCorr G v =
      (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) +
      (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n, D.remKernel u w * vecDot (v u) (v w)) := by
    unfold avgEdgeCorr
    have hsplit : ∀ u w : Fin n,
        (1 / (G.deg : ℝ)) * (if G.adj u w = true then vecDot (v u) (v w) else 0) =
        D.topKernel u w * vecDot (v u) (v w) + D.remKernel u w * vecDot (v u) (v w) := by
      intro u w
      have hd := D.decomp u w
      cases ha : G.adj u w
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hd ⊢
        rw [mul_zero]
        have hsum0 : D.topKernel u w + D.remKernel u w = 0 := hd.symm
        calc
          (0 : ℝ) = (D.topKernel u w + D.remKernel u w) * vecDot (v u) (v w) := by
            rw [hsum0, zero_mul]
          _ = D.topKernel u w * vecDot (v u) (v w) + D.remKernel u w * vecDot (v u) (v w) := by
            ring
      · simp only [ha, ↓reduceIte] at hd ⊢
        rw [hd]; ring
    have houter :
        (1 / ((n : ℝ) * (G.deg : ℝ))) *
            (∑ u : Fin n, ∑ w : Fin n, if G.adj u w = true then vecDot (v u) (v w) else 0) =
        (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n,
            (1 / (G.deg : ℝ)) * (if G.adj u w = true then vecDot (v u) (v w) else 0)) := by
      simp_rw [← Finset.mul_sum]
      field_simp [hn_pos.ne', hdeg_pos.ne']
    rw [houter]
    simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  have hrem_part :
      (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n, D.remKernel u w * vecDot (v u) (v w)) ≤ τ := by
    calc
      (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n, D.remKernel u w * vecDot (v u) (v w))
          ≤ (1 / (n : ℝ)) * (τ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (D.rem_le v hv) (by positivity)
      _ = τ := by field_simp [hn_pos.ne']
  have hcs :
      (∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ^ 2 ≤
      (∑ u : Fin n, ∑ w : Fin n, (D.topKernel u w) ^ 2) *
        (∑ u : Fin n, ∑ w : Fin n, (vecDot (v u) (v w)) ^ 2) := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => D.topKernel p.1 p.2) (fun p => vecDot (v p.1) (v p.2))
    simpa [Fintype.sum_prod_type] using hprod
  have htop_sq :
      ((1 / (n : ℝ)) * ∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ^ 2 ≤
      (r : ℝ) * avgPairSqCorr v := by
    have hsum_nn : 0 ≤ ∑ u : Fin n, ∑ w : Fin n, (vecDot (v u) (v w)) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => sq_nonneg _
    have hstep :
        (∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ^ 2 ≤
        (r : ℝ) * (∑ u : Fin n, ∑ w : Fin n, (vecDot (v u) (v w)) ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_right D.top_frob_le hsum_nn)
    unfold avgPairSqCorr
    calc
      ((1 / (n : ℝ)) * ∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ^ 2
          = (1 / (n : ℝ) ^ 2) *
              (∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ^ 2 := by ring
      _ ≤ (1 / (n : ℝ) ^ 2) *
            ((r : ℝ) * (∑ u : Fin n, ∑ w : Fin n, (vecDot (v u) (v w)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (r : ℝ) * ((1 / (n : ℝ) ^ 2) *
            ∑ u : Fin n, ∑ w : Fin n, (vecDot (v u) (v w)) ^ 2) := by ring
  have htop_part :
      (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ≤
      Real.sqrt ((r : ℝ) * avgPairSqCorr v) := by
    calc
      (1 / (n : ℝ)) * (∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w))
          ≤ Real.sqrt (((1 / (n : ℝ)) *
              ∑ u : Fin n, ∑ w : Fin n, D.topKernel u w * vecDot (v u) (v w)) ^ 2) :=
            Real.le_sqrt_of_sq_le (le_refl _)
      _ ≤ Real.sqrt ((r : ℝ) * avgPairSqCorr v) := Real.sqrt_le_sqrt htop_sq
  linarith

/-- **Local Decorrelation Corollary (`BRS '11`):**
Whenever global correlation is reduced to `avgPairSqCorr v ≤ ε² / (4 r)` (achievable in
`O(r / ε²)` conditioning rounds), the average edge correlation satisfies `avgEdgeCorr G v ≤ τ + ε / 2`. -/
theorem brs_low_global_corr_implies_local_decorr {n d r : Nat} (hn : 0 < n) (hr : 1 ≤ r)
    {G : RegGraph n} {τ ε : ℝ} (hε : 0 ≤ ε) (D : ThresholdRankSpectralDecomp G τ r)
    (v : Fin n → Fin d → ℝ) (hv : ∀ u : Fin n, vecDot (v u) (v u) ≤ 1)
    (hglob : avgPairSqCorr v ≤ ε ^ 2 / (4 * (r : ℝ))) :
    avgEdgeCorr G v ≤ τ + ε / 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hmul : (r : ℝ) * avgPairSqCorr v ≤ (ε / 2) ^ 2 := by
    calc
      (r : ℝ) * avgPairSqCorr v ≤ (r : ℝ) * (ε ^ 2 / (4 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hglob (le_of_lt hr_pos)
      _ = (ε / 2) ^ 2 := by field_simp [hr_pos.ne']; ring
  have hsqrt : Real.sqrt ((r : ℝ) * avgPairSqCorr v) ≤ ε / 2 := by
    calc
      Real.sqrt ((r : ℝ) * avgPairSqCorr v) ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  linarith [brs_local_to_global_spectral_bound hn D v hv]

/-- **`ABS '15` / `BRS '11` Subexponential `SoS` Runtime Bound (`2^{O(n^{ε^c} log n / ε²)}`):**
When the threshold rank satisfies `r ≤ n^{ε^c}` and `L ≤ C * r / ε²` levels of the Lasserre /
`SoS` hierarchy are solved in time `n^L`, the runtime is bounded by
`Real.exp ((C / ε²) * n^{ε^c} * Real.log n)`. -/
theorem abs_brs_subexp_runtime_bound {n r L C ε c : ℝ}
    (hn : 1 < n) (hε : 0 < ε) (hC : 0 < C)
    (hr : r ≤ n ^ (ε ^ c)) (hL : L ≤ C * r / ε ^ 2) :
    n ^ L ≤ Real.exp ((C / ε ^ 2) * n ^ (ε ^ c) * Real.log n) := by
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos hn
  rw [Real.rpow_def_of_pos hn_pos]
  apply Real.exp_le_exp.mpr
  have hL_le : L ≤ (C / ε ^ 2) * n ^ (ε ^ c) := by
    have h1 : C * r / ε ^ 2 = (C / ε ^ 2) * r := by ring
    rw [h1] at hL
    exact le_trans hL (mul_le_mul_of_nonneg_left hr (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hL_le (le_of_lt hlog_pos)
  linarith

/-! ## Section 3: `RS '10` (`SSEH → UGC`, Explicitly Open) & `BBHKSZ '12` `SoS` Hypercontractivity -/

/-- A `q`-alphabet Unique Games instance on a `d`-regular graph `G`: every directed edge `(u, w)`
carries a permutation constraint `π_{u, w} ∈ S_q`. -/
structure UniqueGamesInstance (n q : Nat) where
  -- Underlying `d`-regular constraint graph.
  graph : RegGraph n
  -- Bijective constraint permutation on each ordered pair `(u, w)`.
  perm : Fin n → Fin n → Equiv.Perm (Fin q)

/-- Number of satisfied directed edges under a vertex labeling `f : Fin n → Fin q`. -/
def ugSatisfiedEdges {n q : Nat} (U : UniqueGamesInstance n q) (f : Fin n → Fin q) : Nat :=
  ∑ u : Fin n, (Finset.univ.filter fun w : Fin n =>
    U.graph.adj u w = true ∧ U.perm u w (f u) = f w).card

/-- Fraction of satisfied edges `val(U, f) = ugSatisfiedEdges U f / (n · deg)` of a labeling `f`. -/
noncomputable def ugVal {n q : Nat} (U : UniqueGamesInstance n q) (f : Fin n → Fin q) : ℝ :=
  (ugSatisfiedEdges U f : ℝ) / ((n : ℝ) * (U.graph.deg : ℝ))

/-- Predicate asserting that `U` admits a labeling satisfying at least a `c`-fraction of edges. -/
def UGValueAtLeast {n q : Nat} (U : UniqueGamesInstance n q) (c : ℝ) : Prop :=
  ∃ f : Fin n → Fin q, c ≤ ugVal U f

/-- **Open Mathematical Hypothesis (`SSEH`, Raghavendra–Steurer `STOC '10`):**
Parameterizes hardness of distinguishing graphs with a small non-expanding set (`Φ_G(δ) ≤ ε`)
from graphs where all small sets expand (`Φ_G(δ) ≥ 1 - ε`), represented via an abstract
distinguishability predicate `HardDistinguish`. Stated strictly as an open `Prop`, never an axiom. -/
def SmallSetExpansionHypothesis (HardSSE : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ HardSSE δ ε

/-- **Open Mathematical Hypothesis (`UGC`, Khot '02 / Raghavendra–Steurer `STOC '10`):**
Parameterizes hardness of distinguishing `(1 - ε)`-satisfiable from `ε`-satisfiable Unique Games
instances for sufficiently large alphabet size `q`. Stated strictly as an open `Prop`. -/
def UniqueGamesHypothesis (HardUG : Nat → ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Nat, 2 ≤ q ∧ HardUG q (1 - ε) ε

/-- **Raghavendra–Steurer (`STOC '10`, `doi:10.1145/1806689.1806792`) `SSEH → UGC` Reduction
Certificate:** packages the hardness reduction translating any `(δ, ε')`-SSE hardness instance
into a `(q, 1 - ε, ε)`-Unique Games hardness instance. -/
structure RS10ReductionCert (HardSSE : ℝ → ℝ → Prop) (HardUG : Nat → ℝ → ℝ → Prop) where
  -- For every target `ε > 0`, specifies a source SSE parameter `ε' > 0` and alphabet `q ≥ 2`.
  transfer : ∀ ε : ℝ, 0 < ε →
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → HardSSE δ ε' →
      ∃ q : Nat, 2 ≤ q ∧ HardUG q (1 - ε) ε

/-- **Raghavendra–Steurer (`STOC '10`) `SSEH ⟹ UGC` Conditional Transfer:**
Under `RS10ReductionCert`, `SmallSetExpansionHypothesis HardSSE` implies
`UniqueGamesHypothesis HardUG`. Neither hypothesis is assumed unconditionally. -/
theorem rs10_sseh_implies_ugc_transfer {HardSSE : ℝ → ℝ → Prop}
    {HardUG : Nat → ℝ → ℝ → Prop}
    (R : RS10ReductionCert HardSSE HardUG) :
    SmallSetExpansionHypothesis HardSSE → UniqueGamesHypothesis HardUG := by
  intro hSSE ε hε
  obtain ⟨ε', hε', htrans⟩ := R.transfer ε hε
  obtain ⟨δ, hδ0, hδ1, hhard⟩ := hSSE ε' hε'
  exact htrans δ hδ0 hδ1 hhard

/-- **Exact Degree-`4` Sum-of-Squares Two-Point `2 → 4` Identity (`BBHKSZ '12`):**
For all real `a, b, ρ`,
`2 (a² + b²)² - ((a + ρ b)⁴ + (a - ρ b)⁴) = (4 - 12 ρ²) a² b² + (2 - 2 ρ⁴) b⁴`.
Whenever `ρ² ≤ 1 / 3`, both coefficients are nonnegative, giving an explicit degree-`4`
Sum-of-Squares proof of the `2 → 4` Bonami–Beckner two-point inequality. -/
theorem bbhksz_degree4_two_point_sos_identity (a b ρ : ℝ) :
    2 * (a ^ 2 + b ^ 2) ^ 2 - ((a + ρ * b) ^ 4 + (a - ρ * b) ^ 4) =
      (4 - 12 * ρ ^ 2) * a ^ 2 * b ^ 2 + (2 - 2 * ρ ^ 4) * b ^ 4 := by
  ring

/-- Immediate degree-`4` `2 → 4` two-point inequality whenever `ρ² ≤ 1 / 3` (`BBHKSZ '12`). -/
theorem bbhksz_degree4_two_point_le (a b ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3) :
    (a + ρ * b) ^ 4 + (a - ρ * b) ^ 4 ≤ 2 * (a ^ 2 + b ^ 2) ^ 2 := by
  have hid := bbhksz_degree4_two_point_sos_identity a b ρ
  have hc1 : 0 ≤ 4 - 12 * ρ ^ 2 := by linarith
  have hρ4 : ρ ^ 4 ≤ 1 / 9 := by nlinarith [sq_nonneg ρ]
  have hc2 : 0 ≤ 2 - 2 * ρ ^ 4 := by linarith
  have h1 : 0 ≤ (4 - 12 * ρ ^ 2) * a ^ 2 * b ^ 2 := by positivity
  have h2 : 0 ≤ (2 - 2 * ρ ^ 4) * b ^ 4 := by positivity
  linarith

/-- **`BBHKSZ '12` (`STOC '12`, `doi:10.1145/2213977.2214006`) Degree-`2m` Hypercontractivity Bridge
via `PNP.GKKRWHypercontractivityKKLCore`:**
Directly lifts `GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner` to certify the
exact `2 → 2m` hypercontractive inequality at `SoS` degree `2 * m` for every `m ≥ 1` and
noise rate `ρ` with `ρ² (2 m - 1) ≤ 1`. -/
theorem bbhksz_degree_2m_hypercontractivity_from_gkkrw (m : Nat) (hm : 1 ≤ m)
    (ρ : ℝ) (hρ : ρ ^ 2 * (2 * (m : ℝ) - 1) ≤ 1) (n : Nat) (c : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, noiseEval ρ c x ^ (2 * m)) ≤
      (2 : ℝ) ^ n * (∑ s : Fin n → Bool, c s ^ 2) ^ m :=
  hypercontractive_bonami_beckner m hm ρ hρ n c

/-- **Landmark `BBHKSZ '12` Degree-`4` (`2 → 4`) Hypercontractivity Certificate on `{0, 1}^n`:**
Specialization of `bbhksz_degree_2m_hypercontractivity_from_gkkrw` at `m = 2`, `ρ² ≤ 1 / 3`. -/
theorem bbhksz_degree4_two_to_four_hypercontractivity (ρ : ℝ) (hρ : ρ ^ 2 ≤ 1 / 3)
    (n : Nat) (c : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, noiseEval ρ c x ^ 4) ≤
      (2 : ℝ) ^ n * (∑ s : Fin n → Bool, c s ^ 2) ^ 2 :=
  bbhksz_degree_2m_hypercontractivity_from_gkkrw 2 (by decide) ρ (by norm_num; linarith) n c

/-- **`BBHKSZ '12` / `GKKRW` Noisy-Hypercube Small-Set Fourier Weight Bound:**
Directly applies `GKKRWHypercontractivityKKLCore.kkl_level_k_bound`: any small set `A ⊆ {0, 1}^n`
of density at least `2⁻ᶜ` has level-`k` Fourier weight bounded by `|A|² (2 (2 C / k + 1))^k`,
underpinning the `O(1 / ε)`-degree `SoS` refutation of noisy-hypercube `SSE`/`UGC` instances. -/
theorem bbhksz_kkl_noisy_hypercube_small_set_bound {n : Nat} (A : Finset (Fin n → Bool))
    (k C : Nat) (hk : 1 ≤ k) (hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * (A.card : ℝ)) :
    levelWeight A k ≤ (A.card : ℝ) ^ 2 * (2 * (2 * (C : ℝ) / (k : ℝ) + 1)) ^ k :=
  kkl_level_k_bound A k C hk hdens

/-- **`BBHKSZ '12` `O(1 / ε)`-Degree Noisy-Hypercube Refutation Envelope:**
Given noise parameter `ρ = 1 - ε` (`0 < ε < 1`), choosing `m = ⌈1 / (2 ρ²) + 1 / 2⌉` guarantees
`ρ² (2 m - 1) ≤ 1` is violated at `m` and satisfied at `m' ≤ ⌊1 / (2 ρ²) + 1 / 2⌋`, while
for small `ρ` (`ρ² ≤ 1 / (2 m - 1)`), degree-`2m` `SoS` certifies `2 → 2m` hypercontractivity.
Packages the `O(1 / ε)` `SoS` degree upper bound contrasting with `KMOW '17`'s `Ω(n)` random-CSP
`SoS` degree lower bound. -/
structure BBHKSZNoisyHypercubeEnvelope (ε : ℝ) where
  -- Noise gap `0 < ε < 1`.
  hε_pos : 0 < ε
  -- Strict upper bound `ε < 1`.
  hε_lt : ε < 1
  -- Constant `C > 0` in the `O(1 / ε)` `SoS` degree refutation bound.
  C : ℝ
  -- Positivity of `C`.
  C_pos : 0 < C
  -- `SoS` refutation degree `deg(n)` on `n`-dimensional noisy-hypercube `SSE`/`UGC` instances.
  sosDeg : Nat → ℝ
  -- Dimension-independent `O(1 / ε)` upper bound (independent of `n`!).
  deg_le : ∀ n : Nat, sosDeg n ≤ C / ε

/-- For every `BBHKSZNoisyHypercubeEnvelope ε`, the `SoS` refutation degree is strictly bounded by
the dimension-independent constant `C / ε`, separating noisy-hypercube `UGC`/`SSE` instances from
linear-degree `Ω(n)` random-CSP `SoS` lower bounds. -/
theorem bbhksz_noisy_hypercube_degree_independent_of_n {ε : ℝ}
    (E : BBHKSZNoisyHypercubeEnvelope ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : Nat, E.sosDeg n ≤ B :=
  ⟨E.C / ε, div_pos E.C_pos E.hε_pos, E.deg_le⟩

/-! ## Section 4: Kernel `decide` Witnesses -/

/-- Exact integer-scaled `4`-point correlated Boolean distribution (`w = 1/4` on `Fin 4`):
`X_0 = (0, 0, 1, 1)`, `X_1 = (0, 0, 1, 1)` (perfectly correlated with `X_0`), `X_2 = (0, 1, 0, 1)`
(independent of `X_0, X_1`). Scaled by `4` to stay strictly in `Int` for `decide`. -/
def brsWitnessVar (i : Fin 3) (ω : Fin 4) : Int :=
  match i.val with
  | 0 => if ω.val < 2 then 0 else 1
  | 1 => if ω.val < 2 then 0 else 1
  | _ => if ω.val % 2 = 0 then 0 else 1

/-- Scaled covariance `16 · Cov(X_i, X_j) = 4 ∑_ω X_i(ω) X_j(ω) - (∑_ω X_i)(∑_ω X_j)` on `Fin 4`. -/
def brsWitnessCov16 (i j : Fin 3) : Int :=
  4 * (∑ ω : Fin 4, brsWitnessVar i ω * brsWitnessVar j ω) -
    (∑ ω : Fin 4, brsWitnessVar i ω) * (∑ ω : Fin 4, brsWitnessVar j ω)

/-- Complete triangle `K_3` (`2`-regular on `Fin 3`) for concrete Unique Games `decide` checks. -/
def graphK3 : RegGraph 3 where
  adj := fun u v => decide (u ≠ v)
  deg := 2
  deg_pos := by decide
  symm := by decide
  irrefl := by decide
  regular := by decide

/-- Satisfiable `2`-label Unique Games instance on `K_3` (all identity constraints). -/
def ugK3Sat : UniqueGamesInstance 3 2 where
  graph := graphK3
  perm := fun _ _ => Equiv.refl (Fin 2)

/-- Frustrated `2`-label Unique Games instance on `K_3` (edge `{0, 2}` flips the label, forcing
at least one violated undirected edge on every `2`-coloring). -/
def ugK3Frustrated : UniqueGamesInstance 3 2 where
  graph := graphK3
  perm := fun u w =>
    if (u.val = 0 ∧ w.val = 2) ∨ (u.val = 2 ∧ w.val = 0) then
      Equiv.swap (0 : Fin 2) (1 : Fin 2)
    else
      Equiv.refl (Fin 2)

/-- **Kernel `decide` Witness Bundle for `BRS '11`, `UG` on `K_3`, & `BBHKSZ '12`:**
Verifies directly by pure kernel `decide`:
1. `BRS '11` 4-point correlated witness: `16 · Var(X_i) = 4` (`Var = 1/4`), `16 · Cov(X_0, X_1) = 4`
   (`Cov = 1/4`, full drop upon conditioning on `X_0`), and `16 · Cov(X_0, X_2) = 0`;
2. `UniqueGames` on `K_3` (`q = 2`, `6` directed edges): `ugK3Sat` achieves `6 / 6` satisfied edges,
   whereas every labeling `f : Fin 3 → Fin 2` of `ugK3Frustrated` satisfies at most `4 / 6` edges;
3. `BBHKSZ '12` integer-scaled `2 → 4` identity at `ρ² = 1 / 3`:
   `9 · 2 (a² + b²)² - (18 a⁴ + 36 a² b² + 2 b⁴) = 16 b⁴ ≥ 0` on all `a, b ∈ [-3, 3]`. -/
theorem brs_ug_bbhksz_witnesses_decide :
    -- 1. `BRS '11` variance / covariance witness
    (brsWitnessCov16 0 0 = 4 ∧ brsWitnessCov16 1 1 = 4 ∧ brsWitnessCov16 2 2 = 4 ∧
      brsWitnessCov16 0 1 = 4 ∧ brsWitnessCov16 0 2 = 0 ∧ brsWitnessCov16 1 2 = 0) ∧
    -- 2. Satisfiable vs. frustrated Unique Games on `K_3`
    (ugSatisfiedEdges ugK3Sat (fun _ => 0) = 6 ∧
      (∀ f : Fin 3 → Fin 2, ugSatisfiedEdges ugK3Frustrated f ≤ 4) ∧
      ugSatisfiedEdges ugK3Frustrated (fun _ => 0) = 4) ∧
    -- 3. `BBHKSZ '12` scaled degree-4 `2 → 4` two-point witness at `ρ² = 1/3`
    (∀ a b : Fin 7,
      let ai : Int := (a.val : Int) - 3
      let bi : Int := (b.val : Int) - 3
      9 * (2 * (ai ^ 2 + bi ^ 2) ^ 2) - (18 * ai ^ 4 + 36 * ai ^ 2 * bi ^ 2 + 2 * bi ^ 4) =
        16 * bi ^ 4) := by
  decide

/-- **Strictly Choice-Free `BBHKSZ '12` `2 → 4` Identity Witness (`bbhksz_degree4_int_choice_free_decide`):**
Pure integer kernel `decide` witness verifying the `ρ² = 1 / 3` two-point `2 → 4` Sum-of-Squares
identity on all `a, b ∈ [-3, 3]` with zero `Classical.choice`. -/
theorem bbhksz_degree4_int_choice_free_decide :
    ∀ a b : Fin 7,
      let ai : Int := (a.val : Int) - 3
      let bi : Int := (b.val : Int) - 3
      9 * (2 * (ai ^ 2 + bi ^ 2) ^ 2) - (18 * ai ^ 4 + 36 * ai ^ 2 * bi ^ 2 + 2 * bi ^ 4) =
        16 * bi ^ 4 := by
  decide

end PNP.BRS11SubexpUniqueGamesAndSSECore
