/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MOO10HypercontractivityInvarianceCore
import PNP.MOO10LowInfluenceGaussianInvarianceCore

/-!
# MOO10 Noise-Stability Invariance Theorem, Sharpness Witnesses, and Majority-Is-Stablest

This module proves the headline Noise-Stability Invariance Theorem (Theorem 4.4 / Theorem 3.20)
and the discrete-to-CLT Majority-Is-Stablest reduction of Elchanan Mossel, Ryan O'Donnell, and
Krzysztof Oleszkiewicz, *"Noise Stability of Functions with Low Influences: Invariance and
Optimality"*, *Annals of Mathematics* 171(1):295–341 (2010), `doi:10.4007/annals.2010.171.295`
(preliminary version *FOCS 2005*, `doi:10.1109/sfcs.2005.53`).

## Contents

1. **Correlated-ensemble noise stability (`expectCorr`, `ensembleNoiseStab`).** For any product
   ensemble `Y` and correlation `0 ≤ ρ ≤ 1`, the `ρ`-correlated pair distribution `(Y, Y')`,
   exact marginal identities, Cauchy–Schwarz, spectral evaluation
   `ensembleNoiseStab Y ρ (evalPoly Q) = ∑_S ρ^|S| Q(S)^2`, and `L^2`-stability continuity.
2. **Unconditional MOO10 `[0, 1]`-clipping distance invariance.** Combining `M2`'s `T_ρ`
   truncation and non-linear Lindeberg invariance with `M1`'s `C^4` mollifier `smoothClipDistSq ε`
   yields explicit 3rd-order and sharp 4th-order bounds on `𝔼_Y[dist(Q(Y), [0, 1])^2]`.
3. **Unconditional MOO10 Noise-Stability Invariance Theorem (`moo10_noise_stability_invariance`).**
   For every `[0, 1]`-valued low-influence Boolean function `f : {0, 1}^n → [0, 1]` with
   `max_i Inf_i(f) ≤ τ₀`, any `0 ≤ ρ < 1`, and any `(C, B₃)`-hypercontractive ensemble `Y`
   (in particular `stdBinomEnsemble m n` or `discreteGauss3Ensemble n`), the clipped low-degree
   extension `g = clip01 ∘ (T_γ f)^{≤ d}` preserves `[0, 1]`-boundedness, mean, and `ρ`-noise
   stability up to arbitrary `η > 0`, with `τ₀` completely independent of `n`.
4. **Concrete sharpness witnesses (`Dictator`, `MAJ_3`, `PARITY_n`).** Exact Fourier expansions,
   coordinate influences, and noise stabilities: `Stab_ρ(Dictator) = ρ`,
   `Stab_ρ(MAJ_3) = (3/4) ρ + (1/4) ρ^3`, `Stab_ρ(PARITY_n) = ρ^n`, the strict separation
   `Stab_ρ(MAJ_3) < Stab_ρ(Dictator)` for `0 < ρ < 1` demonstrating the strict necessity of
   the low-influence hypothesis, and the concrete `ρ = 1/2` hierarchy
   `(2/π) arcsin(1/2) = 1/3 < 13/32 = Stab_{1/2}(MAJ_3) < 1/2 = Stab_{1/2}(Dictator)`.
5. **Conditional Majority-Is-Stablest corollary (`moo10_majority_is_stablest_of_borell`).**
   Continuous Gaussian isoperimetry (Borell's theorem) is stated cleanly as an explicit named
   hypothesis `BorellGaussianIsoperimetry`, deriving the `(2/π) arcsin ρ` bound for balanced
   low-influence functions without introducing any Lean axioms.

## Scope

Sections 1–4 (correlated-ensemble stability, `[0, 1]`-clipping invariance, the full MOO10
Noise-Stability Invariance Theorem, and all Dictator/`MAJ_3`/`PARITY_n` witnesses) are proved
100% unconditionally using only `[propext, Classical.choice, Quot.sound]`. Section 5 derives
Majority-Is-Stablest conditionally from the explicit hypothesis `BorellGaussianIsoperimetry`.
-/

set_option autoImplicit false

namespace PNP.MOO10NoiseStabilityInvarianceTheorem

open Finset
open PNP.MOO10HypercontractivityInvarianceCore
open PNP.MOO10LowInfluenceGaussianInvarianceCore

noncomputable section

/-! ## Section 1: Correlated-ensemble noise stability (`expectCorr`, `ensembleNoiseStab`) -/

/-- Single-coordinate `ρ`-correlated pair weight on `Fin X.support × Fin X.support`:
with probability `ρ`, `Y'_i = Y_i`; with probability `1 - ρ`, `Y'_i` is drawn independently. -/
def corrProb1 (X : FinRV) (ρ : ℝ) (a b : Fin X.support) : ℝ :=
  (1 - ρ) * X.prob a * X.prob b + if a = b then ρ * X.prob a else 0

/-- For `0 ≤ ρ ≤ 1`, single-coordinate correlated weights are nonnegative. -/
theorem corrProb1_nonneg (X : FinRV) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : Fin X.support) : 0 ≤ corrProb1 X ρ a b := by
  unfold corrProb1
  have h1 : 0 ≤ (1 - ρ) * X.prob a * X.prob b :=
    mul_nonneg (mul_nonneg (by linarith) (X.prob_nonneg a)) (X.prob_nonneg b)
  split_ifs
  · linarith [mul_nonneg hρ0 (X.prob_nonneg a)]
  · linarith

/-- Summing `corrProb1 X ρ a b` over `b` recovers the marginal `X.prob a`. -/
theorem sum_corrProb1_right (X : FinRV) (ρ : ℝ) (a : Fin X.support) :
    (∑ b : Fin X.support, corrProb1 X ρ a b) = X.prob a := by
  unfold corrProb1
  rw [Finset.sum_add_distrib]
  have h1 : (∑ b : Fin X.support, (1 - ρ) * X.prob a * X.prob b) = (1 - ρ) * X.prob a := by
    rw [← Finset.mul_sum, X.sum_prob, mul_one]
  have h2 : (∑ b : Fin X.support, if a = b then ρ * X.prob a else 0) = ρ * X.prob a := by
    rw [Finset.sum_ite_eq]
    simp
  rw [h1, h2]
  ring

/-- Summing `corrProb1 X ρ a b` over `a` recovers the marginal `X.prob b`. -/
theorem sum_corrProb1_left (X : FinRV) (ρ : ℝ) (b : Fin X.support) :
    (∑ a : Fin X.support, corrProb1 X ρ a b) = X.prob b := by
  unfold corrProb1
  rw [Finset.sum_add_distrib]
  have h1 : (∑ a : Fin X.support, (1 - ρ) * X.prob a * X.prob b) = (1 - ρ) * X.prob b := by
    have hpt : (fun a : Fin X.support => (1 - ρ) * X.prob a * X.prob b) =
        fun a => ((1 - ρ) * X.prob b) * X.prob a := by ext a; ring
    rw [hpt, ← Finset.mul_sum, X.sum_prob, mul_one]
  have h2 : (∑ a : Fin X.support, if a = b then ρ * X.prob a else 0) = ρ * X.prob b := by
    rw [Finset.sum_ite_eq']
    simp
  rw [h1, h2]
  ring

/-- Correlated one-coordinate expectation of `f(Y_i) g(Y'_i)` for a standardized `FinRV`. -/
theorem sum_corrProb1_mul_vals {X : FinRV} (hX : IsStandardRV X) (ρ : ℝ) (s t : Bool) :
    (∑ a : Fin X.support, ∑ b : Fin X.support,
        corrProb1 X ρ a b * ((if s then X.val a else 1) * (if t then X.val b else 1))) =
      if s = t then (if s then ρ else 1) else 0 := by
  have hexp1 : ∀ f g : ℝ → ℝ,
      (∑ a : Fin X.support, ∑ b : Fin X.support, corrProb1 X ρ a b * (f (X.val a) * g (X.val b))) =
        (1 - ρ) * X.expect f * X.expect g + ρ * X.expect (fun u => f u * g u) := by
    intro f g
    unfold corrProb1 FinRV.expect
    have hsplit : ∀ a : Fin X.support,
        (∑ b : Fin X.support,
            ((1 - ρ) * X.prob a * X.prob b + if a = b then ρ * X.prob a else 0) *
              (f (X.val a) * g (X.val b))) =
          (1 - ρ) * (X.prob a * f (X.val a)) * (∑ b : Fin X.support, X.prob b * g (X.val b)) +
            ρ * (X.prob a * (f (X.val a) * g (X.val a))) := by
      intro a
      have hpt : ∀ b : Fin X.support,
          ((1 - ρ) * X.prob a * X.prob b + if a = b then ρ * X.prob a else 0) *
            (f (X.val a) * g (X.val b)) =
          ((1 - ρ) * (X.prob a * f (X.val a))) * (X.prob b * g (X.val b)) +
            if a = b then ρ * (X.prob a * (f (X.val a) * g (X.val a))) else 0 := by
        intro b
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
      simp
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hcall := hexp1 (fun u => if s then u else 1) (fun u => if t then u else 1)
  rw [hcall]
  cases s <;> cases t
  · simp [FinRV.expect_const]
  · simp [FinRV.expect_const, hX.mean_zero]
  · simp [FinRV.expect_const, hX.mean_zero]
  · have hsq : (fun u : ℝ => u * u) = fun u => u ^ 2 := by ext u; ring
    simp [hsq, hX.mean_zero, hX.second_moment_one]

/-- Product `ρ`-correlated pair weight on `SampleSpace Y × SampleSpace Y`. -/
def corrProb {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (ω ω' : SampleSpace Y) : ℝ :=
  ∏ i : Fin n, corrProb1 (Y i) ρ (ω i) (ω' i)

/-- Nonnegativity of `corrProb` for `0 ≤ ρ ≤ 1`. -/
theorem corrProb_nonneg {n : ℕ} (Y : Ensemble n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ω ω' : SampleSpace Y) : 0 ≤ corrProb Y ρ ω ω' :=
  Finset.prod_nonneg fun i _ => corrProb1_nonneg (Y i) hρ0 hρ1 (ω i) (ω' i)

/-- Right marginal of `corrProb` equals `prodProb`. -/
theorem sum_corrProb_right {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (ω : SampleSpace Y) :
    (∑ ω' : SampleSpace Y, corrProb Y ρ ω ω') = prodProb Y ω := by
  unfold corrProb prodProb
  rw [← Fintype.prod_sum (fun i b => corrProb1 (Y i) ρ (ω i) b)]
  refine Finset.prod_congr rfl fun i _ => sum_corrProb1_right (Y i) ρ (ω i)

/-- Left marginal of `corrProb` equals `prodProb`. -/
theorem sum_corrProb_left {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (ω' : SampleSpace Y) :
    (∑ ω : SampleSpace Y, corrProb Y ρ ω ω') = prodProb Y ω' := by
  unfold corrProb prodProb
  rw [← Fintype.prod_sum (fun i a => corrProb1 (Y i) ρ a (ω' i))]
  refine Finset.prod_congr rfl fun i _ => sum_corrProb1_left (Y i) ρ (ω' i)

/-- Correlated pair expectation `𝔼_{(Y, Y') ~ ρ}[F(Y, Y')]`. -/
def expectCorr {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ ω : SampleSpace Y, ∑ ω' : SampleSpace Y,
    corrProb Y ρ ω ω' * F (prodVal Y ω) (prodVal Y ω')

/-- Left-marginal reduction of `expectCorr`. -/
theorem expectCorr_left {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (G : (Fin n → ℝ) → ℝ) :
    expectCorr Y ρ (fun x _ => G x) = expectProd Y G := by
  unfold expectCorr expectProd
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_mul, sum_corrProb_right]

/-- Right-marginal reduction of `expectCorr`. -/
theorem expectCorr_right {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (G : (Fin n → ℝ) → ℝ) :
    expectCorr Y ρ (fun _ y => G y) = expectProd Y G := by
  unfold expectCorr expectProd
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [← Finset.sum_mul, sum_corrProb_left]

/-- Additivity of `expectCorr`. -/
theorem expectCorr_add {n : ℕ} (Y : Ensemble n) (ρ : ℝ)
    (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    expectCorr Y ρ (fun x y => F x y + G x y) = expectCorr Y ρ F + expectCorr Y ρ G := by
  unfold expectCorr
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `expectCorr`. -/
theorem expectCorr_sub {n : ℕ} (Y : Ensemble n) (ρ : ℝ)
    (F G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    expectCorr Y ρ (fun x y => F x y - G x y) = expectCorr Y ρ F - expectCorr Y ρ G := by
  unfold expectCorr
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication commutes with `expectCorr`. -/
theorem expectCorr_const_mul {n : ℕ} (Y : Ensemble n) (ρ c : ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    expectCorr Y ρ (fun x y => c * F x y) = c * expectCorr Y ρ F := by
  unfold expectCorr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ => by ring

/-- Nonnegativity of `expectCorr` for `0 ≤ ρ ≤ 1`. -/
theorem expectCorr_nonneg {n : ℕ} (Y : Ensemble n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} (hF : ∀ x y, 0 ≤ F x y) :
    0 ≤ expectCorr Y ρ F :=
  Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun ω' _ =>
    mul_nonneg (corrProb_nonneg Y hρ0 hρ1 ω ω') (hF _ _)

/-- Cauchy–Schwarz for `expectCorr` (using marginal identities):
`|𝔼[F(Y) G(Y')]| ≤ √(𝔼[F(Y)^2]) · √(𝔼[G(Y)^2])`. -/
theorem abs_expectCorr_mul_le {n : ℕ} (Y : Ensemble n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (F G : (Fin n → ℝ) → ℝ) :
    |expectCorr Y ρ (fun x y => F x * G y)| ≤
      Real.sqrt (expectProd Y (fun x => (F x) ^ 2)) *
      Real.sqrt (expectProd Y (fun y => (G y) ^ 2)) := by
  have hquad : ∀ s : ℝ, 0 ≤ expectCorr Y ρ (fun x y => (s * F x + G y) ^ 2) := fun s =>
    expectCorr_nonneg Y hρ0 hρ1 fun _ _ => sq_nonneg _
  have hexp : ∀ s : ℝ,
      expectCorr Y ρ (fun x y => (s * F x + G y) ^ 2) =
        s ^ 2 * expectProd Y (fun x => (F x) ^ 2) +
        2 * s * expectCorr Y ρ (fun x y => F x * G y) +
        expectProd Y (fun y => (G y) ^ 2) := by
    intro s
    have hpt : (fun x y => (s * F x + G y) ^ 2) =
        fun x y => (s ^ 2 * (F x) ^ 2 + 2 * s * (F x * G y)) + (G y) ^ 2 := by
      ext x y; ring
    rw [hpt, expectCorr_add, expectCorr_add, expectCorr_const_mul, expectCorr_const_mul,
      expectCorr_left, expectCorr_right]
  set A := expectProd Y (fun x => (F x) ^ 2)
  set B := expectCorr Y ρ (fun x y => F x * G y)
  set C := expectProd Y (fun y => (G y) ^ 2)
  have hA : 0 ≤ A := expectProd_nonneg Y fun _ => sq_nonneg _
  have hC : 0 ≤ C := expectProd_nonneg Y fun _ => sq_nonneg _
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have h1 := hquad (-(C + 1) / (2 * B))
        rw [hexp, hA0] at h1
        have hsimp : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
        linarith
      simp [hA0, hB0]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (-B / A)
      rw [hexp] at h1
      have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA0]; ring
      rw [h2] at h1
      have h3 : 0 ≤ A * C - B ^ 2 := by
        have := mul_nonneg h1 (le_of_lt hApos)
        rwa [div_mul_cancel₀ _ hA0] at this
      linarith
  calc
    |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Correlated expectation of monomials under any standardized ensemble:
`𝔼_{(Y, Y') ~ ρ}[χ_S(Y) χ_T(Y')] = ρ^|S|` if `S = T`, else `0`. -/
theorem expectCorr_monomial_mul {n : ℕ} {Y : Ensemble n} (hY : IsStandardEnsemble Y)
    (ρ : ℝ) (S T : Finset (Fin n)) :
    expectCorr Y ρ (fun x y => monomial S x * monomial T y) =
      if S = T then ρ ^ S.card else 0 := by
  unfold expectCorr corrProb prodVal monomial
  have hfactor : ∀ ω ω' : SampleSpace Y,
      (∏ i : Fin n, corrProb1 (Y i) ρ (ω i) (ω' i)) *
        ((∏ i ∈ S, (Y i).val (ω i)) * (∏ i ∈ T, (Y i).val (ω' i))) =
      ∏ i : Fin n,
        corrProb1 (Y i) ρ (ω i) (ω' i) *
          ((if decide (i ∈ S) then (Y i).val (ω i) else 1) *
            (if decide (i ∈ T) then (Y i).val (ω' i) else 1)) := by
    intro ω ω'
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    congr 1
    · rw [← Finset.univ_inter S, ← Finset.prod_ite_mem]
      refine Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
    · rw [← Finset.univ_inter T, ← Finset.prod_ite_mem]
      refine Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ T <;> simp [h]
  simp_rw [hfactor]
  let e : (SampleSpace Y × SampleSpace Y) ≃
      (∀ i : Fin n, Fin (Y i).support × Fin (Y i).support) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun q => (fun i => (q i).1, fun i => (q i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e.symm]
  have hrew :
      (∑ p : (∀ i : Fin n, Fin (Y i).support × Fin (Y i).support),
          ∏ i : Fin n, corrProb1 (Y i) ρ ((e.symm p).1 i) ((e.symm p).2 i) *
            ((if decide (i ∈ S) then (Y i).val ((e.symm p).1 i) else 1) *
              (if decide (i ∈ T) then (Y i).val ((e.symm p).2 i) else 1))) =
        ∏ i : Fin n, ∑ ab : Fin (Y i).support × Fin (Y i).support,
          corrProb1 (Y i) ρ ab.1 ab.2 *
            ((if decide (i ∈ S) then (Y i).val ab.1 else 1) *
              (if decide (i ∈ T) then (Y i).val ab.2 else 1)) := by
    rw [Fintype.prod_sum]
    rfl
  rw [hrew]
  have hcoord : ∀ i : Fin n,
      (∑ ab : Fin (Y i).support × Fin (Y i).support,
          corrProb1 (Y i) ρ ab.1 ab.2 *
            ((if decide (i ∈ S) then (Y i).val ab.1 else 1) *
              (if decide (i ∈ T) then (Y i).val ab.2 else 1))) =
        if decide (i ∈ S) = decide (i ∈ T) then (if decide (i ∈ S) then ρ else 1) else 0 := by
    intro i
    rw [Fintype.sum_prod_type]
    exact sum_corrProb1_mul_vals (hY i) ρ (decide (i ∈ S)) (decide (i ∈ T))
  simp_rw [hcoord]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    have hpt : (fun i : Fin n => if decide (i ∈ S) = true then ρ else 1) =
        fun i => if i ∈ S then ρ else 1 := by ext i; simp
    simp only [hpt, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · simp only [hST, ite_false]
    have hdiff : ∃ i : Fin n, decide (i ∈ S) ≠ decide (i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      simpa using congrArg (· = true) (hall i)
    rcases hdiff with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

/-- Finite sums commute with `expectCorr`. -/
theorem expectCorr_sum {n : ℕ} {ι : Type*} (s : Finset ι) (Y : Ensemble n) (ρ : ℝ)
    (F : ι → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    expectCorr Y ρ (fun x y => ∑ a ∈ s, F a x y) = ∑ a ∈ s, expectCorr Y ρ (F a) := by
  unfold expectCorr
  have hinner : ∀ ω : SampleSpace Y,
      (∑ ω' : SampleSpace Y, corrProb Y ρ ω ω' * ∑ a ∈ s, F a (prodVal Y ω) (prodVal Y ω')) =
        ∑ a ∈ s, ∑ ω' : SampleSpace Y, corrProb Y ρ ω ω' * F a (prodVal Y ω) (prodVal Y ω') := by
    intro ω
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Noise stability `Stab_ρ(h)` of a function `h : (Fin n → ℝ) → ℝ` under a product ensemble `Y`. -/
def ensembleNoiseStab {n : ℕ} (Y : Ensemble n) (ρ : ℝ) (h : (Fin n → ℝ) → ℝ) : ℝ :=
  expectCorr Y ρ (fun x y => h x * h y)

/-- Spectral formula for `ensembleNoiseStab` of a multilinear polynomial `Q` under any
standardized ensemble `Y`: `Stab_ρ(Q) = ∑_S ρ^|S| Q(S)^2`. -/
theorem ensembleNoiseStab_evalPoly {n : ℕ} {Y : Ensemble n} (hY : IsStandardEnsemble Y)
    (ρ : ℝ) (Q : Finset (Fin n) → ℝ) :
    ensembleNoiseStab Y ρ (evalPoly Q) = ∑ S : Finset (Fin n), ρ ^ S.card * (Q S) ^ 2 := by
  unfold ensembleNoiseStab
  have hpt : (fun x y => evalPoly Q x * evalPoly Q y) =
      fun x y => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        (Q S * Q T) * (monomial S x * monomial T y) := by
    ext x y
    unfold evalPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hpt, expectCorr_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [expectCorr_sum]
  simp_rw [expectCorr_const_mul, expectCorr_monomial_mul hY]
  simp [sq, mul_comm]

/-- On the Rademacher ensemble, `ensembleNoiseStab` of `evalPoly (fourierCoeff f)` coincides
with `noiseStab ρ f`. -/
theorem ensembleNoiseStab_rademacher_eq {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    ensembleNoiseStab (rademacherEnsemble n) ρ (evalPoly (fourierCoeff f)) = noiseStab ρ f := by
  have hstd : IsStandardEnsemble (rademacherEnsemble n) := fun _ => rademacherRV_isStandard
  rw [ensembleNoiseStab_evalPoly hstd]
  rfl

/-- `L^2`-continuity of `ensembleNoiseStab`: if `h₁, h₂` have `L^2` norm `≤ 1`, then
`|Stab_ρ(h₁) - Stab_ρ(h₂)| ≤ 2 · ‖h₁ - h₂‖_2`. -/
theorem abs_ensembleNoiseStab_sub_le {n : ℕ} (Y : Ensemble n) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {h₁ h₂ : (Fin n → ℝ) → ℝ}
    (hh₁ : expectProd Y (fun y => (h₁ y) ^ 2) ≤ 1)
    (hh₂ : expectProd Y (fun y => (h₂ y) ^ 2) ≤ 1) :
    |ensembleNoiseStab Y ρ h₁ - ensembleNoiseStab Y ρ h₂| ≤
      2 * Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := by
  unfold ensembleNoiseStab
  have hdecomp :
      expectCorr Y ρ (fun x y => h₁ x * h₁ y) - expectCorr Y ρ (fun x y => h₂ x * h₂ y) =
        expectCorr Y ρ (fun x y => (h₁ x - h₂ x) * h₁ y) +
        expectCorr Y ρ (fun x y => h₂ x * (h₁ y - h₂ y)) := by
    rw [← expectCorr_sub, ← expectCorr_add]
    congr 1; ext x y; ring
  rw [hdecomp]
  have hcs1 := abs_expectCorr_mul_le Y hρ0 hρ1 (fun x => h₁ x - h₂ x) h₁
  have hcs2 := abs_expectCorr_mul_le Y hρ0 hρ1 h₂ (fun y => h₁ y - h₂ y)
  have hsq1 : Real.sqrt (expectProd Y (fun y => (h₁ y) ^ 2)) ≤ 1 := by
    calc
      Real.sqrt (expectProd Y (fun y => (h₁ y) ^ 2)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh₁
      _ = 1 := Real.sqrt_one
  have hsq2 : Real.sqrt (expectProd Y (fun y => (h₂ y) ^ 2)) ≤ 1 := by
    calc
      Real.sqrt (expectProd Y (fun y => (h₂ y) ^ 2)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh₂
      _ = 1 := Real.sqrt_one
  have hdiff_nn : 0 ≤ Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) :=
    Real.sqrt_nonneg _
  have h1 : |expectCorr Y ρ (fun x y => (h₁ x - h₂ x) * h₁ y)| ≤
      Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := by
    calc
      |expectCorr Y ρ (fun x y => (h₁ x - h₂ x) * h₁ y)|
          ≤ Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) *
              Real.sqrt (expectProd Y (fun y => (h₁ y) ^ 2)) := hcs1
      _ ≤ Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hsq1 hdiff_nn
      _ = Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := mul_one _
  have h2 : |expectCorr Y ρ (fun x y => h₂ x * (h₁ y - h₂ y))| ≤
      Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := by
    calc
      |expectCorr Y ρ (fun x y => h₂ x * (h₁ y - h₂ y))|
          ≤ Real.sqrt (expectProd Y (fun y => (h₂ y) ^ 2)) *
              Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := hcs2
      _ ≤ 1 * Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsq2 hdiff_nn
      _ = Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := one_mul _
  calc
    |expectCorr Y ρ (fun x y => (h₁ x - h₂ x) * h₁ y) +
        expectCorr Y ρ (fun x y => h₂ x * (h₁ y - h₂ y))|
        ≤ |expectCorr Y ρ (fun x y => (h₁ x - h₂ x) * h₁ y)| +
          |expectCorr Y ρ (fun x y => h₂ x * (h₁ y - h₂ y))| := abs_add_le _ _
    _ ≤ Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) +
        Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := add_le_add h1 h2
    _ = 2 * Real.sqrt (expectProd Y (fun y => (h₁ y - h₂ y) ^ 2)) := by ring

/-! ## Section 2: Unconditional MOO10 `[0, 1]`-clipping distance invariance -/

/-- On the Boolean hypercube, the truncated damped polynomial `(T_γ f)^{≤ d}` of any
`[0, 1]`-valued function has expected squared distance to `[0, 1]` at most `γ^(2 d)`. -/
theorem rademacher_clipDistSq_trunc_noise_le {n d : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    expectProd (rademacherEnsemble n)
      (fun x => clipDistSq (evalPoly (truncPoly d (noisePoly γ (fourierCoeff f))) x)) ≤
        γ ^ (2 * d) := by
  let Qγ := noisePoly γ (fourierCoeff f)
  let Q := truncPoly d Qγ
  have hpt : ∀ x : Fin n → Bool,
      clipDistSq (evalPoly Q (boolVecToSign x)) ≤
        (evalPoly Q (boolVecToSign x) - evalPoly Qγ (boolVecToSign x)) ^ 2 := by
    intro x
    have hmem := noiseOp_mem_Icc (by linarith : -1 ≤ γ) hγ1 hf x
    exact clipDistSq_le_sq_sub_of_mem_Icc _ hmem.1 hmem.2
  have hle :
      expectProd (rademacherEnsemble n) (fun x => clipDistSq (evalPoly Q x)) ≤
        expectProd (rademacherEnsemble n) (fun x => (evalPoly Q x - evalPoly Qγ x) ^ 2) := by
    rw [expectProd_rademacher_eq_expectBool, expectProd_rademacher_eq_expectBool]
    unfold expectBool
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by positivity)
  have hstd : IsStandardEnsemble (rademacherEnsemble n) := fun _ => rademacherRV_isStandard
  have heq :
      expectProd (rademacherEnsemble n) (fun x => (evalPoly Q x - evalPoly Qγ x) ^ 2) =
        l2Sq (fun S => Qγ S - Q S) := by
    have hfn : (fun x => (evalPoly Q x - evalPoly Qγ x) ^ 2) =
        fun x => (evalPoly (fun S => Qγ S - Q S) x) ^ 2 := by
      ext x
      rw [evalPoly_sub]
      ring
    rw [hfn, expectProd_evalPoly_sq hstd]
  have htrunc := l2Sq_noisePoly_sub_trunc (d := d) (ρ := γ)
    (abs_le.mpr ⟨by linarith, hγ1⟩) (fourierCoeff f)
  have hl2 : l2Sq (fourierCoeff f) ≤ 1 := (fourier_l2Sq_le_one_of_Icc hf).1
  have hγpow : 0 ≤ γ ^ (2 * d) := pow_nonneg hγ0 _
  calc
    expectProd (rademacherEnsemble n) (fun x => clipDistSq (evalPoly Q x))
        ≤ l2Sq (fun S => Qγ S - Q S) := by rw [← heq]; exact hle
    _ ≤ γ ^ (2 * d) * l2Sq (fourierCoeff f) := htrunc
    _ ≤ γ ^ (2 * d) * 1 := mul_le_mul_of_nonneg_left hl2 hγpow
    _ = γ ^ (2 * d) := mul_one _

/-- **MOO10 Clipping-Distance Invariance (3rd-order, general hypercontractive ensemble `Y`):**
For any `[0, 1]`-valued `f` with `max_i Inf_i(f) ≤ τ`, any `0 ≤ γ ≤ 1`, `d : ℕ`, `ε > 0`, and
any `(C, B₃)`-hypercontractive ensemble `Y` (`3 ≤ C`, `1 ≤ B₃`):
`𝔼_Y[dist((T_γ f)^{≤ d}(Y), [0, 1])^2] ≤ γ^(2 d) + ε^2 + (48160 / ε) · B₃ · C^(d - 1) · d · √τ`. -/
theorem moo10_clip_distance_invariance_order3 {n d : ℕ} {Y : Ensemble n} {C B₃ γ ε τ : ℝ}
    (hC : 3 ≤ C) (hB₃ : 1 ≤ B₃) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ) :
    expectProd Y
      (fun y => clipDistSq (evalPoly (truncPoly d (noisePoly γ (fourierCoeff f))) y)) ≤
      γ ^ (2 * d) + ε ^ 2 + (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ := by
  let Q := truncPoly d (noisePoly γ (fourierCoeff f))
  have hγabs : |γ| ≤ 1 := abs_le.mpr ⟨by linarith, hγ1⟩
  have hradHC : ∀ i : Fin n, IsHypercontractive24 (rademacherEnsemble n i) C := by
    intro i
    refine
      { mean_zero := rademacherRV_isStandard.mean_zero
        second_moment_one := rademacherRV_isStandard.second_moment_one
        one_le_const := by linarith
        two_four_ineq := fun a b => by
          refine (rademacherRV_hypercontractive.two_four_ineq a b).trans ?_
          have hle : a ^ 2 + 3 * b ^ 2 ≤ a ^ 2 + C * b ^ 2 := by nlinarith [sq_nonneg b]
          exact sq_le_sq' (by nlinarith [sq_nonneg a, sq_nonneg b]) hle }
  have hrad3 : ∀ i : Fin n, (rademacherEnsemble n i).expect (fun t => |t| ^ 3) ≤ B₃ := by
    intro i; change rademacherRV.expect (fun t => |t| ^ 3) ≤ B₃
    rw [rademacherRV_abs_third_moment]; exact hB₃
  have hvar : variance Q ≤ 1 :=
    (variance_trunc_noise_le hγabs (fourierCoeff f)).trans (fourier_l2Sq_le_one_of_Icc hf).2
  have hinfQ : ∀ i : Fin n, infCoord Q i ≤ τ := fun i =>
    (infCoord_trunc_noise_le hγabs (fourierCoeff f) i).trans (hinf i)
  have hlin := moo10_lindeberg_invariance_order3_var_le_one
    (by linarith : (1 : ℝ) ≤ C) (by linarith : (0 : ℝ) ≤ B₃)
    hradHC hY hrad3 hY3 (hasDegLe_truncPoly d _) hvar hinfQ
    (smoothClipDistSq_hasTaylorBound3 hε)
  have hXsmooth :
      expectProd (rademacherEnsemble n) (fun x => smoothClipDistSq ε (evalPoly Q x)) ≤
        γ ^ (2 * d) := by
    refine (expectProd_mono _ fun x => (smoothClipDistSq_bounds hε (evalPoly Q x)).2.1).trans ?_
    exact rademacher_clipDistSq_trunc_noise_le hγ0 hγ1 hf
  have hYdiff :
      expectProd Y (fun y => clipDistSq (evalPoly Q y)) ≤
        expectProd Y (fun y => smoothClipDistSq ε (evalPoly Q y)) + ε ^ 2 := by
    have hpt : ∀ y : Fin n → ℝ,
        clipDistSq (evalPoly Q y) ≤ smoothClipDistSq ε (evalPoly Q y) + ε ^ 2 := fun y => by
      linarith [(smoothClipDistSq_bounds hε (evalPoly Q y)).2.2]
    calc
      expectProd Y (fun y => clipDistSq (evalPoly Q y))
          ≤ expectProd Y (fun y => smoothClipDistSq ε (evalPoly Q y) + ε ^ 2) :=
            expectProd_mono Y hpt
      _ = expectProd Y (fun y => smoothClipDistSq ε (evalPoly Q y)) + ε ^ 2 := by
            rw [expectProd_add, expectProd_const]
  have habs := abs_le.mp hlin
  have hlin' :
      ((144480 / ε) / 3) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ =
        (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ := by ring
  linarith [habs.1, hXsmooth, hYdiff, hlin']

/-- **MOO10 Sharp 4th-Order Clipping-Distance Invariance (symmetric ensembles `Y`):**
For symmetric ensembles (`𝔼[Y_i^3] = 0`, `𝔼[Y_i^4] ≤ B₄`, e.g., `stdBinomEnsemble m n` or
`discreteGauss3Ensemble n`), the dependence on `τ` improves from `√τ` to linear `τ`! -/
theorem moo10_clip_distance_invariance_order4 {n d : ℕ} {Y : Ensemble n} {C B₄ γ ε τ : ℝ}
    (hC : 3 ≤ C) (hB₄ : 1 ≤ B₄) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hτ : 0 ≤ τ)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (hYsym : ∀ i : Fin n, (Y i).expect (fun t => t ^ 3) = 0)
    (hY4 : ∀ i : Fin n, (Y i).expect (fun t => t ^ 4) ≤ B₄)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ) :
    expectProd Y
      (fun y => clipDistSq (evalPoly (truncPoly d (noisePoly γ (fourierCoeff f))) y)) ≤
      γ ^ (2 * d) + ε ^ 2 + (51800 / ε ^ 2) * B₄ * C ^ (2 * (d - 1)) * (d : ℝ) * τ := by
  let Q := truncPoly d (noisePoly γ (fourierCoeff f))
  have hγabs : |γ| ≤ 1 := abs_le.mpr ⟨by linarith, hγ1⟩
  have hradHC : ∀ i : Fin n, IsHypercontractive24 (rademacherEnsemble n i) C := by
    intro i
    refine
      { mean_zero := rademacherRV_isStandard.mean_zero
        second_moment_one := rademacherRV_isStandard.second_moment_one
        one_le_const := by linarith
        two_four_ineq := fun a b => by
          refine (rademacherRV_hypercontractive.two_four_ineq a b).trans ?_
          have hle : a ^ 2 + 3 * b ^ 2 ≤ a ^ 2 + C * b ^ 2 := by nlinarith [sq_nonneg b]
          exact sq_le_sq' (by nlinarith [sq_nonneg a, sq_nonneg b]) hle }
  have hrad4 : ∀ i : Fin n, (rademacherEnsemble n i).expect (fun t => t ^ 4) ≤ B₄ := by
    intro i; change rademacherRV.expect (fun t => t ^ 4) ≤ B₄
    rw [rademacherRV_fourth_moment]; exact hB₄
  have h3m : ∀ i : Fin n,
      (rademacherEnsemble n i).expect (fun t => t ^ 3) = (Y i).expect (fun t => t ^ 3) := by
    intro i; change rademacherRV.expect (fun t => t ^ 3) = _
    rw [rademacherRV_third_moment, hYsym i]
  have hvar : variance Q ≤ 1 :=
    (variance_trunc_noise_le hγabs (fourierCoeff f)).trans (fourier_l2Sq_le_one_of_Icc hf).2
  have hinfQ : ∀ i : Fin n, infCoord Q i ≤ τ := fun i =>
    (infCoord_trunc_noise_le hγabs (fourierCoeff f) i).trans (hinf i)
  have hlin := moo10_lindeberg_invariance_order4_var_le_one
    (by linarith : (1 : ℝ) ≤ C) (by linarith : (0 : ℝ) ≤ B₄) hτ
    hradHC hY h3m hrad4 hY4 (hasDegLe_truncPoly d _) hvar hinfQ
    (smoothClipDistSq_hasTaylorBound4 hε)
  have hXsmooth :
      expectProd (rademacherEnsemble n) (fun x => smoothClipDistSq ε (evalPoly Q x)) ≤
        γ ^ (2 * d) := by
    refine (expectProd_mono _ fun x => (smoothClipDistSq_bounds hε (evalPoly Q x)).2.1).trans ?_
    exact rademacher_clipDistSq_trunc_noise_le hγ0 hγ1 hf
  have hYdiff :
      expectProd Y (fun y => clipDistSq (evalPoly Q y)) ≤
        expectProd Y (fun y => smoothClipDistSq ε (evalPoly Q y)) + ε ^ 2 := by
    have hpt : ∀ y : Fin n → ℝ,
        clipDistSq (evalPoly Q y) ≤ smoothClipDistSq ε (evalPoly Q y) + ε ^ 2 := fun y => by
      linarith [(smoothClipDistSq_bounds hε (evalPoly Q y)).2.2]
    calc
      expectProd Y (fun y => clipDistSq (evalPoly Q y))
          ≤ expectProd Y (fun y => smoothClipDistSq ε (evalPoly Q y) + ε ^ 2) :=
            expectProd_mono Y hpt
      _ = expectProd Y (fun y => smoothClipDistSq ε (evalPoly Q y)) + ε ^ 2 := by
            rw [expectProd_add, expectProd_const]
  have habs := abs_le.mp hlin
  have hlin' :
      ((621600 / ε ^ 2) / 12) * B₄ * C ^ (2 * (d - 1)) * (d : ℝ) * τ =
        (51800 / ε ^ 2) * B₄ * C ^ (2 * (d - 1)) * (d : ℝ) * τ := by ring
  linarith [habs.1, hXsmooth, hYdiff, hlin']

/-! ## Section 3: Unconditional MOO10 Noise-Stability Invariance Theorem -/

/-- Elementary geometric-series bound: for `0 ≤ ρ < 1`, `0 ≤ γ ≤ 1`, and `k : ℕ`,
`0 ≤ ρ^k - ρ^k γ^(2 k) ≤ (ρ / (1 - ρ)) * (1 - γ^2)`. -/
private theorem rho_pow_sub_damped_le {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ ρ ^ k - ρ ^ k * (γ ^ 2) ^ k ∧
      ρ ^ k - ρ ^ k * (γ ^ 2) ^ k ≤ (ρ / (1 - ρ)) * (1 - γ ^ 2) := by
  have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith
  have hpow_le : (γ ^ 2) ^ k ≤ 1 := pow_le_one₀ hγ2_nn hγ2_le
  have hnn : 0 ≤ ρ ^ k - ρ ^ k * (γ ^ 2) ^ k := by
    have : ρ ^ k * (γ ^ 2) ^ k ≤ ρ ^ k * 1 := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hρ0 k)
    linarith
  refine ⟨hnn, ?_⟩
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, sub_self]
    have h1ρ : 0 < 1 - ρ := by linarith
    have h1γ : 0 ≤ 1 - γ ^ 2 := by linarith
    exact mul_nonneg (div_nonneg hρ0 (le_of_lt h1ρ)) h1γ
  | succ m =>
    have hbernoulli : 1 - (γ ^ 2) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * (1 - γ ^ 2) := by
      clear hnn hpow_le
      induction m with
      | zero => simp
      | succ j ih =>
        have hstep : 1 - (γ ^ 2) ^ (j + 2) =
            (1 - (γ ^ 2) ^ (j + 1)) + (γ ^ 2) ^ (j + 1) * (1 - γ ^ 2) := by ring
        rw [hstep]
        have h1 : (γ ^ 2) ^ (j + 1) * (1 - γ ^ 2) ≤ 1 * (1 - γ ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hγ2_nn hγ2_le) (by linarith)
        have hcast : ((j + 2 : ℕ) : ℝ) * (1 - γ ^ 2) =
            ((j + 1 : ℕ) : ℝ) * (1 - γ ^ 2) + 1 * (1 - γ ^ 2) := by push_cast; ring
        linarith
    have hkrho : ((m + 1 : ℕ) : ℝ) * ρ ^ m ≤ 1 / (1 - ρ) := by
      have hsum : ((m + 1 : ℕ) : ℝ) * ρ ^ m ≤ ∑ j ∈ Finset.range (m + 1), ρ ^ j := by
        calc
          ((m + 1 : ℕ) : ℝ) * ρ ^ m = ∑ _j ∈ Finset.range (m + 1), ρ ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range (m + 1), ρ ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact pow_le_pow_of_le_one hρ0 (le_of_lt hρ1) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have hgeom : (1 - ρ) * (∑ j ∈ Finset.range (m + 1), ρ ^ j) = 1 - ρ ^ (m + 1) := by
        have h := geom_sum_mul ρ (m + 1)
        linarith
      have h1ρ : 0 < 1 - ρ := by linarith
      have hbound : (1 - ρ) * (((m + 1 : ℕ) : ℝ) * ρ ^ m) ≤ 1 := by
        calc
          (1 - ρ) * (((m + 1 : ℕ) : ℝ) * ρ ^ m)
              ≤ (1 - ρ) * (∑ j ∈ Finset.range (m + 1), ρ ^ j) :=
                mul_le_mul_of_nonneg_left hsum (le_of_lt h1ρ)
          _ = 1 - ρ ^ (m + 1) := hgeom
          _ ≤ 1 := by linarith [pow_nonneg hρ0 (m + 1)]
      exact (le_div_iff₀ h1ρ).mpr (by linarith)
    calc
      ρ ^ (m + 1) - ρ ^ (m + 1) * (γ ^ 2) ^ (m + 1)
          = ρ ^ (m + 1) * (1 - (γ ^ 2) ^ (m + 1)) := by ring
      _ ≤ ρ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbernoulli (pow_nonneg hρ0 _)
      _ = (ρ * (((m + 1 : ℕ) : ℝ) * ρ ^ m)) * (1 - γ ^ 2) := by rw [pow_succ]; ring
      _ ≤ (ρ * (1 / (1 - ρ))) * (1 - γ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkrho hρ0) (by linarith)
      _ = (ρ / (1 - ρ)) * (1 - γ ^ 2) := by ring

/-- **Explicit Quantitative MOO10 Noise-Stability Invariance Theorem:**
For any `[0, 1]`-valued `f` with `max_i Inf_i(f) ≤ τ`, `0 ≤ ρ < 1`, damping `0 ≤ γ ≤ 1`,
degree cutoff `d`, smoothing `ε > 0`, and any `(C, B₃)`-hypercontractive ensemble `Y`
(`3 ≤ C`, `1 ≤ B₃`), letting `Q = (T_γ f)^{≤ d}` and `g = clip01 ∘ Q`:
1. `0 ≤ g y ≤ 1` for every `y`,
2. `𝔼_Y[dist(Q(Y), [0, 1])^2] ≤ δ`,
3. `|𝔼_Y[g(Y)] - 𝔼[f]| ≤ √δ`,
4. `|Stab_ρ(f) - Stab_ρ^Y(g)| ≤ (ρ / (1 - ρ)) · (1 - γ^2) + (ρ γ^2)^d + 2 · √δ`. -/
theorem moo10_noise_stability_invariance_explicit {n d : ℕ} {Y : Ensemble n}
    {C B₃ ρ γ ε τ : ℝ}
    (hC : 3 ≤ C) (hB₃ : 1 ≤ B₃)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ) :
    let Q := truncPoly d (noisePoly γ (fourierCoeff f))
    let g : (Fin n → ℝ) → ℝ := fun y => clip01 (evalPoly Q y)
    let δ := γ ^ (2 * d) + ε ^ 2 + (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ
    (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
    expectProd Y (fun y => clipDistSq (evalPoly Q y)) ≤ δ ∧
    |expectProd Y g - expectBool f| ≤ Real.sqrt δ ∧
    |noiseStab ρ f - ensembleNoiseStab Y ρ g| ≤
      (ρ / (1 - ρ)) * (1 - γ ^ 2) + (ρ * γ ^ 2) ^ d + 2 * Real.sqrt δ := by
  intro Q g δ
  have hstdY : IsStandardEnsemble Y := fun i => (hY i).toIsStandardRV
  have hgIcc : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => clip01_mem_Icc _
  have hclip : expectProd Y (fun y => clipDistSq (evalPoly Q y)) ≤ δ :=
    moo10_clip_distance_invariance_order3 hC hB₃ hγ0 hγ1 hε hY hY3 hf hinf
  have hmean : |expectProd Y g - expectBool f| ≤ Real.sqrt δ := by
    have hQmean : expectProd Y (evalPoly Q) = expectBool f := by
      rw [expectProd_evalPoly hstdY]
      simp [Q, truncPoly, noisePoly, fourierCoeff, monomial_empty]
    have hdiff : expectProd Y g - expectBool f = expectProd Y (fun y => g y - evalPoly Q y) := by
      rw [← hQmean, expectProd_sub]
    rw [hdiff]
    have hcs := expectProd_cauchy_schwarz Y (fun _ => (1 : ℝ)) (fun y => g y - evalPoly Q y)
    have h1 : (fun y : Fin n → ℝ => (1 : ℝ) * (g y - evalPoly Q y)) =
        fun y => g y - evalPoly Q y := by ext y; ring
    have h2 : (fun _ : Fin n → ℝ => (1 : ℝ) ^ 2) = fun _ => (1 : ℝ) := by ext y; ring
    have h3 : (fun y : Fin n → ℝ => (g y - evalPoly Q y) ^ 2) =
        fun y => clipDistSq (evalPoly Q y) := by
      ext y; unfold g clipDistSq; ring
    rw [h1, h2, h3, expectProd_const, one_mul] at hcs
    calc
      |expectProd Y (fun y => g y - evalPoly Q y)|
          = Real.sqrt ((expectProd Y (fun y => g y - evalPoly Q y)) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (expectProd Y (fun y => clipDistSq (evalPoly Q y))) :=
            Real.sqrt_le_sqrt hcs
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hclip
  have hstab : |noiseStab ρ f - ensembleNoiseStab Y ρ g| ≤
      (ρ / (1 - ρ)) * (1 - γ ^ 2) + (ρ * γ ^ 2) ^ d + 2 * Real.sqrt δ := by
    have hstep1 : |noiseStab ρ f - ensembleNoiseStab Y ρ (evalPoly Q)| ≤
        (ρ / (1 - ρ)) * (1 - γ ^ 2) + (ρ * γ ^ 2) ^ d := by
      rw [ensembleNoiseStab_evalPoly hstdY]
      unfold noiseStab
      rw [← Finset.sum_sub_distrib]
      have hsum_split :
          (∑ S : Finset (Fin n), (ρ ^ S.card * (fourierCoeff f S) ^ 2 - ρ ^ S.card * (Q S) ^ 2)) =
            (∑ S : Finset (Fin n),
              (ρ ^ S.card - ρ ^ S.card * (γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2) +
            (∑ S : Finset (Fin n),
              (if S.card ≤ d then (0 : ℝ) else (ρ * γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold Q truncPoly noisePoly
        by_cases hcard : S.card ≤ d
        · simp only [hcard, ite_true, zero_mul, add_zero, mul_pow, ← pow_mul, mul_comm S.card 2]
          rw [pow_mul]
          ring
        · simp only [hcard, ite_false, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, mul_pow]
          ring
      rw [hsum_split]
      have hl2 : l2Sq (fourierCoeff f) ≤ 1 := (fourier_l2Sq_le_one_of_Icc hf).1
      have hterm1 :
          |∑ S : Finset (Fin n),
              (ρ ^ S.card - ρ ^ S.card * (γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2| ≤
            (ρ / (1 - ρ)) * (1 - γ ^ 2) := by
        have hnn : 0 ≤ ∑ S : Finset (Fin n),
            (ρ ^ S.card - ρ ^ S.card * (γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2 :=
          Finset.sum_nonneg fun S _ =>
            mul_nonneg (rho_pow_sub_damped_le hρ0 hρ1 hγ0 hγ1 S.card).1 (sq_nonneg _)
        rw [abs_of_nonneg hnn]
        calc
          (∑ S : Finset (Fin n),
              (ρ ^ S.card - ρ ^ S.card * (γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2)
              ≤ ∑ S : Finset (Fin n), ((ρ / (1 - ρ)) * (1 - γ ^ 2)) * (fourierCoeff f S) ^ 2 := by
                refine Finset.sum_le_sum fun S _ =>
                  mul_le_mul_of_nonneg_right
                    (rho_pow_sub_damped_le hρ0 hρ1 hγ0 hγ1 S.card).2 (sq_nonneg _)
          _ = ((ρ / (1 - ρ)) * (1 - γ ^ 2)) * l2Sq (fourierCoeff f) := by
                rw [← Finset.mul_sum]; rfl
          _ ≤ ((ρ / (1 - ρ)) * (1 - γ ^ 2)) * 1 := by
                have hcoeff_nn : 0 ≤ (ρ / (1 - ρ)) * (1 - γ ^ 2) :=
                  mul_nonneg (div_nonneg hρ0 (by linarith)) (by nlinarith)
                exact mul_le_mul_of_nonneg_left hl2 hcoeff_nn
          _ = (ρ / (1 - ρ)) * (1 - γ ^ 2) := mul_one _
      have hterm2 :
          |∑ S : Finset (Fin n),
              (if S.card ≤ d then (0 : ℝ) else (ρ * γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2| ≤
            (ρ * γ ^ 2) ^ d := by
        have hργ0 : 0 ≤ ρ * γ ^ 2 := mul_nonneg hρ0 (sq_nonneg γ)
        have hργ1 : ρ * γ ^ 2 ≤ 1 := by nlinarith [sq_nonneg γ]
        have hnn : 0 ≤ ∑ S : Finset (Fin n),
            (if S.card ≤ d then (0 : ℝ) else (ρ * γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2 := by
          refine Finset.sum_nonneg fun S _ => ?_
          split_ifs
          · simp
          · exact mul_nonneg (pow_nonneg hργ0 _) (sq_nonneg _)
        rw [abs_of_nonneg hnn]
        calc
          (∑ S : Finset (Fin n),
              (if S.card ≤ d then (0 : ℝ) else (ρ * γ ^ 2) ^ S.card) * (fourierCoeff f S) ^ 2)
              ≤ ∑ S : Finset (Fin n), (ρ * γ ^ 2) ^ d * (fourierCoeff f S) ^ 2 := by
                refine Finset.sum_le_sum fun S _ => ?_
                split_ifs with hcard
                · simp; exact mul_nonneg (pow_nonneg hργ0 _) (sq_nonneg _)
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hργ0 hργ1 (Nat.le_of_not_ge hcard)) (sq_nonneg _)
          _ = (ρ * γ ^ 2) ^ d * l2Sq (fourierCoeff f) := by rw [← Finset.mul_sum]; rfl
          _ ≤ (ρ * γ ^ 2) ^ d * 1 := mul_le_mul_of_nonneg_left hl2 (pow_nonneg hργ0 _)
          _ = (ρ * γ ^ 2) ^ d := mul_one _
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hstep2 : |ensembleNoiseStab Y ρ (evalPoly Q) - ensembleNoiseStab Y ρ g| ≤
        2 * Real.sqrt δ := by
      have hQ2 : expectProd Y (fun y => (evalPoly Q y) ^ 2) ≤ 1 := by
        rw [expectProd_evalPoly_sq hstdY]
        exact (l2Sq_trunc_noise_le (abs_le.mpr ⟨by linarith, hγ1⟩) (fourierCoeff f)).trans
          (fourier_l2Sq_le_one_of_Icc hf).1
      have hg2 : expectProd Y (fun y => (g y) ^ 2) ≤ 1 := by
        calc
          expectProd Y (fun y => (g y) ^ 2) ≤ expectProd Y (fun _ => (1 : ℝ)) :=
            expectProd_mono Y fun y => by nlinarith [(hgIcc y).1, (hgIcc y).2]
          _ = 1 := expectProd_const Y 1
      have hcont := abs_ensembleNoiseStab_sub_le Y hρ0 (le_of_lt hρ1) hQ2 hg2
      have hdiff_eq : (fun y => (evalPoly Q y - g y) ^ 2) = fun y => clipDistSq (evalPoly Q y) :=
        rfl
      rw [hdiff_eq] at hcont
      exact hcont.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hclip) (by norm_num))
    calc
      |noiseStab ρ f - ensembleNoiseStab Y ρ g|
          = |(noiseStab ρ f - ensembleNoiseStab Y ρ (evalPoly Q)) +
              (ensembleNoiseStab Y ρ (evalPoly Q) - ensembleNoiseStab Y ρ g)| := by ring_nf
      _ ≤ |noiseStab ρ f - ensembleNoiseStab Y ρ (evalPoly Q)| +
          |ensembleNoiseStab Y ρ (evalPoly Q) - ensembleNoiseStab Y ρ g| := abs_add_le _ _
      _ ≤ ((ρ / (1 - ρ)) * (1 - γ ^ 2) + (ρ * γ ^ 2) ^ d) + 2 * Real.sqrt δ :=
            add_le_add hstep1 hstep2
      _ = (ρ / (1 - ρ)) * (1 - γ ^ 2) + (ρ * γ ^ 2) ^ d + 2 * Real.sqrt δ := by ring
  exact ⟨hgIcc, hclip, hmean, hstab⟩

/-- **Headline MOO10 Noise-Stability Invariance Theorem (Theorem 4.4 / 3.20 — UNCONDITIONAL):**
For every `0 ≤ ρ < 1`, hypercontractivity parameters `C ≥ 3`, `B₃ ≥ 1`, and tolerance `η > 0`,
there exist dimension-independent parameters `γ ∈ (0, 1)`, `d : ℕ`, and `τ₀ > 0` such that
for EVERY dimension `n`, EVERY `[0, 1]`-valued `f : {0, 1}^n → [0, 1]` with
`max_i Inf_i(f) ≤ τ₀`, and EVERY `(C, B₃)`-hypercontractive ensemble `Y : Ensemble n`, the
clipped extension `g = clip01 ∘ (T_γ f)^{≤ d}` satisfies:
- `0 ≤ g y ≤ 1`,
- `𝔼_Y[dist((T_γ f)^{≤ d}(Y), [0, 1])^2] ≤ η`,
- `|𝔼_Y[g(Y)] - 𝔼[f]| ≤ η`, AND
- `|Stab_ρ(f) - Stab_ρ^Y(g)| ≤ η`. -/
theorem moo10_noise_stability_invariance {C B₃ ρ η : ℝ}
    (hC : 3 ≤ C) (hB₃ : 1 ≤ B₃) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ (γ : ℝ) (d : ℕ) (τ₀ : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < τ₀ ∧
      ∀ (n : ℕ) (Y : Ensemble n)
        (_hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
        (_hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
        (f : (Fin n → Bool) → ℝ)
        (_hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
        (_hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀),
        let Q := truncPoly d (noisePoly γ (fourierCoeff f))
        let g : (Fin n → ℝ) → ℝ := fun y => clip01 (evalPoly Q y)
        (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
        expectProd Y (fun y => clipDistSq (evalPoly Q y)) ≤ η ∧
        |expectProd Y g - expectBool f| ≤ η ∧
        |noiseStab ρ f - ensembleNoiseStab Y ρ g| ≤ η := by
  -- Step 1: Choose target `δ₀ > 0` with `δ₀ ≤ η` and `2 * √δ₀ ≤ η / 3`.
  set s := min η (η / 6)
  have hs : 0 < s := lt_min hη (by linarith)
  set δ₀ := min η (s ^ 2)
  have hδ₀ : 0 < δ₀ := lt_min hη (sq_pos_of_pos hs)
  have hsqrtδ₀ : Real.sqrt δ₀ ≤ η / 6 := by
    calc
      Real.sqrt δ₀ ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = s := Real.sqrt_sq (le_of_lt hs)
      _ ≤ η / 6 := min_le_right _ _
  -- Step 2: Choose `γ ∈ (0, 1)` so `(ρ / (1 - ρ)) * (1 - γ^2) ≤ η / 3`.
  set α := min (1 / 2) ((η / 3) * (1 - ρ) / (ρ + 1))
  have hα0 : 0 < α := lt_min (by norm_num) (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hα1 : α ≤ 1 / 2 := min_le_left _ _
  set γ := Real.sqrt (1 - α)
  have h1α : 0 < 1 - α := by linarith
  have hγ0 : 0 < γ := Real.sqrt_pos.mpr h1α
  have hγsq : γ ^ 2 = 1 - α := Real.sq_sqrt (le_of_lt h1α)
  have hγ1 : γ < 1 := by
    have hlt : γ ^ 2 < 1 ^ 2 := by rw [hγsq]; linarith
    nlinarith [hγ0]
  have hterm_γ : (ρ / (1 - ρ)) * (1 - γ ^ 2) ≤ η / 3 := by
    rw [hγsq]
    have h1 : 1 - (1 - α) = α := by ring
    rw [h1]
    have hαle : α ≤ (η / 3) * (1 - ρ) / (ρ + 1) := min_le_right _ _
    have h1ρ : 0 < 1 - ρ := by linarith
    have hρ1p : 0 < ρ + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hαle (div_nonneg hρ0 (le_of_lt h1ρ))
    refine hmul.trans ?_
    have hrew : (ρ / (1 - ρ)) * ((η / 3) * (1 - ρ) / (ρ + 1)) = (η / 3) * (ρ / (ρ + 1)) := by
      field_simp [ne_of_gt h1ρ, ne_of_gt hρ1p]
    rw [hrew]
    have hfrac : ρ / (ρ + 1) ≤ 1 := (div_le_one hρ1p).mpr (by linarith)
    nlinarith
  -- Step 3: Choose `d : ℕ` so `(γ^2)^d ≤ min (δ₀ / 3) (η / 3)`.
  have hγ2_lt : γ ^ 2 < 1 := by rw [hγsq]; linarith
  have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (lt_min (by linarith : 0 < δ₀ / 3) (by linarith : 0 < η / 3))
    hγ2_lt
  have hγ2d : γ ^ (2 * d) ≤ δ₀ / 3 := by
    rw [pow_mul]
    exact le_of_lt (lt_of_lt_of_le hd (min_le_left _ _))
  have hργd : (ρ * γ ^ 2) ^ d ≤ η / 3 := by
    have hle1 : (ρ * γ ^ 2) ^ d ≤ (γ ^ 2) ^ d :=
      pow_le_pow_left₀ (mul_nonneg hρ0 hγ2_nn) (by nlinarith) d
    exact hle1.trans (le_of_lt (lt_of_lt_of_le hd (min_le_right _ _)))
  -- Step 4: Choose `ε = √(δ₀ / 3) > 0` so `ε^2 = δ₀ / 3`.
  set ε := Real.sqrt (δ₀ / 3)
  have hε : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  have hε2 : ε ^ 2 = δ₀ / 3 := Real.sq_sqrt (by linarith)
  -- Step 5: Choose `τ₀ > 0` so `(48160 / ε) * B₃ * C^(d - 1) * d * √τ₀ ≤ δ₀ / 3`.
  set M := (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) + 1
  have hMpos : 0 < M := by
    have hCnn : 0 ≤ C := by linarith
    have hBnn : 0 ≤ B₃ := by linarith
    have h1 : 0 ≤ (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) := by positivity
    linarith
  set τ₀ := ((δ₀ / 3) / M) ^ 2
  have hτ₀ : 0 < τ₀ := sq_pos_of_pos (div_pos (by linarith) hMpos)
  refine ⟨γ, d, τ₀, hγ0, hγ1, hτ₀, ?_⟩
  intro n Y hY hY3 f hf hinf
  have hexp := moo10_noise_stability_invariance_explicit (d := d) hC hB₃ hρ0 hρ1
    (le_of_lt hγ0) (le_of_lt hγ1) hε hY hY3 hf hinf
  set δ := γ ^ (2 * d) + ε ^ 2 + (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ₀
  have hlin_bd : (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ₀ ≤ δ₀ / 3 := by
    have hsqτ : Real.sqrt τ₀ = (δ₀ / 3) / M :=
      Real.sqrt_sq (le_of_lt (div_pos (by linarith) hMpos))
    rw [hsqτ]
    have hleM : (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) ≤ M := by linarith
    calc
      (48160 / ε) * B₃ * C ^ (d - 1) * (d : ℝ) * ((δ₀ / 3) / M)
          ≤ M * ((δ₀ / 3) / M) :=
            mul_le_mul_of_nonneg_right hleM (le_of_lt (div_pos (by linarith) hMpos))
      _ = δ₀ / 3 := mul_div_cancel₀ _ (ne_of_gt hMpos)
  have hδ_le : δ ≤ δ₀ := by
    dsimp only [δ]
    linarith [hγ2d, hε2, hlin_bd]
  have hsqrt_le : Real.sqrt δ ≤ η / 6 :=
    (Real.sqrt_le_sqrt hδ_le).trans hsqrtδ₀
  refine ⟨hexp.1, ?_, ?_, ?_⟩
  · exact hexp.2.1.trans (hδ_le.trans (min_le_left _ _))
  · exact hexp.2.2.1.trans (hsqrt_le.trans (by linarith))
  · exact hexp.2.2.2.trans (by linarith [hterm_γ, hργd, hsqrt_le])

/-- Concrete specialization of `moo10_noise_stability_invariance` to the standardized `m`-bit
binomial CLT ensemble `stdBinomEnsemble m n` (uniform in both `n` and `m ≥ 1`!). -/
theorem moo10_noise_stability_invariance_stdBinom {ρ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) :
    ∃ (γ : ℝ) (d : ℕ) (τ₀ : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < τ₀ ∧
      ∀ (n m : ℕ) (_hm : 1 ≤ m) (f : (Fin n → Bool) → ℝ)
        (_hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
        (_hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀),
        let Q := truncPoly d (noisePoly γ (fourierCoeff f))
        let g : (Fin n → ℝ) → ℝ := fun y => clip01 (evalPoly Q y)
        (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
        expectProd (stdBinomEnsemble m n) (fun y => clipDistSq (evalPoly Q y)) ≤ η ∧
        |expectProd (stdBinomEnsemble m n) g - expectBool f| ≤ η ∧
        |noiseStab ρ f - ensembleNoiseStab (stdBinomEnsemble m n) ρ g| ≤ η := by
  obtain ⟨γ, d, τ₀, hγ0, hγ1, hτ₀, hmain⟩ :=
    moo10_noise_stability_invariance (C := 3) (B₃ := 2) (by norm_num) (by norm_num) hρ0 hρ1 hη
  refine ⟨γ, d, τ₀, hγ0, hγ1, hτ₀, ?_⟩
  intro n m hm f hf hinf
  have hY : ∀ i : Fin n, IsHypercontractive24 (stdBinomEnsemble m n i) 3 :=
    fun _ => stdBinomRV_hypercontractive hm
  have hY3 : ∀ i : Fin n, (stdBinomEnsemble m n i).expect (fun t => |t| ^ 3) ≤ 2 := by
    intro _
    change (stdBinomRV m).expect (fun t => |t| ^ 3) ≤ 2
    have h1 := (stdBinomRV_isStandard hm).expect_abs_cube_le_sqrt (stdBinomRV_fourth_moment_le_three hm)
    have h2 : Real.sqrt 3 ≤ 2 := by
      calc
        Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h1.trans h2
  exact hmain n (stdBinomEnsemble m n) hY hY3 f hf hinf

/-! ## Section 4: Concrete sharpness witnesses (`Dictator`, `MAJ_3`, `PARITY_n`) -/

/-- `±1`-valued dictator function `x ↦ x_i`. -/
def dictatorPM {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ := boolToSign (x i)

/-- `[0, 1]`-valued dictator function `x ↦ (1 + x_i) / 2`. -/
def dictator01 {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ := (1 + boolToSign (x i)) / 2

/-- `±1`-valued 3-bit Majority function `MAJ_3(x_0, x_1, x_2)`. -/
def maj3PM (x : Fin 3 → Bool) : ℝ :=
  (1 / 2) * (boolToSign (x 0) + boolToSign (x 1) + boolToSign (x 2) -
    boolToSign (x 0) * boolToSign (x 1) * boolToSign (x 2))

/-- `[0, 1]`-valued 3-bit Majority function `(1 + MAJ_3) / 2`. -/
def maj3_01 (x : Fin 3 → Bool) : ℝ := (1 + maj3PM x) / 2

/-- `±1`-valued `n`-bit Parity function `∏_i x_i`. -/
def parityPM (n : ℕ) (x : Fin n → Bool) : ℝ := monomial Finset.univ (boolVecToSign x)

/-- Uniqueness of multilinear Fourier coefficients on `{0, 1}^n`. -/
theorem fourierCoeff_evalPoly_eq {n : ℕ} (Q : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => evalPoly Q (boolVecToSign x)) S = Q S := by
  unfold fourierCoeff
  rw [← expectProd_rademacher_eq_expectBool (fun x => evalPoly Q x * monomial S x)]
  have hstd : IsStandardEnsemble (rademacherEnsemble n) := fun _ => rademacherRV_isStandard
  have hmon : monomial S = evalPoly (fun T => if T = S then 1 else 0) := by
    ext x
    unfold evalPoly
    simp
  rw [hmon, expectProd_evalPoly_mul hstd]
  simp

/-- Exact Fourier coefficients of `dictatorPM i`. -/
theorem fourierCoeff_dictatorPM {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (dictatorPM i) S = if S = {i} then 1 else 0 := by
  have heq : dictatorPM i = fun x => evalPoly (fun T => if T = {i} then 1 else 0) (boolVecToSign x) := by
    ext x
    unfold dictatorPM evalPoly
    simp [monomial, boolVecToSign]
  rw [heq, fourierCoeff_evalPoly_eq]

/-- Coordinate `i` of `dictatorPM i` has influence `1`. -/
theorem infCoord_dictatorPM {n : ℕ} (i : Fin n) :
    infCoord (fourierCoeff (dictatorPM i)) i = 1 := by
  unfold infCoord
  simp_rw [fourierCoeff_dictatorPM]
  rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩)).elim

/-- Exact noise stability of `dictatorPM i`: `Stab_ρ(Dictator) = ρ`. -/
theorem noiseStab_dictatorPM {n : ℕ} (i : Fin n) (ρ : ℝ) :
    noiseStab ρ (dictatorPM i) = ρ := by
  unfold noiseStab
  simp_rw [fourierCoeff_dictatorPM]
  rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact noise stability of `[0, 1]`-valued `dictator01 i`: `1/4 + (1/4) ρ`. -/
theorem noiseStab_dictator01 {n : ℕ} (i : Fin n) (ρ : ℝ) :
    noiseStab ρ (dictator01 i) = 1 / 4 + (1 / 4) * ρ := by
  have heq : dictator01 i = fun x =>
      evalPoly (fun T => if T = ∅ then 1 / 2 else if T = {i} then 1 / 2 else 0) (boolVecToSign x) := by
    ext x
    unfold dictator01 evalPoly
    have hne : ({i} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ({i} : Finset (Fin n))⟩)]
    have hrest :
        (∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))).erase {i},
            (if S = ∅ then (1 / 2 : ℝ) else if S = {i} then 1 / 2 else 0) *
              monomial S (boolVecToSign x)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have h1 : S ≠ {i} := (Finset.mem_erase.mp hS).1
      have h2 : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
      simp [h1, h2]
    rw [hrest, add_zero]
    simp [hne, monomial, boolVecToSign]
    ring
  unfold noiseStab
  simp_rw [heq, fourierCoeff_evalPoly_eq]
  have hne : ({i} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ({i} : Finset (Fin n))⟩)]
  have hrest :
      (∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))).erase {i},
          ρ ^ S.card * (if S = ∅ then (1 / 2 : ℝ) else if S = {i} then 1 / 2 else 0) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have h1 : S ≠ {i} := (Finset.mem_erase.mp hS).1
    have h2 : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
    simp [h1, h2]
  rw [hrest, add_zero]
  simp [hne]
  ring

/-- `maj3PM` takes values in `{-1, +1}` and agrees with the 3-bit Boolean majority vote. -/
theorem maj3PM_eq_vote (x : Fin 3 → Bool) :
    maj3PM x = if (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) then -1 else 1 := by
  unfold maj3PM boolToSign
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- Explicit Fourier spectrum of `maj3PM`. -/
def maj3Poly : Finset (Fin 3) → ℝ :=
  fun S => if S.card = 1 then 1 / 2 else if S.card = 3 then -(1 / 2) else 0

/-- Explicit 8-term expansion of a sum over `Finset (Fin 3)`. -/
private theorem sum_finset_fin3 (g : Finset (Fin 3) → ℝ) :
    (∑ S : Finset (Fin 3), g S) =
      g ∅ + g {0} + g {1} + g {2} + g {0, 1} + g {0, 2} + g {1, 2} + g {0, 1, 2} := by
  have huniv :
      (Finset.univ : Finset (Finset (Fin 3))) =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- `maj3PM` equals `evalPoly maj3Poly`. -/
theorem maj3PM_eq_evalPoly (x : Fin 3 → Bool) :
    maj3PM x = evalPoly maj3Poly (boolVecToSign x) := by
  unfold evalPoly maj3PM
  rw [sum_finset_fin3]
  have hcards :
      maj3Poly ∅ = 0 ∧
      maj3Poly {0} = 1 / 2 ∧
      maj3Poly {1} = 1 / 2 ∧
      maj3Poly {2} = 1 / 2 ∧
      maj3Poly {0, 1} = 0 ∧
      maj3Poly {0, 2} = 0 ∧
      maj3Poly {1, 2} = 0 ∧
      maj3Poly {0, 1, 2} = -(1 / 2) := by
    unfold maj3Poly; norm_num
  have hp0 : monomial ({0} : Finset (Fin 3)) (boolVecToSign x) = boolToSign (x 0) := by
    simp [monomial, boolVecToSign]
  have hp1 : monomial ({1} : Finset (Fin 3)) (boolVecToSign x) = boolToSign (x 1) := by
    simp [monomial, boolVecToSign]
  have hp2 : monomial ({2} : Finset (Fin 3)) (boolVecToSign x) = boolToSign (x 2) := by
    simp [monomial, boolVecToSign]
  have hp3 : monomial ({0, 1, 2} : Finset (Fin 3)) (boolVecToSign x) =
      boolToSign (x 0) * boolToSign (x 1) * boolToSign (x 2) := by
    unfold monomial boolVecToSign
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1,
    hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2.1, hcards.2.2.2.2.2.2.2, hp0, hp1, hp2, hp3]
  ring

/-- Exact Fourier coefficients of `maj3PM`. -/
theorem fourierCoeff_maj3PM (S : Finset (Fin 3)) :
    fourierCoeff maj3PM S = maj3Poly S := by
  have heq : maj3PM = fun x => evalPoly maj3Poly (boolVecToSign x) := funext maj3PM_eq_evalPoly
  rw [heq, fourierCoeff_evalPoly_eq]

/-- Every coordinate of `MAJ_3` has influence `1 / 2`. -/
theorem infCoord_maj3PM (i : Fin 3) :
    infCoord (fourierCoeff maj3PM) i = 1 / 2 := by
  unfold infCoord
  simp_rw [fourierCoeff_maj3PM]
  have hcards :
      maj3Poly {0} = 1 / 2 ∧
      maj3Poly {1} = 1 / 2 ∧
      maj3Poly {2} = 1 / 2 ∧
      maj3Poly {0, 1} = 0 ∧
      maj3Poly {0, 2} = 0 ∧
      maj3Poly {1, 2} = 0 ∧
      maj3Poly {0, 1, 2} = -(1 / 2) := by
    unfold maj3Poly; norm_num
  fin_cases i
  · change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => (0 : Fin 3) ∈ S),
        (maj3Poly S) ^ 2) = 1 / 2
    have hf : Finset.univ.filter (fun S : Finset (Fin 3) => (0 : Fin 3) ∈ S) =
        {{0}, {0, 1}, {0, 2}, {0, 1, 2}} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hcards.1, hcards.2.2.2.1, hcards.2.2.2.2.1, hcards.2.2.2.2.2.2]; norm_num
  · change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => (1 : Fin 3) ∈ S),
        (maj3Poly S) ^ 2) = 1 / 2
    have hf : Finset.univ.filter (fun S : Finset (Fin 3) => (1 : Fin 3) ∈ S) =
        {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hcards.2.1, hcards.2.2.2.1, hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2]; norm_num
  · change (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S),
        (maj3Poly S) ^ 2) = 1 / 2
    have hf : Finset.univ.filter (fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S) =
        {{2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hcards.2.2.1, hcards.2.2.2.2.1, hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2]; norm_num

/-- Exact noise stability of 3-bit Majority: `Stab_ρ(MAJ_3) = (3 / 4) ρ + (1 / 4) ρ^3`. -/
theorem noiseStab_maj3PM (ρ : ℝ) :
    noiseStab ρ maj3PM = (3 / 4) * ρ + (1 / 4) * ρ ^ 3 := by
  unfold noiseStab
  simp_rw [fourierCoeff_maj3PM]
  rw [sum_finset_fin3]
  have hcards :
      maj3Poly ∅ = 0 ∧
      maj3Poly {0} = 1 / 2 ∧
      maj3Poly {1} = 1 / 2 ∧
      maj3Poly {2} = 1 / 2 ∧
      maj3Poly {0, 1} = 0 ∧
      maj3Poly {0, 2} = 0 ∧
      maj3Poly {1, 2} = 0 ∧
      maj3Poly {0, 1, 2} = -(1 / 2) := by
    unfold maj3Poly; norm_num
  have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1,
    hcards.2.2.2.2.2.1, hcards.2.2.2.2.2.2.1, hcards.2.2.2.2.2.2.2, hc3]
  simp only [Finset.card_singleton, pow_one]
  ring

/-- Exact noise stability of `[0, 1]`-valued `maj3_01`: `1/4 + (3/16) ρ + (1/16) ρ^3`. -/
theorem noiseStab_maj3_01 (ρ : ℝ) :
    noiseStab ρ maj3_01 = 1 / 4 + (3 / 16) * ρ + (1 / 16) * ρ ^ 3 := by
  let P : Finset (Fin 3) → ℝ := fun S => if S = ∅ then 1 / 2 else (1 / 2) * maj3Poly S
  have heq : maj3_01 = fun x => evalPoly P (boolVecToSign x) := by
    ext x
    unfold maj3_01
    rw [maj3PM_eq_evalPoly]
    unfold evalPoly P
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 3)))]
    have hrest :
        (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin 3)),
            (if S = ∅ then (1 / 2 : ℝ) else (1 / 2) * maj3Poly S) *
              monomial S (boolVecToSign x)) =
          (1 / 2) * ∑ S : Finset (Fin 3), maj3Poly S * monomial S (boolVecToSign x) := by
      rw [Finset.mul_sum]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 3)))]
      have h0 : maj3Poly ∅ = 0 := by simp [maj3Poly]
      rw [h0, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      simp [hne]; ring
    rw [hrest]
    simp [monomial_empty]
    ring
  unfold noiseStab
  simp_rw [heq, fourierCoeff_evalPoly_eq]
  rw [sum_finset_fin3]
  have hP :
      P ∅ = 1 / 2 ∧
      P {0} = 1 / 4 ∧
      P {1} = 1 / 4 ∧
      P {2} = 1 / 4 ∧
      P {0, 1} = 0 ∧
      P {0, 2} = 0 ∧
      P {1, 2} = 0 ∧
      P {0, 1, 2} = -(1 / 4) := by
    unfold P maj3Poly; norm_num
  have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2, hc3]
  simp only [Finset.card_empty, Finset.card_singleton, pow_zero, pow_one]
  ring

/-- **Strict necessity of low influences:** For every `0 < ρ < 1`, Dictator strictly beats
`MAJ_3` in noise stability (`Stab_ρ(MAJ_3) < Stab_ρ(Dictator)` with gap `(1/4) ρ (1 - ρ^2)`). -/
theorem dictator_strictly_beats_maj3 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStab ρ maj3PM < noiseStab ρ (dictatorPM (0 : Fin 3)) ∧
    noiseStab ρ (dictatorPM (0 : Fin 3)) - noiseStab ρ maj3PM = (1 / 4) * ρ * (1 - ρ ^ 2) := by
  rw [noiseStab_maj3PM, noiseStab_dictatorPM]
  constructor
  · have hpos : 0 < (1 / 4) * ρ * (1 - ρ ^ 2) := by nlinarith
    linarith
  · ring

/-- Exact Fourier coefficients of `n`-bit Parity. -/
theorem fourierCoeff_parityPM (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (parityPM n) S = if S = Finset.univ then 1 else 0 := by
  have heq : parityPM n = fun x =>
      evalPoly (fun T => if T = Finset.univ then 1 else 0) (boolVecToSign x) := by
    ext x; unfold parityPM evalPoly; simp
  rw [heq, fourierCoeff_evalPoly_eq]

/-- Every coordinate of `PARITY_n` has unit influence `1`. -/
theorem infCoord_parityPM (n : ℕ) (i : Fin n) :
    infCoord (fourierCoeff (parityPM n)) i = 1 := by
  unfold infCoord
  simp_rw [fourierCoeff_parityPM]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩)).elim

/-- Exact noise stability of `PARITY_n`: `Stab_ρ(PARITY_n) = ρ^n`. -/
theorem noiseStab_parityPM (n : ℕ) (ρ : ℝ) :
    noiseStab ρ (parityPM n) = ρ ^ n := by
  unfold noiseStab
  simp_rw [fourierCoeff_parityPM]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · simp
  · intro S _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## Section 5: Borell Gaussian Isoperimetry hypothesis & Majority-Is-Stablest corollary -/

/-- Borell's continuous Gaussian noise-stability ceiling for balanced `±1`-valued functions:
`(2 / π) arcsin ρ`. -/
def borellBalancedStabPM (ρ : ℝ) : ℝ := (2 / Real.pi) * Real.arcsin ρ

/-- Borell's continuous Gaussian noise-stability ceiling for balanced `[0, 1]`-valued functions:
`1/4 + (1 / (2 π)) arcsin ρ`. -/
def borellBalancedStab01 (ρ : ℝ) : ℝ := 1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin ρ

/-- Concrete `ρ = 1/2` hierarchy witness:
`borellBalancedStabPM (1/2) = 1/3 < 13/32 = Stab_{1/2}(MAJ_3) < 1/2 = Stab_{1/2}(Dictator)`,
illustrating why `MAJ_3` (max influence `1/2`) and `Dictator` (max influence `1`) strictly
exceed the asymptotic low-influence Majority-Is-Stablest limit `(2/π) arcsin ρ`. -/
theorem half_stability_hierarchy :
    borellBalancedStabPM (1 / 2) = 1 / 3 ∧
    borellBalancedStabPM (1 / 2) < noiseStab (1 / 2) maj3PM ∧
    noiseStab (1 / 2) maj3PM < noiseStab (1 / 2) (dictatorPM (0 : Fin 3)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hborell : borellBalancedStabPM (1 / 2) = 1 / 3 := by
    unfold borellBalancedStabPM
    rw [harcsin]
    field_simp [hpi]
    ring
  rw [hborell, noiseStab_maj3PM, noiseStab_dictatorPM]
  refine ⟨rfl, by norm_num, by norm_num⟩

/-- Explicit named hypothesis encapsulating Borell's continuous Gaussian isoperimetric inequality
(as realized asymptotically along a uniformly hypercontractive CLT ensemble family `Y m n`,
such as `stdBinomEnsemble m n`), with stability ceiling curve `Λ : ℝ → ℝ`. -/
structure BorellGaussianIsoperimetry (ρ : ℝ) (Λ : ℝ → ℝ)
    (Y : ℕ → ∀ n : ℕ, Ensemble n) : Prop where
  -- Uniform `(2, 4)`-hypercontractivity and third-moment control across the CLT family.
  uniform_hypercontractive : ∃ C B₃ : ℝ, 3 ≤ C ∧ 1 ≤ B₃ ∧
    (∀ m n (i : Fin n), IsHypercontractive24 (Y m n i) C) ∧
    (∀ m n (i : Fin n), (Y m n i).expect (fun t => |t| ^ 3) ≤ B₃)
  -- Upper semicontinuity / continuity of the Gaussian stability ceiling `Λ` at every `μ`.
  ceiling_cont : ∀ μ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ μ' : ℝ, |μ' - μ| ≤ δ → Λ μ' ≤ Λ μ + ε
  -- Asymptotic Borell Gaussian noise-stability bound along the CLT family `Y m n`.
  gaussian_bound : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ),
    (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
    ensembleNoiseStab (Y m n) ρ g ≤ Λ (expectProd (Y m n) g) + ε

/-- **Conditional Majority-Is-Stablest Theorem (MOO10 Theorem 4.4 / Corollary from Borell):**
Assuming `BorellGaussianIsoperimetry ρ Λ Y`, for every `0 ≤ ρ < 1`, mean `μ`, and tolerance
`η > 0`, there exists `τ₀ > 0` (independent of `n`) such that every `[0, 1]`-valued Boolean
function `f : {0, 1}^n → [0, 1]` with `𝔼[f] = μ` and `max_i Inf_i(f) ≤ τ₀` satisfies
`Stab_ρ(f) ≤ Λ(μ) + η`. -/
theorem moo10_majority_is_stablest_of_borell {ρ μ η : ℝ} {Λ : ℝ → ℝ}
    {Y : ℕ → ∀ n : ℕ, Ensemble n}
    (hBorell : BorellGaussianIsoperimetry ρ Λ Y)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      expectBool f = μ →
      (∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀) →
      noiseStab ρ f ≤ Λ μ + η := by
  obtain ⟨C, B₃, hC, hB₃, hhc, h3m⟩ := hBorell.uniform_hypercontractive
  obtain ⟨δ_cont, hδ_cont, hcont⟩ := hBorell.ceiling_cont μ (η / 3) (by linarith)
  obtain ⟨m, hm⟩ := hBorell.gaussian_bound (η / 3) (by linarith)
  set η' := min (η / 3) δ_cont
  have hη' : 0 < η' := lt_min (by linarith) hδ_cont
  obtain ⟨γ, d, τ₀, _, _, hτ₀, hinv⟩ :=
    moo10_noise_stability_invariance hC hB₃ hρ0 hρ1 hη'
  refine ⟨τ₀, hτ₀, ?_⟩
  intro n f hf hμ hinf
  have hres := hinv n (Y m n) (hhc m n) (h3m m n) f hf hinf
  let Q := truncPoly d (noisePoly γ (fourierCoeff f))
  let g : (Fin n → ℝ) → ℝ := fun y => clip01 (evalPoly Q y)
  have hgIcc : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := hres.1
  have hmean : |expectProd (Y m n) g - μ| ≤ δ_cont := by
    rw [← hμ]
    exact hres.2.2.1.trans (min_le_right _ _)
  have hstab_diff : |noiseStab ρ f - ensembleNoiseStab (Y m n) ρ g| ≤ η / 3 :=
    hres.2.2.2.trans (min_le_left _ _)
  have hborell_g : ensembleNoiseStab (Y m n) ρ g ≤ Λ (expectProd (Y m n) g) + η / 3 :=
    hm n g hgIcc
  have hΛ : Λ (expectProd (Y m n) g) ≤ Λ μ + η / 3 := hcont _ hmean
  have hstab_le : noiseStab ρ f ≤ ensembleNoiseStab (Y m n) ρ g + η / 3 := by
    linarith [(abs_le.mp hstab_diff).2]
  linarith

/-- Rescaling identity between a balanced `[-1, 1]`-valued function `f` and its `[0, 1]`-valued
shift `f01 x = (1 + f x) / 2`. -/
theorem noiseStab_shift_to_01 {n : ℕ} (ρ : ℝ) {f : (Fin n → Bool) → ℝ}
    (hbal : expectBool f = 0) :
    noiseStab ρ (fun x => (1 + f x) / 2) = 1 / 4 + (1 / 4) * noiseStab ρ f := by
  let f01 : (Fin n → Bool) → ℝ := fun x => (1 + f x) / 2
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff f01 S = (if S = ∅ then 1 / 2 else 0) + (1 / 2) * fourierCoeff f S := by
    intro S
    have hpt : f01 = fun x =>
        evalPoly (fun T => (if T = ∅ then 1 / 2 else 0) + (1 / 2) * fourierCoeff f T)
          (boolVecToSign x) := by
      ext x
      rw [evalPoly_add, evalPoly_const_mul, fourier_expansion]
      have hconst : evalPoly (fun T => if T = ∅ then (1 / 2 : ℝ) else 0) (boolVecToSign x) =
          1 / 2 := by
        unfold evalPoly; simp [monomial_empty]
      rw [hconst]
      unfold f01; ring
    rw [hpt, fourierCoeff_evalPoly_eq]
  have hf0 : fourierCoeff f ∅ = 0 := by
    unfold fourierCoeff
    simp [monomial_empty, hbal]
  change noiseStab ρ f01 = 1 / 4 + (1 / 4) * noiseStab ρ f
  unfold noiseStab
  simp_rw [hcoeff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hrest :
      (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          ρ ^ S.card * ((if S = ∅ then (1 / 2 : ℝ) else 0) + (1 / 2) * fourierCoeff f S) ^ 2) =
        (1 / 4) * ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), ρ ^ S.card * (fourierCoeff f S) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    simp [hne]; ring
  rw [hrest, hf0]
  simp
  ring

/-- Shifting `f` to `f01 x = (1 + f x) / 2` scales every coordinate influence by `1 / 4`. -/
theorem infCoord_shift_to_01 {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    infCoord (fourierCoeff (fun x => (1 + f x) / 2)) i = (1 / 4) * infCoord (fourierCoeff f) i := by
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => (1 + f x) / 2) S =
        (if S = ∅ then 1 / 2 else 0) + (1 / 2) * fourierCoeff f S := by
    intro S
    have hpt : (fun x => (1 + f x) / 2) = fun x =>
        evalPoly (fun T => (if T = ∅ then 1 / 2 else 0) + (1 / 2) * fourierCoeff f T)
          (boolVecToSign x) := by
      ext x
      rw [evalPoly_add, evalPoly_const_mul, fourier_expansion]
      have hconst : evalPoly (fun T => if T = ∅ then (1 / 2 : ℝ) else 0) (boolVecToSign x) =
          1 / 2 := by
        unfold evalPoly; simp [monomial_empty]
      rw [hconst]; ring
    rw [hpt, fourierCoeff_evalPoly_eq]
  unfold infCoord
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hiS
  rw [hcoeff S]
  simp [hne]
  ring

/-- **Balanced `±1` Majority-Is-Stablest Corollary (`(2 / π) arcsin ρ` bound):**
Assuming `BorellGaussianIsoperimetry ρ Λ Y` with `Λ (1 / 2) = 1 / 4 + (1 / (2 π)) arcsin ρ`,
every balanced `[-1, 1]`-valued low-influence function `f` satisfies
`Stab_ρ(f) ≤ (2 / π) arcsin ρ + η`. -/
theorem moo10_majority_is_stablest_balanced_pm_of_borell {ρ η : ℝ} {Λ : ℝ → ℝ}
    {Y : ℕ → ∀ n : ℕ, Ensemble n}
    (hBorell : BorellGaussianIsoperimetry ρ Λ Y)
    (hΛhalf : Λ (1 / 2) = borellBalancedStab01 ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∀ x, |f x| ≤ 1) →
      expectBool f = 0 →
      (∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀) →
      noiseStab ρ f ≤ borellBalancedStabPM ρ + η := by
  obtain ⟨τ₁, hτ₁, hmain⟩ :=
    moo10_majority_is_stablest_of_borell hBorell hρ0 hρ1 (by linarith : 0 < η / 4)
  refine ⟨4 * τ₁, by linarith, ?_⟩
  intro n f hf hbal hinf
  let f01 : (Fin n → Bool) → ℝ := fun x => (1 + f x) / 2
  have hf01 : ∀ x, 0 ≤ f01 x ∧ f01 x ≤ 1 := fun x => by
    have hab := abs_le.mp (hf x)
    exact ⟨by unfold f01; linarith, by unfold f01; linarith⟩
  have hmean01 : expectBool f01 = 1 / 2 := by
    unfold f01 expectBool
    have hsplit : (∑ x : Fin n → Bool, (1 + f x) / 2) =
        (1 / 2) * (∑ _x : Fin n → Bool, (1 : ℝ)) + (1 / 2) * (∑ x : Fin n → Bool, f x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit]
    have hcard : (∑ _x : Fin n → Bool, (1 : ℝ)) = (2 : ℝ) ^ n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hsumf : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x = 0 := hbal
    rw [hcard, mul_add]
    have h2 : ((2 : ℝ) ^ n)⁻¹ * ((1 / 2) * (2 : ℝ) ^ n) = 1 / 2 := by
      have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      field_simp [hne]
    have h3 : ((2 : ℝ) ^ n)⁻¹ * ((1 / 2) * ∑ x : Fin n → Bool, f x) = 0 := by
      calc
        ((2 : ℝ) ^ n)⁻¹ * ((1 / 2) * ∑ x : Fin n → Bool, f x)
            = (1 / 2) * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x) := by ring
        _ = (1 / 2) * 0 := by rw [hsumf]
        _ = 0 := mul_zero _
    linarith
  have hinf01 : ∀ i : Fin n, infCoord (fourierCoeff f01) i ≤ τ₁ := fun i => by
    have := infCoord_shift_to_01 f i
    change infCoord (fourierCoeff f01) i = (1 / 4) * infCoord (fourierCoeff f) i at this
    linarith [hinf i]
  have hbd := hmain n f01 hf01 hmean01 hinf01
  rw [hΛhalf] at hbd
  have hshift := noiseStab_shift_to_01 ρ hbal
  change noiseStab ρ f01 = 1 / 4 + (1 / 4) * noiseStab ρ f at hshift
  unfold borellBalancedStab01 at hbd
  unfold borellBalancedStabPM
  have h4 : 4 * (1 / (2 * Real.pi) * Real.arcsin ρ) = 2 / Real.pi * Real.arcsin ρ := by ring
  linarith

end

end PNP.MOO10NoiseStabilityInvarianceTheorem
