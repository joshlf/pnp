/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FreeProbNonCrossingCumulantsCore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear Matrix Models, Intrinsic Freeness, and the Commutative Sharpness Guard

This module records the finite, checkable part of the matrix-concentration theory of
Bandeira, Boedihardjo, and van Handel for *linear* random matrix models
`X = A₀ + ∑ᵢ gᵢ Aᵢ` with independent scalar coefficients `gᵢ`.

1. **Variance parameters.** For a model with coefficient matrices `Aᵢ`, the matrix variance is
   `σ(X)² = ‖∑ᵢ Aᵢ²‖` and the covariance parameter is
   `v(X)² = sup_{‖M‖_F = 1} ∑ᵢ ⟨Aᵢ, M⟩²` (the operator norm of the entry covariance). The
   predicates `HasCovBound` and `AttainsCov` pin down `v(X)²` exactly
   (`covBound_le_of_attains`).
2. **Commuting diagonal control.** The diagonal model `X = diag(g₁, …, g_d)` has
   `∑ᵢ Aᵢ² = 1` and `v(X)² = 1` for every `d ≥ 1` (`diagonalModel_variance`,
   `diagonalModel_cov`), so `v(X) = σ(X) = 1`.
3. **Wigner model.** The symmetric model `X_{ab} = g_{ab} + g_{ba}` has `∑ᵢ Aᵢ² = (2d + 2) · 1`
   and `v(X)² = 4` for every `d ≥ 1` (`wignerModel_variance`, `wignerModel_cov`), so
   `v(X)² / σ(X)² = 2 / (d + 1) → 0`: the intrinsic-freeness regime.
4. **Comparison of bounds.** Writing `t = (log d)^(1/4)`, the noncommutative Khintchine bound is
   `√2 σ t²` and the BBvH bound is `‖X_free‖ + C (v σ)^(1/2) t³`. In the commuting control
   (`v = σ = 1`, `‖X_free‖ = 2`) the Khintchine bound is never larger and is smaller by at least
   `t³ / 4` once `t ≥ 2` (`commuting_control_nck_sharper`, `commuting_control_bbvh_lossy`),
   whereas whenever `v C² t⁶ ≤ ε² σ` the BBvH bound is within `ε σ` of `‖X_free‖`
   (`bbvh_asymptotically_free`).
5. **Semicircle norm.** The free model of a single unit coefficient is a semicircular element of
   norm `2`; its even moments are Catalan numbers with `(k + 1)⁻² 4ᵏ ≤ C_k ≤ 4ᵏ` for `k ≤ 12`
   (`semicircle_moment_growth`).
6. **Linear-only guard.** Every entry of a linear model is an affine function of the
   coefficients (`linearModel_entry_affine`), while the degree-two chaos `g₀ g₁` is not affine
   even on sign vectors (`degree_two_chaos_not_affine`). Hence entries of graph matrices with at
   least two edges, such as `∑_w χ(u, w) χ(w, v)`, lie outside the scope of the BBvH theorem and
   need the separate minimum-vertex-separator norm bounds.

## Scope

The BBvH inequality `E‖X‖ ≤ ‖X_free‖ + C v(X)^(1/2) σ(X)^(1/2) (log d)^(3/4)` itself, the
Haagerup–Thorbjørnsen and Lehner formulas for `‖X_free‖`, and all probabilistic statements are
not formalized here: this module verifies the variance parameters of the two model families
and the arithmetic comparison of the resulting bounds. The theorem applies only to models that
are linear in independent coefficients; nothing here concerns polynomial (nonlinear) models.

## References

- Uffe Haagerup and Steen Thorbjørnsen (2005), *"A new application of random matrices:
  `Ext(C*_red(F₂))` is not a group"*, *Ann. of Math.* 162(2):711–775
  (`doi:10.4007/annals.2005.162.711`).
- Afonso S. Bandeira, March T. Boedihardjo, and Ramon van Handel (2023), *"Matrix concentration
  inequalities and free probability"*, *Invent. Math.* 234:419–487
  (`doi:10.1007/s00222-023-01204-6`).
- Tatiana Brailovskaya and Ramon van Handel (2024), *"Universality and sharp matrix
  concentration inequalities"*, *Geom. Funct. Anal.* 34:1734–1838
  (`doi:10.1007/s00039-024-00692-9`).
- Afonso S. Bandeira, Giorgio Cipolloni, Dominik Schröder, and Ramon van Handel (2026),
  *"Matrix concentration inequalities and free probability II: Two-sided bounds and
  applications"*, *Comm. Amer. Math. Soc.* 6:896–946 (`doi:10.1090/cams/75`).
-/

namespace PNP.BBvHFreeMatrixConcentrationCore

open Finset
open PNP.FreeProbNonCrossingCumulantsCore

/-! ## Section 1: Linear Matrix Models and Their Variance Parameters -/

/-- A linear random matrix model `X = A₀ + ∑ᵢ gᵢ Aᵢ` with `d × d` rational coefficient matrices
indexed by a finite type `ι` of independent scalar coefficients. -/
structure LinearMatrixModel (d : ℕ) (ι : Type) where
  -- The deterministic part `A₀`.
  base : Matrix (Fin d) (Fin d) ℚ
  -- The coefficient matrices `Aᵢ`.
  coeff : ι → Matrix (Fin d) (Fin d) ℚ

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The realization `A₀ + ∑ᵢ gᵢ Aᵢ` of a linear model at coefficient vector `g`. -/
def LinearMatrixModel.eval (X : LinearMatrixModel d ι) (g : ι → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  X.base + ∑ i, g i • X.coeff i

/-- The matrix variance `∑ᵢ Aᵢ²`, whose operator norm is `σ(X)²`. -/
def LinearMatrixModel.varianceMatrix (X : LinearMatrixModel d ι) : Matrix (Fin d) (Fin d) ℚ :=
  ∑ i, X.coeff i * X.coeff i

/-- The entrywise pairing `⟨A, M⟩ = ∑_{a, b} A_{ab} M_{ab}`. -/
def pairing (A M : Matrix (Fin d) (Fin d) ℚ) : ℚ := ∑ a, ∑ b, A a b * M a b

/-- The squared Frobenius norm `‖M‖_F² = ∑_{a, b} M_{ab}²`. -/
def frobSq (M : Matrix (Fin d) (Fin d) ℚ) : ℚ := ∑ a, ∑ b, M a b ^ 2

/-- The covariance quadratic form `∑ᵢ ⟨Aᵢ, M⟩²`, the variance of `⟨X, M⟩` for unit-variance
coefficients. -/
def LinearMatrixModel.covForm (X : LinearMatrixModel d ι) (M : Matrix (Fin d) (Fin d) ℚ) : ℚ :=
  ∑ i, pairing (X.coeff i) M ^ 2

/-- `c` bounds the covariance form: `∑ᵢ ⟨Aᵢ, M⟩² ≤ c ‖M‖_F²` for all `M`, i.e. `v(X)² ≤ c`. -/
def LinearMatrixModel.HasCovBound (X : LinearMatrixModel d ι) (c : ℚ) : Prop :=
  ∀ M, X.covForm M ≤ c * frobSq M

/-- The covariance form attains the ratio `c` at a nonzero matrix, i.e. `v(X)² ≥ c`. -/
def LinearMatrixModel.AttainsCov (X : LinearMatrixModel d ι) (c : ℚ) : Prop :=
  ∃ M, frobSq M ≠ 0 ∧ X.covForm M = c * frobSq M

/-- The squared Frobenius norm is nonnegative. -/
theorem frobSq_nonneg (M : Matrix (Fin d) (Fin d) ℚ) : 0 ≤ frobSq M := by
  unfold frobSq
  positivity

/-- **Uniqueness of `v(X)²`.** An attained ratio never exceeds a bound, so `HasCovBound c` and
`AttainsCov c` together determine `v(X)² = c`. -/
theorem covBound_le_of_attains {X : LinearMatrixModel d ι} {c c' : ℚ} (hb : X.HasCovBound c)
    (ha : X.AttainsCov c') : c' ≤ c := by
  obtain ⟨M, hM, heq⟩ := ha
  have hpos : 0 < frobSq M := lt_of_le_of_ne (frobSq_nonneg M) (Ne.symm hM)
  have h := hb M
  rw [heq] at h
  exact le_of_mul_le_mul_right h hpos

/-- Every entry of a linear model is the affine function `(A₀)_{ab} + ∑ᵢ gᵢ (Aᵢ)_{ab}`. -/
theorem LinearMatrixModel.eval_apply (X : LinearMatrixModel d ι) (g : ι → ℚ) (a b : Fin d) :
    X.eval g a b = X.base a b + ∑ i, g i * X.coeff i a b := by
  simp [LinearMatrixModel.eval, Matrix.add_apply, Matrix.sum_apply]

/-! ## Section 2: The Commuting Diagonal Control -/

/-- The diagonal matrix unit `E_{ii}`. -/
def diagUnit (i : Fin d) : Matrix (Fin d) (Fin d) ℚ := fun a b => if a = i ∧ b = i then 1 else 0

/-- The commuting diagonal model `X = diag(g₁, …, g_d)`. -/
def diagonalModel (d : ℕ) : LinearMatrixModel d (Fin d) := ⟨0, diagUnit⟩

/-- `E_{ii}² = E_{ii}`. -/
theorem diagUnit_mul_self (i : Fin d) : diagUnit i * diagUnit i = diagUnit i := by
  ext a b
  simp only [Matrix.mul_apply, diagUnit]
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

/-- `∑ᵢ E_{ii} = 1`. -/
theorem sum_diagUnit : ∑ i : Fin d, diagUnit i = 1 := by
  ext a b
  simp only [Matrix.sum_apply, diagUnit, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : a = i
    · subst ha
      simp [Ne.symm hab]
    · simp [ha]

/-- **Diagonal matrix variance.** `∑ᵢ Aᵢ² = 1`, so `σ(X) = 1` for the diagonal model. -/
theorem diagonalModel_variance : (diagonalModel d).varianceMatrix = 1 := by
  simp only [LinearMatrixModel.varianceMatrix, diagonalModel, diagUnit_mul_self, sum_diagUnit]

/-- `⟨E_{ii}, M⟩ = M_{ii}`. -/
theorem pairing_diagUnit (i : Fin d) (M : Matrix (Fin d) (Fin d) ℚ) :
    pairing (diagUnit i) M = M i i := by
  unfold pairing diagUnit
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · simp

/-- `‖E_{ii}‖_F² = 1`. -/
theorem frobSq_diagUnit (i : Fin d) : frobSq (diagUnit i) = 1 := by
  unfold frobSq diagUnit
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [ha]
  · simp

/-- `∑_a (E_{ii})_{aa}² = 1`. -/
theorem sum_diag_diagUnit_sq (i : Fin d) : ∑ a, diagUnit i a a ^ 2 = 1 := by
  unfold diagUnit
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

/-- **Diagonal covariance parameter.** `v(X)² = 1` for the diagonal model with `d ≥ 1`. -/
theorem diagonalModel_cov (hd : 0 < d) :
    (diagonalModel d).HasCovBound 1 ∧ (diagonalModel d).AttainsCov 1 := by
  constructor
  · intro M
    simp only [LinearMatrixModel.covForm, diagonalModel, pairing_diagUnit, one_mul, frobSq]
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum (f := fun b => M a b ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  · refine ⟨diagUnit ⟨0, hd⟩, by rw [frobSq_diagUnit]; norm_num, ?_⟩
    simp only [LinearMatrixModel.covForm, diagonalModel, pairing_diagUnit, frobSq_diagUnit,
      one_mul, sum_diag_diagUnit_sq]

/-! ## Section 3: The Wigner Model -/

/-- The symmetric coefficient matrix `E_{ij} + E_{ji}` (equal to `2 E_{ii}` on the diagonal). -/
def symUnit (p : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℚ :=
  fun a b => (if a = p.1 ∧ b = p.2 then 1 else 0) + (if a = p.2 ∧ b = p.1 then 1 else 0)

/-- The Wigner model `X_{ab} = g_{ab} + g_{ba}`, a symmetric Gaussian matrix with off-diagonal
variance `2` and diagonal variance `4`. -/
def wignerModel (d : ℕ) : LinearMatrixModel d (Fin d × Fin d) := ⟨0, symUnit⟩

/-- `⟨E_{ij} + E_{ji}, M⟩ = M_{ij} + M_{ji}`. -/
theorem pairing_symUnit (p : Fin d × Fin d) (M : Matrix (Fin d) (Fin d) ℚ) :
    pairing (symUnit p) M = M p.1 p.2 + M p.2 p.1 := by
  unfold pairing symUnit
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ite_and]
  simp

/-- `∑_{i, j} M_{ji}² = ∑_{i, j} M_{ij}²`. -/
theorem sum_sq_transpose (M : Matrix (Fin d) (Fin d) ℚ) :
    ∑ p : Fin d × Fin d, M p.2 p.1 ^ 2 = frobSq M := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- **Wigner covariance parameter.** `v(X)² = 4` for the Wigner model with `d ≥ 1`. -/
theorem wignerModel_cov (hd : 0 < d) :
    (wignerModel d).HasCovBound 4 ∧ (wignerModel d).AttainsCov 4 := by
  constructor
  · intro M
    simp only [LinearMatrixModel.covForm, wignerModel, pairing_symUnit]
    have hle : ∀ p : Fin d × Fin d, (M p.1 p.2 + M p.2 p.1) ^ 2 ≤
        2 * M p.1 p.2 ^ 2 + 2 * M p.2 p.1 ^ 2 := by
      intro p
      nlinarith [sq_nonneg (M p.1 p.2 - M p.2 p.1)]
    calc ∑ p : Fin d × Fin d, (M p.1 p.2 + M p.2 p.1) ^ 2
        ≤ ∑ p : Fin d × Fin d, (2 * M p.1 p.2 ^ 2 + 2 * M p.2 p.1 ^ 2) :=
          Finset.sum_le_sum fun p _ => hle p
      _ = 2 * ∑ p : Fin d × Fin d, M p.1 p.2 ^ 2 + 2 * ∑ p : Fin d × Fin d, M p.2 p.1 ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 4 * frobSq M := by
          rw [sum_sq_transpose, Fintype.sum_prod_type]
          unfold frobSq
          ring
  · let z : Fin d := ⟨0, hd⟩
    refine ⟨diagUnit z, by rw [frobSq_diagUnit]; norm_num, ?_⟩
    rw [frobSq_diagUnit]
    simp only [LinearMatrixModel.covForm, wignerModel, pairing_symUnit]
    rw [Finset.sum_eq_single (z, z)]
    · simp [diagUnit]
      norm_num
    · intro p _ hp
      have : ¬ (p.1 = z ∧ p.2 = z) := fun h => hp (Prod.ext h.1 h.2)
      by_cases h1 : p.1 = z
      · have h2 : p.2 ≠ z := fun h2 => this ⟨h1, h2⟩
        simp [diagUnit, h1, h2]
      · simp [diagUnit, h1]
    · simp

/-- **Wigner matrix variance.** `∑_{i, j} (E_{ij} + E_{ji})² = (2d + 2) · 1`, so
`σ(X)² = 2d + 2` and `v(X)² / σ(X)² = 2 / (d + 1)`. -/
theorem wignerModel_variance : (wignerModel d).varianceMatrix = ((2 * d + 2 : ℕ) : ℚ) • 1 := by
  ext a b
  simp only [LinearMatrixModel.varianceMatrix, wignerModel, Matrix.sum_apply, Matrix.mul_apply,
    symUnit, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, ite_and]
    simp
    have h1 : ∀ x : Fin d, (if a = x then (if x = a then (1 : ℚ) else 0) else 0) =
        if a = x then 1 else 0 := by
      intro x
      by_cases h : a = x
      · subst h
        simp
      · simp [h]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, ite_and]
    simp [hab]

/-! ## Section 4: Comparison of the Khintchine and BBvH Bounds -/

/-- The noncommutative Khintchine bound `σ √(2 log d)` written with `t = (log d)^(1/4)`. -/
noncomputable def nckBound (σ t : ℝ) : ℝ := Real.sqrt 2 * σ * t ^ 2

/-- The BBvH bound `‖X_free‖ + C (v σ)^(1/2) (log d)^(3/4)` written with `t = (log d)^(1/4)`. -/
noncomputable def bbvhBound (freeNorm v σ C t : ℝ) : ℝ := freeNorm + C * Real.sqrt (v * σ) * t ^ 3

/-- `√2 ≤ 3 / 2`. -/
theorem sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- **Commuting control: Khintchine is never weaker.** With `v = σ = 1` and `‖X_free‖ = 2`, the
Khintchine bound `√2 t²` is at most the BBvH bound `2 + C t³` for every `C ≥ 1` and `t ≥ 0`. -/
theorem commuting_control_nck_sharper {C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) :
    nckBound 1 t ≤ bbvhBound 2 1 1 C t := by
  unfold nckBound bbvhBound
  have hs := sqrt_two_le_three_halves
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  simp only [mul_one, Real.sqrt_one]
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have h1 : Real.sqrt 2 * t ^ 2 ≤ 3 / 2 * t ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg t)
  have h2 : t ^ 3 ≤ C * t ^ 3 := le_mul_of_one_le_left ht3 hC
  nlinarith [sq_nonneg (t - 1), mul_nonneg (sq_nonneg (t - 1)) ht]

/-- **Commuting control: BBvH is lossy.** With `v = σ = 1`, `‖X_free‖ = 2`, `C ≥ 1`, and
`t ≥ 2`, the BBvH bound exceeds the Khintchine bound by at least `t³ / 4`; in this commutative
regime `E max_i |gᵢ| ~ √(2 log d)`, so Khintchine is sharp and the `(log d)^(3/4)` term is
genuinely lossy. -/
theorem commuting_control_bbvh_lossy {C t : ℝ} (hC : 1 ≤ C) (ht : 2 ≤ t) :
    nckBound 1 t + t ^ 3 / 4 ≤ bbvhBound 2 1 1 C t := by
  unfold nckBound bbvhBound
  have hs := sqrt_two_le_three_halves
  simp only [mul_one, Real.sqrt_one]
  have ht0 : 0 ≤ t := by linarith
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
  have h1 : Real.sqrt 2 * t ^ 2 ≤ 3 / 2 * t ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg t)
  have h2 : t ^ 3 ≤ C * t ^ 3 := le_mul_of_one_le_left ht3 hC
  have h3 : 3 / 2 * t ^ 2 ≤ 3 / 4 * t ^ 3 := by
    have : t ^ 3 = t * t ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg t]
  linarith

/-- **Intrinsic-freeness regime.** If `v ≤ δ σ` then the BBvH correction is at most
`C σ √δ t³`. -/
theorem bbvh_intrinsic_regime {F v σ C t δ : ℝ} (hσ : 0 ≤ σ) (hvσ : v ≤ δ * σ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) :
    bbvhBound F v σ C t ≤ F + C * σ * Real.sqrt δ * t ^ 3 := by
  unfold bbvhBound
  have hsq : Real.sqrt (v * σ) ≤ σ * Real.sqrt δ := by
    have h1 : v * σ ≤ δ * σ * σ := mul_le_mul_of_nonneg_right hvσ hσ
    calc Real.sqrt (v * σ) ≤ Real.sqrt (δ * σ * σ) := Real.sqrt_le_sqrt h1
      _ = σ * Real.sqrt δ := by
        rw [show δ * σ * σ = σ ^ 2 * δ by ring, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC) ht3
  linarith

/-- **Asymptotic freeness of the norm.** If `v C² t⁶ ≤ ε² σ` then the BBvH bound is within `ε σ`
of `‖X_free‖`; thus `E‖X‖ ≤ (1 + o(1)) ‖X_free‖` whenever `v / σ = o((log d)^(-3/2))`. -/
theorem bbvh_asymptotically_free {F v σ C t ε : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hsmall : v * C ^ 2 * t ^ 6 ≤ ε ^ 2 * σ) :
    bbvhBound F v σ C t ≤ F + ε * σ := by
  unfold bbvhBound
  have hct : 0 ≤ C * t ^ 3 := mul_nonneg hC (pow_nonneg ht 3)
  have heq : C * Real.sqrt (v * σ) * t ^ 3 = Real.sqrt ((C * t ^ 3) ^ 2 * (v * σ)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hct]
    ring
  have hle : (C * t ^ 3) ^ 2 * (v * σ) ≤ (ε * σ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hsmall hσ
    nlinarith [h]
  have hfin : Real.sqrt ((C * t ^ 3) ^ 2 * (v * σ)) ≤ ε * σ := by
    calc Real.sqrt ((C * t ^ 3) ^ 2 * (v * σ)) ≤ Real.sqrt ((ε * σ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = ε * σ := Real.sqrt_sq (mul_nonneg hε hσ)
  linarith

/-- **Khintchine is loose for Wigner.** For the Wigner model `‖X‖ → ‖X_free‖ = 2σ`, while the
Khintchine bound `√2 σ t²` exceeds `K · 2σ` as soon as `t² ≥ 2K` (with `σ ≥ 0`). -/
theorem nck_loose_for_free_norm {σ t K : ℝ} (hσ : 0 ≤ σ) (ht : 2 * K ≤ t ^ 2) :
    K * (2 * σ) ≤ nckBound σ t := by
  unfold nckBound
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : 2 * K * σ ≤ t ^ 2 * σ := mul_le_mul_of_nonneg_right ht hσ
  have h2 : t ^ 2 * σ ≤ Real.sqrt 2 * (t ^ 2 * σ) :=
    le_mul_of_one_le_left (mul_nonneg (sq_nonneg t) hσ) hs
  nlinarith [h1, h2]

/-! ## Section 5: The Semicircular Free Model -/

/-- **Semicircle norm `2`.** The even moments `C_k` of the semicircular element satisfy
`4ᵏ ≤ (k + 1)² C_k` and `C_k ≤ 4ᵏ` for `k ≤ 12`, consistent with spectral radius `2`. -/
theorem semicircle_moment_growth :
    (List.range 13).all (fun k => catalanNum k ≤ 4 ^ k && 4 ^ k ≤ (k + 1) ^ 2 * catalanNum k) =
      true := by
  decide +kernel

/-- The free model `s` of the one-dimensional model `X = g` is semicircular: its free cumulants
are `0, 1, 0, 0, …` and its moments are those of `semicircleCumulant`, with fourth moment `2`
(a Gaussian has fourth moment `3`). -/
theorem free_model_scalar_semicircle :
    momentOfCumulants semicircleCumulant 2 = 1 ∧ momentOfCumulants semicircleCumulant 4 = 2 := by
  decide +kernel

/-! ## Section 6: The Linear-Only Guard -/

/-- A function of `k` scalar coefficients is affine on sign vectors if it agrees with
`c + ∑ᵢ aᵢ gᵢ` whenever every `gᵢ ∈ {1, -1}`. -/
def IsAffineOnSigns {κ : Type} [Fintype κ] (f : (κ → ℚ) → ℚ) : Prop :=
  ∃ (c : ℚ) (a : κ → ℚ), ∀ g : κ → ℚ, (∀ i, g i = 1 ∨ g i = -1) → f g = c + ∑ i, a i * g i

/-- **Entries of linear models are affine.** -/
theorem linearModel_entry_affine (X : LinearMatrixModel d ι) (a b : Fin d) :
    IsAffineOnSigns (fun g => X.eval g a b) :=
  ⟨X.base a b, fun i => X.coeff i a b, fun g _ => by
    show X.eval g a b = X.base a b + ∑ i, X.coeff i a b * g i
    rw [LinearMatrixModel.eval_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

/-- **Degree-two chaos is not affine.** `g₀ g₁` does not agree with any affine function on the
four sign vectors `(±1, ±1)`. -/
theorem degree_two_chaos_not_affine : ¬ IsAffineOnSigns (fun g : Fin 2 → ℚ => g 0 * g 1) := by
  rintro ⟨c, a, h⟩
  have e1 := h ![1, 1] (by intro i; fin_cases i <;> simp)
  have e2 := h ![1, -1] (by intro i; fin_cases i <;> simp)
  have e3 := h ![-1, 1] (by intro i; fin_cases i <;> simp)
  have e4 := h ![-1, -1] (by intro i; fin_cases i <;> simp)
  simp [Fin.sum_univ_two] at e1 e2 e3 e4
  linarith

/-- **Linear-only scope.** No linear model with two coefficients has an entry equal to the
degree-two chaos `g₀ g₁` on sign vectors, so polynomial graph-matrix entries with two or more
edge variables are outside the scope of linear matrix concentration. -/
theorem no_linear_model_realizes_chaos (X : LinearMatrixModel d (Fin 2)) (a b : Fin d) :
    ¬ ∀ g : Fin 2 → ℚ, (∀ i, g i = 1 ∨ g i = -1) → X.eval g a b = g 0 * g 1 := by
  intro h
  obtain ⟨c, w, hw⟩ := linearModel_entry_affine X a b
  exact degree_two_chaos_not_affine ⟨c, w, fun g hg => (h g hg).symm.trans (hw g hg)⟩

end PNP.BBvHFreeMatrixConcentrationCore
