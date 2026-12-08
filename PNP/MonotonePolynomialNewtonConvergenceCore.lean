/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import PNP.RecursiveMarkovChainLFPCore
import PNP.OneExitRMCQualitativeAndSqrtSumCore

/-!
# Monotone-Polynomial Newton Convergence, Decomposed Newton & Precision Bounds

This module formalizes Newton's method for monotone polynomial systems over `ℝ_{\ge 0}^n` and
its convergence speed dichotomy due to:

- S. Kiefer, M. Luttenberger, and J. Esparza, *On the Convergence of Newton's Method for Monotone
  Systems of Polynomial Equations*, *STOC '07*, pp. 217–226 (2007),
  `doi:10.1145/1250790.1250822` (non-singular quadratic convergence vs. singular critical linear
  rate `2^{-k}`).
- J. Esparza, S. Kiefer, and M. Luttenberger, *Newtonian Program Analysis*, *Journal of the ACM*
  **57**(6):1–47 (2010), `doi:10.1145/1857914.1857917` (monotonicity, `ν^{(k)} ≤ q*`, dominance
  over Kleene iteration, global convergence, and decomposed SCC Newton).
- K. Etessami, A. Stewart, and M. Yannakakis, *Polynomial Time Algorithms for Branching Markov
  Decision Processes and Probabilistic Min(Max) Polynomial Bellman Equations* / *Polynomial-Time
  Approximation of 1-Exit RMC Termination via Decomposed Newton*, *STOC '12*, pp. 579–588 (2012),
  `doi:10.1145/2213977.2214030`.

## Main Definitions & Theorems

1. **M-Matrix Inverse Positivity & Neumann Series (`Section 1`):**
   - `IsNonnegMat`, `IsMMatrixInv`, `mmatrix_inv_ge_one`, `mmatrix_inv_le_of_le`,
     `mmatrix_inv_exists_of_contractive` (constructive Neumann series `B = ∑' k, M^k`), and
     explicit `2 × 2` M-matrix inverse `inv2x2`.
2. **Global Monotone Newton Convergence (`EKL '10`, `Section 2`):**
   - `newtonStep`, `ekl10_newton_step_invariants` (`x ≤ P(x) ≤ ν' ≤ q*` and `ν' ≤ P(ν')`),
     `ekl10_newton_dominates_kleene_and_converges` (`κ^{(k)} ≤ ν^{(k)} ≤ q*` and `ν^{(k)} → q*`),
     and `contractive_has_newton_trajectory`.
3. **Decomposed Block-Triangular SCC Newton (`EKL '10` §5, `ESY '12`, `Section 3`):**
   - `IsBlockTriangularSys`, `lowerBlockSys`, `substUpperBlockSys`, and
     `ekl10_decomposed_lfp_eq_global_lfp`.
4. **Quadratic vs. Singular Convergence & Concrete Rational Witnesses (`KLE '07`, `ESY '12`,
   `Section 4`–`Section 6`):**
   - `kle07_quadratic_step_bound` and `kle07_quadratic_doubly_exp_decay`.
   - Exact rational Newton convergence `< 10^{-30}` in 6 steps on irrational SCFG
     `q* = 1 - √2 / 2` (`irrational_scfg_newton_lt_10_neg_30_in_6_steps`).
   - Exact singular critical linear rate `q* - ν_k = 2^{-k}` (`kle07_singular_linear_rate_exact`),
     impossibility of quadratic rate (`kle07_singular_not_quadratic`), Kleene lower bound
     `1 - κ_k ≥ 1 / (k + 1)` (`kleene_critical_slow_lower_bound`), and exponential separation
     `newton_exponentially_beats_kleene_critical`.
   - Exact 2D coupled M-matrix Newton convergence `< 10^{-20}` in 7 steps
     (`coupled2D_mmatrix_newton_lt_10_neg_20_in_7_steps`).
   - Bit-precision iteration complexity (`esy12_bit_precision_iterations`).
-/

set_option autoImplicit false

namespace PNP.MonotonePolynomialNewtonConvergenceCore

open Filter Topology
open PNP.RecursiveMarkovChainLFPCore
open PNP.OneExitRMCQualitativeAndSqrtSumCore

/-! ## Section 1: Nonnegative M-Matrices, Neumann Series & Monotone Inverse Comparison -/

/-- Entrywise nonnegativity of a real square matrix. -/
def IsNonnegMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Entrywise inequality `M₁ ≤ M₂` for real square matrices. -/
def MatLe {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, M₁ i j ≤ M₂ i j

/-- `B` is a nonnegative M-matrix inverse of `1 - M`: `B ≥ 0`, `(1 - M) * B = 1`, `B * (1 - M) = 1`. -/
def IsMMatrixInv {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsNonnegMat B ∧ (1 - M) * B = 1 ∧ B * (1 - M) = 1

/-- Product of two entrywise nonnegative matrices is entrywise nonnegative. -/
theorem isNonnegMat_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNonnegMat A) (hB : IsNonnegMat B) : IsNonnegMat (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- Every natural power of a nonnegative matrix is entrywise nonnegative. -/
theorem isNonnegMat_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNonnegMat M) :
    ∀ k : ℕ, IsNonnegMat (M ^ k)
  | 0 => by
    intro i j
    by_cases h : i = j <;> simp [h]
  | k + 1 => by
    rw [pow_succ]
    exact isNonnegMat_mul (isNonnegMat_pow hM k) hM

/-- A nonnegative matrix maps nonnegative vectors to nonnegative vectors. -/
theorem mulVec_nonneg_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNonnegMat A) {u : Fin n → ℝ} (hu : 0 ≤ u) : 0 ≤ A.mulVec u := by
  intro i
  change 0 ≤ ∑ j : Fin n, A i j * u j
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hu j)

/-- A nonnegative matrix preserves vector inequalities: `u ≤ v → A u ≤ A v`. -/
theorem mulVec_mono_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNonnegMat A) {u v : Fin n → ℝ} (huv : u ≤ v) : A.mulVec u ≤ A.mulVec v := by
  intro i
  change (∑ j : Fin n, A i j * u j) ≤ ∑ j : Fin n, A i j * v j
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (huv j) (hA i j)

/-- For `M ≥ 0` and `IsMMatrixInv M B`, we have `B = 1 + M * B` and hence `1 ≤ B` entrywise. -/
theorem mmatrix_inv_ge_one {n : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNonnegMat M) (hB : IsMMatrixInv M B) :
    MatLe (1 : Matrix (Fin n) (Fin n) ℝ) B := by
  have hMB : B = 1 + M * B := by
    have h1 := hB.2.1
    rw [sub_mul, one_mul] at h1
    exact eq_add_of_sub_eq h1
  intro i j
  rw [hMB]
  have hnn : 0 ≤ (M * B) i j := isNonnegMat_mul hM hB.1 i j
  change (1 : Matrix (Fin n) (Fin n) ℝ) i j ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i j + (M * B) i j
  linarith

/-- Consequently `u ≤ B.mulVec u` whenever `M ≥ 0`, `IsMMatrixInv M B`, and `0 ≤ u`. -/
theorem mmatrix_inv_mulVec_ge {n : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNonnegMat M) (hB : IsMMatrixInv M B) {u : Fin n → ℝ} (hu : 0 ≤ u) :
    u ≤ B.mulVec u := by
  have hMB : B = 1 + M * B := by
    have h1 := hB.2.1
    rw [sub_mul, one_mul] at h1
    exact eq_add_of_sub_eq h1
  intro i
  rw [hMB, Matrix.add_mulVec, Matrix.one_mulVec]
  have hnn : 0 ≤ (M * B).mulVec u i := mulVec_nonneg_of_nonneg (isNonnegMat_mul hM hB.1) hu i
  change u i ≤ u i + (M * B).mulVec u i
  linarith

/-- **Monotone M-Matrix Inverse Comparison (`mmatrix_inv_le_of_le`):**
If `0 ≤ M₁ ≤ M₂` and both `1 - M₁` and `1 - M₂` have nonnegative M-matrix inverses `B₁, B₂`,
then `B₁ ≤ B₂` entrywise (`B₂ - B₁ = B₂ * (M₂ - M₁) * B₁ ≥ 0`). -/
theorem mmatrix_inv_le_of_le {n : ℕ} {M₁ M₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM : MatLe M₁ M₂) (hB₁ : IsMMatrixInv M₁ B₁) (hB₂ : IsMMatrixInv M₂ B₂) :
    MatLe B₁ B₂ := by
  have hdiff : B₂ - B₁ = B₂ * (M₂ - M₁) * B₁ := by
    have h1 : B₂ * (1 - M₁) * B₁ = B₂ := by
      rw [Matrix.mul_assoc, hB₁.2.1, Matrix.mul_one]
    have h2 : B₂ * (1 - M₂) * B₁ = B₁ := by
      rw [hB₂.2.2, Matrix.one_mul]
    calc
      B₂ - B₁ = B₂ * (1 - M₁) * B₁ - B₂ * (1 - M₂) * B₁ := by rw [h1, h2]
      _ = B₂ * ((1 - M₁) - (1 - M₂)) * B₁ := by
        rw [← sub_mul, ← mul_sub]
      _ = B₂ * (M₂ - M₁) * B₁ := by
        have : (1 - M₁) - (1 - M₂) = M₂ - M₁ := by abel
        rw [this]
  have hMdiff : IsNonnegMat (M₂ - M₁) := fun i j => sub_nonneg.mpr (hM i j)
  have hnn : IsNonnegMat (B₂ - B₁) := by
    rw [hdiff]
    exact isNonnegMat_mul (isNonnegMat_mul hB₂.1 hMdiff) hB₁.1
  intro i j
  have := hnn i j
  change 0 ≤ B₂ i j - B₁ i j at this
  linarith

/-- **Constructive Neumann-Series M-Matrix Inverse (`mmatrix_inv_exists_of_contractive`):**
If `M ≥ 0` and there exist `v > 0` and `0 ≤ c < 1` with `M v ≤ c • v`, then the entrywise
Neumann series `B i j := ∑' k, (M ^ k) i j` converges and defines a nonnegative M-matrix inverse
`IsMMatrixInv M B` with explicit entrywise bound `B i j ≤ (v i / v j) / (1 - c)`. -/
theorem mmatrix_inv_exists_of_contractive {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNonnegMat M) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ i, M.mulVec v i ≤ c * v i) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsMMatrixInv M B ∧ ∀ i j, B i j ≤ (v i / v j) / (1 - c) := by
  have hpow_mulVec : ∀ k : ℕ, ∀ i, (M ^ k).mulVec v i ≤ c ^ k * v i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hle : M.mulVec ((M ^ k).mulVec v) i ≤ M.mulVec (fun j => c ^ k * v j) i :=
        mulVec_mono_of_nonneg hM ih i
      have hscale : M.mulVec (fun j => c ^ k * v j) i = c ^ k * M.mulVec v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hscale] at hle
      calc
        M.mulVec ((M ^ k).mulVec v) i ≤ c ^ k * M.mulVec v i := hle
        _ ≤ c ^ k * (c * v i) := mul_le_mul_of_nonneg_left (hcontr i) (pow_nonneg hc0 k)
        _ = c ^ (k + 1) * v i := by rw [pow_succ]; ring
  have hentry_bound : ∀ k : ℕ, ∀ i j, (M ^ k) i j ≤ (v i / v j) * c ^ k := by
    intro k i j
    have hnn_term : ∀ l ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (M ^ k) i l * v l := fun l _ =>
      mul_nonneg (isNonnegMat_pow hM k i l) (le_of_lt (hv l))
    have hsingle : (M ^ k) i j * v j ≤ (M ^ k).mulVec v i := by
      simpa [Matrix.mulVec, dotProduct] using
        Finset.single_le_sum hnn_term (Finset.mem_univ j)
    have hle : (M ^ k) i j * v j ≤ c ^ k * v i := le_trans hsingle (hpow_mulVec k i)
    have hdiv := (le_div_iff₀ (hv j)).mpr hle
    calc
      (M ^ k) i j ≤ (c ^ k * v i) / v j := hdiv
      _ = (v i / v j) * c ^ k := by ring
  have hsumm : ∀ i j : Fin n, Summable (fun k : ℕ => (M ^ k) i j) := by
    intro i j
    have hgeom : Summable (fun k : ℕ => (v i / v j) * c ^ k) :=
      (summable_geometric_of_lt_one hc0 hc1).mul_left (v i / v j)
    exact Summable.of_nonneg_of_le (fun k => isNonnegMat_pow hM k i j)
      (fun k => hentry_bound k i j) hgeom
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => ∑' k : ℕ, (M ^ k) i j
  have hB_nn : IsNonnegMat B := fun i j =>
    tsum_nonneg (fun k => isNonnegMat_pow hM k i j)
  have hB_bound : ∀ i j, B i j ≤ (v i / v j) / (1 - c) := by
    intro i j
    have hgeom : Summable (fun k : ℕ => (v i / v j) * c ^ k) :=
      (summable_geometric_of_lt_one hc0 hc1).mul_left (v i / v j)
    have hle := Summable.tsum_le_tsum (fun k => hentry_bound k i j) (hsumm i j) hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hc0 hc1] at hle
    simpa [div_eq_mul_inv] using hle
  have hMB : M * B = fun i j => ∑' k : ℕ, (M ^ (k + 1)) i j := by
    ext i j
    change ∑ l : Fin n, M i l * (∑' k : ℕ, (M ^ k) l j) = ∑' k : ℕ, (M ^ (k + 1)) i j
    have h1 : ∀ l : Fin n, M i l * (∑' k : ℕ, (M ^ k) l j) = ∑' k : ℕ, M i l * (M ^ k) l j :=
      fun l => (tsum_mul_left).symm
    have hsum : (∑ l : Fin n, M i l * (∑' k : ℕ, (M ^ k) l j)) =
        ∑ l : Fin n, ∑' k : ℕ, M i l * (M ^ k) l j :=
      Finset.sum_congr rfl fun l _ => h1 l
    rw [hsum, ← Summable.tsum_finsetSum (fun l _ => (hsumm l j).mul_left (M i l))]
    refine tsum_congr fun k => ?_
    rw [pow_succ', Matrix.mul_apply]
  have hBM : B * M = fun i j => ∑' k : ℕ, (M ^ (k + 1)) i j := by
    ext i j
    change ∑ l : Fin n, (∑' k : ℕ, (M ^ k) i l) * M l j = ∑' k : ℕ, (M ^ (k + 1)) i j
    have h1 : ∀ l : Fin n, (∑' k : ℕ, (M ^ k) i l) * M l j = ∑' k : ℕ, (M ^ k) i l * M l j :=
      fun l => (tsum_mul_right).symm
    have hsum : (∑ l : Fin n, (∑' k : ℕ, (M ^ k) i l) * M l j) =
        ∑ l : Fin n, ∑' k : ℕ, (M ^ k) i l * M l j :=
      Finset.sum_congr rfl fun l _ => h1 l
    rw [hsum, ← Summable.tsum_finsetSum (fun l _ => (hsumm i l).mul_right (M l j))]
    refine tsum_congr fun k => ?_
    rw [pow_succ, Matrix.mul_apply]
  have hleft : (1 - M) * B = 1 := by
    rw [sub_mul, one_mul, hMB]
    ext i j
    change (∑' k : ℕ, (M ^ k) i j) - (∑' k : ℕ, (M ^ (k + 1)) i j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [(hsumm i j).tsum_eq_zero_add, add_sub_cancel_right, pow_zero]
  have hright : B * (1 - M) = 1 := by
    rw [mul_sub, mul_one, hBM]
    ext i j
    change (∑' k : ℕ, (M ^ k) i j) - (∑' k : ℕ, (M ^ (k + 1)) i j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [(hsumm i j).tsum_eq_zero_add, add_sub_cancel_right, pow_zero]
  exact ⟨B, ⟨hB_nn, hleft, hright⟩, hB_bound⟩

/-- Explicit `2 × 2` inverse of `1 - M` over `ℝ`. -/
noncomputable def inv2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let det := (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (1 - M 1 1) / det
    | ⟨0, _⟩, ⟨1, _⟩ => M 0 1 / det
    | ⟨1, _⟩, ⟨0, _⟩ => M 1 0 / det
    | ⟨1, _⟩, ⟨1, _⟩ => (1 - M 0 0) / det

/-- Verification that `inv2x2 M` is a nonnegative M-matrix inverse of `1 - M` whenever `M ≥ 0`,
`M 0 0 < 1`, `M 1 1 < 1`, and `det(1 - M) > 0`. -/
theorem isMMatrixInv_inv2x2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsNonnegMat M) (h00 : M 0 0 < 1) (h11 : M 1 1 < 1)
    (hdet : 0 < (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) :
    IsMMatrixInv M (inv2x2 M) := by
  have hdet_ne : (1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0 ≠ 0 := ne_of_gt hdet
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [inv2x2]
    · exact div_nonneg (by linarith) (le_of_lt hdet)
    · exact div_nonneg (hM 0 1) (le_of_lt hdet)
    · exact div_nonneg (hM 1 0) (le_of_lt hdet)
    · exact div_nonneg (by linarith) (le_of_lt hdet)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.one_apply, inv2x2, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
    · calc
        (1 - M 0 0) * ((1 - M 1 1) / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0)) +
            (0 - M 0 1) * (M 1 0 / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0))
            = ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) /
              ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) := by ring
        _ = 1 := div_self hdet_ne
    · ring
    · ring
    · calc
        (0 - M 1 0) * (M 0 1 / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0)) +
            (1 - M 1 1) * ((1 - M 0 0) / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0))
            = ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) /
              ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) := by ring
        _ = 1 := div_self hdet_ne
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.one_apply, inv2x2, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]
    · calc
        (1 - M 1 1) / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) * (1 - M 0 0) +
            M 0 1 / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) * (0 - M 1 0)
            = ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) /
              ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) := by ring
        _ = 1 := div_self hdet_ne
    · ring
    · ring
    · calc
        M 1 0 / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) * (0 - M 0 1) +
            (1 - M 0 0) / ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) * (1 - M 1 1)
            = ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) /
              ((1 - M 0 0) * (1 - M 1 1) - M 0 1 * M 1 0) := by ring
        _ = 1 := div_self hdet_ne

/-! ## Section 2: General Monotone-Polynomial Newton Convergence (`EKL '10`) -/

/-- One Newton iteration step for a monotone polynomial system `P` at `x` using M-matrix inverse
`B = (1 - P'(x))⁻¹`: `ν' = x + B (P(x) - x)`. -/
def newtonStep {n : ℕ} (P : MonoPolySys n) (x : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  x + B.mulVec (evalSys P x - x)

/-- **Esparza–Kiefer–Luttenberger (2010) Step Invariants (`ekl10_newton_step_invariants`):**
At any sub-solution `0 ≤ x ≤ q*` (`x ≤ P(x)`, `P(q*) = q*`) with M-matrix inverse
`IsMMatrixInv (jacobianMat P x) B`, the Newton step `ν' = newtonStep P x B` satisfies all four
fundamental invariants:
1. Monotone advance: `x ≤ ν'`.
2. Domination over Kleene step: `P(x) ≤ ν'`.
3. Never overshoots `q*`: `ν' ≤ q*`.
4. Sub-solution preservation: `ν' ≤ P(ν')`. -/
theorem ekl10_newton_step_invariants {n : ℕ} (P : MonoPolySys n)
    {q x : Fin n → ℝ} (hq_fix : evalSys P q = q)
    (hx0 : 0 ≤ x) (hxq : x ≤ q) (hsub : x ≤ evalSys P x)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsMMatrixInv (jacobianMat P x) B) :
    x ≤ newtonStep P x B ∧
    evalSys P x ≤ newtonStep P x B ∧
    newtonStep P x B ≤ q ∧
    newtonStep P x B ≤ evalSys P (newtonStep P x B) := by
  have hdx_nn : 0 ≤ evalSys P x - x := fun i => sub_nonneg.mpr (hsub i)
  have hJ_nn : IsNonnegMat (jacobianMat P x) := jacobianMat_nonneg P hx0
  have hstep_nn : 0 ≤ B.mulVec (evalSys P x - x) := mulVec_nonneg_of_nonneg hB.1 hdx_nn
  have hmono : x ≤ newtonStep P x B := fun i => by
    have hi : 0 ≤ B.mulVec (evalSys P x - x) i := hstep_nn i
    change x i ≤ x i + B.mulVec (evalSys P x - x) i
    linarith
  have hdom : evalSys P x ≤ newtonStep P x B := by
    have hge := mmatrix_inv_mulVec_ge hJ_nn hB hdx_nn
    intro i
    have hi := hge i
    change evalSys P x i - x i ≤ B.mulVec (evalSys P x - x) i at hi
    change evalSys P x i ≤ x i + B.mulVec (evalSys P x - x) i
    linarith
  have hle_q : newtonStep P x B ≤ q := by
    have htay := evalSys_taylor_lower P hx0 hxq
    rw [hq_fix] at htay
    have hineq : evalSys P x - x ≤ (1 - jacobianMat P x).mulVec (q - x) := by
      intro i
      have hi := htay i
      change evalSys P x i + (jacobianMat P x).mulVec (q - x) i ≤ q i at hi
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      change evalSys P x i - x i ≤ (q i - x i) - (jacobianMat P x).mulVec (q - x) i
      linarith
    have hBmul := mulVec_mono_of_nonneg hB.1 hineq
    rw [Matrix.mulVec_mulVec, hB.2.2, Matrix.one_mulVec] at hBmul
    intro i
    have hi := hBmul i
    change B.mulVec (evalSys P x - x) i ≤ q i - x i at hi
    change x i + B.mulVec (evalSys P x - x) i ≤ q i
    linarith
  have hsub_next : newtonStep P x B ≤ evalSys P (newtonStep P x B) := by
    have htay := evalSys_taylor_lower P hx0 hmono
    have hdiff : newtonStep P x B - x = B.mulVec (evalSys P x - x) := by
      funext i; simp [newtonStep]
    rw [hdiff, Matrix.mulVec_mulVec] at htay
    have hJB : jacobianMat P x * B = B - 1 := by
      have h1 := hB.2.1
      rw [sub_mul, one_mul] at h1
      ext i j
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.sub_apply] at hij ⊢
      linarith
    rw [hJB, Matrix.sub_mulVec, Matrix.one_mulVec] at htay
    intro i
    have hi := htay i
    change evalSys P x i + (B.mulVec (evalSys P x - x) i - (evalSys P x i - x i)) ≤
      evalSys P (newtonStep P x B) i at hi
    change x i + B.mulVec (evalSys P x - x) i ≤ evalSys P (newtonStep P x B) i
    linarith
  exact ⟨hmono, hdom, hle_q, hsub_next⟩

/-- A valid Newton trajectory for `P` starting from `ν 0 = 0`, accompanied by M-matrix inverses
`B k` of `1 - P'(ν k)` at every iterate `k`. -/
structure NewtonTrajectory {n : ℕ} (P : MonoPolySys n) where
  -- Sequence of Newton iterates `ν^{(k)}`.
  iter : ℕ → (Fin n → ℝ)
  -- Sequence of M-matrix inverses `B^{(k)} = (1 - P'(ν^{(k)}))⁻¹`.
  invMat : ℕ → Matrix (Fin n) (Fin n) ℝ
  -- Starts at `ν^{(0)} = 0`.
  init_zero : iter 0 = 0
  -- Each `invMat k` is a nonnegative M-matrix inverse of `1 - P'(iter k)`.
  inv_spec : ∀ k, IsMMatrixInv (jacobianMat P (iter k)) (invMat k)
  -- Each step applies `newtonStep`.
  step_eq : ∀ k, iter (k + 1) = newtonStep P (iter k) (invMat k)

/-- **Global Monotone Convergence & Kleene Domination (`ekl10_newton_dominates_kleene_and_converges`):**
For any monotone polynomial system `P` admitting a nonnegative pre-fixed point (hence `lfpSys P`
exists) and any valid `NewtonTrajectory P`:
1. `0 ≤ ν^{(k)} ≤ ν^{(k+1)} ≤ lfpSys P` and `ν^{(k)} ≤ P(ν^{(k)})` for all `k`.
2. Newton dominates Kleene at every step: `kleeneIter P k ≤ ν^{(k)} ≤ lfpSys P`.
3. Global convergence: `Tendsto traj.iter atTop (nhds (lfpSys P))` (`EKL '10`, Theorem 4.1). -/
theorem ekl10_newton_dominates_kleene_and_converges {n : ℕ} (P : MonoPolySys n)
    {y : Fin n → ℝ} (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y)
    (traj : NewtonTrajectory P) :
    (∀ k, 0 ≤ traj.iter k ∧ traj.iter k ≤ traj.iter (k + 1) ∧
          traj.iter k ≤ lfpSys P ∧ traj.iter k ≤ evalSys P (traj.iter k)) ∧
    (∀ k, kleeneIter P k ≤ traj.iter k) ∧
    Tendsto traj.iter atTop (nhds (lfpSys P)) := by
  have hlfp_nn : 0 ≤ lfpSys P := lfpSys_nonneg P hy0 hyp
  have hlfp_fix : evalSys P (lfpSys P) = lfpSys P := evalSys_lfpSys P hy0 hyp
  have hinv_all : ∀ k, 0 ≤ traj.iter k ∧ traj.iter k ≤ lfpSys P ∧
      traj.iter k ≤ evalSys P (traj.iter k) := by
    intro k
    induction k with
    | zero =>
      rw [traj.init_zero]
      exact ⟨le_rfl, hlfp_nn, evalSys_nonneg P le_rfl⟩
    | succ k ih =>
      have hstep := ekl10_newton_step_invariants P hlfp_fix ih.1 ih.2.1 ih.2.2 (traj.inv_spec k)
      rw [← traj.step_eq k] at hstep
      exact ⟨le_trans ih.1 hstep.1, hstep.2.2.1, hstep.2.2.2⟩
  have hmono_step : ∀ k, traj.iter k ≤ traj.iter (k + 1) := by
    intro k
    have ih := hinv_all k
    have hstep := ekl10_newton_step_invariants P hlfp_fix ih.1 ih.2.1 ih.2.2 (traj.inv_spec k)
    rw [← traj.step_eq k] at hstep
    exact hstep.1
  have hdom : ∀ k, kleeneIter P k ≤ traj.iter k := by
    intro k
    induction k with
    | zero => rw [traj.init_zero]; rfl
    | succ k ih =>
      have hcur := hinv_all k
      have hstep := ekl10_newton_step_invariants P hlfp_fix hcur.1 hcur.2.1 hcur.2.2 (traj.inv_spec k)
      rw [← traj.step_eq k] at hstep
      exact le_trans (evalSys_mono P (kleeneIter_nonneg P k) ih) hstep.2.1
  have htend : Tendsto traj.iter atTop (nhds (lfpSys P)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hkleene_i : Tendsto (fun k => kleeneIter P k i) atTop (nhds (lfpSys P i)) :=
      (tendsto_pi_nhds.mp (tendsto_kleeneIter_lfpSys P hy0 hyp)) i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hkleene_i tendsto_const_nhds
      (fun k => hdom k i) (fun k => (hinv_all k).2.1 i)
  exact ⟨fun k => ⟨(hinv_all k).1, hmono_step k, (hinv_all k).2.1, (hinv_all k).2.2⟩, hdom, htend⟩

/-- **Existence of Canonical Newton Trajectory under Contractivity (`contractive_has_newton_trajectory`):**
Whenever `P` admits a nonnegative pre-fixed point and `P'(lfpSys P)` is strictly contractive
(`∃ v > 0, c < 1, P'(lfpSys P) v ≤ c • v`), there exists a valid `NewtonTrajectory P` whose
M-matrix inverses are bounded entrywise by `B* = (1 - P'(lfpSys P))⁻¹`. -/
theorem contractive_has_newton_trajectory {n : ℕ} (P : MonoPolySys n)
    {y : Fin n → ℝ} (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hcontr : ∀ i, (jacobianMat P (lfpSys P)).mulVec v i ≤ c * v i) :
    ∃ (traj : NewtonTrajectory P) (Bstar : Matrix (Fin n) (Fin n) ℝ),
      IsMMatrixInv (jacobianMat P (lfpSys P)) Bstar ∧
      (∀ i j, Bstar i j ≤ (v i / v j) / (1 - c)) ∧
      (∀ k, MatLe (traj.invMat k) Bstar) := by
  have hlfp_nn : 0 ≤ lfpSys P := lfpSys_nonneg P hy0 hyp
  have hlfp_fix : evalSys P (lfpSys P) = lfpSys P := evalSys_lfpSys P hy0 hyp
  obtain ⟨Bstar, hBstar, hBstar_bd⟩ :=
    mmatrix_inv_exists_of_contractive (jacobianMat_nonneg P hlfp_nn) v hv hc0 hc1 hcontr
  -- For any `0 ≤ x ≤ lfpSys P`, `P'(x) ≤ P'(lfpSys P)` is also contractive with the same `(v, c)`.
  have hinv_any : ∀ x : Fin n → ℝ, 0 ≤ x → x ≤ lfpSys P →
      ∃ B : Matrix (Fin n) (Fin n) ℝ, IsMMatrixInv (jacobianMat P x) B := by
    intro x hx0 hxq
    have hJ_le : MatLe (jacobianMat P x) (jacobianMat P (lfpSys P)) :=
      jacobianMat_mono P hx0 hxq
    have hcontr_x : ∀ i, (jacobianMat P x).mulVec v i ≤ c * v i := by
      intro i
      have h1 : (jacobianMat P x).mulVec v i ≤ (jacobianMat P (lfpSys P)).mulVec v i := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (hJ_le i j) (le_of_lt (hv j))
      exact le_trans h1 (hcontr i)
    obtain ⟨B, hB, _⟩ := mmatrix_inv_exists_of_contractive (jacobianMat_nonneg P hx0) v hv hc0 hc1 hcontr_x
    exact ⟨B, hB⟩
  -- Build the trajectory inductively as a sequence of subtypes preserving `0 ≤ x ≤ lfpSys P ∧ x ≤ P(x)`.
  let State := { x : Fin n → ℝ // 0 ≤ x ∧ x ≤ lfpSys P ∧ x ≤ evalSys P x }
  let nextPair : State → State × Matrix (Fin n) (Fin n) ℝ := fun s =>
    let B := Classical.choose (hinv_any s.val s.property.1 s.property.2.1)
    let hB := Classical.choose_spec (hinv_any s.val s.property.1 s.property.2.1)
    let hstep := ekl10_newton_step_invariants P hlfp_fix s.property.1 s.property.2.1 s.property.2.2 hB
    (⟨newtonStep P s.val B, le_trans s.property.1 hstep.1, hstep.2.2.1, hstep.2.2.2⟩, B)
  let seqState : ℕ → State := Nat.rec ⟨0, le_rfl, hlfp_nn, evalSys_nonneg P le_rfl⟩
    (fun _ s => (nextPair s).1)
  let traj : NewtonTrajectory P :=
    { iter := fun k => (seqState k).val
      invMat := fun k => (nextPair (seqState k)).2
      init_zero := rfl
      inv_spec := fun k =>
        Classical.choose_spec (hinv_any (seqState k).val (seqState k).property.1 (seqState k).property.2.1)
      step_eq := fun _ => rfl }
  refine ⟨traj, Bstar, hBstar, hBstar_bd, fun k => ?_⟩
  exact mmatrix_inv_le_of_le
    (jacobianMat_mono P (seqState k).property.1 (seqState k).property.2.1)
    (traj.inv_spec k) hBstar

/-! ## Section 3: Decomposed Block-Triangular (SCC) Newton's Method (`EKL '10` §5, `ESY '12`) -/

/-- Index injection of lower block `Fin n₁` into `Fin (n₁ + n₂)`. -/
def inlIdx {n₁ n₂ : ℕ} (i : Fin n₁) : Fin (n₁ + n₂) :=
  ⟨i.val, by omega⟩

/-- Index injection of upper block `Fin n₂` into `Fin (n₁ + n₂)`. -/
def inrIdx {n₁ n₂ : ℕ} (j : Fin n₂) : Fin (n₁ + n₂) :=
  ⟨n₁ + j.val, by omega⟩

/-- Combine lower-block vector `x₁ : Fin n₁ → ℝ` and upper-block vector `x₂ : Fin n₂ → ℝ`. -/
def splitVec {n₁ n₂ : ℕ} (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) : Fin (n₁ + n₂) → ℝ :=
  fun k => if h : k.val < n₁ then x₁ ⟨k.val, h⟩ else x₂ ⟨k.val - n₁, by omega⟩

/-- Predicate stating that `P : MonoPolySys (n₁ + n₂)` is lower block-triangular: the first `n₁`
equations depend exclusively on variables `< n₁` (representing a bottom SCC in the dependency DAG). -/
def IsBlockTriangularSys {n₁ n₂ : ℕ} (P : MonoPolySys (n₁ + n₂)) : Prop :=
  ∀ i : Fin n₁, ∀ t ∈ P (inlIdx i), ∀ k ∈ t.factors, k.val < n₁

/-- Extract the closed lower-block polynomial system on `Fin n₁` from a block-triangular system. -/
def lowerBlockSys {n₁ n₂ : ℕ} (P : MonoPolySys (n₁ + n₂))
    (hbt : IsBlockTriangularSys P) : MonoPolySys n₁ :=
  fun i => (P (inlIdx i)).attach.map fun ⟨t, ht⟩ =>
    ⟨t.coeff, t.coeff_nonneg, t.factors.attach.map fun ⟨k, hk⟩ => ⟨k.val, hbt i t ht k hk⟩⟩

/-- Substitute a fixed nonnegative lower-block solution `q₁ : Fin n₁ → ℝ` into the upper block
`Fin n₂`, yielding a reduced `n₂`-variable monotone polynomial system (`EKL '10` §5). -/
def substUpperBlockSys {n₁ n₂ : ℕ} (P : MonoPolySys (n₁ + n₂))
    (q₁ : Fin n₁ → ℝ) (hq₁ : 0 ≤ q₁) : MonoPolySys n₂ :=
  fun j => (P (inrIdx j)).map fun t =>
    let lowerVals := (t.factors.filterMap fun k => if h : k.val < n₁ then some (q₁ ⟨k.val, h⟩) else none)
    let upperVars := (t.factors.filterMap fun k => if h : k.val < n₁ then none else some ⟨k.val - n₁, by omega⟩)
    ⟨t.coeff * lowerVals.prod,
     mul_nonneg t.coeff_nonneg (List.prod_nonneg fun v hv => by
       rcases List.mem_filterMap.mp hv with ⟨k, _, hk⟩
       split_ifs at hk with hlt
       simp at hk; subst hk; exact hq₁ _),
     upperVars⟩

/-- Helper: evaluation of `lowerBlockSys P hbt` agrees with `evalSys P` on `splitVec x₁ x₂`. -/
theorem evalSys_lowerBlockSys {n₁ n₂ : ℕ} (P : MonoPolySys (n₁ + n₂))
    (hbt : IsBlockTriangularSys P) (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ) (i : Fin n₁) :
    evalSys (lowerBlockSys P hbt) x₁ i = evalSys P (splitVec x₁ x₂) (inlIdx i) := by
  unfold evalSys lowerBlockSys evalPoly
  rw [List.map_map]
  have h1 : ∀ (ls : List (MonoTerm (n₁ + n₂)))
      (hls : ∀ t ∈ ls, ∀ k ∈ t.factors, k.val < n₁),
      (ls.attach.map (fun x => evalTerm
        ⟨x.val.coeff, x.val.coeff_nonneg,
         x.val.factors.attach.map fun y => ⟨y.val.val, hls x.val x.property y.val y.property⟩⟩ x₁)).sum =
      (ls.map (fun t => evalTerm t (splitVec x₁ x₂))).sum := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons t tl ih =>
      simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
      have hterm : evalTerm ⟨t.coeff, t.coeff_nonneg,
          t.factors.attach.map fun y => ⟨y.val.val, hls t (by simp) y.val y.property⟩⟩ x₁ =
          evalTerm t (splitVec x₁ x₂) := by
        unfold evalTerm evalFactors
        congr 1
        have hfac : ∀ (fs : List (Fin (n₁ + n₂))) (hfs : ∀ k ∈ fs, k.val < n₁),
            ((fs.attach.map fun y => (⟨y.val.val, hfs y.val y.property⟩ : Fin n₁)).map x₁).prod =
            (fs.map (splitVec x₁ x₂)).prod := by
          intro fs hfs
          induction fs with
          | nil => rfl
          | cons k rest ihf =>
            have hk_lt : k.val < n₁ := hfs k (by simp)
            simp only [List.attach_cons, List.map_cons, List.prod_cons, splitVec, hk_lt, ↓reduceDIte]
            congr 1
            have hstep := ihf (fun m hm => hfs m (by simp [hm]))
            simpa only [List.map_map, Function.comp_def] using hstep
        exact hfac t.factors (hls t (by simp))
      rw [hterm]
      congr 1
      have htl := ih (fun u hu => hls u (by simp [hu]))
      simpa only [List.map_map, Function.comp_def] using htl
  exact h1 (P (inlIdx i)) (hbt i)

/-- Helper: evaluation of `substUpperBlockSys P q₁ hq₁` at `x₂` agrees with `evalSys P` at
`splitVec q₁ x₂`. -/
theorem evalSys_substUpperBlockSys {n₁ n₂ : ℕ} (P : MonoPolySys (n₁ + n₂))
    (q₁ : Fin n₁ → ℝ) (hq₁ : 0 ≤ q₁) (x₂ : Fin n₂ → ℝ) (j : Fin n₂) :
    evalSys (substUpperBlockSys P q₁ hq₁) x₂ j = evalSys P (splitVec q₁ x₂) (inrIdx j) := by
  unfold evalSys substUpperBlockSys evalPoly
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, evalTerm, evalFactors, mul_assoc]
  congr 1
  induction t.factors with
  | nil => simp
  | cons k tl ih =>
    simp only [List.filterMap_cons, List.map_cons, List.prod_cons, splitVec]
    split_ifs with hlt
    · simp only [List.prod_cons, mul_assoc]
      rw [← ih]
    · simp only [List.map_cons, List.prod_cons]
      rw [← ih]; ring

/-- Helper: splitting and recombining any vector `y : Fin (n₁ + n₂) → ℝ` recovers `y`. -/
theorem splitVec_inl_inr {n₁ n₂ : ℕ} (y : Fin (n₁ + n₂) → ℝ) :
    splitVec (fun a => y (inlIdx a)) (fun b => y (inrIdx b)) = y := by
  funext k
  unfold splitVec
  split_ifs with hlt
  · exact congrArg y (Fin.ext rfl)
  · exact congrArg y (Fin.ext (by simp [inrIdx]; omega))

/-- **Decomposed Block-Triangular Least Fixed Point Theorem (`ekl10_decomposed_lfp_eq_global_lfp`):**
For any block-triangular monotone polynomial system `P : MonoPolySys (n₁ + n₂)` admitting a
nonnegative pre-fixed point, solving the lower SCC `q₁ = lfpSys (lowerBlockSys P hbt)` and
substituting `q₁` into the upper block `q₂ = lfpSys (substUpperBlockSys P q₁ hq₁)` recovers the
**exact** global least fixed point `lfpSys P = splitVec q₁ q₂` (`EKL '10` §5; `ESY '12`). -/
theorem ekl10_decomposed_lfp_eq_global_lfp {n₁ n₂ : ℕ} (P : MonoPolySys (n₁ + n₂))
    (hbt : IsBlockTriangularSys P)
    {y : Fin (n₁ + n₂) → ℝ} (hy0 : 0 ≤ y) (hyp : evalSys P y ≤ y) :
    let q₁ := lfpSys (lowerBlockSys P hbt)
    have hq₁_nn : 0 ≤ q₁ := lfpSys_nonneg (lowerBlockSys P hbt)
      (fun i => hy0 (inlIdx i))
      (fun i => by
        rw [evalSys_lowerBlockSys P hbt _ (fun b => y (inrIdx b)) i, splitVec_inl_inr]
        exact hyp (inlIdx i))
    let q₂ := lfpSys (substUpperBlockSys P q₁ hq₁_nn)
    lfpSys P = splitVec q₁ q₂ := by
  intro q₁ hq₁_nn q₂
  have hy1_nn : 0 ≤ fun a : Fin n₁ => y (inlIdx a) := fun a => hy0 (inlIdx a)
  have hy1_pre : evalSys (lowerBlockSys P hbt) (fun a => y (inlIdx a)) ≤ fun a => y (inlIdx a) := by
    intro i
    rw [evalSys_lowerBlockSys P hbt _ (fun b => y (inrIdx b)) i, splitVec_inl_inr]
    exact hyp (inlIdx i)
  have hq₁_fix : evalSys (lowerBlockSys P hbt) q₁ = q₁ :=
    evalSys_lfpSys (lowerBlockSys P hbt) hy1_nn hy1_pre
  have hq₁_le_y1 : q₁ ≤ fun a => y (inlIdx a) :=
    lfpSys_le_prefix (lowerBlockSys P hbt) hy1_nn hy1_pre
  have hy2_nn : 0 ≤ fun b : Fin n₂ => y (inrIdx b) := fun b => hy0 (inrIdx b)
  have hy2_pre : evalSys (substUpperBlockSys P q₁ hq₁_nn) (fun b => y (inrIdx b)) ≤
      fun b => y (inrIdx b) := by
    intro j
    rw [evalSys_substUpperBlockSys P q₁ hq₁_nn]
    have hsplit_le : splitVec q₁ (fun b => y (inrIdx b)) ≤ y := by
      intro k; unfold splitVec
      split_ifs with hlt
      · exact hq₁_le_y1 ⟨k.val, hlt⟩
      · exact le_of_eq (congrArg y (Fin.ext (by simp [inrIdx]; omega)))
    have hsplit_nn : 0 ≤ splitVec q₁ (fun b => y (inrIdx b)) := by
      intro k; unfold splitVec
      split_ifs with hlt
      · exact hq₁_nn ⟨k.val, hlt⟩
      · exact hy0 (inrIdx ⟨k.val - n₁, by omega⟩)
    exact le_trans (evalSys_mono P hsplit_nn hsplit_le (inrIdx j)) (hyp (inrIdx j))
  have hq₂_nn : 0 ≤ q₂ := lfpSys_nonneg _ hy2_nn hy2_pre
  have hq₂_fix : evalSys (substUpperBlockSys P q₁ hq₁_nn) q₂ = q₂ :=
    evalSys_lfpSys _ hy2_nn hy2_pre
  -- Step 1: `splitVec q₁ q₂` is a nonnegative fixed point of `P`, hence `lfpSys P ≤ splitVec q₁ q₂`.
  have hsplit_nn : 0 ≤ splitVec q₁ q₂ := by
    intro k; unfold splitVec; split_ifs with hlt
    · exact hq₁_nn ⟨k.val, hlt⟩
    · exact hq₂_nn ⟨k.val - n₁, by omega⟩
  have hsplit_fix : evalSys P (splitVec q₁ q₂) = splitVec q₁ q₂ := by
    funext k
    by_cases hlt : k.val < n₁
    · have hk : inlIdx (n₂ := n₂) ⟨k.val, hlt⟩ = k := Fin.ext rfl
      have hrhs : splitVec q₁ q₂ k = q₁ ⟨k.val, hlt⟩ := by simp [splitVec, hlt]
      rw [hrhs]
      exact (congrArg (evalSys P (splitVec q₁ q₂)) hk.symm).trans
        ((evalSys_lowerBlockSys P hbt q₁ q₂ ⟨k.val, hlt⟩).symm.trans (congrFun hq₁_fix ⟨k.val, hlt⟩))
    · have hk : inrIdx (n₁ := n₁) ⟨k.val - n₁, by omega⟩ = k :=
        Fin.ext (by simp [inrIdx]; omega)
      have hrhs : splitVec q₁ q₂ k = q₂ ⟨k.val - n₁, by omega⟩ := by simp [splitVec, hlt]
      rw [hrhs]
      exact (congrArg (evalSys P (splitVec q₁ q₂)) hk.symm).trans
        ((evalSys_substUpperBlockSys P q₁ hq₁_nn q₂ ⟨k.val - n₁, by omega⟩).symm.trans
          (congrFun hq₂_fix ⟨k.val - n₁, by omega⟩))
  have hle : lfpSys P ≤ splitVec q₁ q₂ :=
    lfpSys_le_prefix P hsplit_nn (le_of_eq hsplit_fix)
  -- Step 2: Conversely, restricting `lfpSys P` gives pre-fixed points for both blocks.
  have hlfp_nn : 0 ≤ lfpSys P := lfpSys_nonneg P hy0 hyp
  have hlfp_fix : evalSys P (lfpSys P) = lfpSys P := evalSys_lfpSys P hy0 hyp
  have hq₁_le : q₁ ≤ fun a => lfpSys P (inlIdx a) := by
    apply lfpSys_le_prefix (lowerBlockSys P hbt) (fun a => hlfp_nn (inlIdx a))
    intro i
    rw [evalSys_lowerBlockSys P hbt _ (fun b => lfpSys P (inrIdx b)) i, splitVec_inl_inr]
    exact le_of_eq (congrFun hlfp_fix (inlIdx i))
  have hq₁_eq : q₁ = fun a => lfpSys P (inlIdx a) :=
    le_antisymm hq₁_le (fun a => by simpa [splitVec, inlIdx, a.isLt] using hle (inlIdx a))
  have hq₂_le : q₂ ≤ fun b => lfpSys P (inrIdx b) := by
    apply lfpSys_le_prefix (substUpperBlockSys P q₁ hq₁_nn) (fun b => hlfp_nn (inrIdx b))
    intro j
    rw [evalSys_substUpperBlockSys P q₁ hq₁_nn, hq₁_eq, splitVec_inl_inr]
    exact le_of_eq (congrFun hlfp_fix (inrIdx j))
  have hge : splitVec q₁ q₂ ≤ lfpSys P := by
    intro k; unfold splitVec
    split_ifs with hlt
    · exact hq₁_le ⟨k.val, hlt⟩
    · have hk : inrIdx ⟨k.val - n₁, by omega⟩ = k := by ext; simp [inrIdx]; omega
      simpa [hk] using hq₂_le ⟨k.val - n₁, by omega⟩
  exact le_antisymm hle hge

/-! ## Section 4: `KLE '07` Non-Singular Quadratic Convergence & `ESY '12` Bit Precision -/

/-- **General Quadratic Error Bound for Monotone Quadratic Systems (`kle07_quadratic_step_bound`):**
For any quadratic monotone polynomial system `P` (`IsQuadraticSys P`), fixed point `q* ≥ 0`,
sub-solution `0 ≤ x ≤ q*`, M-matrix inverse `B` of `1 - P'(x)` bounded above by `Bstar`,
row-sum bound `∀ i, ∑ j, Bstar i j ≤ M_inv`, quadratic coefficient bound
`∀ i, quadCoeffSum (P i) ≤ Q_max`, and uniform error bound `∀ j, q* j - x j ≤ ε`:
the next Newton iterate `ν' = newtonStep P x B` satisfies
`0 ≤ q* i - ν' i ≤ (M_inv * Q_max) * ε ^ 2` for every coordinate `i` (`KLE '07`, Theorem 4.1). -/
theorem kle07_quadratic_step_bound {n : ℕ} (P : MonoPolySys n) (hquad : IsQuadraticSys P)
    {q x : Fin n → ℝ} (hq_fix : evalSys P q = q)
    (hx0 : 0 ≤ x) (hxq : x ≤ q) (hsub : x ≤ evalSys P x)
    {B Bstar : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsMMatrixInv (jacobianMat P x) B) (hBle : MatLe B Bstar)
    {M_inv Q_max ε : ℝ} (hQ_nn : 0 ≤ Q_max)
    (hM_row : ∀ i, ∑ j : Fin n, Bstar i j ≤ M_inv)
    (hQ_bd : ∀ i, quadCoeffSum (P i) ≤ Q_max)
    (hε : ∀ j, q j - x j ≤ ε) :
    ∀ i : Fin n,
      0 ≤ q i - newtonStep P x B i ∧
      q i - newtonStep P x B i ≤ (M_inv * Q_max) * ε ^ 2 := by
  have hinv := ekl10_newton_step_invariants P hq_fix hx0 hxq hsub hB
  -- Exact quadratic error identity: `(1 - P'(x))(q - ν') = Q(q - x)`.
  have herr_id : q - newtonStep P x B = B.mulVec (evalSysQuadPart P (q - x)) := by
    have hq_id := evalSys_quad_identity P hquad x q
    rw [hq_fix] at hq_id
    have h1 : (1 - jacobianMat P x).mulVec (q - x) - (evalSys P x - x) =
        evalSysQuadPart P (q - x) := by
      funext i
      have hi := congrFun hq_id i
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi ⊢
      linarith
    have hmul := congrArg (B.mulVec) h1
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hB.2.2, Matrix.one_mulVec] at hmul
    funext i
    have hi := congrFun hmul i
    simp only [Pi.sub_apply, newtonStep, Pi.add_apply] at hi ⊢
    linarith
  have hdx_nn : 0 ≤ q - x := fun j => sub_nonneg.mpr (hxq j)
  intro i
  refine ⟨sub_nonneg.mpr (hinv.2.2.1 i), ?_⟩
  have hi_eq : q i - newtonStep P x B i = B.mulVec (evalSysQuadPart P (q - x)) i :=
    congrFun herr_id i
  rw [hi_eq]
  have hquad_le : ∀ j : Fin n, evalSysQuadPart P (q - x) j ≤ Q_max * ε ^ 2 := by
    intro j
    calc
      evalQuadPart (P j) (q - x) ≤ quadCoeffSum (P j) * ε ^ 2 :=
        evalQuadPart_le_mul_sq (P j) hdx_nn hε
      _ ≤ Q_max * ε ^ 2 := mul_le_mul_of_nonneg_right (hQ_bd j) (sq_nonneg ε)
  have hquad_nn : ∀ j : Fin n, 0 ≤ evalSysQuadPart P (q - x) j :=
    fun j => evalQuadPart_nonneg (P j) hdx_nn
  calc
    B.mulVec (evalSysQuadPart P (q - x)) i
        = ∑ j : Fin n, B i j * evalSysQuadPart P (q - x) j := rfl
    _ ≤ ∑ j : Fin n, Bstar i j * (Q_max * ε ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hBstar_nn : 0 ≤ Bstar i j := le_trans (hB.1 i j) (hBle i j)
        exact mul_le_mul (hBle i j) (hquad_le j) (hquad_nn j) hBstar_nn
    _ = (∑ j : Fin n, Bstar i j) * (Q_max * ε ^ 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ M_inv * (Q_max * ε ^ 2) :=
        mul_le_mul_of_nonneg_right (hM_row i) (mul_nonneg hQ_nn (sq_nonneg ε))
    _ = (M_inv * Q_max) * ε ^ 2 := by ring

/-- **Doubly-Exponential Decay of Quadratic Recurrences (`kle07_quadratic_doubly_exp_decay`):**
If `0 ≤ e k` and `e (k + 1) ≤ C * (e k) ^ 2` with `C > 0` and `C * e 0 ≤ r`, then
`e m ≤ (1 / C) * r ^ (2 ^ m)` for all `m : ℕ`. -/
theorem kle07_quadratic_doubly_exp_decay {e : ℕ → ℝ} {C r : ℝ}
    (hC : 0 < C) (he0 : ∀ k, 0 ≤ e k)
    (hstep : ∀ k, e (k + 1) ≤ C * (e k) ^ 2)
    (hbase : C * e 0 ≤ r) :
    ∀ m : ℕ, e m ≤ (1 / C) * r ^ (2 ^ m) := by
  have hscaled : ∀ m : ℕ, C * e m ≤ r ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      have h1 : C * e (m + 1) ≤ (C * e m) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hstep m) (le_of_lt hC)
        linarith [show C * (C * e m ^ 2) = (C * e m) ^ 2 by ring]
      have h2 : (C * e m) ^ 2 ≤ (r ^ (2 ^ m)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hC) (he0 m)) ih 2
      have h3 : (r ^ (2 ^ m)) ^ 2 = r ^ (2 ^ (m + 1)) := by
        rw [← pow_mul, pow_succ]
      exact le_trans h1 (h3 ▸ h2)
  intro m
  have hle := hscaled m
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have := (le_div_iff₀' hC).mpr hle
  simpa [div_eq_mul_inv, one_div, mul_comm] using this

/-- **`ESY '12` Bit-Precision Iteration Complexity (`esy12_bit_precision_iterations`):**
Under quadratic convergence `e (k + 1) ≤ C * (e k) ^ 2` starting with `C * e 0 ≤ 1 / 2`, reaching
scaled accuracy `C * e m ≤ 2^{-b}` (`b` bits of precision) takes at most `m = Nat.clog 2 b`
iterations (in particular, `b ≤ 2 ^ m` implies `e m ≤ (1 / C) * (2 : ℝ)⁻¹ ^ b`). -/
theorem esy12_bit_precision_iterations {e : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (he0 : ∀ k, 0 ≤ e k)
    (hstep : ∀ k, e (k + 1) ≤ C * (e k) ^ 2)
    (hbase : C * e 0 ≤ 1 / 2) (b m : ℕ) (hm : b ≤ 2 ^ m) :
    e m ≤ (1 / C) * (2 : ℝ)⁻¹ ^ b := by
  have hdec := kle07_quadratic_doubly_exp_decay hC he0 hstep hbase m
  have hpow : (1 / 2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ)⁻¹ ^ b := by
    rw [one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  exact le_trans hdec (mul_le_mul_of_nonneg_left hpow (by positivity))

/-! ## Section 5: Exact Rational Witnesses (`q* = 1 - √2 / 2` & Singular Linear Rate `2^{-k}`) -/

/-- Exact computable rational Newton iterates for the irrational SCFG system
`P(x) = 1/4 + (1/2) x^2` (`q* = 1 - √2 / 2`):
`ν_0 = 0`, `ν_{k+1} = (1/4 - (1/2) ν_k^2) / (1 - ν_k)`. -/
def irrSCFGNewtonQ : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let x := irrSCFGNewtonQ k
    (1 / 4 - (1 / 2) * x ^ 2) / (1 - x)

/-- Exact first three rational Newton checkpoints on `x = 1/4 + (1/2) x^2`. -/
theorem irrSCFGNewtonQ_checkpoints :
    irrSCFGNewtonQ 1 = 1 / 4 ∧
    irrSCFGNewtonQ 2 = 7 / 24 ∧
    irrSCFGNewtonQ 3 = 239 / 816 := by
  refine ⟨by norm_num [irrSCFGNewtonQ], by norm_num [irrSCFGNewtonQ], by norm_num [irrSCFGNewtonQ]⟩

/-- Exact error identity & monotonicity of `irrSCFGNewtonQ`:
for every `k`, `0 ≤ ν_k ≤ q* < 1`, `ν_{k+1}` equals the exact `newtonStep` of `irrational1DSys`,
and `q* - ν_{k+1} = (q* - ν_k)^2 / (2 * (1 - ν_k)) ≤ (q* - ν_k)^2`! -/
theorem irrSCFGNewtonQ_exact_error_recurrence :
    ∀ k : ℕ,
      let q := lfpSys irrational1DSys 0
      0 ≤ (irrSCFGNewtonQ k : ℝ) ∧
      (irrSCFGNewtonQ k : ℝ) ≤ q ∧
      (irrSCFGNewtonQ (k + 1) : ℝ) =
        newtonStep irrational1DSys (fun _ => (irrSCFGNewtonQ k : ℝ))
          (fun _ _ => (1 - (irrSCFGNewtonQ k : ℝ))⁻¹) 0 ∧
      q - (irrSCFGNewtonQ (k + 1) : ℝ) =
        (q - (irrSCFGNewtonQ k : ℝ)) ^ 2 / (2 * (1 - (irrSCFGNewtonQ k : ℝ))) := by
  set q := lfpSys irrational1DSys 0
  have hq_val : q = 1 - Real.sqrt 2 / 2 := irrational1DSys_lfp_eq
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_le2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)
  have hq_nn : 0 ≤ q := by rw [hq_val]; linarith
  have hq_lt1 : q < 1 := by rw [hq_val]; linarith
  have hq_eq : 1 / 4 + (1 / 2) * q ^ 2 = q := by
    have := congrFun (subStochastic_lfp_exists_inUnitBox irrational1DSys_spec.2).2.1 0
    rwa [evalSys_irrational1DSys] at this
  have hmain : ∀ k : ℕ, 0 ≤ (irrSCFGNewtonQ k : ℝ) ∧ (irrSCFGNewtonQ k : ℝ) ≤ q := by
    intro k
    induction k with
    | zero => exact ⟨by simp [irrSCFGNewtonQ], by simpa [irrSCFGNewtonQ] using hq_nn⟩
    | succ k ih =>
      have h1x_pos : 0 < 1 - (irrSCFGNewtonQ k : ℝ) := by linarith [ih.2, hq_lt1]
      have h1x_ne : (1 - (irrSCFGNewtonQ k : ℝ)) ≠ 0 := ne_of_gt h1x_pos
      have hq_cast : (irrSCFGNewtonQ (k + 1) : ℝ) =
          (1 / 4 - (1 / 2) * (irrSCFGNewtonQ k : ℝ) ^ 2) / (1 - (irrSCFGNewtonQ k : ℝ)) := by
        simp [irrSCFGNewtonQ]
      have herr : q - (irrSCFGNewtonQ (k + 1) : ℝ) =
          (q - (irrSCFGNewtonQ k : ℝ)) ^ 2 / (2 * (1 - (irrSCFGNewtonQ k : ℝ))) := by
        rw [hq_cast]
        field_simp [h1x_ne]
        linarith [hq_eq]
      have hnum_nn : 0 ≤ 1 / 4 - (1 / 2) * (irrSCFGNewtonQ k : ℝ) ^ 2 := by
        have hsq_le : (irrSCFGNewtonQ k : ℝ) ^ 2 ≤ q ^ 2 :=
          pow_le_pow_left₀ ih.1 ih.2 2
        have hq2_le : q ^ 2 ≤ 1 / 2 := by
          have : q ≤ 1 / 2 := by
            have h1_lt : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            rw [hq_val]; linarith
          nlinarith [hq_nn]
        linarith
      constructor
      · rw [hq_cast]; exact div_nonneg hnum_nn (le_of_lt h1x_pos)
      · have herr_nn : 0 ≤ q - (irrSCFGNewtonQ (k + 1) : ℝ) := by
          rw [herr]; exact div_nonneg (sq_nonneg _) (by linarith)
        linarith
  intro k
  have hk := hmain k
  have h1x_pos : 0 < 1 - (irrSCFGNewtonQ k : ℝ) := by linarith [hk.2, hq_lt1]
  have h1x_ne : (1 - (irrSCFGNewtonQ k : ℝ)) ≠ 0 := ne_of_gt h1x_pos
  have hq_cast : (irrSCFGNewtonQ (k + 1) : ℝ) =
      (1 / 4 - (1 / 2) * (irrSCFGNewtonQ k : ℝ) ^ 2) / (1 - (irrSCFGNewtonQ k : ℝ)) := by
    simp [irrSCFGNewtonQ]
  refine ⟨hk.1, hk.2, ?_, ?_⟩
  · unfold newtonStep
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
      evalSys_irrational1DSys, hq_cast]
    field_simp [h1x_ne]; ring
  · rw [hq_cast]
    field_simp [h1x_ne]
    linarith [hq_eq]

/-- **Exact Rational Quadratic Witness (`irrational_scfg_newton_lt_10_neg_30_in_6_steps`):**
On the irrational SCFG equation `x = 1/4 + (1/2) x^2` (`q* = 1 - √2 / 2`), just **6** rational
Newton steps from `ν_0 = 0` achieve additive error strictly below `10^{-30}`! -/
theorem irrational_scfg_newton_lt_10_neg_30_in_6_steps :
    0 ≤ lfpSys irrational1DSys 0 - (irrSCFGNewtonQ 6 : ℝ) ∧
    lfpSys irrational1DSys 0 - (irrSCFGNewtonQ 6 : ℝ) < (10 : ℝ)⁻¹ ^ 30 := by
  set q := lfpSys irrational1DSys 0
  have hq_val : q = 1 - Real.sqrt 2 / 2 := irrational1DSys_lfp_eq
  have hstep : ∀ k : ℕ, q - (irrSCFGNewtonQ (k + 1) : ℝ) ≤ (q - (irrSCFGNewtonQ k : ℝ)) ^ 2 := by
    intro k
    have hrec := irrSCFGNewtonQ_exact_error_recurrence k
    rw [hrec.2.2.2]
    have hden : (1 : ℝ) ≤ 2 * (1 - (irrSCFGNewtonQ k : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h2 : (irrSCFGNewtonQ k : ℝ) ≤ q := hrec.2.1
      rw [hq_val] at h2
      linarith
    exact div_le_self (sq_nonneg _) hden
  have he1 : q - (irrSCFGNewtonQ 1 : ℝ) ≤ 1 / 20 := by
    have h1 : irrSCFGNewtonQ 1 = 1 / 4 := irrSCFGNewtonQ_checkpoints.1
    rw [h1, hq_val]
    have h7 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
      have hsq : ((7 / 5 : ℝ)) ^ 2 ≤ 2 := by norm_num
      have hle : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
        calc (7 / 5 : ℝ) = Real.sqrt ((7 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq
      linarith
    norm_num; linarith
  have he_nn : ∀ k, 0 ≤ q - (irrSCFGNewtonQ k : ℝ) := fun k =>
    sub_nonneg.mpr (irrSCFGNewtonQ_exact_error_recurrence k).2.1
  have hdec := kle07_quadratic_doubly_exp_decay (e := fun k => q - (irrSCFGNewtonQ (k + 1) : ℝ))
    (C := 1) (r := 1 / 20) one_pos (fun k => he_nn (k + 1))
    (fun k => by simpa using hstep (k + 1)) (by simpa using he1) 5
  refine ⟨he_nn 6, lt_of_le_of_lt hdec ?_⟩
  norm_num

/-- **Critical Singular 1-Variable Stochastic System (`critical1DSys`):**
`P(x) = 1/2 + (1/2) x^2` (`KLE '07`, Theorem 3.1). Its least fixed point is `q* = 1`, where
`P'(1) = 1` so `1 - P'(q*) = 0` is **singular**. -/
noncomputable def critical1DSys : MonoPolySys 1 :=
  fun _ => [⟨1 / 2, by norm_num, []⟩, ⟨1 / 2, by norm_num, [0, 0]⟩]

/-- Evaluation formula for `critical1DSys`. -/
theorem evalSys_critical1DSys (x : Fin 1 → ℝ) :
    evalSys critical1DSys x 0 = 1 / 2 + (1 / 2) * (x 0) ^ 2 := by
  simp [evalSys, critical1DSys, evalPoly, evalTerm, evalFactors, sq]

/-- `critical1DSys` is stochastic, quadratic, has `lfpSys critical1DSys 0 = 1`, and is singular
at `q* = 1` (`jacobianMat critical1DSys 1 0 0 = 1`). -/
theorem critical1DSys_spec :
    IsStochastic critical1DSys ∧
    IsQuadraticSys critical1DSys ∧
    lfpSys critical1DSys 0 = 1 ∧
    jacobianMat critical1DSys (onesVec 1) 0 0 = 1 := by
  have hstoch : IsStochastic critical1DSys := by
    funext i; fin_cases i; dsimp only
    change evalSys critical1DSys (onesVec 1) 0 = 1
    rw [evalSys_critical1DSys]; simp [onesVec]; norm_num
  have hquad : IsQuadraticSys critical1DSys := by
    intro i t ht; simp [critical1DSys] at ht; rcases ht with rfl | rfl <;> simp
  have hjac : jacobianMat critical1DSys (onesVec 1) 0 0 = 1 := by
    simp [jacobianMat, critical1DSys, derivPoly, derivTerm, derivFactors, evalPoly, evalTerm]
    norm_num
  have hnl : HasNonLinearTerm (critical1DSys 0) :=
    ⟨⟨1 / 2, by norm_num, [0, 0]⟩, by simp [critical1DSys], by norm_num, by simp⟩
  have hlfp : lfpSys critical1DSys 0 = 1 :=
    (oneVar_stochastic_qualitative_dichotomy hstoch hnl).mpr (by rw [hjac])
  exact ⟨hstoch, hquad, hlfp, hjac⟩

/-- Exact computable rational Newton iterates for critical `P(x) = 1/2 + (1/2) x^2`:
`ν_0 = 0`, `ν_{k+1} = (1 + ν_k) / 2` (since `(1/2 + ν^2/2 - ν)/(1 - ν) = (1 - ν)/2`). -/
def critNewtonQ : ℕ → ℚ
  | 0 => 0
  | k + 1 => (1 + critNewtonQ k) / 2

/-- **Kiefer–Luttenberger–Esparza (2007) Singular Linear Rate `2^{-k}` (`kle07_singular_linear_rate_exact`):**
1. At every step `k`, `1 - ν_k = 2^{-k} > 0` so `1 - P'(ν_k)` is nonsingular even though
   `1 - P'(q*) = 0` is singular!
2. `critNewtonQ (k + 1)` equals the exact `newtonStep` of `critical1DSys`.
3. Exact linear convergence rate: `lfpSys critical1DSys 0 - (critNewtonQ k : ℝ) = (2 : ℝ)⁻¹ ^ k`
   for EVERY `k : ℕ` (gaining exactly 1 bit per iteration). -/
theorem kle07_singular_linear_rate_exact :
    (∀ k : ℕ, lfpSys critical1DSys 0 - (critNewtonQ k : ℝ) = (2 : ℝ)⁻¹ ^ k) ∧
    (∀ k : ℕ, (critNewtonQ (k + 1) : ℝ) =
      newtonStep critical1DSys (fun _ => (critNewtonQ k : ℝ))
        (fun _ _ => (1 - (critNewtonQ k : ℝ))⁻¹) 0) := by
  have herr : ∀ k : ℕ, 1 - (critNewtonQ k : ℝ) = (2 : ℝ)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => simp [critNewtonQ]
    | succ k ih =>
      simp only [critNewtonQ, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
      rw [pow_succ]
      linarith
  refine ⟨fun k => by rw [critical1DSys_spec.2.2.1]; exact herr k, fun k => ?_⟩
  have h1x_pos : 0 < 1 - (critNewtonQ k : ℝ) := by rw [herr k]; positivity
  have h1x_ne : 1 - (critNewtonQ k : ℝ) ≠ 0 := ne_of_gt h1x_pos
  unfold newtonStep
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply,
    evalSys_critical1DSys, critNewtonQ, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  field_simp [h1x_ne]; ring

/-- **Impossibility of Quadratic Convergence on Singular Systems (`kle07_singular_not_quadratic`):**
For every constant `C > 0`, there exists `k` such that the singular Newton error `e_k = 2^{-k}`
violates `e_{k+1} ≤ C * e_k^2` — proving a strict convergence-order separation between singular
and non-singular monotone polynomial systems (`KLE '07`). -/
theorem kle07_singular_not_quadratic (C : ℝ) :
    ∃ k : ℕ, C * ((2 : ℝ)⁻¹ ^ k) ^ 2 < (2 : ℝ)⁻¹ ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max C 0)
  refine ⟨k, ?_⟩
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hC_lt : 2 * C < (2 : ℝ) ^ k := by
    have hle : C ≤ max C 0 := le_max_left C 0
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt hpos
  have hlhs : C * ((2 : ℝ)⁻¹ ^ k) ^ 2 = (2 * C) / (2 * ((2 : ℝ) ^ k) ^ 2) := by
    rw [inv_pow]; field_simp [h2k_ne]
  have hrhs : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ) ^ k / (2 * ((2 : ℝ) ^ k) ^ 2) := by
    rw [inv_pow, pow_succ]; field_simp [h2k_ne]
  rw [hlhs, hrhs]
  exact div_lt_div_of_pos_right hC_lt (by positivity)

/-- **Slow Kleene Lower Bound on Critical `x = 1/2 + (1/2) x^2` (`kleene_critical_slow_lower_bound`):**
For every `k : ℕ`, the `k`-th Kleene iterate satisfies `1 / (k + 1) ≤ 1 - kleeneIter critical1DSys k 0`. -/
theorem kleene_critical_slow_lower_bound :
    ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 - kleeneIter critical1DSys k 0 := by
  intro k
  induction k with
  | zero => simp [kleeneIter]
  | succ k ih =>
    have hstep : kleeneIter critical1DSys (k + 1) 0 =
        1 / 2 + (1 / 2) * (kleeneIter critical1DSys k 0) ^ 2 := by
      change evalSys critical1DSys (kleeneIter critical1DSys k) 0 = _
      exact evalSys_critical1DSys _
    rw [hstep]
    set d := 1 - kleeneIter critical1DSys k 0
    have hd_le1 : d ≤ 1 := by
      have hnn : 0 ≤ kleeneIter critical1DSys k 0 := kleeneIter_nonneg critical1DSys k 0
      dsimp [d]; linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1_id : 1 - (1 / 2 + (1 / 2) * (kleeneIter critical1DSys k 0) ^ 2) = d - d ^ 2 / 2 := by
      dsimp [d]; ring
    rw [h1_id]
    -- `t ↦ t - t^2 / 2` is increasing on `[0, 1]`, and `1/(k+1) ≤ d ≤ 1`.
    have hmono : (1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 1)) ^ 2 / 2 ≤ d - d ^ 2 / 2 := by
      have hdiff : (d - d ^ 2 / 2) - ((1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 1)) ^ 2 / 2) =
          (d - 1 / ((k : ℝ) + 1)) * (1 - (d + 1 / ((k : ℝ) + 1)) / 2) := by ring
      have hf1 : 0 ≤ d - 1 / ((k : ℝ) + 1) := sub_nonneg.mpr ih
      have hf2 : 0 ≤ 1 - (d + 1 / ((k : ℝ) + 1)) / 2 := by
        have hinv_le1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one hk1_pos).mpr (by linarith)
        linarith
      linarith [mul_nonneg hf1 hf2]
    have halg : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤
        (1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 1)) ^ 2 / 2 := by
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := ne_of_gt hk2_pos
      rw [← sub_nonneg]
      have hcomb : (1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 1)) ^ 2 / 2 - 1 / ((k : ℝ) + 2) =
          (k : ℝ) / (2 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) := by
        field_simp [hk1_ne, hk2_ne]; ring
      rw [hcomb]
      positivity
    exact le_trans halg hmono

/-- **Exponential Separation Between Newton & Kleene on Critical Systems
(`newton_exponentially_beats_kleene_critical`):**
To achieve precision `< 2^{-b}` on `x = 1/2 + (1/2) x^2`, Newton's method needs only `b + 1`
iterations, whereas Kleene iteration still has error `≥ 2^{-b}` for EVERY `k < 2^b`! -/
theorem newton_exponentially_beats_kleene_critical (b : ℕ) :
    lfpSys critical1DSys 0 - (critNewtonQ (b + 1) : ℝ) < (2 : ℝ)⁻¹ ^ b ∧
    ∀ k : ℕ, k < 2 ^ b → (2 : ℝ)⁻¹ ^ b ≤ lfpSys critical1DSys 0 - kleeneIter critical1DSys k 0 := by
  constructor
  · rw [kle07_singular_linear_rate_exact.1 (b + 1), pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ b := by positivity
    linarith
  · intro k hk
    rw [critical1DSys_spec.2.2.1]
    have hkleene := kleene_critical_slow_lower_bound k
    have hle_nat : k + 1 ≤ 2 ^ b := hk
    have hle_real : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ b := by exact_mod_cast hle_nat
    have hinv : (2 : ℝ)⁻¹ ^ b ≤ 1 / ((k : ℝ) + 1) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) hle_real
    exact le_trans hinv hkleene

/-! ## Section 6: Concrete 2D Coupled M-Matrix Newton Witness (`< 10^{-20}` in 7 Steps) -/

/-- A genuinely coupled 2-variable quadratic sub-stochastic system:
`P_0(x, y) = 1/4 + (1/4) x^2 + (1/4) x y`
`P_1(x, y) = 1/5 + (1/4) y^2 + (1/4) x y`.
Both components have off-diagonal nonlinear coupling (`x y`), pre-fixed point `(7/20, 7/20)`,
contractive Jacobian `‖P'(q*)‖_∞ ≤ 7/20`, and quadratic constant `C = 10/13 < 1`. -/
noncomputable def coupled2DSys : MonoPolySys 2
  | ⟨0, _⟩ =>
    [⟨1 / 4, by norm_num, []⟩,
     ⟨1 / 4, by norm_num, [0, 0]⟩,
     ⟨1 / 4, by norm_num, [0, 1]⟩]
  | ⟨1, _⟩ =>
    [⟨1 / 5, by norm_num, []⟩,
     ⟨1 / 4, by norm_num, [1, 1]⟩,
     ⟨1 / 4, by norm_num, [0, 1]⟩]

/-- Evaluation formulas for `coupled2DSys`. -/
theorem evalSys_coupled2DSys (x : Fin 2 → ℝ) :
    evalSys coupled2DSys x 0 = 1 / 4 + (1 / 4) * (x 0) ^ 2 + (1 / 4) * x 0 * x 1 ∧
    evalSys coupled2DSys x 1 = 1 / 5 + (1 / 4) * (x 1) ^ 2 + (1 / 4) * x 0 * x 1 := by
  constructor <;> simp [evalSys, coupled2DSys, evalPoly, evalTerm, evalFactors, sq] <;> ring

/-- Exact Jacobian formulas for `coupled2DSys`. -/
theorem jacobianMat_coupled2DSys (x : Fin 2 → ℝ) :
    jacobianMat coupled2DSys x 0 0 = (1 / 2) * x 0 + (1 / 4) * x 1 ∧
    jacobianMat coupled2DSys x 0 1 = (1 / 4) * x 0 ∧
    jacobianMat coupled2DSys x 1 0 = (1 / 4) * x 1 ∧
    jacobianMat coupled2DSys x 1 1 = (1 / 2) * x 1 + (1 / 4) * x 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [jacobianMat, coupled2DSys, derivPoly, derivTerm, derivFactors, evalPoly, evalTerm,
      evalFactors] <;>
    ring

/-- `coupled2DSys` is quadratic, sub-stochastic, has `quadCoeffSum = 1/2`, and satisfies
`lfpSys coupled2DSys ≤ 7 / 20` coordinatewise. -/
theorem coupled2DSys_spec :
    IsQuadraticSys coupled2DSys ∧
    IsSubStochastic coupled2DSys ∧
    (∀ i, quadCoeffSum (coupled2DSys i) = 1 / 2) ∧
    (∀ i, lfpSys coupled2DSys i ≤ 7 / 20) := by
  have hquad : IsQuadraticSys coupled2DSys := by
    intro i t ht
    fin_cases i <;> simp [coupled2DSys] at ht <;>
      rcases ht with rfl | rfl | rfl <;> simp
  have hsub : IsSubStochastic coupled2DSys := by
    intro i; fin_cases i <;> dsimp only
    · change evalSys coupled2DSys (onesVec 2) 0 ≤ 1
      rw [(evalSys_coupled2DSys (onesVec 2)).1]; simp [onesVec]; norm_num
    · change evalSys coupled2DSys (onesVec 2) 1 ≤ 1
      rw [(evalSys_coupled2DSys (onesVec 2)).2]; simp [onesVec]; norm_num
  have hqsum : ∀ i, quadCoeffSum (coupled2DSys i) = 1 / 2 := by
    intro i; fin_cases i <;> simp [quadCoeffSum, coupled2DSys] <;> norm_num
  have hpre : evalSys coupled2DSys (fun _ => (7 / 20 : ℝ)) ≤ fun _ => (7 / 20 : ℝ) := by
    intro i; fin_cases i <;> dsimp only
    · change evalSys coupled2DSys (fun _ => (7 / 20 : ℝ)) 0 ≤ 7 / 20
      rw [(evalSys_coupled2DSys _).1]; norm_num
    · change evalSys coupled2DSys (fun _ => (7 / 20 : ℝ)) 1 ≤ 7 / 20
      rw [(evalSys_coupled2DSys _).2]; norm_num
  have hlfp_le : ∀ i, lfpSys coupled2DSys i ≤ 7 / 20 :=
    lfpSys_le_prefix coupled2DSys (fun _ => by norm_num) hpre
  exact ⟨hquad, hsub, hqsum, hlfp_le⟩

/-- Exact computable rational 2D Newton iteration for `coupled2DSys` using exact `2 × 2` M-matrix
inversion over `ℚ`. -/
def coupled2DNewtonQ : ℕ → Fin 2 → ℚ
  | 0 => fun _ => 0
  | k + 1 =>
    let x := coupled2DNewtonQ k
    let x0 := x 0
    let x1 := x 1
    let r0 := (1 / 4 + (1 / 4) * x0 ^ 2 + (1 / 4) * x0 * x1) - x0
    let r1 := (1 / 5 + (1 / 4) * x1 ^ 2 + (1 / 4) * x0 * x1) - x1
    let a := 1 - ((1 / 2) * x0 + (1 / 4) * x1)
    let b := (1 / 4) * x0
    let c := (1 / 4) * x1
    let d := 1 - ((1 / 2) * x1 + (1 / 4) * x0)
    let det := a * d - b * c
    fun i =>
      match i with
      | ⟨0, _⟩ => x0 + (d * r0 + b * r1) / det
      | ⟨1, _⟩ => x1 + (c * r0 + a * r1) / det

/-- **Exact 2D Coupled M-Matrix Newton Theorem (`coupled2D_mmatrix_newton_lt_10_neg_20_in_7_steps`):**
1. The rational 2D Newton sequence `coupled2DNewtonQ` forms an exact `NewtonTrajectory coupled2DSys`
   using explicit `inv2x2` M-matrix solves at every step (`0 ≤ ν^{(k)} ≤ ν^{(k+1)} ≤ q*`,
   `κ^{(k)} ≤ ν^{(k)} → q*`).
2. After **7** steps from `(0, 0)`, both coupled coordinates have additive error strictly below
   `10^{-20}`! -/
theorem coupled2D_mmatrix_newton_lt_10_neg_20_in_7_steps :
    (∀ k : ℕ, (fun i => (coupled2DNewtonQ (k + 1) i : ℝ)) =
      newtonStep coupled2DSys (fun i => (coupled2DNewtonQ k i : ℝ))
        (inv2x2 (jacobianMat coupled2DSys (fun i => (coupled2DNewtonQ k i : ℝ))))) ∧
    (∀ i : Fin 2,
      0 ≤ lfpSys coupled2DSys i - (coupled2DNewtonQ 7 i : ℝ) ∧
      lfpSys coupled2DSys i - (coupled2DNewtonQ 7 i : ℝ) < (10 : ℝ)⁻¹ ^ 20) := by
  have hspec := coupled2DSys_spec
  have hlfp_all := subStochastic_lfp_exists_inUnitBox hspec.2.1
  have hlfp_nn : 0 ≤ lfpSys coupled2DSys := hlfp_all.1.1
  have hlfp_fix : evalSys coupled2DSys (lfpSys coupled2DSys) = lfpSys coupled2DSys := hlfp_all.2.1
  -- Show any `x ∈ [0, 7/20]^2` has valid `inv2x2` M-matrix inverse.
  have hinv_box : ∀ x : Fin 2 → ℝ, 0 ≤ x → (∀ i, x i ≤ 7 / 20) →
      IsMMatrixInv (jacobianMat coupled2DSys x) (inv2x2 (jacobianMat coupled2DSys x)) := by
    intro x hx0 hxle
    have hJ := jacobianMat_coupled2DSys x
    have h00 : jacobianMat coupled2DSys x 0 0 < 1 := by
      rw [hJ.1]; linarith [hxle 0, hxle 1]
    have h11 : jacobianMat coupled2DSys x 1 1 < 1 := by
      rw [hJ.2.2.2]; linarith [hxle 0, hxle 1]
    have hdet : 0 < (1 - jacobianMat coupled2DSys x 0 0) * (1 - jacobianMat coupled2DSys x 1 1) -
        jacobianMat coupled2DSys x 0 1 * jacobianMat coupled2DSys x 1 0 := by
      rw [hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
      have hx0_nn : 0 ≤ x 0 := hx0 0
      have hx1_nn : 0 ≤ x 1 := hx0 1
      have hx0_le : x 0 ≤ 7 / 20 := hxle 0
      have hx1_le : x 1 ≤ 7 / 20 := hxle 1
      nlinarith
    exact isMMatrixInv_inv2x2 (jacobianMat_nonneg coupled2DSys hx0) h00 h11 hdet
  -- Show `coupled2DNewtonQ (k + 1)` matches `newtonStep` for every `k`.
  have hstep_match : ∀ k : ℕ,
      (fun i => (coupled2DNewtonQ (k + 1) i : ℝ)) =
      newtonStep coupled2DSys (fun i => (coupled2DNewtonQ k i : ℝ))
        (inv2x2 (jacobianMat coupled2DSys (fun i => (coupled2DNewtonQ k i : ℝ)))) := by
    intro k
    funext i
    have hJ := jacobianMat_coupled2DSys (fun j => (coupled2DNewtonQ k j : ℝ))
    have hE := evalSys_coupled2DSys (fun j => (coupled2DNewtonQ k j : ℝ))
    fin_cases i
    · simp only [coupled2DNewtonQ, newtonStep, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.sub_apply, inv2x2, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, hE.1, hE.2]
      push_cast; ring
    · simp only [coupled2DNewtonQ, newtonStep, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.sub_apply, inv2x2, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, hE.1, hE.2]
      push_cast; ring
  -- Inductively prove every iterate stays a sub-solution in `[0, q*] ⊆ [0, 7/20]^2`.
  have htraj_inv : ∀ k : ℕ,
      let xk := fun i => (coupled2DNewtonQ k i : ℝ)
      0 ≤ xk ∧ xk ≤ lfpSys coupled2DSys ∧ xk ≤ evalSys coupled2DSys xk := by
    intro k
    induction k with
    | zero =>
      have hx0 : (fun i => (coupled2DNewtonQ 0 i : ℝ)) = 0 := by funext i; simp [coupled2DNewtonQ]
      exact ⟨by rw [hx0], by rw [hx0]; exact hlfp_nn, by rw [hx0]; exact evalSys_nonneg _ le_rfl⟩
    | succ k ih =>
      have hxk_le720 : ∀ i, (coupled2DNewtonQ k i : ℝ) ≤ 7 / 20 :=
        fun i => le_trans (ih.2.1 i) (hspec.2.2.2 i)
      have hBk := hinv_box _ ih.1 hxk_le720
      have hstep := ekl10_newton_step_invariants coupled2DSys hlfp_fix ih.1 ih.2.1 ih.2.2 hBk
      rw [← hstep_match k] at hstep
      exact ⟨le_trans ih.1 hstep.1, hstep.2.2.1, hstep.2.2.2⟩
  -- Bound `Bstar = inv2x2 (J(7/20, 7/20))` row sums by `20 / 13`.
  let topVec : Fin 2 → ℝ := fun _ => 7 / 20
  have hBstar : IsMMatrixInv (jacobianMat coupled2DSys topVec)
      (inv2x2 (jacobianMat coupled2DSys topVec)) :=
    hinv_box topVec (fun _ => by norm_num) (fun _ => le_rfl)
  have hBstar_row : ∀ i : Fin 2,
      ∑ j : Fin 2, inv2x2 (jacobianMat coupled2DSys topVec) i j ≤ 20 / 13 := by
    have hJ := jacobianMat_coupled2DSys topVec
    intro i; fin_cases i <;>
      simp [Fin.sum_univ_two, inv2x2, hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, topVec] <;>
      norm_num
  -- Apply `kle07_quadratic_step_bound` with `M_inv = 20 / 13`, `Q_max = 1 / 2` -> `M_inv * Q_max = 10 / 13 ≤ 1`!
  let errMax : ℕ → ℝ := fun k =>
    max (lfpSys coupled2DSys 0 - (coupled2DNewtonQ k 0 : ℝ))
        (lfpSys coupled2DSys 1 - (coupled2DNewtonQ k 1 : ℝ))
  have herr_nn : ∀ k, 0 ≤ errMax k := fun k =>
    le_trans (sub_nonneg.mpr ((htraj_inv k).2.1 0)) (le_max_left _ _)
  have herr_step : ∀ k, errMax (k + 1) ≤ (1 : ℝ) * (errMax k) ^ 2 := by
    intro k
    have hk := htraj_inv k
    have hxk_le720 : ∀ i, (coupled2DNewtonQ k i : ℝ) ≤ 7 / 20 :=
      fun i => le_trans (hk.2.1 i) (hspec.2.2.2 i)
    have hBk := hinv_box _ hk.1 hxk_le720
    have hBle : MatLe (inv2x2 (jacobianMat coupled2DSys (fun i => (coupled2DNewtonQ k i : ℝ))))
        (inv2x2 (jacobianMat coupled2DSys topVec)) :=
      mmatrix_inv_le_of_le (jacobianMat_mono coupled2DSys hk.1 hxk_le720) hBk hBstar
    have hqbd := kle07_quadratic_step_bound coupled2DSys hspec.1 hlfp_fix hk.1 hk.2.1 hk.2.2
      hBk hBle (M_inv := 20 / 13) (Q_max := 1 / 2) (ε := errMax k) (by norm_num)
      hBstar_row (fun i => le_of_eq (hspec.2.2.1 i))
      (fun j => by fin_cases j; exact le_max_left _ _; exact le_max_right _ _)
    rw [← hstep_match k] at hqbd
    have hC_le1 : ((20 / 13 : ℝ) * (1 / 2)) * (errMax k) ^ 2 ≤ 1 * (errMax k) ^ 2 := by
      have : (20 / 13 : ℝ) * (1 / 2) ≤ 1 := by norm_num
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    exact max_le (le_trans (hqbd 0).2 hC_le1) (le_trans (hqbd 1).2 hC_le1)
  have herr1 : errMax 1 ≤ 3 / 20 := by
    have h10 : coupled2DNewtonQ 1 0 = 1 / 4 := by norm_num [coupled2DNewtonQ]
    have h11 : coupled2DNewtonQ 1 1 = 1 / 5 := by norm_num [coupled2DNewtonQ]
    dsimp [errMax]
    rw [h10, h11]
    have hq0 := hspec.2.2.2 0
    have hq1 := hspec.2.2.2 1
    exact max_le (by norm_num; linarith) (by norm_num; linarith)
  have hdec := kle07_quadratic_doubly_exp_decay (e := fun m => errMax (m + 1))
    (C := 1) (r := 3 / 20) one_pos (fun m => herr_nn (m + 1))
    (fun m => herr_step (m + 1)) (by simpa using herr1) 6
  refine ⟨hstep_match, fun i => ?_⟩
  refine ⟨sub_nonneg.mpr ((htraj_inv 7).2.1 i), ?_⟩
  have hi_le : lfpSys coupled2DSys i - (coupled2DNewtonQ 7 i : ℝ) ≤ errMax 7 := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h7_lt : errMax 7 < (10 : ℝ)⁻¹ ^ 20 := by
    refine lt_of_le_of_lt hdec ?_
    -- `(3 / 20) ^ 64 < (1 / 10) ^ 20` since `(3 / 20) ^ 2 = 9 / 400 < 1 / 10`,
    -- so `(3 / 20) ^ 64 < (1 / 10) ^ 32 < (1 / 10) ^ 20`!
    have h1 : (1 / (1 : ℝ)) * (3 / 20 : ℝ) ^ (2 ^ 6) = ((3 / 20 : ℝ) ^ 2) ^ 32 := by norm_num
    rw [h1]
    have h2 : ((3 / 20 : ℝ) ^ 2) ^ 32 < ((10 : ℝ)⁻¹) ^ 32 :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
    have h3 : ((10 : ℝ)⁻¹) ^ 32 ≤ ((10 : ℝ)⁻¹) ^ 20 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact lt_of_le_of_lt hi_le h7_lt

end PNP.MonotonePolynomialNewtonConvergenceCore
