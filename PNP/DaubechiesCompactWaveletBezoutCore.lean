/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Daubechies Compact Wavelet Bézout Core, Exact `ℚ(√3)` `D4` Filters, & Mallat MRA Theory

This module formalizes three foundational pillars of compactly supported orthonormal wavelets
and continuous-frequency multiresolution analysis (MRA):

1. **Daubechies (1988) Bézout Polynomial Identity (`Section 1`):**
   - Formalizes `daubechiesP N = ∑_{k < N} C(N - 1 + k, k) X^k` in `Polynomial ℚ` and proves
     the exact Bézout identity `(1 - X)^N * P_N(X) + X^N * P_N(1 - X) = 1` for **all** `N ≥ 1`
     via the telescoping ODE `(1 - X) P_N'(X) - N P_N(X) = -(2N - 1) C(2N - 2, N - 1) X^{N - 1}`
     and evaluation at `0`, together with explicit witnesses for `N = 1..6`
     (*CPAM* **41**(7):909–996, 1988, `doi:10.1002/cpa.3160410705`).
   - Lifts `daubechiesP N` to the trigonometric QMF modulus squared
     `daubechiesTrigNormSq N ω = cos^{2N}(ω / 2) P_N(sin^2(ω / 2))`, proving QMF
     `daubechiesTrigNormSq N ω + daubechiesTrigNormSq N (ω + π) = 1`, DC normalization `= 1`,
     nonnegativity and unit bound, and the exact `2N`-order zero at `ω = π` (both as a
     nonvanishing order-`2N` limit and vanishing `iteratedDeriv k` for all `k < 2N`).
2. **Exact `ℚ(√3)` Field & Daubechies `D4` Filters & Vanishing Moments (`Section 2`):**
   - Constructs the exact quadratic field `QSqrt3` (`ℚ(√3)`), proves the canonical ring
     isomorphism `QSqrt3 ≃+* Polynomial ℚ ⧸ Ideal.span {X^2 - C 3}` and its real embedding
     `QSqrt3 →+* ℝ`.
   - Formalizes the exact `√2`-scaled `D4` scaling and wavelet taps in `QSqrt3` and their
     `(1 / √2)`-normalized real counterparts, proving orthogonality, vanishing moments `0` and
     `1` (`= 0`), and the exact nonzero second moment (`-√3` in `QSqrt3` and `-√3 / √2` in `ℝ`).
   - Defines the trigonometric `D4` frequency responses `d4ScalingFilter` and `d4WaveletFilter`,
     proving `‖d4ScalingFilter ω‖^2 = cos^4(ω/2) (1 + 2 sin^2(ω/2)) = daubechiesTrigNormSq 2 ω`
     and the exact QMF identity `‖d4ScalingFilter ω‖^2 + ‖d4ScalingFilter (ω + π)‖^2 = 1`.
3. **Mallat (1989) Frequency-Domain MRA Characterization & Battle–Lemarié Splines (`Section 3`):**
   - Formalizes continuous-time `L²(ℝ, ℂ)` translation `translateLp` and angular-frequency
     spectrum `angSpectrum`, proving the exact `Orthonormal (T_n φ) ↔ ∑_k |φ̂(ω + 2πk)|^2 = 1`
     orthonormality criterion (*Trans. Amer. Math. Soc.* **315**(1):69–87, 1989,
     `doi:10.2307/2001373`), two-scale QMF derivation `φ̂(2ω) = m₀(ω) φ̂(ω) → |m₀(ω)|^2 +
     |m₀(ω + π)|^2 = 1` (pointwise, a.e., and `L²`), canonical mirror high-pass `m₁(ω) =
     e^{-iω} conj(m₀(ω + π))`, unitary `2 × 2` modulation matrix `[[m₀(ω), m₀(ω+π)], [m₁(ω),
     m₁(ω+π)]]`, wavelet spectral orthogonality, and concrete Battle–Lemarié cubic-spline Riesz
     bounds, orthonormalized MRA QMF, and `sinc^4(3π/4) = 64 / (81 π^4)` admissibility bracket
     `(8111/1000000, 8113/1000000)`.

## Prior-Art Credit and Deductions

This module is strictly disjoint from, and claims zero overlap with, the following existing
formalizations in `google-deepmind/formal-papers` (all at commit
`c28811be418dce558b225fd513bc3756df808472`):

* `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/NumericalAnalysis/Approximation/DaubechiesD4.lean`, `#L464`: discrete periodic
  finite-grid `d4StepEquiv` on `ℝ^{2n}` and real `d4Low`/`d4High` filter moments `0, 1, 2`,
  deducted in full; our module adds the general `N ≥ 1` Daubechies Bézout polynomial theorem,
  trigonometric lift, exact `QSqrt3 ≃+* ℚ[X]/(X^2 - 3)` algebra, and continuous
  frequency-domain `D4` filter factorization matching `daubechiesTrigNormSq 2`),
* `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Analysis/WaveletMRA/GeneralizedMeyer.lean`, `#L1080`:
  `generalizedMeyerWaveletHilbertBasis` for continuous band-limited Meyer cutoffs, deducted),
* `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Analysis/WaveletMRA/MallatWavelet.lean`, `#L1270`: abstract Hilbert-space
  `IsComplexDyadicMRA`, `mallatWaveletHilbertBasis`, and QMF orthogonality equivalences in
  `ShiftOrthogonality`, deducted; our module provides a self-contained `L²(ℝ, ℂ)`
  angular-frequency bridge, `2 × 2` modulation matrix determinant and energy conservation,
  and the Battle–Lemarié cubic-spline MRA and `sinc^4(3π/4)` check),
* `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Analysis/Fourier/BoundaryWavelet/CohenDaubechiesVial.lean`, `#L218`:
  boundary-adapted `[0, 1]` Hermite multiwavelet `exists_dyadicWaveletBasis`, deducted),
* `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Analysis/Fourier/FejerRiesz.lean`, `#L1087`: trigonometric Fejér–Riesz spectral
  factorization `fejerRiesz_factorization`, deducted).
-/

set_option autoImplicit false

namespace PNP.DaubechiesCompactWaveletBezoutCore

open scoped BigOperators Topology Interval FourierTransform Matrix ComplexConjugate ENNReal
open scoped InnerProductSpace SchwartzMap
open Filter MeasureTheory

/-! ### Section 1: Daubechies (1988) Bézout Polynomial Identity & Trigonometric Lift -/

section DaubechiesBezout

/-- Daubechies (1988) compactly supported wavelet polynomial
`P_N(y) = ∑_{k < N} C(N - 1 + k, k) y^k` in `Polynomial ℚ`. -/
noncomputable def daubechiesP (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range N, Polynomial.C ((Nat.choose (N - 1 + k) k : ℕ) : ℚ) * Polynomial.X ^ k

/-- Definitional unfolding of `daubechiesP`. -/
theorem daubechiesP_def (N : ℕ) :
    daubechiesP N =
      ∑ k ∈ Finset.range N,
        Polynomial.C ((Nat.choose (N - 1 + k) k : ℕ) : ℚ) * Polynomial.X ^ k := by
  rfl

/-- Exact `k`-th coefficient formula for `daubechiesP N`: equals `C(N - 1 + k, k)` for `k < N`
and `0` for `N ≤ k`. -/
theorem daubechiesP_coeff (N k : ℕ) :
    (daubechiesP N).coeff k = if k < N then ((Nat.choose (N - 1 + k) k : ℕ) : ℚ) else 0 := by
  rw [daubechiesP_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  simp_rw [eq_comm (a := k)]
  simp only [Finset.sum_ite_eq', Finset.mem_range]

/-- At `N = 0`, `daubechiesP 0` is the zero polynomial. -/
@[simp]
theorem daubechiesP_zero : daubechiesP 0 = 0 := by
  simp [daubechiesP_def]

/-- Evaluation of `daubechiesP N` at `0` equals `1` for every `N ≥ 1`. -/
theorem daubechiesP_eval_zero {N : ℕ} (hN : 1 ≤ N) : (daubechiesP N).eval 0 = 1 := by
  rw [daubechiesP_def, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp [Nat.choose_zero_right]
  · intro k _ hk0
    simp [hk0]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (by omega)))

private lemma sum_range_choose_add (a : ℕ) :
    ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range m, Nat.choose (a + k) k = Nat.choose (a + m) (m - 1)
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    rw [Finset.sum_range_succ, sum_range_choose_add a (m + 1) (by omega)]
    have hadd : a + (m + 1) + 1 = a + (m + 2) := by omega
    rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, ← hadd,
      Nat.choose_succ_succ (a + (m + 1)) m, add_comm]

/-- Evaluation of `daubechiesP N` at `1` equals `C(2 * N - 1, N - 1)` for every `N ≥ 1`
(hockey-stick identity). -/
theorem daubechiesP_eval_one {N : ℕ} (hN : 1 ≤ N) :
    (daubechiesP N).eval 1 = (Nat.choose (2 * N - 1) (N - 1) : ℚ) := by
  rw [daubechiesP_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  norm_cast
  rw [sum_range_choose_add (N - 1) N hN, show N - 1 + N = 2 * N - 1 by omega]

/-- For every `N ≥ 1`, `daubechiesP N` has natural degree `N - 1`. -/
theorem daubechiesP_natDegree {N : ℕ} (hN : 1 ≤ N) : (daubechiesP N).natDegree = N - 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [daubechiesP_coeff]
    split_ifs with hlt
    · omega
    · rfl
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [daubechiesP_coeff]
    split_ifs with hlt
    · exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    · omega

/-- Evaluating `daubechiesP N` over `ℝ` at any `y ≥ 0` yields a nonnegative real number. -/
theorem daubechiesP_eval_nonneg (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Polynomial.eval y ((daubechiesP N).map (algebraMap ℚ ℝ)) := by
  rw [daubechiesP_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact mul_nonneg (by positivity) (pow_nonneg hy k)

/-- Telescoping polynomial differential identity satisfied by `daubechiesP N` for all `N ≥ 1`:
`(1 - X) * P_N'(X) - N * P_N(X) = -((2N - 1) * C(2N - 2, N - 1)) * X^{N - 1}`. -/
theorem daubechiesP_ode_identity {N : ℕ} (hN : 1 ≤ N) :
    (1 - Polynomial.X) * Polynomial.derivative (daubechiesP N) -
        Polynomial.C (N : ℚ) * daubechiesP N =
      -Polynomial.C (((2 * N - 1) * Nat.choose (2 * N - 2) (N - 1) : ℕ) : ℚ) *
        Polynomial.X ^ (N - 1) := by
  ext j
  have hsub :
      ((1 - Polynomial.X) * Polynomial.derivative (daubechiesP N) -
          Polynomial.C (N : ℚ) * daubechiesP N).coeff j =
        (Polynomial.derivative (daubechiesP N)).coeff j -
          (Polynomial.X * Polynomial.derivative (daubechiesP N)).coeff j -
          (N : ℚ) * (daubechiesP N).coeff j := by
    rw [Polynomial.coeff_sub, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hXmul :
      (Polynomial.X * Polynomial.derivative (daubechiesP N)).coeff j =
        (j : ℚ) * (daubechiesP N).coeff j := by
    cases j with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast
      ring
  have hLHS :
      ((1 - Polynomial.X) * Polynomial.derivative (daubechiesP N) -
          Polynomial.C (N : ℚ) * daubechiesP N).coeff j =
        ((j + 1 : ℕ) : ℚ) * (daubechiesP N).coeff (j + 1) -
          ((N + j : ℕ) : ℚ) * (daubechiesP N).coeff j := by
    rw [hsub, hXmul, Polynomial.coeff_derivative]
    push_cast
    ring
  have hRHS :
      (-Polynomial.C (((2 * N - 1) * Nat.choose (2 * N - 2) (N - 1) : ℕ) : ℚ) *
          Polynomial.X ^ (N - 1)).coeff j =
        if j = N - 1 then
          -(((2 * N - 1) * Nat.choose (2 * N - 2) (N - 1) : ℕ) : ℚ)
        else 0 := by
    rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
  rw [hLHS, hRHS, daubechiesP_coeff, daubechiesP_coeff]
  rcases lt_trichotomy j (N - 1) with hj_lt | rfl | hj_gt
  · have hj1 : j + 1 < N := by omega
    have hj : j < N := by omega
    have hne : j ≠ N - 1 := by omega
    simp only [hj1, hj, hne, ↓reduceIte]
    have hbin : (N + j) * Nat.choose (N - 1 + j) j =
        Nat.choose (N - 1 + (j + 1)) (j + 1) * (j + 1) := by
      have hba := Nat.add_one_mul_choose_eq (N - 1 + j) j
      rw [show N - 1 + j + 1 = N + j by omega] at hba
      rw [show N - 1 + (j + 1) = N + j by omega]
      exact hba
    have hbinQ : ((N + j : ℕ) : ℚ) * ((Nat.choose (N - 1 + j) j : ℕ) : ℚ) =
        ((j + 1 : ℕ) : ℚ) * ((Nat.choose (N - 1 + (j + 1)) (j + 1) : ℕ) : ℚ) := by
      exact_mod_cast hbin.trans (mul_comm _ _)
    linarith
  · have hj1 : ¬ (N - 1 + 1 < N) := by omega
    have hj : N - 1 < N := by omega
    simp only [hj1, hj, ↓reduceIte]
    rw [show N - 1 + (N - 1) = 2 * N - 2 by omega, show N + (N - 1) = 2 * N - 1 by omega]
    push_cast; ring
  · have hj1 : ¬ (j + 1 < N) := by omega
    have hj : ¬ (j < N) := by omega
    have hne : j ≠ N - 1 := by omega
    simp only [hj1, hj, hne, ↓reduceIte]
    ring

/-- Left Bézout summand `(1 - X)^N * P_N(X)` in `Polynomial ℚ`. -/
noncomputable def daubechiesBezoutLeft (N : ℕ) : Polynomial ℚ :=
  (1 - Polynomial.X) ^ N * daubechiesP N

/-- Full Daubechies Bézout polynomial `(1 - X)^N * P_N(X) + X^N * P_N(1 - X)` in `Polynomial ℚ`. -/
noncomputable def daubechiesBezout (N : ℕ) : Polynomial ℚ :=
  daubechiesBezoutLeft N + Polynomial.X ^ N * (daubechiesP N).comp (1 - Polynomial.X)

private lemma daubechiesBezoutLeft_comp_one_sub (N : ℕ) :
    (daubechiesBezoutLeft N).comp (1 - Polynomial.X) =
      Polynomial.X ^ N * (daubechiesP N).comp (1 - Polynomial.X) := by
  rw [daubechiesBezoutLeft, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp]
  have h1 : (1 - (1 - Polynomial.X) : Polynomial ℚ) = Polynomial.X := by ring
  rw [h1]

private lemma daubechiesBezoutLeft_derivative {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.derivative (daubechiesBezoutLeft N) =
      -Polynomial.C (((2 * N - 1) * Nat.choose (2 * N - 2) (N - 1) : ℕ) : ℚ) *
        ((1 - Polynomial.X) * Polynomial.X) ^ (N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [daubechiesBezoutLeft, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]
  simp only [Nat.add_sub_cancel, zero_sub]
  have hode := daubechiesP_ode_identity (N := m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hode
  calc
    ((m + 1 : ℕ) : Polynomial ℚ) * (1 - Polynomial.X) ^ m * (-1) * daubechiesP (m + 1) +
        (1 - Polynomial.X) ^ (m + 1) * Polynomial.derivative (daubechiesP (m + 1))
      = (1 - Polynomial.X) ^ m *
          ((1 - Polynomial.X) * Polynomial.derivative (daubechiesP (m + 1)) -
            Polynomial.C ((m + 1 : ℕ) : ℚ) * daubechiesP (m + 1)) := by
          rw [pow_succ', Polynomial.C_eq_natCast]; ring
    _ = (1 - Polynomial.X) ^ m *
          (-Polynomial.C (((2 * (m + 1) - 1) *
              Nat.choose (2 * (m + 1) - 2) m : ℕ) : ℚ) * Polynomial.X ^ m) := by
          rw [hode]
    _ = -Polynomial.C (((2 * (m + 1) - 1) *
            Nat.choose (2 * (m + 1) - 2) m : ℕ) : ℚ) *
          ((1 - Polynomial.X) * Polynomial.X) ^ m := by
          rw [mul_pow]; ring

/-- **Daubechies (1988) Bézout Polynomial Identity**: for every `N ≥ 1`,
`(1 - X)^N * daubechiesP N + X^N * (daubechiesP N).comp (1 - X) = 1` in `Polynomial ℚ`. -/
theorem daubechies_bezout_identity {N : ℕ} (hN : 1 ≤ N) :
    (1 - Polynomial.X) ^ N * daubechiesP N +
      Polynomial.X ^ N * (daubechiesP N).comp (1 - Polynomial.X) = 1 := by
  change daubechiesBezout N = 1
  have hcomp := daubechiesBezoutLeft_comp_one_sub N
  have hderiv_zero : Polynomial.derivative (daubechiesBezout N) = 0 := by
    rw [daubechiesBezout, ← hcomp, Polynomial.derivative_add, Polynomial.derivative_comp,
      daubechiesBezoutLeft_derivative hN, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub]
    simp only [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    have h1 : ((1 : Polynomial ℚ) - (1 - Polynomial.X)) = Polynomial.X := by ring
    rw [h1, mul_comm Polynomial.X (1 - Polynomial.X)]
    ring
  have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv_zero
  have heval0 := congrArg (Polynomial.eval (0 : ℚ)) hconst
  rw [Polynomial.eval_C] at heval0
  have hval0 : (daubechiesBezout N).eval 0 = 1 := by
    rw [daubechiesBezout, daubechiesBezoutLeft, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_zero, one_pow, one_mul, daubechiesP_eval_zero hN, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_mul, add_zero]
  rw [hconst, ← heval0, hval0, Polynomial.C_1]

/-- Explicit witness for `daubechiesP 1` and its Bézout identity (`N = 1`, Haar). -/
theorem daubechiesP_one_witness :
    daubechiesP 1 = 1 ∧
      (1 - Polynomial.X) ^ 1 * daubechiesP 1 +
        Polynomial.X ^ 1 * (daubechiesP 1).comp (1 - Polynomial.X) = 1 := by
  have hP : daubechiesP 1 = 1 := by simp [daubechiesP_def]
  exact ⟨hP, daubechies_bezout_identity (by omega)⟩

/-- Explicit witness for `daubechiesP 2` and its Bézout identity (`N = 2`, `D4`). -/
theorem daubechiesP_two_witness :
    daubechiesP 2 = 1 + 2 * Polynomial.X ∧
      (1 - Polynomial.X) ^ 2 * daubechiesP 2 +
        Polynomial.X ^ 2 * (daubechiesP 2).comp (1 - Polynomial.X) = 1 := by
  have hP : daubechiesP 2 = 1 + 2 * Polynomial.X := by
    simp [daubechiesP_def, Finset.sum_range_succ, Nat.choose]
  exact ⟨hP, daubechies_bezout_identity (by omega)⟩

/-- Explicit witness for `daubechiesP 3` and its Bézout identity (`N = 3`, `D6`). -/
theorem daubechiesP_three_witness :
    daubechiesP 3 = 1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 ∧
      (1 - Polynomial.X) ^ 3 * daubechiesP 3 +
        Polynomial.X ^ 3 * (daubechiesP 3).comp (1 - Polynomial.X) = 1 := by
  have hP : daubechiesP 3 = 1 + 3 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
    simp [daubechiesP_def, Finset.sum_range_succ, Nat.choose]
  exact ⟨hP, daubechies_bezout_identity (by omega)⟩

/-- Explicit witness for `daubechiesP 4` and its Bézout identity (`N = 4`, `D8`). -/
theorem daubechiesP_four_witness :
    daubechiesP 4 = 1 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 20 * Polynomial.X ^ 3 ∧
      (1 - Polynomial.X) ^ 4 * daubechiesP 4 +
        Polynomial.X ^ 4 * (daubechiesP 4).comp (1 - Polynomial.X) = 1 := by
  have hP : daubechiesP 4 = 1 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 20 * Polynomial.X ^ 3 := by
    simp [daubechiesP_def, Finset.sum_range_succ, Nat.choose]
  exact ⟨hP, daubechies_bezout_identity (by omega)⟩

/-- Explicit witness for `daubechiesP 5` and its Bézout identity (`N = 5`, `D10`). -/
theorem daubechiesP_five_witness :
    daubechiesP 5 =
        1 + 5 * Polynomial.X + 15 * Polynomial.X ^ 2 + 35 * Polynomial.X ^ 3 +
          70 * Polynomial.X ^ 4 ∧
      (1 - Polynomial.X) ^ 5 * daubechiesP 5 +
        Polynomial.X ^ 5 * (daubechiesP 5).comp (1 - Polynomial.X) = 1 := by
  have hP :
      daubechiesP 5 =
        1 + 5 * Polynomial.X + 15 * Polynomial.X ^ 2 + 35 * Polynomial.X ^ 3 +
          70 * Polynomial.X ^ 4 := by
    simp [daubechiesP_def, Finset.sum_range_succ, Nat.choose]
  exact ⟨hP, daubechies_bezout_identity (by omega)⟩

/-- Explicit witness for `daubechiesP 6` and its Bézout identity (`N = 6`, `D12`). -/
theorem daubechiesP_six_witness :
    daubechiesP 6 =
        1 + 6 * Polynomial.X + 21 * Polynomial.X ^ 2 + 56 * Polynomial.X ^ 3 +
          126 * Polynomial.X ^ 4 + 252 * Polynomial.X ^ 5 ∧
      (1 - Polynomial.X) ^ 6 * daubechiesP 6 +
        Polynomial.X ^ 6 * (daubechiesP 6).comp (1 - Polynomial.X) = 1 := by
  have hP :
      daubechiesP 6 =
        1 + 6 * Polynomial.X + 21 * Polynomial.X ^ 2 + 56 * Polynomial.X ^ 3 +
          126 * Polynomial.X ^ 4 + 252 * Polynomial.X ^ 5 := by
    simp [daubechiesP_def, Finset.sum_range_succ, Nat.choose]
  exact ⟨hP, daubechies_bezout_identity (by omega)⟩

/-- Continuous trigonometric Daubechies QMF squared-modulus symbol
`|M_0(ω)|^2 = cos^{2N}(ω / 2) * P_N(sin^2(ω / 2))`. -/
noncomputable def daubechiesTrigNormSq (N : ℕ) (ω : ℝ) : ℝ :=
  (Real.cos (ω / 2) ^ 2) ^ N *
    Polynomial.eval (Real.sin (ω / 2) ^ 2) ((daubechiesP N).map (algebraMap ℚ ℝ))

/-- Definitional unfolding of `daubechiesTrigNormSq`. -/
theorem daubechiesTrigNormSq_def (N : ℕ) (ω : ℝ) :
    daubechiesTrigNormSq N ω =
      (Real.cos (ω / 2) ^ 2) ^ N *
        Polynomial.eval (Real.sin (ω / 2) ^ 2) ((daubechiesP N).map (algebraMap ℚ ℝ)) := by
  rfl

/-- Explicit finite-sum expansion of `daubechiesTrigNormSq N ω`. -/
theorem daubechiesTrigNormSq_eq_sum (N : ℕ) (ω : ℝ) :
    daubechiesTrigNormSq N ω =
      (Real.cos (ω / 2) ^ 2) ^ N *
        ∑ k ∈ Finset.range N, ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (ω / 2) ^ 2) ^ k := by
  rw [daubechiesTrigNormSq_def, daubechiesP_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Evaluation of `daubechiesTrigNormSq` at the half-period shift `ω + π`:
`|M_0(ω + π)|^2 = sin^{2N}(ω / 2) * P_N(cos^2(ω / 2))`. -/
theorem daubechiesTrigNormSq_add_pi (N : ℕ) (ω : ℝ) :
    daubechiesTrigNormSq N (ω + Real.pi) =
      (Real.sin (ω / 2) ^ 2) ^ N *
        Polynomial.eval (Real.cos (ω / 2) ^ 2) ((daubechiesP N).map (algebraMap ℚ ℝ)) := by
  have hcos : Real.cos ((ω + Real.pi) / 2) = -Real.sin (ω / 2) := by
    rw [show (ω + Real.pi) / 2 = ω / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hsin : Real.sin ((ω + Real.pi) / 2) = Real.cos (ω / 2) := by
    rw [show (ω + Real.pi) / 2 = ω / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  rw [daubechiesTrigNormSq_def, hcos, hsin, neg_sq]

/-- **Continuous Trigonometric QMF Identity for Daubechies Wavelets**: for every `N ≥ 1` and
every `ω : ℝ`, `|M_0(ω)|^2 + |M_0(ω + π)|^2 = 1`. -/
theorem daubechiesTrigNormSq_qmf {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) :
    daubechiesTrigNormSq N ω + daubechiesTrigNormSq N (ω + Real.pi) = 1 := by
  rw [daubechiesTrigNormSq_def, daubechiesTrigNormSq_add_pi]
  set s : ℝ := Real.sin (ω / 2) ^ 2
  have hcs : Real.cos (ω / 2) ^ 2 = 1 - s := by
    have h1 := Real.sin_sq_add_cos_sq (ω / 2)
    linarith
  rw [hcs]
  have hbez := congrArg (fun p : Polynomial ℚ ↦ Polynomial.eval s (p.map (algebraMap ℚ ℝ)))
    (daubechies_bezout_identity hN)
  simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_comp, Polynomial.eval_comp] using hbez

/-- Nonnegativity of `daubechiesTrigNormSq N ω` for every `N : ℕ` and `ω : ℝ`. -/
theorem daubechiesTrigNormSq_nonneg (N : ℕ) (ω : ℝ) : 0 ≤ daubechiesTrigNormSq N ω := by
  rw [daubechiesTrigNormSq_def]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) N) (daubechiesP_eval_nonneg N (sq_nonneg _))

/-- Unit upper bound `daubechiesTrigNormSq N ω ≤ 1` for every `N ≥ 1` and `ω : ℝ`. -/
theorem daubechiesTrigNormSq_le_one {N : ℕ} (hN : 1 ≤ N) (ω : ℝ) :
    daubechiesTrigNormSq N ω ≤ 1 := by
  linarith [daubechiesTrigNormSq_qmf hN ω, daubechiesTrigNormSq_nonneg N (ω + Real.pi)]

/-- DC normalization: `|M_0(0)|^2 = 1` for every `N ≥ 1`. -/
theorem daubechiesTrigNormSq_zero {N : ℕ} (hN : 1 ≤ N) : daubechiesTrigNormSq N 0 = 1 := by
  rw [daubechiesTrigNormSq_eq_sum]
  simp only [zero_div, Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
    one_mul]
  rw [Finset.sum_eq_single 0]
  · simp [Nat.choose_zero_right]
  · intro k _ hk0
    simp [hk0]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (by omega)))

/-- `2π`-periodicity of `daubechiesTrigNormSq N`. -/
theorem daubechiesTrigNormSq_periodic (N : ℕ) :
    Function.Periodic (daubechiesTrigNormSq N) (2 * Real.pi) := by
  intro ω
  have hcos : Real.cos ((ω + 2 * Real.pi) / 2) = -Real.cos (ω / 2) := by
    rw [show (ω + 2 * Real.pi) / 2 = ω / 2 + Real.pi by ring, Real.cos_add_pi]
  have hsin : Real.sin ((ω + 2 * Real.pi) / 2) = -Real.sin (ω / 2) := by
    rw [show (ω + 2 * Real.pi) / 2 = ω / 2 + Real.pi by ring, Real.sin_add_pi]
  simp only [daubechiesTrigNormSq_def, hcos, hsin, neg_sq]

/-- Nyquist vanishing: `|M_0(π)|^2 = 0` for every `N ≥ 1`. -/
theorem daubechiesTrigNormSq_pi {N : ℕ} (hN : 1 ≤ N) : daubechiesTrigNormSq N Real.pi = 0 := by
  rw [daubechiesTrigNormSq_def, Real.cos_pi_div_two]
  simp [show N ≠ 0 by omega]

/-- Factorization of `daubechiesTrigNormSq N ω` around `ω = π` showing the `2N`-fold zero factor
`sin((ω - π) / 2)^{2N}`. -/
theorem daubechiesTrigNormSq_eq_sin_pow_two_mul (N : ℕ) (ω : ℝ) :
    daubechiesTrigNormSq N ω =
      Real.sin ((ω - Real.pi) / 2) ^ (2 * N) *
        Polynomial.eval (Real.sin (ω / 2) ^ 2) ((daubechiesP N).map (algebraMap ℚ ℝ)) := by
  have hsin : Real.sin ((ω - Real.pi) / 2) = -Real.cos (ω / 2) := by
    rw [show (ω - Real.pi) / 2 = -(Real.pi / 2 - ω / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  rw [daubechiesTrigNormSq_def, pow_mul, hsin, neg_sq]

/-- Smoothness (`C^∞`) of `daubechiesTrigNormSq N` on `ℝ`. -/
theorem contDiff_daubechiesTrigNormSq (N : ℕ) :
    ContDiff ℝ ⊤ (daubechiesTrigNormSq N) := by
  have hfn :
      daubechiesTrigNormSq N = fun ω : ℝ ↦
        (Real.cos (ω / 2) ^ 2) ^ N *
          ∑ k ∈ Finset.range N, ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (ω / 2) ^ 2) ^ k := by
    ext ω
    exact daubechiesTrigNormSq_eq_sum N ω
  rw [hfn]
  have hcos : ContDiff ℝ ⊤ (fun ω : ℝ ↦ (Real.cos (ω / 2) ^ 2) ^ N) :=
    ((Real.contDiff_cos.comp (contDiff_id.div_const 2)).pow 2).pow N
  have hsin : ContDiff ℝ ⊤ (fun ω : ℝ ↦ Real.sin (ω / 2) ^ 2) :=
    (Real.contDiff_sin.comp (contDiff_id.div_const 2)).pow 2
  have hsum : ∀ m : ℕ, ContDiff ℝ ⊤ (fun ω : ℝ ↦
      ∑ k ∈ Finset.range m, ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (ω / 2) ^ 2) ^ k) := by
    intro m
    induction m with
    | zero => simpa using contDiff_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (contDiff_const.mul (hsin.pow m))
  exact hcos.mul (hsum N)

/-- Exact nonvanishing order-`2N` limit at `ω = π`:
`daubechiesTrigNormSq N ω / (ω - π)^{2N} → (2⁻¹)^{2N} * C(2N - 1, N - 1)` as `ω → π` (`ω ≠ π`). -/
theorem tendsto_daubechiesTrigNormSq_div_pow_two_mul {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun ω : ℝ ↦ daubechiesTrigNormSq N ω / (ω - Real.pi) ^ (2 * N))
      (𝓝[≠] Real.pi)
      (𝓝 ((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ))) := by
  have hsinc :
      Tendsto (fun ω : ℝ ↦ Real.sinc ((ω - Real.pi) / 2)) (𝓝[≠] Real.pi) (𝓝 1) := by
    have hcont : ContinuousAt (fun ω : ℝ ↦ Real.sinc ((ω - Real.pi) / 2)) Real.pi :=
      Real.continuous_sinc.continuousAt.comp
        ((continuous_id.sub continuous_const).div_const 2).continuousAt
    have hval : Real.sinc ((Real.pi - Real.pi) / 2) = 1 := by simp
    exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpoly_lim :
      Tendsto
        (fun ω : ℝ ↦
          ∑ k ∈ Finset.range N, ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (ω / 2) ^ 2) ^ k)
        (𝓝[≠] Real.pi)
        (𝓝 ((Nat.choose (2 * N - 1) (N - 1) : ℕ) : ℝ)) := by
    have hcont : Continuous
        (fun ω : ℝ ↦
          ∑ k ∈ Finset.range N,
            ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (ω / 2) ^ 2) ^ k) :=
      continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2).pow k)
    have heval_pi :
        (∑ k ∈ Finset.range N,
            ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (Real.pi / 2) ^ 2) ^ k) =
          ((Nat.choose (2 * N - 1) (N - 1) : ℕ) : ℝ) := by
      rw [Real.sin_pi_div_two]
      simp only [one_pow, mul_one]
      norm_cast
      rw [sum_range_choose_add (N - 1) N hN, show N - 1 + N = 2 * N - 1 by omega]
    exact heval_pi ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmain :
      Tendsto
        (fun ω : ℝ ↦
          ((2⁻¹ : ℝ) * Real.sinc ((ω - Real.pi) / 2)) ^ (2 * N) *
            ∑ k ∈ Finset.range N,
              ((Nat.choose (N - 1 + k) k : ℕ) : ℝ) * (Real.sin (ω / 2) ^ 2) ^ k)
        (𝓝[≠] Real.pi)
        (𝓝 ((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ))) := by
    have ht := ((tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hsinc).pow (2 * N)
    rw [mul_one] at ht
    exact ht.mul hpoly_lim
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hne : (ω - Real.pi) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hω) two_ne_zero
  have hsin : Real.sin ((ω - Real.pi) / 2) = -Real.cos (ω / 2) := by
    rw [show (ω - Real.pi) / 2 = -(Real.pi / 2 - ω / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  rw [daubechiesTrigNormSq_eq_sum, Real.sinc_of_ne_zero hne]
  have hdiv : (2⁻¹ : ℝ) * (Real.sin ((ω - Real.pi) / 2) / ((ω - Real.pi) / 2)) =
      Real.sin ((ω - Real.pi) / 2) / (ω - Real.pi) := by field_simp
  rw [hdiv, div_pow, pow_mul, hsin, neg_sq, ← pow_mul, div_mul_eq_mul_div]

/-- Every quotient of order `k < 2 * N` vanishes at `ω = π`:
`daubechiesTrigNormSq N ω / (ω - π)^k → 0` as `ω → π` (`ω ≠ π`). -/
theorem tendsto_daubechiesTrigNormSq_div_pow_lt {N k : ℕ} (hN : 1 ≤ N) (hk : k < 2 * N) :
    Tendsto (fun ω : ℝ ↦ daubechiesTrigNormSq N ω / (ω - Real.pi) ^ k) (𝓝[≠] Real.pi) (𝓝 0) := by
  have hmul :
      Tendsto
        (fun ω : ℝ ↦
          (daubechiesTrigNormSq N ω / (ω - Real.pi) ^ (2 * N)) * (ω - Real.pi) ^ (2 * N - k))
        (𝓝[≠] Real.pi)
        (𝓝 (((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ)) * 0)) := by
    refine (tendsto_daubechiesTrigNormSq_div_pow_two_mul hN).mul ?_
    have hpow : ContinuousAt (fun ω : ℝ ↦ (ω - Real.pi) ^ (2 * N - k)) Real.pi :=
      ((continuous_id.sub continuous_const).pow (2 * N - k)).continuousAt
    have hval : (Real.pi - Real.pi) ^ (2 * N - k) = 0 := by
      rw [sub_self, zero_pow (by omega)]
    exact hval ▸ hpow.tendsto.mono_left nhdsWithin_le_nhds
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hne : ω - Real.pi ≠ 0 := sub_ne_zero.mpr hω
  have hsplit : (ω - Real.pi) ^ (2 * N) = (ω - Real.pi) ^ k * (ω - Real.pi) ^ (2 * N - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk.le]
  rw [hsplit]
  field_simp [hne]

private lemma iteratedDeriv_eq_zero_of_tendsto_div_pow_lt {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {x₀ : ℝ} {m : ℕ}
    (hlim : ∀ k : ℕ, k < m → Tendsto (fun x : ℝ ↦ f x / (x - x₀) ^ k) (𝓝[≠] x₀) (𝓝 0)) :
    ∀ k : ℕ, k < m → iteratedDeriv k f x₀ = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hlo := (taylor_isLittleO_univ (n := k) (hf.of_le le_top) (x₀ := x₀)).norm_norm
    rw [Asymptotics.isLittleO_iff_tendsto' ?_] at hlo
    · have hlo_norm :
          Tendsto
            (fun x : ℝ ↦ ‖(f x - taylorWithinEval f k Set.univ x₀ x) / (x - x₀) ^ k‖)
            (𝓝[≠] x₀) (𝓝 0) := by
        have h1 := hlo.mono_left (nhdsWithin_le_nhds (s := {x₀}ᶜ))
        simpa [norm_div] using h1
      have hlo' :
          Tendsto
            (fun x : ℝ ↦ (f x - taylorWithinEval f k Set.univ x₀ x) / (x - x₀) ^ k)
            (𝓝[≠] x₀) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hlo_norm
      have htay : ∀ x : ℝ,
          taylorWithinEval f k Set.univ x₀ x =
            (((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) * iteratedDeriv k f x₀) := by
        intro x
        rw [taylor_within_apply, Finset.sum_range_succ]
        have hzero :
            ∑ j ∈ Finset.range k,
              (((j.factorial : ℝ)⁻¹ * (x - x₀) ^ j) •
                iteratedDerivWithin j f Set.univ x₀) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [iteratedDerivWithin_univ, ih j hj (hj.trans hk), smul_zero]
        rw [hzero, zero_add, iteratedDerivWithin_univ, smul_eq_mul]
      have hdiff :
          Tendsto
            (fun x : ℝ ↦
              f x / (x - x₀) ^ k -
                (f x - taylorWithinEval f k Set.univ x₀ x) / (x - x₀) ^ k)
            (𝓝[≠] x₀) (𝓝 (0 - 0)) := (hlim k hk).sub hlo'
      rw [sub_zero] at hdiff
      have hconst :
          Tendsto (fun _ : ℝ ↦ (k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀) (𝓝[≠] x₀) (𝓝 0) := by
        refine hdiff.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
        rw [htay x]
        field_simp [hx0]
        ring
      have hne0 : (k.factorial : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      have heq := tendsto_const_nhds_iff.mp hconst
      exact (mul_eq_zero.mp heq).resolve_left hne0
    · refine Eventually.of_forall fun x hx ↦ ?_
      rw [norm_eq_zero] at hx
      by_cases hk0 : k = 0
      · subst hk0; simp at hx
      · have hsub : x - x₀ = 0 := eq_zero_of_pow_eq_zero hx
        have hxx : x = x₀ := sub_eq_zero.mp hsub
        subst hxx
        simp [taylorWithinEval_self]

/-- **Exact `2N`-order zero of `daubechiesTrigNormSq N` at `ω = π`**: all derivatives of order
`k < 2 * N` vanish at `ω = π`, while the `(2 * N)`-th derivative is strictly positive. -/
theorem daubechiesTrigNormSq_order_two_mul_zero_at_pi {N : ℕ} (hN : 1 ≤ N) :
    (∀ k : ℕ, k < 2 * N → iteratedDeriv k (daubechiesTrigNormSq N) Real.pi = 0) ∧
      iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi =
        ((2 * N).factorial : ℝ) *
          ((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ)) ∧
      iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi ≠ 0 := by
  have hsmooth := contDiff_daubechiesTrigNormSq N
  have hvan : ∀ k : ℕ, k < 2 * N → iteratedDeriv k (daubechiesTrigNormSq N) Real.pi = 0 :=
    iteratedDeriv_eq_zero_of_tendsto_div_pow_lt hsmooth
      (fun k hk ↦ tendsto_daubechiesTrigNormSq_div_pow_lt hN hk)
  have hlo := (taylor_isLittleO_univ (n := 2 * N) (hsmooth.of_le le_top) (x₀ := Real.pi)).norm_norm
  rw [Asymptotics.isLittleO_iff_tendsto' ?_] at hlo
  · have hlo_norm :
        Tendsto
          (fun ω : ℝ ↦
            ‖(daubechiesTrigNormSq N ω -
                taylorWithinEval (daubechiesTrigNormSq N) (2 * N) Set.univ Real.pi ω) /
              (ω - Real.pi) ^ (2 * N)‖)
          (𝓝[≠] Real.pi) (𝓝 0) := by
      have h1 := hlo.mono_left (nhdsWithin_le_nhds (s := {Real.pi}ᶜ))
      simpa [norm_div] using h1
    have hlo' :
        Tendsto
          (fun ω : ℝ ↦
            (daubechiesTrigNormSq N ω -
                taylorWithinEval (daubechiesTrigNormSq N) (2 * N) Set.univ Real.pi ω) /
              (ω - Real.pi) ^ (2 * N))
          (𝓝[≠] Real.pi) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hlo_norm
    have htay : ∀ ω : ℝ,
        taylorWithinEval (daubechiesTrigNormSq N) (2 * N) Set.univ Real.pi ω =
          (((2 * N).factorial : ℝ)⁻¹ * (ω - Real.pi) ^ (2 * N)) *
            iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi := by
      intro ω
      rw [taylor_within_apply, Finset.sum_range_succ]
      have hzero :
          ∑ j ∈ Finset.range (2 * N),
            (((j.factorial : ℝ)⁻¹ * (ω - Real.pi) ^ j) •
              iteratedDerivWithin j (daubechiesTrigNormSq N) Set.univ Real.pi) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [iteratedDerivWithin_univ, hvan j hj, smul_zero]
      rw [hzero, zero_add, iteratedDerivWithin_univ, smul_eq_mul]
    have hdiff :
        Tendsto
          (fun ω : ℝ ↦
            daubechiesTrigNormSq N ω / (ω - Real.pi) ^ (2 * N) -
              (daubechiesTrigNormSq N ω -
                  taylorWithinEval (daubechiesTrigNormSq N) (2 * N) Set.univ Real.pi ω) /
                (ω - Real.pi) ^ (2 * N))
          (𝓝[≠] Real.pi)
          (𝓝 (((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ)) - 0)) :=
      (tendsto_daubechiesTrigNormSq_div_pow_two_mul hN).sub hlo'
    rw [sub_zero] at hdiff
    have hconst :
        Tendsto
          (fun _ : ℝ ↦
            ((2 * N).factorial : ℝ)⁻¹ * iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi)
          (𝓝[≠] Real.pi)
          (𝓝 ((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ))) := by
      refine hdiff.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ω hω
      have hne : ω - Real.pi ≠ 0 := sub_ne_zero.mpr hω
      rw [htay ω]
      field_simp [hne]
      ring
    have heq := tendsto_const_nhds_iff.mp hconst
    have hval :
        iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi =
          ((2 * N).factorial : ℝ) *
            ((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ)) := by
      have hfac : ((2 * N).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * N))
      calc
        iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi
          = ((2 * N).factorial : ℝ) *
              (((2 * N).factorial : ℝ)⁻¹ *
                iteratedDeriv (2 * N) (daubechiesTrigNormSq N) Real.pi) := by
              field_simp [hfac]
        _ = ((2 * N).factorial : ℝ) *
              ((2⁻¹ : ℝ) ^ (2 * N) * (Nat.choose (2 * N - 1) (N - 1) : ℝ)) := by
              rw [heq]
    refine ⟨hvan, hval, ?_⟩
    rw [hval]
    have hch : 0 < Nat.choose (2 * N - 1) (N - 1) := Nat.choose_pos (by omega)
    positivity
  · refine Eventually.of_forall fun ω hω ↦ ?_
    rw [norm_eq_zero] at hω
    have hsub : ω - Real.pi = 0 := eq_zero_of_pow_eq_zero hω
    have hxx : ω = Real.pi := sub_eq_zero.mp hsub
    subst hxx
    simp [taylorWithinEval_self]

end DaubechiesBezout

/-! ### Section 2: Exact `ℚ(√3)` Field & Daubechies `D4` Filters & Vanishing Moments -/

section QSqrt3Field

/-- Exact quadratic number field `ℚ(√3)` represented as pairs `(re, im) : ℚ × ℚ` denoting
`re + im * √3`. -/
@[ext]
structure QSqrt3 where
  -- Rational part of `re + im * √3`.
  re : ℚ
  -- Coefficient of `√3` in `re + im * √3`.
  im : ℚ
  deriving DecidableEq, Repr

namespace QSqrt3

/-- Canonical embedding of `ℚ` into `QSqrt3`. -/
def ofRat (q : ℚ) : QSqrt3 := ⟨q, 0⟩

/-- The distinguished generator `√3 ∈ QSqrt3`. -/
def sqrt3 : QSqrt3 := ⟨0, 1⟩

/-- Zero element of `QSqrt3`. -/
instance : Zero QSqrt3 := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity of `QSqrt3`. -/
instance : One QSqrt3 := ⟨⟨1, 0⟩⟩

/-- Addition in `QSqrt3`. -/
instance : Add QSqrt3 := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩

/-- Negation in `QSqrt3`. -/
instance : Neg QSqrt3 := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩

/-- Subtraction in `QSqrt3`. -/
instance : Sub QSqrt3 := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩

/-- Multiplication in `QSqrt3`: `(a + b√3)(c + d√3) = (ac + 3bd) + (ad + bc)√3`. -/
instance : Mul QSqrt3 :=
  ⟨fun x y ↦ ⟨x.re * y.re + 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

/-- Field norm `N(a + b√3) = a^2 - 3 * b^2` in `ℚ`. -/
def normSq (x : QSqrt3) : ℚ := x.re ^ 2 - 3 * x.im ^ 2

/-- Rational part of `0 : QSqrt3`. -/
@[simp] theorem zero_re : (0 : QSqrt3).re = 0 := rfl

/-- Radical part of `0 : QSqrt3`. -/
@[simp] theorem zero_im : (0 : QSqrt3).im = 0 := rfl

/-- Rational part of `1 : QSqrt3`. -/
@[simp] theorem one_re : (1 : QSqrt3).re = 1 := rfl

/-- Radical part of `1 : QSqrt3`. -/
@[simp] theorem one_im : (1 : QSqrt3).im = 0 := rfl

/-- Rational part of `sqrt3`. -/
@[simp] theorem sqrt3_re : sqrt3.re = 0 := rfl

/-- Radical part of `sqrt3`. -/
@[simp] theorem sqrt3_im : sqrt3.im = 1 := rfl

/-- Rational part of `ofRat q`. -/
@[simp] theorem ofRat_re (q : ℚ) : (ofRat q).re = q := rfl

/-- Radical part of `ofRat q`. -/
@[simp] theorem ofRat_im (q : ℚ) : (ofRat q).im = 0 := rfl

/-- Rational part of addition in `QSqrt3`. -/
@[simp] theorem add_re (x y : QSqrt3) : (x + y).re = x.re + y.re := rfl

/-- Radical part of addition in `QSqrt3`. -/
@[simp] theorem add_im (x y : QSqrt3) : (x + y).im = x.im + y.im := rfl

/-- Rational part of negation in `QSqrt3`. -/
@[simp] theorem neg_re (x : QSqrt3) : (-x).re = -x.re := rfl

/-- Radical part of negation in `QSqrt3`. -/
@[simp] theorem neg_im (x : QSqrt3) : (-x).im = -x.im := rfl

/-- Rational part of subtraction in `QSqrt3`. -/
@[simp] theorem sub_re (x y : QSqrt3) : (x - y).re = x.re - y.re := rfl

/-- Radical part of subtraction in `QSqrt3`. -/
@[simp] theorem sub_im (x y : QSqrt3) : (x - y).im = x.im - y.im := rfl

/-- Rational part of multiplication in `QSqrt3`. -/
@[simp] theorem mul_re (x y : QSqrt3) : (x * y).re = x.re * y.re + 3 * x.im * y.im := rfl

/-- Radical part of multiplication in `QSqrt3`. -/
@[simp] theorem mul_im (x y : QSqrt3) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Natural number scalar multiplication on `QSqrt3`. -/
instance : SMul ℕ QSqrt3 := ⟨fun n x ↦ ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩⟩

/-- Integer scalar multiplication on `QSqrt3`. -/
instance : SMul ℤ QSqrt3 := ⟨fun n x ↦ ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩⟩

private lemma nsmul_re' (n : ℕ) (x : QSqrt3) : (n • x).re = (n : ℚ) * x.re := rfl
private lemma nsmul_im' (n : ℕ) (x : QSqrt3) : (n • x).im = (n : ℚ) * x.im := rfl
private lemma zsmul_re' (n : ℤ) (x : QSqrt3) : (n • x).re = (n : ℚ) * x.re := rfl
private lemma zsmul_im' (n : ℤ) (x : QSqrt3) : (n • x).im = (n : ℚ) * x.im := rfl

/-- Commutative ring structure on `QSqrt3`. -/
instance : CommRing QSqrt3 where
  add := (· + ·)
  add_assoc := fun x y z ↦ by ext <;> simp <;> ring
  zero := 0
  zero_add := fun x ↦ by ext <;> simp
  add_zero := fun x ↦ by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero := fun x ↦ by ext <;> simp [nsmul_re', nsmul_im']
  nsmul_succ := fun n x ↦ by
    ext
    · simp only [nsmul_re', add_re]; push_cast; ring
    · simp only [nsmul_im', add_im]; push_cast; ring
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := fun x y ↦ by ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' := fun x ↦ by ext <;> simp [zsmul_re', zsmul_im']
  zsmul_succ' := fun n x ↦ by
    ext
    · simp only [zsmul_re', add_re]; push_cast; ring
    · simp only [zsmul_im', add_im]; push_cast; ring
  zsmul_neg' := fun n x ↦ by
    ext
    · simp only [zsmul_re', neg_re]; push_cast; ring
    · simp only [zsmul_im', neg_im]; push_cast; ring
  neg_add_cancel := fun x ↦ by ext <;> simp
  add_comm := fun x y ↦ by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib := fun x y z ↦ by ext <;> simp <;> ring
  right_distrib := fun x y z ↦ by ext <;> simp <;> ring
  zero_mul := fun x ↦ by ext <;> simp
  mul_zero := fun x ↦ by ext <;> simp
  mul_assoc := fun x y z ↦ by ext <;> simp <;> ring
  one := 1
  one_mul := fun x ↦ by ext <;> simp
  mul_one := fun x ↦ by ext <;> simp
  natCast := fun n ↦ ⟨(n : ℚ), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ := fun n ↦ by
    ext
    · change ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1; push_cast; ring
    · change (0 : ℚ) = 0 + 0; ring
  intCast := fun n ↦ ⟨(n : ℚ), 0⟩
  intCast_ofNat := fun n ↦ by ext <;> rfl
  intCast_negSucc := fun n ↦ by
    ext
    · change ((Int.negSucc n : ℤ) : ℚ) = -((n + 1 : ℕ) : ℚ); push_cast; ring
    · change (0 : ℚ) = -0; ring
  mul_comm := fun x y ↦ by ext <;> simp <;> ring

/-- Rational part of a natural-number cast into `QSqrt3`. -/
@[simp] theorem natCast_re (n : ℕ) : ((n : QSqrt3)).re = (n : ℚ) := rfl

/-- Radical part of a natural-number cast into `QSqrt3`. -/
@[simp] theorem natCast_im (n : ℕ) : ((n : QSqrt3)).im = 0 := rfl

/-- Rational part of an integer cast into `QSqrt3`. -/
@[simp] theorem intCast_re (n : ℤ) : ((n : QSqrt3)).re = (n : ℚ) := rfl

/-- Radical part of an integer cast into `QSqrt3`. -/
@[simp] theorem intCast_im (n : ℤ) : ((n : QSqrt3)).im = 0 := rfl

/-- Fundamental algebraic relation `√3 ^ 2 = 3` in `QSqrt3`. -/
@[simp] theorem sqrt3_sq : sqrt3 ^ 2 = 3 := by
  rw [sq]
  have h3 : (3 : QSqrt3) = ⟨3, 0⟩ := by
    calc (3 : QSqrt3) = 1 + 1 + 1 := by ring
      _ = ⟨3, 0⟩ := by
        ext
        · simp; norm_num
        · simp
  rw [h3]
  ext
  · simp
  · simp

private lemma nat_sq_eq_three_mul_sq_zero {u v : ℕ} (h : u ^ 2 = 3 * v ^ 2) : u = 0 ∧ v = 0 := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    by_cases hu : u = 0
    · subst hu
      have hv : v ^ 2 = 0 := by omega
      exact ⟨rfl, eq_zero_of_pow_eq_zero hv⟩
    · have hp3 : Nat.Prime 3 := by decide
      have h3u2 : 3 ∣ u ^ 2 := ⟨v ^ 2, h⟩
      have h3u : 3 ∣ u := hp3.dvd_of_dvd_pow h3u2
      obtain ⟨u', rfl⟩ := h3u
      have h3v2 : 3 ∣ v ^ 2 := ⟨u' ^ 2, by nlinarith⟩
      have h3v : 3 ∣ v := hp3.dvd_of_dvd_pow h3v2
      obtain ⟨v', rfl⟩ := h3v
      have hlt : u' < 3 * u' := by omega
      have hsub : u' ^ 2 = 3 * v' ^ 2 := by nlinarith
      obtain ⟨hu', hv'⟩ := ih u' hlt hsub
      exact ⟨by omega, by omega⟩

/-- The field norm `x.re ^ 2 - 3 * x.im ^ 2` vanishes if and only if `x = 0`. -/
theorem normSq_eq_zero_iff (x : QSqrt3) : x.normSq = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : x.re ^ 2 = 3 * x.im ^ 2 := sub_eq_zero.mp h
    have hden : (x.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.re.den_nz
    have hden2 : (x.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.im.den_nz
    have hnum_eq :
        (x.re.num * (x.im.den : ℤ)) ^ 2 = 3 * (x.im.num * (x.re.den : ℤ)) ^ 2 := by
      have hq :
          ((x.re.num * (x.im.den : ℤ) : ℤ) : ℚ) ^ 2 =
            3 * ((x.im.num * (x.re.den : ℤ) : ℤ) : ℚ) ^ 2 := by
        have hre : x.re = (x.re.num : ℚ) / (x.re.den : ℚ) := (Rat.num_div_den x.re).symm
        have him : x.im = (x.im.num : ℚ) / (x.im.den : ℚ) := (Rat.num_div_den x.im).symm
        push_cast
        rw [hre, him] at hsq
        field_simp [hden, hden2] at hsq
        linarith
      exact_mod_cast hq
    have hnat :
        (x.re.num * (x.im.den : ℤ)).natAbs ^ 2 =
          3 * (x.im.num * (x.re.den : ℤ)).natAbs ^ 2 := by
      have hz :
          (((x.re.num * (x.im.den : ℤ)).natAbs : ℤ) ^ 2) =
            3 * (((x.im.num * (x.re.den : ℤ)).natAbs : ℤ) ^ 2) := by
        simp only [Int.natAbs_sq]
        exact hnum_eq
      exact_mod_cast hz
    obtain ⟨h1, h2⟩ := nat_sq_eq_three_mul_sq_zero hnat
    have hre0 : x.re = 0 := by
      have hmul : x.re.num * (x.im.den : ℤ) = 0 := Int.natAbs_eq_zero.mp h1
      have hnum0 : x.re.num = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (by exact_mod_cast x.im.den_nz)
      exact Rat.num_eq_zero.mp hnum0
    have him0 : x.im = 0 := by
      have hmul : x.im.num * (x.re.den : ℤ) = 0 := Int.natAbs_eq_zero.mp h2
      have hnum0 : x.im.num = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (by exact_mod_cast x.re.den_nz)
      exact Rat.num_eq_zero.mp hnum0
    ext <;> simp [hre0, him0]
  · rintro rfl
    simp [normSq]

/-- Multiplicative inverse in `QSqrt3`. -/
instance : Inv QSqrt3 :=
  ⟨fun x ↦ if x = 0 then 0 else ⟨x.re / x.normSq, -x.im / x.normSq⟩⟩

private lemma inv_re' (x : QSqrt3) :
    (x⁻¹).re = if x = 0 then 0 else x.re / x.normSq := by
  change (if x = 0 then (0 : QSqrt3) else ⟨x.re / x.normSq, -x.im / x.normSq⟩).re = _
  split_ifs <;> rfl

private lemma inv_im' (x : QSqrt3) :
    (x⁻¹).im = if x = 0 then 0 else -x.im / x.normSq := by
  change (if x = 0 then (0 : QSqrt3) else ⟨x.re / x.normSq, -x.im / x.normSq⟩).im = _
  split_ifs <;> rfl

/-- Field instance for `QSqrt3`. -/
instance : Field QSqrt3 where
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := fun x hx ↦ by
    have hnorm : x.normSq ≠ 0 := mt x.normSq_eq_zero_iff.mp hx
    dsimp [normSq] at hnorm
    ext
    · rw [mul_re, inv_re', inv_im']
      split_ifs
      · contradiction
      · dsimp [normSq]; field_simp [hnorm]; ring
    · rw [mul_im, inv_re', inv_im']
      split_ifs
      · contradiction
      · dsimp [normSq]; field_simp [hnorm]; ring
  inv_zero := by change (if (0 : QSqrt3) = 0 then 0 else _) = 0; simp
  nnqsmul := _
  qsmul := _
  ratCast := fun q ↦ ⟨q, 0⟩
  ratCast_def := fun q ↦ by
    have hden_ne : ((q.den : ℕ) : QSqrt3) ≠ 0 := by
      intro h
      have hre := congrArg QSqrt3.re h
      exact (Nat.cast_ne_zero.mpr q.den_nz) hre
    have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    change (⟨q, 0⟩ : QSqrt3) = (q.num : QSqrt3) * (((q.den : ℕ) : QSqrt3)⁻¹)
    ext
    · rw [mul_re, inv_re', inv_im']
      split_ifs
      · contradiction
      · simp only [normSq, natCast_re, natCast_im, intCast_re, intCast_im, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, neg_zero,
          zero_div, add_zero]
        field_simp [hden_q]
        exact Rat.mul_den_eq_num q
    · rw [mul_im, inv_re', inv_im']
      split_ifs <;> simp
  nnratCast := fun q ↦ ⟨(q : ℚ), 0⟩
  nnratCast_def := fun q ↦ by
    have hden_ne : ((q.den : ℕ) : QSqrt3) ≠ 0 := by
      intro h
      have hre := congrArg QSqrt3.re h
      exact (Nat.cast_ne_zero.mpr q.den_ne_zero) hre
    have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    change (⟨(q : ℚ), 0⟩ : QSqrt3) = (q.num : QSqrt3) * (((q.den : ℕ) : QSqrt3)⁻¹)
    ext
    · rw [mul_re, inv_re', inv_im']
      split_ifs
      · contradiction
      · simp only [normSq, natCast_re, natCast_im, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, sub_zero, neg_zero, zero_div, add_zero]
        field_simp [hden_q]
        have hm := Rat.mul_den_eq_num (q : ℚ)
        simpa only [NNRat.num_coe, NNRat.den_coe, Int.cast_natCast] using hm
    · rw [mul_im, inv_re', inv_im']
      split_ifs <;> simp

/-- Rational part of `2` in `QSqrt3`. -/
@[simp] theorem two_re : (2 : QSqrt3).re = 2 := rfl

/-- Radical part of `2` in `QSqrt3`. -/
@[simp] theorem two_im : (2 : QSqrt3).im = 0 := rfl

/-- Rational part of `3` in `QSqrt3`. -/
@[simp] theorem three_re : (3 : QSqrt3).re = 3 := rfl

/-- Radical part of `3` in `QSqrt3`. -/
@[simp] theorem three_im : (3 : QSqrt3).im = 0 := rfl

/-- Rational part of `4` in `QSqrt3`. -/
@[simp] theorem four_re : (4 : QSqrt3).re = 4 := rfl

/-- Radical part of `4` in `QSqrt3`. -/
@[simp] theorem four_im : (4 : QSqrt3).im = 0 := rfl

private lemma inv_four : (4 : QSqrt3)⁻¹ = ⟨1 / 4, 0⟩ := by
  have h4 : (4 : QSqrt3) ≠ 0 := by
    intro h
    have hre := congrArg QSqrt3.re h
    simp at hre
  (ext <;> simp [inv_re', inv_im', normSq, h4]); norm_num

/-- Rational part of a rational cast into `QSqrt3`. -/
@[simp] theorem ratCast_re (q : ℚ) : ((q : QSqrt3)).re = q := rfl

/-- Radical part of a rational cast into `QSqrt3`. -/
@[simp] theorem ratCast_im (q : ℚ) : ((q : QSqrt3)).im = 0 := rfl

/-- Canonical ring homomorphism `ℚ →+* QSqrt3`. -/
def ofRatHom : ℚ →+* QSqrt3 where
  toFun := fun q ↦ ⟨q, 0⟩
  map_one' := rfl
  map_mul' := fun a b ↦ by ext <;> simp
  map_zero' := rfl
  map_add' := fun a b ↦ by ext <;> simp

/-- Canonical ring homomorphism `ℚ(√3) →+* ℚ[X] / (X^2 - 3)`. -/
noncomputable def toPolyQuot :
    QSqrt3 →+*
      Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C 3} : Set (Polynomial ℚ)) where
  toFun x := Ideal.Quotient.mk _ (Polynomial.C x.re + Polynomial.C x.im * Polynomial.X)
  map_one' := by simp
  map_mul' x y := by
    rw [← map_mul, Ideal.Quotient.eq]
    have hX2 :
        Polynomial.X ^ 2 - Polynomial.C (3 : ℚ) ∈
          Ideal.span ({Polynomial.X ^ 2 - Polynomial.C 3} : Set (Polynomial ℚ)) :=
      Ideal.subset_span (Set.mem_singleton _)
    have hid :
        (Polynomial.C (x * y).re + Polynomial.C (x * y).im * Polynomial.X) -
          (Polynomial.C x.re + Polynomial.C x.im * Polynomial.X) *
            (Polynomial.C y.re + Polynomial.C y.im * Polynomial.X) =
          (-Polynomial.C (x.im * y.im)) * (Polynomial.X ^ 2 - Polynomial.C 3) := by
      simp only [mul_re, mul_im, map_add, map_mul, map_ofNat]
      ring
    rw [hid]
    exact Ideal.mul_mem_left _ _ hX2
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add]
    congr 1
    simp only [add_re, add_im, map_add]
    ring

/-- Canonical ring homomorphism `ℚ[X] / (X^2 - 3) →+* ℚ(√3)`. -/
noncomputable def ofPolyQuot :
    Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C 3} : Set (Polynomial ℚ)) →+* QSqrt3 :=
  Ideal.Quotient.lift _
    (Polynomial.eval₂RingHom ofRatHom sqrt3)
    (fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      change Polynomial.eval₂ ofRatHom sqrt3 ((Polynomial.X ^ 2 - Polynomial.C 3) * q) = 0
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sqrt3_sq]
      have h3 : ofRatHom 3 = (3 : QSqrt3) := by ext <;> rfl
      rw [h3, sub_self, zero_mul])

/-- Canonical ring isomorphism `QSqrt3 ≃+* Polynomial ℚ ⧸ Ideal.span {X^2 - 3}`. -/
noncomputable def equivPolyQuot :
    QSqrt3 ≃+*
      Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C 3} : Set (Polynomial ℚ)) where
  toFun := toPolyQuot
  invFun := ofPolyQuot
  left_inv x := by
    dsimp [toPolyQuot, ofPolyQuot]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    ext
    · simp [ofRatHom]
    · simp [ofRatHom]
  right_inv q := by
    have hcomp :
        toPolyQuot.comp (Polynomial.eval₂RingHom ofRatHom sqrt3) =
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2 - Polynomial.C 3} : Set (Polynomial ℚ))) := by
      refine Polynomial.ringHom_ext' ?_ ?_
      · ext a
        simp [toPolyQuot, ofRatHom]
      · simp [toPolyQuot]
    refine Quotient.inductionOn' q fun p ↦ ?_
    change toPolyQuot (ofPolyQuot (Ideal.Quotient.mk _ p)) = Ideal.Quotient.mk _ p
    dsimp [ofPolyQuot]
    exact RingHom.congr_fun hcomp p
  map_mul' := toPolyQuot.map_mul'
  map_add' := toPolyQuot.map_add'

/-- Canonical ring embedding `QSqrt3 →+* ℝ` sending `sqrt3 ↦ Real.sqrt 3`. -/
noncomputable def toReal : QSqrt3 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 3
  map_one' := by simp
  map_mul' x y := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [mul_re, mul_im, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    ring_nf
    rw [hsq3]
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_im, Rat.cast_add]
    ring

/-- Image of `QSqrt3.sqrt3` in `ℝ` is `Real.sqrt 3`. -/
@[simp] theorem toReal_sqrt3 : sqrt3.toReal = Real.sqrt 3 := by
  simp [toReal]

/-- Image of a rational cast `(q : QSqrt3)` in `ℝ` is `(q : ℝ)`. -/
@[simp] theorem toReal_ratCast (q : ℚ) : ((q : QSqrt3)).toReal = (q : ℝ) := by
  simp [toReal]

/-- Injectivity of `QSqrt3.toReal : QSqrt3 →+* ℝ`. -/
theorem toReal_injective : Function.Injective toReal :=
  RingHom.injective toReal

end QSqrt3

end QSqrt3Field

section DaubechiesD4

/-- `√2`-scaled Daubechies `D4` low-pass scaling taps in `ℚ(√3)`:
`((1 + √3)/4, (3 + √3)/4, (3 - √3)/4, (1 - √3)/4)`. -/
def d4ScalingTapsQ (m : Fin 4) : QSqrt3 :=
  match m with
  | 0 => (1 + QSqrt3.sqrt3) / 4
  | 1 => (3 + QSqrt3.sqrt3) / 4
  | 2 => (3 - QSqrt3.sqrt3) / 4
  | 3 => (1 - QSqrt3.sqrt3) / 4

/-- `√2`-scaled Daubechies `D4` high-pass wavelet taps in `ℚ(√3)`:
`((1 - √3)/4, -(3 - √3)/4, (3 + √3)/4, -(1 + √3)/4)`. -/
def d4WaveletTapsQ (m : Fin 4) : QSqrt3 :=
  match m with
  | 0 => (1 - QSqrt3.sqrt3) / 4
  | 1 => -(3 - QSqrt3.sqrt3) / 4
  | 2 => (3 + QSqrt3.sqrt3) / 4
  | 3 => -(1 + QSqrt3.sqrt3) / 4

/-- Exact QMF mirror relation `g_m = (-1)^m h_{3 - m}` in `QSqrt3`. -/
theorem d4WaveletTapsQ_eq_qmf (m : Fin 4) :
    d4WaveletTapsQ m = (-1 : QSqrt3) ^ m.1 * d4ScalingTapsQ ⟨3 - m.1, by omega⟩ := by
  fin_cases m <;> ext <;>
    simp [d4WaveletTapsQ, d4ScalingTapsQ, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num

/-- Normalization sum of `d4ScalingTapsQ` in `ℚ(√3)`: `∑ m, h_m = 2`. -/
theorem sum_d4ScalingTapsQ : ∑ m : Fin 4, d4ScalingTapsQ m = 2 := by
  rw [Fin.sum_univ_four]
  (ext <;> simp [d4ScalingTapsQ, div_eq_mul_inv, QSqrt3.inv_four]); norm_num

/-- Squared norm sum of `√2`-scaled `D4` scaling taps in `ℚ(√3)`: `∑ m, h_m^2 = 2`. -/
theorem sum_d4ScalingTapsQ_sq : ∑ m : Fin 4, d4ScalingTapsQ m ^ 2 = 2 := by
  rw [Fin.sum_univ_four]
  ext <;> simp [d4ScalingTapsQ, sq, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num

/-- Squared norm sum of `√2`-scaled `D4` wavelet taps in `ℚ(√3)`: `∑ m, g_m^2 = 2`. -/
theorem sum_d4WaveletTapsQ_sq : ∑ m : Fin 4, d4WaveletTapsQ m ^ 2 = 2 := by
  rw [Fin.sum_univ_four]
  ext <;> simp [d4WaveletTapsQ, sq, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num

/-- Two-shift orthogonality of `d4ScalingTapsQ` in `ℚ(√3)`: `h_0 h_2 + h_1 h_3 = 0`. -/
theorem d4ScalingTapsQ_shift_ortho :
    d4ScalingTapsQ 0 * d4ScalingTapsQ 2 + d4ScalingTapsQ 1 * d4ScalingTapsQ 3 = 0 := by
  ext <;> simp [d4ScalingTapsQ, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num

/-- Cross-orthogonality of `d4ScalingTapsQ` and `d4WaveletTapsQ` in `ℚ(√3)`: `∑ m, h_m g_m = 0`. -/
theorem d4Scaling_d4Wavelet_orthoQ :
    ∑ m : Fin 4, d4ScalingTapsQ m * d4WaveletTapsQ m = 0 := by
  rw [Fin.sum_univ_four]
  ext <;> simp [d4ScalingTapsQ, d4WaveletTapsQ, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num

/-- Zeroth vanishing moment of `d4WaveletTapsQ` in `ℚ(√3)`: `∑ m, g_m = 0`. -/
theorem d4WaveletTapsQ_moment_zero : ∑ m : Fin 4, d4WaveletTapsQ m = 0 := by
  rw [Fin.sum_univ_four]
  ext <;> simp [d4WaveletTapsQ, div_eq_mul_inv, QSqrt3.inv_four]

/-- First vanishing moment of `d4WaveletTapsQ` in `ℚ(√3)`: `∑ m, m * g_m = 0`. -/
theorem d4WaveletTapsQ_moment_one :
    ∑ m : Fin 4, (m.1 : QSqrt3) * d4WaveletTapsQ m = 0 := by
  rw [Fin.sum_univ_four]
  ext <;> simp [d4WaveletTapsQ, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num

/-- Exact nonzero second moment of the `√2`-scaled `D4` wavelet taps in `ℚ(√3)`:
`∑ m, m^2 * g_m = -√3` (and `≠ 0`). -/
theorem d4WaveletTapsQ_moment_two :
    ∑ m : Fin 4, (m.1 : QSqrt3) ^ 2 * d4WaveletTapsQ m = -QSqrt3.sqrt3 ∧
      ∑ m : Fin 4, (m.1 : QSqrt3) ^ 2 * d4WaveletTapsQ m ≠ 0 := by
  have hval : ∑ m : Fin 4, (m.1 : QSqrt3) ^ 2 * d4WaveletTapsQ m = -QSqrt3.sqrt3 := by
    rw [Fin.sum_univ_four]
    ext <;> simp [d4WaveletTapsQ, sq, div_eq_mul_inv, QSqrt3.inv_four] <;> norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h
  have h1 := congrArg QSqrt3.im h
  simp at h1

/-- `(1 / √2)`-normalized real Daubechies `D4` scaling filter taps `h_m / √2`. -/
noncomputable def d4LowReal (m : Fin 4) : ℝ :=
  (d4ScalingTapsQ m).toReal / Real.sqrt 2

/-- `(1 / √2)`-normalized real Daubechies `D4` wavelet filter taps `g_m / √2`. -/
noncomputable def d4HighReal (m : Fin 4) : ℝ :=
  (d4WaveletTapsQ m).toReal / Real.sqrt 2

/-- Real vanishing moments `0` and `1` (`= 0`) and exact nonzero second moment `-√3 / √2` for
`(1 / √2)`-normalized `d4HighReal`. -/
theorem d4HighReal_moments :
    ∑ m : Fin 4, d4HighReal m = 0 ∧
      ∑ m : Fin 4, (m.1 : ℝ) * d4HighReal m = 0 ∧
      ∑ m : Fin 4, (m.1 : ℝ) ^ 2 * d4HighReal m = -Real.sqrt 3 / Real.sqrt 2 ∧
      ∑ m : Fin 4, (m.1 : ℝ) ^ 2 * d4HighReal m ≠ 0 := by
  have h0 : ∑ m : Fin 4, d4HighReal m = 0 := by
    simp only [d4HighReal, ← Finset.sum_div, ← map_sum QSqrt3.toReal, d4WaveletTapsQ_moment_zero,
      map_zero, zero_div]
  have h1 : ∑ m : Fin 4, (m.1 : ℝ) * d4HighReal m = 0 := by
    have hm :
        (∑ m : Fin 4, (m.1 : ℝ) * (d4WaveletTapsQ m).toReal) =
          (∑ m : Fin 4, (m.1 : QSqrt3) * d4WaveletTapsQ m).toReal := by
      simp [map_sum, map_mul]
    calc
      ∑ m : Fin 4, (m.1 : ℝ) * d4HighReal m
        = (∑ m : Fin 4, (m.1 : ℝ) * (d4WaveletTapsQ m).toReal) / Real.sqrt 2 := by
            simp only [d4HighReal, mul_div_assoc', Finset.sum_div]
      _ = (∑ m : Fin 4, (m.1 : QSqrt3) * d4WaveletTapsQ m).toReal / Real.sqrt 2 := by rw [hm]
      _ = 0 := by rw [d4WaveletTapsQ_moment_one, map_zero, zero_div]
  have h2 : ∑ m : Fin 4, (m.1 : ℝ) ^ 2 * d4HighReal m = -Real.sqrt 3 / Real.sqrt 2 := by
    have hm :
        (∑ m : Fin 4, (m.1 : ℝ) ^ 2 * (d4WaveletTapsQ m).toReal) =
          (∑ m : Fin 4, (m.1 : QSqrt3) ^ 2 * d4WaveletTapsQ m).toReal := by
      simp [map_sum, map_mul, map_pow]
    calc
      ∑ m : Fin 4, (m.1 : ℝ) ^ 2 * d4HighReal m
        = (∑ m : Fin 4, (m.1 : ℝ) ^ 2 * (d4WaveletTapsQ m).toReal) / Real.sqrt 2 := by
            simp only [d4HighReal, mul_div_assoc', Finset.sum_div]
      _ = (∑ m : Fin 4, (m.1 : QSqrt3) ^ 2 * d4WaveletTapsQ m).toReal / Real.sqrt 2 := by rw [hm]
      _ = -Real.sqrt 3 / Real.sqrt 2 := by
            rw [d4WaveletTapsQ_moment_two.1, map_neg, QSqrt3.toReal_sqrt3]
  refine ⟨h0, h1, h2, ?_⟩
  rw [h2]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  exact div_ne_zero (neg_ne_zero.mpr hs3) hs2

/-- Continuous trigonometric frequency response of the Daubechies `D4` scaling filter:
`m_0(ω) = (1 / 2) ∑_{k=0}^3 h_k e^{-i k ω}` (`m_0(0) = 1`). -/
noncomputable def d4ScalingFilter (ω : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ∑ k : Fin 4, ((d4ScalingTapsQ k).toReal : ℂ) * Complex.exp (-((k.1 : ℕ) : ℂ) * (ω : ℂ) * Complex.I)

/-- Continuous trigonometric frequency response of the Daubechies `D4` wavelet filter:
`m_1(ω) = (1 / 2) ∑_{k=0}^3 g_k e^{-i k ω}`. -/
noncomputable def d4WaveletFilter (ω : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ∑ k : Fin 4, ((d4WaveletTapsQ k).toReal : ℂ) * Complex.exp (-((k.1 : ℕ) : ℂ) * (ω : ℂ) * Complex.I)

/-- `2π`-periodicity of `d4ScalingFilter`. -/
theorem d4ScalingFilter_periodic : Function.Periodic d4ScalingFilter (2 * Real.pi) := by
  intro ω
  simp only [d4ScalingFilter]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hexp :
      -(k.1 : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(k.1 : ℂ) * (ω : ℂ) * Complex.I + ((-k.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `2π`-periodicity of `d4WaveletFilter`. -/
theorem d4WaveletFilter_periodic : Function.Periodic d4WaveletFilter (2 * Real.pi) := by
  intro ω
  simp only [d4WaveletFilter]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hexp :
      -(k.1 : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(k.1 : ℂ) * (ω : ℂ) * Complex.I + ((-k.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- DC normalization of `d4ScalingFilter`: `d4ScalingFilter 0 = 1`. -/
theorem d4ScalingFilter_zero : d4ScalingFilter 0 = 1 := by
  simp only [d4ScalingFilter, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, ← map_sum QSqrt3.toReal, sum_d4ScalingTapsQ]
  have h2 : (2 : QSqrt3).toReal = 2 := by
    simp [QSqrt3.toReal]
  rw [h2]
  norm_num

private lemma d4ScalingTapsQ_toReal_values :
    (d4ScalingTapsQ 0).toReal = (1 + Real.sqrt 3) / 4 ∧
      (d4ScalingTapsQ 1).toReal = (3 + Real.sqrt 3) / 4 ∧
      (d4ScalingTapsQ 2).toReal = (3 - Real.sqrt 3) / 4 ∧
      (d4ScalingTapsQ 3).toReal = (1 - Real.sqrt 3) / 4 := by
  have h3 : (3 : QSqrt3).toReal = 3 := by simp [QSqrt3.toReal]
  have h4 : (4 : QSqrt3).toReal = 4 := by simp [QSqrt3.toReal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [d4ScalingTapsQ, map_div₀, map_add, map_sub, h3, h4]

/-- Exact polynomial-root factorization of `d4ScalingFilter`:
`m_0(ω) = ((1 + e^{-iω}) / 2)^2 * ((1 + √3) + (1 - √3) e^{-iω}) / 2`. -/
theorem d4ScalingFilter_factorization (ω : ℝ) :
    d4ScalingFilter ω =
      ((1 + Complex.exp (-(ω : ℂ) * Complex.I)) / 2) ^ 2 *
        ((((1 + Real.sqrt 3 : ℝ) : ℂ) +
            ((1 - Real.sqrt 3 : ℝ) : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I)) / 2) := by
  set z : ℂ := Complex.exp (-(ω : ℂ) * Complex.I)
  have hz2 : Complex.exp (-((2 : ℕ) : ℂ) * (ω : ℂ) * Complex.I) = z ^ 2 := by
    rw [show -((2 : ℕ) : ℂ) * (ω : ℂ) * Complex.I = ((2 : ℕ) : ℂ) * (-(ω : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul]
  have hz3 : Complex.exp (-((3 : ℕ) : ℂ) * (ω : ℂ) * Complex.I) = z ^ 3 := by
    rw [show -((3 : ℕ) : ℂ) * (ω : ℂ) * Complex.I = ((3 : ℕ) : ℂ) * (-(ω : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul]
  obtain ⟨h0, h1, h2, h3⟩ := d4ScalingTapsQ_toReal_values
  simp only [d4ScalingFilter, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [h0, h1, h2, h3]
  have hz1' : Complex.exp (-(ω : ℂ) * Complex.I) = z := rfl
  have hz2' : Complex.exp (-(2 * (ω : ℂ) * Complex.I)) = z ^ 2 := by
    simpa [neg_mul] using hz2
  have hz3' : Complex.exp (-(3 * (ω : ℂ) * Complex.I)) = z ^ 3 := by
    simpa [neg_mul] using hz3
  rw [show -((ω : ℂ) * Complex.I) = -(ω : ℂ) * Complex.I by ring, hz1', hz2', hz3']
  push_cast
  ring

/-- Nyquist double-zero property of `d4ScalingFilter`: `m_0(π) = 0`. -/
theorem d4ScalingFilter_pi : d4ScalingFilter Real.pi = 0 := by
  rw [d4ScalingFilter_factorization,
    show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- Exact trigonometric modulus-squared identity for `d4ScalingFilter`:
`‖d4ScalingFilter ω‖^2 = cos^4(ω/2) * (1 + 2 * sin^2(ω/2)) = daubechiesTrigNormSq 2 ω`. -/
theorem d4ScalingFilter_normSq (ω : ℝ) :
    ‖d4ScalingFilter ω‖ ^ 2 = (Real.cos (ω / 2) ^ 2) ^ 2 * (1 + 2 * Real.sin (ω / 2) ^ 2) ∧
      ‖d4ScalingFilter ω‖ ^ 2 = daubechiesTrigNormSq 2 ω := by
  have hcos_add : Real.cos ω = Real.cos (ω / 2) ^ 2 - Real.sin (ω / 2) ^ 2 := by
    simpa [add_halves, sq] using Real.cos_add (ω / 2) (ω / 2)
  have hsc_half : Real.sin (ω / 2) ^ 2 + Real.cos (ω / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ω / 2)
  have hcos_half : Real.cos (ω / 2) ^ 2 = (1 + Real.cos ω) / 2 := by linarith
  have hsin_half : Real.sin (ω / 2) ^ 2 = (1 - Real.cos ω) / 2 := by linarith
  have h1p :
      ‖1 + Complex.exp (-(ω : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.cos (ω / 2) ^ 2 := by
    have hre : (1 + Complex.exp (-(ω : ℂ) * Complex.I)).re = 1 + Real.cos ω := by
      rw [show -(ω : ℂ) * Complex.I = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him : (1 + Complex.exp (-(ω : ℂ) * Complex.I)).im = -Real.sin ω := by
      rw [show -(ω : ℂ) * Complex.I = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
    rw [hcos_half]
    nlinarith [hsc]
  have hfac2 :
      ‖(((1 + Real.sqrt 3 : ℝ) : ℂ) +
          ((1 - Real.sqrt 3 : ℝ) : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I)) / 2‖ ^ 2 =
        1 + 2 * Real.sin (ω / 2) ^ 2 := by
    have hre :
        (((1 + Real.sqrt 3 : ℝ) : ℂ) +
            ((1 - Real.sqrt 3 : ℝ) : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I)).re =
          (1 + Real.sqrt 3) + (1 - Real.sqrt 3) * Real.cos ω := by
      rw [show -(ω : ℂ) * Complex.I = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    have him :
        (((1 + Real.sqrt 3 : ℝ) : ℂ) +
            ((1 - Real.sqrt 3 : ℝ) : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I)).im =
          -(1 - Real.sqrt 3) * Real.sin ω := by
      rw [show -(ω : ℂ) * Complex.I = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    rw [norm_div, div_pow, Complex.norm_ofNat, Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnum_id :
        ((1 + Real.sqrt 3 + (1 - Real.sqrt 3) * Real.cos ω) *
            (1 + Real.sqrt 3 + (1 - Real.sqrt 3) * Real.cos ω) +
          -(1 - Real.sqrt 3) * Real.sin ω * (-(1 - Real.sqrt 3) * Real.sin ω)) =
          4 * (2 - Real.cos ω) := by
      calc
        ((1 + Real.sqrt 3 + (1 - Real.sqrt 3) * Real.cos ω) *
            (1 + Real.sqrt 3 + (1 - Real.sqrt 3) * Real.cos ω) +
          -(1 - Real.sqrt 3) * Real.sin ω * (-(1 - Real.sqrt 3) * Real.sin ω))
          = (1 + Real.sqrt 3) ^ 2 + 2 * (1 - Real.sqrt 3 ^ 2) * Real.cos ω +
              (1 - Real.sqrt 3) ^ 2 * (Real.cos ω ^ 2 + Real.sin ω ^ 2) := by ring
        _ = (1 + Real.sqrt 3) ^ 2 + 2 * (1 - Real.sqrt 3 ^ 2) * Real.cos ω +
              (1 - Real.sqrt 3) ^ 2 * 1 := by rw [hsc]
        _ = 2 * (1 + Real.sqrt 3 ^ 2) + 2 * (1 - Real.sqrt 3 ^ 2) * Real.cos ω := by ring
        _ = 4 * (2 - Real.cos ω) := by rw [hsq3]; ring
    rw [hnum_id, hsin_half]
    ring
  have hnorm_eq :
      ‖d4ScalingFilter ω‖ ^ 2 = (Real.cos (ω / 2) ^ 2) ^ 2 * (1 + 2 * Real.sin (ω / 2) ^ 2) := by
    rw [d4ScalingFilter_factorization, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm 2 2,
      pow_mul, norm_div, div_pow, Complex.norm_ofNat, h1p, hfac2]
    ring
  have htrig : daubechiesTrigNormSq 2 ω =
      (Real.cos (ω / 2) ^ 2) ^ 2 * (1 + 2 * Real.sin (ω / 2) ^ 2) := by
    rw [daubechiesTrigNormSq_def, daubechiesP_two_witness.1]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_ofNat]
  exact ⟨hnorm_eq, hnorm_eq.trans htrig.symm⟩

/-- QMF identity for the trigonometric Daubechies `D4` scaling filter:
`‖d4ScalingFilter ω‖^2 + ‖d4ScalingFilter (ω + π)‖^2 = 1` for all `ω : ℝ`. -/
theorem d4ScalingFilter_qmf (ω : ℝ) :
    ‖d4ScalingFilter ω‖ ^ 2 + ‖d4ScalingFilter (ω + Real.pi)‖ ^ 2 = 1 := by
  rw [(d4ScalingFilter_normSq ω).2, (d4ScalingFilter_normSq (ω + Real.pi)).2]
  exact daubechiesTrigNormSq_qmf (by omega) ω

/-- Mirror identity connecting `d4WaveletFilter` and `d4ScalingFilter`:
`d4WaveletFilter ω = -exp(-3 i ω) * star (d4ScalingFilter (ω + π))`. -/
theorem d4WaveletFilter_eq_mirror (ω : ℝ) :
    d4WaveletFilter ω =
      -Complex.exp (-(3 : ℂ) * (ω : ℂ) * Complex.I) * star (d4ScalingFilter (ω + Real.pi)) := by
  have hconj : ∀ t : ℝ, star (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp ((-(t : ℂ)) * Complex.I) := fun t ↦ by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have heq : ∀ j : Fin 4,
      ((d4WaveletTapsQ ⟨3 - j.1, by omega⟩).toReal : ℂ) *
          Complex.exp (-(((3 - j.1 : ℕ) : ℂ)) * (ω : ℂ) * Complex.I) =
        -Complex.exp (-(3 : ℂ) * (ω : ℂ) * Complex.I) *
          (((d4ScalingTapsQ j).toReal : ℂ) *
            star (Complex.exp (-((j.1 : ℕ) : ℂ) * ((ω + Real.pi : ℝ) : ℂ) * Complex.I))) := by
    intro j
    have hq := d4WaveletTapsQ_eq_qmf ⟨3 - j.1, by omega⟩
    have hidx : (⟨3 - (⟨3 - j.1, by omega⟩ : Fin 4).1, by omega⟩ : Fin 4) = j := by
      ext; dsimp; omega
    rw [hidx] at hq
    have hqr :
        (d4WaveletTapsQ ⟨3 - j.1, by omega⟩).toReal =
          (-1 : ℝ) ^ (3 - j.1) * (d4ScalingTapsQ j).toReal := by
      have hm := congrArg QSqrt3.toReal hq
      simpa using hm
    rw [hqr]
    have hstar :
        star (Complex.exp (-((j.1 : ℕ) : ℂ) * ((ω + Real.pi : ℝ) : ℂ) * Complex.I)) =
          ((-1 : ℂ) ^ j.1) * Complex.exp (((j.1 : ℕ) : ℂ) * (ω : ℂ) * Complex.I) := by
      have harg : -((j.1 : ℕ) : ℂ) * ((ω + Real.pi : ℝ) : ℂ) * Complex.I =
          ((-((j.1 : ℝ) * (ω + Real.pi)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, hconj]
      rw [show -(((-((j.1 : ℝ) * (ω + Real.pi)) : ℝ) : ℂ)) * Complex.I =
            ((j.1 : ℕ) : ℂ) * (ω : ℂ) * Complex.I +
              ((j.1 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      ring
    rw [hstar]
    have hsign : ((-1 : ℂ) ^ (3 - j.1)) = -((-1 : ℂ) ^ j.1) := by
      fin_cases j <;> norm_num
    have hexp_split :
        Complex.exp (-(((3 - j.1 : ℕ) : ℂ)) * (ω : ℂ) * Complex.I) =
          Complex.exp (-(3 : ℂ) * (ω : ℂ) * Complex.I) *
            Complex.exp (((j.1 : ℕ) : ℂ) * (ω : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hcast : ((3 - j.1 : ℕ) : ℂ) = 3 - (j.1 : ℂ) := by
        have hj : j.1 ≤ 3 := by omega
        exact_mod_cast (Int.ofNat_sub hj)
      rw [hcast]
      ring
    rw [hexp_split]
    push_cast
    rw [hsign]
    ring
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [star_div₀, star_one]
    norm_num
  have hsum_rev :
      ∑ k : Fin 4,
          ((d4WaveletTapsQ k).toReal : ℂ) *
            Complex.exp (-((k.1 : ℕ) : ℂ) * (ω : ℂ) * Complex.I) =
        ∑ j : Fin 4,
          ((d4WaveletTapsQ ⟨3 - j.1, by omega⟩).toReal : ℂ) *
            Complex.exp (-(((3 - j.1 : ℕ) : ℂ)) * (ω : ℂ) * Complex.I) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp
    ring
  simp only [d4WaveletFilter, d4ScalingFilter, star_mul', star_sum, hstar_half]
  rw [hsum_rev]
  simp_rw [heq]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [RCLike.star_def, Complex.conj_ofReal]
  ring

end DaubechiesD4

/-! ### Section 3: Mallat (1989) Continuous MRA Characterization & Battle–Lemarié Cubic Spline -/

section MallatMRA

/-- Unitary right-translation operator `(T_a f)(x) = f(x - a)` on `L²(ℝ, ℂ)`. -/
noncomputable def translateLp (a : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ (fun x : ℝ ↦ x - a) (measurePreserving_sub_right volume a)
  invFun := Lp.compMeasurePreserving (fun x : ℝ ↦ x - (-a)) (measurePreserving_sub_right volume (-a))
  left_inv f := by
    apply Lp.ext
    let fwd := Lp.compMeasurePreserving (fun x : ℝ ↦ x - a) (measurePreserving_sub_right volume a) f
    filter_upwards [Lp.coeFn_compMeasurePreserving fwd (measurePreserving_sub_right volume (-a)),
      (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a))] with x hx1 hx2
    change (Lp.compMeasurePreserving (fun x : ℝ ↦ x - (-a))
      (measurePreserving_sub_right volume (-a)) fwd) x = f x
    rw [hx1]
    simpa [fwd, Function.comp_apply, sub_neg_eq_add, add_sub_cancel_right] using hx2
  right_inv f := by
    apply Lp.ext
    let bwd := Lp.compMeasurePreserving (fun x : ℝ ↦ x - (-a))
      (measurePreserving_sub_right volume (-a)) f
    filter_upwards [Lp.coeFn_compMeasurePreserving bwd (measurePreserving_sub_right volume a),
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume (-a)))] with x hx1 hx2
    change (Lp.compMeasurePreserving (fun x : ℝ ↦ x - a)
      (measurePreserving_sub_right volume a) bwd) x = f x
    rw [hx1]
    simpa [bwd, Function.comp_apply, sub_neg_eq_add, sub_add_cancel] using hx2
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume a)

/-- Almost-everywhere evaluation formula for `translateLp a f`:
`(translateLp a f) x = f (x - a)` a.e. -/
theorem coeFn_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (translateLp a f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (x - a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)

/-- Additive law for `translateLp`: `translateLp a (translateLp b f) = translateLp (a + b) f`. -/
theorem translateLp_add (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp a (translateLp b f) = translateLp (a + b) f := by
  apply Lp.ext
  filter_upwards [coeFn_translateLp a (translateLp b f), coeFn_translateLp (a + b) f,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp b f)] with x h1 h2 h3
  rw [h1, h2]
  simpa [Function.comp_apply, sub_sub, add_comm a b] using h3

/-- Continuity of `translateLp a` on `Lp ℂ 2 volume`. -/
theorem continuous_translateLp (a : ℝ) : Continuous (translateLp a) :=
  (translateLp a).continuous

/-- Angular-frequency Fourier spectrum of `f ∈ L²(ℝ, ℂ)`, normalized so `∫ |φ̂(ω)|^2 dω = 2π ‖φ‖^2`:
`angSpectrum f ω = (Lp.fourierTransformₗᵢ ℝ ℂ f) (ω / (2 * π))`. -/
noncomputable def angSpectrum (f : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) : ℂ :=
  (Lp.fourierTransformₗᵢ ℝ ℂ f) (ω / (2 * Real.pi))

/-- Definitional unfolding of `angSpectrum`. -/
theorem angSpectrum_def (f : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    angSpectrum f ω = (Lp.fourierTransformₗᵢ ℝ ℂ f) (ω / (2 * Real.pi)) := rfl

private lemma fourier_translateLp_ae (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (translateLp a f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ := by
  have hbdd_mod : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun ξ : ℝ ↦ Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * g ξ) 2 volume := by
    intro g
    have hcont_exp :
        Continuous (fun ξ : ℝ ↦ Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    refine (Lp.memLp g).mono (hcont_exp.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, show -((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * a * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  let modFun : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun g ↦
    (hbdd_mod g).toLp
      (fun ξ : ℝ ↦ Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * g ξ)
  let modLin : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun := modFun
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(hbdd_mod (g₁ + g₂)).coeFn_toLp, (hbdd_mod g₁).coeFn_toLp,
          (hbdd_mod g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add (modFun g₁) (modFun g₂)] with ξ h1 h2 h3 h4 h5
        change modFun (g₁ + g₂) ξ = (modFun g₁ + modFun g₂) ξ
        rw [h1, h5, Pi.add_apply, h4, Pi.add_apply, h2, h3]
        ring
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(hbdd_mod (c • g)).coeFn_toLp, (hbdd_mod g).coeFn_toLp,
          Lp.coeFn_smul c g, Lp.coeFn_smul c (modFun g)] with ξ h1 h2 h3 h4
        change modFun (c • g) ξ = (c • modFun g) ξ
        rw [h1, h4, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h2]
        ring }
  let modOp : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    modLin.mkContinuous 1 fun g ↦ by
      change ‖modFun g‖ ≤ 1 * ‖g‖
      have hnorm_sq : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
          ‖h‖ ^ 2 = ∫ ξ : ℝ, RCLike.re ⟪h ξ, h ξ⟫_ℂ := fun h ↦ by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) h, L2.inner_def,
          integral_re (L2.integrable_inner (𝕜 := ℂ) h h)]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        hnorm_sq (modFun g), hnorm_sq g]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [(hbdd_mod g).coeFn_toLp] with ξ hξ
      rw [RCLike.re_to_complex, RCLike.re_to_complex, RCLike.inner_apply', RCLike.inner_apply']
      change ((starRingEnd ℂ) (modFun g ξ) * modFun g ξ).re = ((starRingEnd ℂ) (g ξ) * g ξ).re
      dsimp only [modFun]
      rw [hξ]
      have hnorm : ‖Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [show -((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I =
            ((-(2 * Real.pi * a * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have h1 := congrArg Complex.re
        (show star (Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * g ξ) *
            (Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * g ξ) =
            star (g ξ) * g ξ by
          rw [star_mul', RCLike.star_def,
            show (starRingEnd ℂ) (Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) *
                (starRingEnd ℂ) (g ξ) *
                (Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) * g ξ) =
              ((starRingEnd ℂ) (Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) *
                Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I)) *
                ((starRingEnd ℂ) (g ξ) * g ξ) by ring,
            Complex.conj_mul', hnorm, Complex.ofReal_one, one_pow, one_mul])
      simpa [RCLike.star_def] using h1
  have hcomp :
      Lp.fourierTransformₗᵢ ℝ ℂ (translateLp a f) =
        modOp (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
    refine DenseRange.induction_on
      (p := fun g ↦ Lp.fourierTransformₗᵢ ℝ ℂ (translateLp a g) =
        modOp (Lp.fourierTransformₗᵢ ℝ ℂ g))
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (continuous_translateLp a))
        (modOp.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)) fun ψ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    have htemp : (fun x : ℝ ↦ x - a).HasTemperateGrowth := by fun_prop
    have hanti : AntilipschitzWith 1 (fun x : ℝ ↦ x - a) :=
      (Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]).antilipschitzWith
    let ψ_tr : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ htemp hanti ψ
    have htr_eq : translateLp a (ψ.toLp 2 volume) = ψ_tr.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [coeFn_translateLp a (ψ.toLp 2 volume), ψ_tr.coeFn_toLp 2 volume,
        (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
          (ψ.coeFn_toLp 2 volume)] with x h1 h2 h3
      rw [h1, h2]
      simpa [ψ_tr, Function.comp_apply] using h3
    rw [htr_eq]
    change 𝓕 (ψ_tr.toLp 2 volume) = modOp (𝓕 (ψ.toLp 2 volume))
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 ψ_tr).coeFn_toLp 2 volume, (hbdd_mod ((𝓕 ψ).toLp 2 volume)).coeFn_toLp,
      (𝓕 ψ).coeFn_toLp 2 volume] with ξ h1 h2 h3
    rw [LinearMap.mkContinuous_apply]
    change ((𝓕 ψ_tr).toLp 2 volume) ξ = (modFun ((𝓕 ψ).toLp 2 volume)) ξ
    dsimp only [modFun]
    rw [h1, h2, h3]
    have hvf :
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
            (fun x : ℝ ↦ (ψ : ℝ → ℂ) (x + (-a))) ξ =
          Real.fourierChar (innerₗ ℝ (-a) ξ) •
            VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (ψ : ℝ → ℂ) ξ :=
      congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ ℝ) (ψ : ℝ → ℂ) (-a)) ξ
    change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
        (fun x : ℝ ↦ (ψ : ℝ → ℂ) (x - a)) ξ =
      Complex.exp (-((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) *
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (ψ : ℝ → ℂ) ξ
    simp_rw [sub_eq_add_neg]
    rw [hvf, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    simp only [innerₗ_apply_apply, RCLike.inner_apply, RCLike.conj_to_real]
    push_cast; ring
  rw [hcomp]
  exact (hbdd_mod (Lp.fourierTransformₗᵢ ℝ ℂ f)).coeFn_toLp

/-- Angular-frequency Fourier translation law:
`angSpectrum (translateLp a f) ω = exp (-i a ω) * angSpectrum f ω` almost everywhere on `ℝ`. -/
theorem angSpectrum_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angSpectrum (translateLp a f) =ᵐ[volume]
      fun ω : ℝ ↦ Complex.exp (-((a : ℂ) * (ω : ℂ) * Complex.I)) * angSpectrum f ω := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hq : Measure.QuasiMeasurePreserving (fun ω : ℝ ↦ ω / (2 * Real.pi)) volume volume := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpi)
  filter_upwards [hq.ae (fourier_translateLp_ae a f)] with ω hω
  simp only [angSpectrum_def]
  rw [hω]
  congr 2
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  push_cast
  field_simp [hpiC]

/-- Spectral periodization bracket of `f, g ∈ L²(ℝ, ℂ)` in angular frequency:
`[f, g]_ω = ∑' k : ℤ, conj (angSpectrum f (ω + 2πk)) * angSpectrum g (ω + 2πk)`. -/
noncomputable def spectralPeriodizationAng (f g : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) : ℂ :=
  ∑' k : ℤ, star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
    angSpectrum g (ω + 2 * Real.pi * (k : ℝ))

/-- Periodized squared-modulus spectrum in angular frequency:
`P_φ(ω) = ∑' k : ℤ, ‖angSpectrum φ (ω + 2πk)‖^2`. -/
noncomputable def spectralNormSqPeriodizationAng (φ : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) : ℝ :=
  ∑' k : ℤ, ‖angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2

/-- `2π`-periodicity of `spectralPeriodizationAng f g`. -/
theorem spectralPeriodizationAng_periodic (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Function.Periodic (spectralPeriodizationAng f g) (2 * Real.pi) := by
  intro ω
  simp only [spectralPeriodizationAng]
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp [Equiv.coe_addRight]
  have harg : ω + 2 * Real.pi + 2 * Real.pi * (((k + -1 : ℤ) : ℝ)) =
      ω + 2 * Real.pi * (k : ℝ) := by
    push_cast; ring
  rw [harg]

/-- Diagonal relation `spectralPeriodizationAng φ φ ω = (spectralNormSqPeriodizationAng φ ω : ℂ)`. -/
theorem spectralPeriodizationAng_self (φ : Lp ℂ 2 (volume : Measure ℝ)) (ω : ℝ) :
    spectralPeriodizationAng φ φ ω = (spectralNormSqPeriodizationAng φ ω : ℂ) := by
  simp only [spectralPeriodizationAng, spectralNormSqPeriodizationAng, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma integrable_angSpectrum_prod (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun ω : ℝ ↦ star (angSpectrum f ω) * angSpectrum g ω) volume := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfg := L2.integrable_inner (𝕜 := ℂ) (Lp.fourierTransformₗᵢ ℝ ℂ f)
    (Lp.fourierTransformₗᵢ ℝ ℂ g)
  have hcomp :
      Integrable (fun ω : ℝ ↦
        ⟪(Lp.fourierTransformₗᵢ ℝ ℂ f) ((2 * Real.pi)⁻¹ * ω),
          (Lp.fourierTransformₗᵢ ℝ ℂ g) ((2 * Real.pi)⁻¹ * ω)⟫_ℂ) volume :=
    hfg.comp_mul_left' (inv_ne_zero h2pi.ne')
  refine hcomp.congr (.of_forall fun ω ↦ ?_)
  simp only [angSpectrum_def, div_eq_inv_mul, RCLike.inner_apply', RCLike.star_def]

private lemma ae_eq_zero_of_forall_fourierCoeff_eq_zero_circle {T : ℝ} [hT : Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf : Integrable f AddCircle.haarAddCircle)
    (hcoeff : ∀ n : ℤ, fourierCoeff f n = 0) :
    f =ᵐ[AddCircle.haarAddCircle] 0 := by
  have hspan :
      ∀ g ∈ Submodule.span ℂ (Set.range (@fourier T)),
        ∫ t : AddCircle T, g t * f t ∂AddCircle.haarAddCircle = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨n, rfl⟩ := hmem
      simpa [fourierCoeff, smul_eq_mul] using hcoeff (-n)
    | zero => simp
    | add x y _ _ hx hy =>
      have hx_int : Integrable (fun t ↦ x t * f t) AddCircle.haarAddCircle :=
        hf.bdd_mul (c := ‖x‖) x.continuous.aestronglyMeasurable
          (ae_of_all _ fun t ↦ x.norm_coe_le_norm t)
      have hy_int : Integrable (fun t ↦ y t * f t) AddCircle.haarAddCircle :=
        hf.bdd_mul (c := ‖y‖) y.continuous.aestronglyMeasurable
          (ae_of_all _ fun t ↦ y.norm_coe_le_norm t)
      simpa [add_mul, integral_add hx_int hy_int] using congrArg₂ (· + ·) hx hy
    | smul c x _ hx =>
      have hmul : (fun t ↦ (c • x) t * f t) = fun t ↦ c * (x t * f t) := by
        ext t; simp [mul_assoc]
      rw [hmul, integral_const_mul, hx, mul_zero]
  let Λ : C(AddCircle T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ ∫ t : AddCircle T, g t * f t ∂AddCircle.haarAddCircle
      map_add' := fun g₁ g₂ ↦ by
        have h1 : Integrable (fun t ↦ g₁ t * f t) AddCircle.haarAddCircle :=
          hf.bdd_mul (c := ‖g₁‖) g₁.continuous.aestronglyMeasurable
            (ae_of_all _ fun t ↦ g₁.norm_coe_le_norm t)
        have h2 : Integrable (fun t ↦ g₂ t * f t) AddCircle.haarAddCircle :=
          hf.bdd_mul (c := ‖g₂‖) g₂.continuous.aestronglyMeasurable
            (ae_of_all _ fun t ↦ g₂.norm_coe_le_norm t)
        simpa [add_mul] using integral_add h1 h2
      map_smul' := fun c g ↦ by
        have hmul : (fun t ↦ (c • g) t * f t) = fun t ↦ c * (g t * f t) := by
          ext t; simp [mul_assoc]
        rw [hmul, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hcont_fn : Continuous Λ := by
    refine AddMonoidHomClass.continuous_of_bound Λ
      (∫ t : AddCircle T, ‖f t‖ ∂AddCircle.haarAddCircle) fun g ↦ ?_
    calc
      ‖Λ g‖ = ‖∫ t : AddCircle T, g t * f t ∂AddCircle.haarAddCircle‖ := rfl
      _ ≤ ∫ t : AddCircle T, ‖g t * f t‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
      _ ≤ ∫ t : AddCircle T, ‖g‖ * ‖f t‖ ∂AddCircle.haarAddCircle := by
          refine integral_mono ?_ (hf.norm.const_mul ‖g‖) fun t ↦ ?_
          · exact (hf.bdd_mul (c := ‖g‖) g.continuous.aestronglyMeasurable
              (ae_of_all _ fun t ↦ g.norm_coe_le_norm t)).norm
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)
      _ = (∫ t : AddCircle T, ‖f t‖ ∂AddCircle.haarAddCircle) * ‖g‖ := by
          rw [integral_const_mul, mul_comm]
  have hall_cont :
      ∀ g : C(AddCircle T, ℂ), ∫ t : AddCircle T, g t * f t ∂AddCircle.haarAddCircle = 0 := by
    intro g
    have hclosed : IsClosed {h : C(AddCircle T, ℂ) | Λ h = 0} :=
      isClosed_eq hcont_fn continuous_const
    have hsub : (Set.univ : Set C(AddCircle T, ℂ)) ⊆
        {h : C(AddCircle T, ℂ) | Λ h = 0} := by
      have htop := congrArg (SetLike.coe : Submodule ℂ C(AddCircle T, ℂ) → Set C(AddCircle T, ℂ))
        (span_fourier_closure_eq_top (T := T))
      rw [Submodule.topologicalClosure_coe, Submodule.top_coe] at htop
      rw [← htop]
      exact hclosed.closure_subset_iff.mpr fun h hh ↦ hspan h hh
    exact hsub (Set.mem_univ g)
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs ↦ ?_
  by_cases hs_ne : s.Nonempty
  · let g : ℕ → C(AddCircle T, ℂ) := fun n ↦
      ⟨fun t ↦ (max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) : ℝ),
        Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.sub (continuous_const.mul
            (Metric.continuous_infDist_pt s))))⟩
    have hbound : ∀ n : ℕ, ∀ t : AddCircle T, ‖(g n t : ℂ) * f t‖ ≤ ‖f t‖ := by
      intro n t
      rw [norm_mul]
      have hg_nn : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) := le_max_left _ _
      have hg_le : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) ≤ 1 := by
        refine max_le zero_le_one ?_
        have hdist : 0 ≤ (n : ℝ) * Metric.infDist t s :=
          mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg
        linarith
      have hng : ‖g n t‖ ≤ 1 := by
        change ‖((max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg hg_nn]
        exact hg_le
      exact mul_le_of_le_one_left (norm_nonneg _) hng
    have htend :
        ∀ t : AddCircle T,
          Tendsto (fun n : ℕ ↦ (g n t : ℂ) * f t) atTop (𝓝 (s.indicator f t)) := by
      intro t
      by_cases ht : t ∈ s
      · have hdist : Metric.infDist t s = 0 := Metric.infDist_zero_of_mem ht
        simp only [g, ContinuousMap.coe_mk, hdist, mul_zero, sub_zero, max_eq_right zero_le_one,
          Complex.ofReal_one, one_mul, Set.indicator_of_mem ht]
        exact tendsto_const_nhds
      · have hpos : 0 < Metric.infDist t s := (hs.notMem_iff_infDist_pos hs_ne).mp ht
        rw [Set.indicator_of_notMem ht]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist t s)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have h1 : 1 < (n : ℝ) * Metric.infDist t s := by
          have hlt : 1 / Metric.infDist t s < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
          exact (div_lt_iff₀ hpos).mp hlt
        have hmax : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) = 0 :=
          max_eq_left (by linarith)
        simp [g, hmax]
    have hlim := tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun n ↦ (hf.bdd_mul (c := 1) ((g n).continuous.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          have hg_nn : 0 ≤ max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) := le_max_left _ _
          have hg_le : max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) ≤ 1 :=
            max_le zero_le_one (by
              linarith [mul_nonneg (Nat.cast_nonneg n) (Metric.infDist_nonneg (x := t) (s := s))])
          change ‖((max (0 : ℝ) (1 - (n : ℝ) * Metric.infDist t s) : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg hg_nn]
          exact hg_le)).aestronglyMeasurable)
      hf.norm (fun n ↦ ae_of_all _ (hbound n)) (ae_of_all _ htend)
    have hzero_seq : ∀ n : ℕ, ∫ t : AddCircle T, (g n t : ℂ) * f t ∂AddCircle.haarAddCircle = 0 :=
      fun n ↦ hall_cont (g n)
    simp_rw [hzero_seq] at hlim
    rw [← integral_indicator hs.measurableSet]
    exact (tendsto_const_nhds_iff.mp hlim).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hs_ne, Measure.restrict_empty, integral_zero_measure]

private lemma iUnion_Ioc_two_pi :
    (⋃ k : ℤ, Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) = Set.univ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
  refine ⟨⌈x / (2 * Real.pi)⌉ - 1, ?_, ?_⟩
  · push_cast
    exact (lt_div_iff₀' h2pi).mp (by linarith [Int.ceil_lt_add_one (x / (2 * Real.pi))])
  · push_cast
    rw [sub_add_cancel]
    exact (div_le_iff₀' h2pi).mp (Int.le_ceil (x / (2 * Real.pi)))

private lemma pairwiseDisjoint_Ioc_two_pi :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1))) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : (j : ℝ) < (k : ℝ) + 1 := by nlinarith
  have h2 : (k : ℝ) < (j : ℝ) + 1 := by nlinarith
  have h1' : j < k + 1 := by exact_mod_cast h1
  have h2' : k < j + 1 := by exact_mod_cast h2
  omega

private lemma preimage_add_two_pi_Ioc (k : ℤ) :
    (fun ω : ℝ ↦ ω + 2 * Real.pi * (k : ℝ)) ⁻¹'
        Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)) =
      Set.Ioc 0 (2 * Real.pi) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma setIntegral_Ioc_two_pi_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℤ) :
    ∫ x in Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)), f x ∂volume =
      ∫ ω in Set.Ioc 0 (2 * Real.pi), f (ω + 2 * Real.pi * (k : ℝ)) ∂volume := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
  have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb f, preimage_add_two_pi_Ioc]

private lemma integrableOn_Ioc_two_pi_shift {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Integrable f volume) (k : ℤ) :
    IntegrableOn (fun ω : ℝ ↦ f (ω + 2 * Real.pi * (k : ℝ))) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
  have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
  rw [← preimage_add_two_pi_Ioc k]
  exact (hmp.integrableOn_comp_preimage hemb).mpr hf.integrableOn

private lemma integral_periodize_two_pi_Ioc {h : ℝ → ℂ} (hh : Integrable h volume) :
    ∫ ω in Set.Ioc 0 (2 * Real.pi), ∑' k : ℤ, h (ω + 2 * Real.pi * (k : ℝ)) = ∫ ω : ℝ, h ω := by
  have hsum_norm :
      Summable (fun k : ℤ ↦ ∫ ω in Set.Ioc 0 (2 * Real.pi), ‖h (ω + 2 * Real.pi * (k : ℝ))‖) := by
    have hs := (hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi
      (by rw [iUnion_Ioc_two_pi]; exact hh.norm.integrableOn)).summable
    exact hs.congr fun k ↦ setIntegral_Ioc_two_pi_shift (fun x ↦ ‖h x‖) k
  rw [← integral_tsum_of_summable_integral_norm
    (fun k ↦ integrableOn_Ioc_two_pi_shift hh k) hsum_norm]
  simp_rw [← setIntegral_Ioc_two_pi_shift h]
  rw [← integral_iUnion (fun _ : ℤ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi
    (by rw [iUnion_Ioc_two_pi]; exact hh.integrableOn), iUnion_Ioc_two_pi, setIntegral_univ]

private lemma ae_of_ae_restrict_Ioc_two_pi {P : ℝ → Prop}
    (hper : ∀ (ω : ℝ) (m : ℤ), P (ω + 2 * Real.pi * (m : ℝ)) ↔ P ω)
    (hI : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), P ω) :
    ∀ᵐ ω ∂volume, P ω := by
  rw [ae_iff] at hI ⊢
  have hsub : {ω : ℝ | ¬ P ω} =
      ⋃ m : ℤ, ({ω : ℝ | ¬ P ω} ∩
        Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) := by
    rw [← Set.inter_iUnion, iUnion_Ioc_two_pi, Set.inter_univ]
  rw [hsub]
  refine measure_iUnion_null fun m ↦ ?_
  have hpre : (fun ω : ℝ ↦ ω + 2 * Real.pi * (m : ℝ)) ⁻¹'
      ({ω : ℝ | ¬ P ω} ∩ Set.Ioc (2 * Real.pi * (m : ℝ)) (2 * Real.pi * ((m : ℝ) + 1))) =
      {ω : ℝ | ¬ P ω} ∩ Set.Ioc 0 (2 * Real.pi) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨hn, h1, h2⟩
      exact ⟨fun h ↦ hn ((hper ω m).mpr h), by linarith, by linarith⟩
    · rintro ⟨hn, h1, h2⟩
      exact ⟨fun h ↦ hn ((hper ω m).mp h), by linarith, by linarith⟩
  rw [← measure_preimage_add_right (volume : Measure ℝ) (2 * Real.pi * (m : ℝ)), hpre,
    ← Measure.restrict_apply' measurableSet_Ioc]
  exact hI

private lemma inner_translateLp_eq_angIntegral (f g : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    ⟪translateLp (n : ℝ) f, g⟫_ℂ =
      (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ, Complex.exp (((n : ℝ) * ω : ℝ) * Complex.I) *
          (star (angSpectrum f ω) * angSpectrum g ω) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Lp.inner_fourier_eq (E := ℝ) (F := ℂ), L2.inner_def]
  have hI :
      (∫ ξ : ℝ, ⟪(𝓕 (translateLp (n : ℝ) f)) ξ, (𝓕 g) ξ⟫_ℂ) =
        ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
          (star ((Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) * (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [fourier_translateLp_ae (n : ℝ) f] with ξ hξ
    rw [RCLike.inner_apply']
    change (starRingEnd ℂ) ((Lp.fourierTransformₗᵢ ℝ ℂ (translateLp (n : ℝ) f)) ξ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ = _
    rw [hξ, map_mul, ← Complex.exp_conj]
    have hconj :
        (starRingEnd ℂ) (-((2 * Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      ring
    rw [hconj, RCLike.star_def, mul_assoc]
  rw [hI]
  have hsub := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
      (star ((Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) * (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ))
    (2 * Real.pi)⁻¹
  have hinv : |(2 * Real.pi)⁻¹⁻¹| = 2 * Real.pi := by rw [inv_inv, abs_of_pos h2pi]
  rw [hinv, Complex.real_smul] at hsub
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  calc
    ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
        (star ((Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) * (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ)
      = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) * ∫ ξ : ℝ,
            Complex.exp (((2 * Real.pi * (n : ℝ) * ξ : ℝ) : ℂ) * Complex.I) *
              (star ((Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) * (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ)) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h2pi.ne', Complex.ofReal_one,
            one_mul]
    _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (((n : ℝ) * ω : ℝ) * Complex.I) *
            (star (angSpectrum f ω) * angSpectrum g ω) := by
          congr 1
          rw [← hsub]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          simp only [angSpectrum_def, div_eq_inv_mul]
          have hexp : Complex.exp (((2 * Real.pi * (n : ℝ) * ((2 * Real.pi)⁻¹ * ω) : ℝ) : ℂ) *
              Complex.I) = Complex.exp (((n : ℝ) * ω : ℝ) * Complex.I) := by
            congr 1; push_cast; field_simp [hpiC]
          rw [hexp]

private lemma integrableOn_spectralPeriodizationAng_Ioc (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (spectralPeriodizationAng f g) (Set.Ioc 0 (2 * Real.pi)) volume := by
  have hh := integrable_angSpectrum_prod f g
  have hlt :
      ∫⁻ ω in Set.Ioc 0 (2 * Real.pi),
          ∑' k : ℤ, ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
            angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume ≠ ⊤ := by
    have hae : ∀ k : ℤ, AEMeasurable
        (fun ω ↦ ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
          angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ₑ)
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k ↦
      ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving
        ).restrict).aemeasurable.enorm
    rw [lintegral_tsum hae]
    have hmp : ∀ k : ℤ,
        ∫⁻ ω in Set.Ioc 0 (2 * Real.pi),
            ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
              angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume =
          ∫⁻ x in Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)),
            ‖star (angSpectrum f x) * angSpectrum g x‖ₑ ∂volume := fun k ↦ by
      have hm := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
      have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
      rw [← hm.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖star (angSpectrum f x) * angSpectrum g x‖ₑ),
        preimage_add_two_pi_Ioc]
    simp_rw [hmp]
    rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi,
      iUnion_Ioc_two_pi, setLIntegral_univ]
    exact (hasFiniteIntegral_iff_enorm.mp hh.2).ne
  have hsum_norm :
      ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
        Summable (fun k : ℤ ↦ ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
          angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖) := by
    have hae : ∀ k : ℤ, AEMeasurable
        (fun ω ↦ ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
          angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ₑ)
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k ↦
      ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving
        ).restrict).aemeasurable.enorm
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hlt] with ω hω
    exact tsum_enorm_ne_top_iff_summable_norm.mp hω.ne
  have hmeas : AEStronglyMeasurable (spectralPeriodizationAng f g)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (N : ℕ) (ω : ℝ) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
          angSpectrum g (ω + 2 * Real.pi * (k : ℝ)))
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (integrableOn_Ioc_two_pi_shift hh k).aestronglyMeasurable) ?_
    filter_upwards [hsum_norm] with ω hω
    refine hω.of_norm.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦
      ⟨s.sup Int.natAbs, fun N hN k hk ↦ ?_⟩)
    have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    ∫⁻ ω in Set.Ioc 0 (2 * Real.pi), ‖spectralPeriodizationAng f g ω‖ₑ ∂volume
      ≤ ∫⁻ ω in Set.Ioc 0 (2 * Real.pi),
          ∑' k : ℤ, ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
            angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsum_norm] with ω hω
          have hle : ‖spectralPeriodizationAng f g ω‖ ≤
              ∑' k : ℤ, ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
                angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ := norm_tsum_le_tsum_norm hω
          have htsum_eq :
              ENNReal.ofReal (∑' k : ℤ, ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
                  angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖) =
                ∑' k : ℤ, ‖star (angSpectrum f (ω + 2 * Real.pi * (k : ℝ))) *
                  angSpectrum g (ω + 2 * Real.pi * (k : ℝ))‖ₑ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω]
            exact tsum_congr fun k ↦ ofReal_norm _
          rw [← ofReal_norm, ← htsum_eq]
          exact ENNReal.ofReal_le_ofReal hle
    _ < ⊤ := lt_top_iff_ne_top.mpr hlt

private lemma fourierCoeffOn_spectralPeriodizationAng (f g : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) (spectralPeriodizationAng f g) n =
      ⟪translateLp ((-n : ℤ) : ℝ) f, g⟫_ℂ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  have hmul :
      Integrable (fun ω : ℝ ↦
        Complex.exp ((((-n : ℤ) : ℝ) * ω : ℝ) * Complex.I) *
          (star (angSpectrum f ω) * angSpectrum g ω)) volume := by
    refine (integrable_angSpectrum_prod f g).norm.mono'
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).aestronglyMeasurable.mul
        (integrable_angSpectrum_prod f g).aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hfold := integral_periodize_two_pi_Ioc hmul
  have hexp_per : ∀ ω : ℝ, ∀ k : ℤ,
      Complex.exp ((((-n : ℤ) : ℝ) * (ω + 2 * Real.pi * (k : ℝ)) : ℝ) * Complex.I) =
        Complex.exp ((((-n : ℤ) : ℝ) * ω : ℝ) * Complex.I) := fun ω k ↦ by
    rw [show ((((-n : ℤ) : ℝ) * (ω + 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((((-n : ℤ) : ℝ) * ω : ℝ) : ℂ) * Complex.I +
          (((-n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le h2pi.le,
    inner_translateLp_eq_angIntegral, ← hfold, one_div, Complex.real_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun ω _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply, spectralPeriodizationAng, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [hexp_per ω k]
  congr 2
  push_cast
  field_simp [hpiC]

/-- **Mallat (1989) `L²(ℝ, ℂ)` Orthonormal-Translates Criterion**: the integer translates
`n ↦ translateLp (n : ℝ) φ` form an orthonormal system in `L²(ℝ, ℂ)` if and only if
`∑' k : ℤ, ‖angSpectrum φ (ω + 2πk)‖^2 = 1` almost everywhere on `ℝ`. -/
theorem orthonormal_translateLp_iff_spectralPeriodization (φ : Lp ℂ 2 (volume : Measure ℝ)) :
    Orthonormal ℂ (fun n : ℤ ↦ translateLp (n : ℝ) φ) ↔
      ∀ᵐ ω ∂volume, spectralNormSqPeriodizationAng φ ω = 1 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  let F : ℝ → ℂ := fun ω ↦ spectralPeriodizationAng φ φ ω - 1
  have hF_per : Function.Periodic F (2 * Real.pi) := fun ω ↦ by
    simp only [F, spectralPeriodizationAng_periodic φ φ ω]
  have hF_int : IntegrableOn F (Set.Ioc 0 (2 * Real.pi)) volume :=
    (integrableOn_spectralPeriodizationAng_Ioc φ φ).sub
      (integrableOn_const (hs := by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_top))
  have hF_coeff : ∀ k : ℤ,
      fourierCoeffOn h2pi F k = ⟪translateLp ((-k : ℤ) : ℝ) φ, φ⟫_ℂ - if k = 0 then 1 else 0 := by
    intro k
    have hdiff :
        fourierCoeffOn h2pi F k =
          fourierCoeffOn h2pi (spectralPeriodizationAng φ φ) k -
            fourierCoeffOn h2pi (fun _ : ℝ ↦ (1 : ℂ)) k := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
        sub_zero, intervalIntegral.integral_of_le h2pi.le,
        intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_of_le h2pi.le,
        ← smul_sub]
      congr 1
      have h1 : IntegrableOn
          (fun (ω : ℝ) ↦
            fourier (-k) (ω : AddCircle (2 * Real.pi)) • spectralPeriodizationAng φ φ ω)
          (Set.Ioc 0 (2 * Real.pi)) volume := by
        refine (integrableOn_spectralPeriodizationAng_Ioc φ φ).norm.mono'
          (((fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)).aestronglyMeasurable.smul
            (integrableOn_spectralPeriodizationAng_Ioc φ φ).aestronglyMeasurable)
          (.of_forall fun (ω : ℝ) ↦ by rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul])
      have h2 : IntegrableOn
          (fun (ω : ℝ) ↦ fourier (-k) (ω : AddCircle (2 * Real.pi)) • (1 : ℂ))
          (Set.Ioc 0 (2 * Real.pi)) volume :=
        (((fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)).smul
          continuous_const).integrableOn_Ioc
      simp_rw [F, smul_sub]
      exact integral_sub h1 h2
    have hc1 : fourierCoeffOn h2pi (fun _ : ℝ ↦ (1 : ℂ)) k = if k = 0 then 1 else 0 := by
      have hfe := fourierCoeff_eq_intervalIntegral
        (T := 2 * Real.pi) (fourier 0 : C(AddCircle (2 * Real.pi), ℂ)) k 0
      rw [fourierCoeff_fourier, Pi.single_apply, zero_add] at hfe
      have hco := fourierCoeffOn_eq_integral (fun _ : ℝ ↦ (1 : ℂ)) k h2pi
      rw [sub_zero] at hco
      have hcongr :
          (∫ x in (0 : ℝ)..2 * Real.pi,
              fourier (-k) (x : AddCircle (2 * Real.pi)) •
                (fourier 0 (x : AddCircle (2 * Real.pi)))) =
            ∫ x in (0 : ℝ)..2 * Real.pi,
              fourier (-k) (x : AddCircle (2 * Real.pi)) • (1 : ℂ) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp
      rw [hcongr, ← hco] at hfe
      rw [← hfe]
    rw [hdiff, fourierCoeffOn_spectralPeriodizationAng, hc1]
  constructor
  · intro horth
    rw [orthonormal_iff_ite] at horth
    have hF_zero_coeffs : ∀ k : ℤ, fourierCoeffOn h2pi F k = 0 := by
      intro k
      rw [hF_coeff]
      have hk := horth (-k) 0
      rw [Int.cast_zero] at hk
      have hz : translateLp (0 : ℝ) φ = φ := by
        apply Lp.ext
        filter_upwards [coeFn_translateLp 0 φ] with x hx
        simp [hx]
      rw [hz] at hk
      rw [hk]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0]
    have hlift_int : Integrable (AddCircle.liftIoc (2 * Real.pi) 0 F) AddCircle.haarAddCircle := by
      have hF1 : MemLp F 1 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
        rw [zero_add, memLp_one_iff_integrable]
        exact hF_int
      exact memLp_one_iff_integrable.mp hF1.memLp_liftIoc.haarAddCircle
    have hlift_zero := ae_eq_zero_of_forall_fourierCoeff_eq_zero_circle hlift_int fun k ↦ by
      rw [fourierCoeff_liftIoc_eq]
      convert hF_zero_coeffs k
      rw [zero_add]
    have hlift_vol :
        AddCircle.liftIoc (2 * Real.pi) 0 F =ᵐ[(volume : Measure (AddCircle (2 * Real.pi)))] 0 := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      have hnull : AddCircle.haarAddCircle {a | ¬AddCircle.liftIoc (2 * Real.pi) 0 F a = 0} = 0 :=
        ae_iff.mp hlift_zero
      change ∀ᵐ x ∂(ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle),
        AddCircle.liftIoc (2 * Real.pi) 0 F x = 0
      rw [ae_iff, Measure.smul_apply, smul_eq_mul, hnull, mul_zero]
    have hIoc_zero : ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), F ω = 0 := by
      have hmk := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).quasiMeasurePreserving
      have hcomp := hmk.ae_eq_comp hlift_vol
      rw [zero_add] at hcomp
      filter_upwards [hcomp, ae_restrict_mem measurableSet_Ioc] with ω hω hmem
      simpa [Function.comp_apply, AddCircle.liftIoc_zero_coe_apply hmem] using hω
    have hF_ae := ae_of_ae_restrict_Ioc_two_pi (P := fun ω ↦ F ω = 0)
      (fun ω m ↦ by
        have hp := hF_per.int_mul m ω
        rw [mul_comm (m : ℝ) (2 * Real.pi)] at hp
        rw [hp]) hIoc_zero
    filter_upwards [hF_ae] with ω hω
    have h1 : (spectralNormSqPeriodizationAng φ ω : ℂ) = 1 := by
      simpa [F, spectralPeriodizationAng_self] using sub_eq_zero.mp hω
    exact Complex.ofReal_injective (by simpa using h1)
  · intro hae
    rw [orthonormal_iff_ite]
    intro n m
    have hinner :
        ⟪translateLp (n : ℝ) φ, translateLp (m : ℝ) φ⟫_ℂ =
          ⟪translateLp (((n - m : ℤ) : ℝ)) φ, φ⟫_ℂ := by
      have hn : translateLp (n : ℝ) φ =
          translateLp (m : ℝ) (translateLp (((n - m : ℤ) : ℝ)) φ) := by
        rw [translateLp_add, show (m : ℝ) + ((n - m : ℤ) : ℝ) = (n : ℝ) by push_cast; ring]
      rw [hn, (translateLp (m : ℝ)).inner_map_map]
    rw [hinner]
    have hzero_coeff : fourierCoeffOn h2pi F (-(n - m)) = 0 := by
      rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le h2pi.le]
      have hz : ∫ ω in Set.Ioc 0 (2 * Real.pi),
          fourier (-(-(n - m))) (ω : AddCircle (2 * Real.pi)) • F ω = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae hae] with ω hω
        simp [F, spectralPeriodizationAng_self, hω]
      rw [hz, smul_zero]
    rw [hF_coeff, neg_neg] at hzero_coeff
    have hsub0 := sub_eq_zero.mp hzero_coeff
    by_cases hnm : n = m
    · subst hnm
      simp only [sub_self, neg_zero, ↓reduceIte] at hsub0 ⊢
      exact hsub0
    · have hne : -(n - m) ≠ 0 := by omega
      simp only [hne, hnm, ↓reduceIte] at hsub0 ⊢
      exact hsub0

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun r ↦ 2 * r) (fun r ↦ 2 * r + 1)
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((k - 1) / 2)
  left_inv x := by
    rcases x with r | r <;> dsimp
    · simp
    · simp
  right_inv k := by
    dsimp
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

private lemma intEvenOddEquiv_inl (r : ℤ) : intEvenOddEquiv (Sum.inl r) = 2 * r := rfl

private lemma intEvenOddEquiv_inr (r : ℤ) : intEvenOddEquiv (Sum.inr r) = 2 * r + 1 := rfl

private lemma tsum_int_even_odd {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' r : ℤ, f (2 * r)) + ∑' r : ℤ, f (2 * r + 1) := by
  have h1' : Summable (fun r : ℤ ↦ f (2 * r)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℤ))
  have h2' : Summable (fun r : ℤ ↦ f (2 * r + 1)) :=
    hf.comp_injective ((add_left_injective (1 : ℤ)).comp (mul_right_injective₀ (two_ne_zero' ℤ)))
  have h1 : Summable (fun r : ℤ ↦ f (intEvenOddEquiv (Sum.inl r))) := by
    simp only [intEvenOddEquiv_inl]
    exact h1'
  have h2 : Summable (fun r : ℤ ↦ f (intEvenOddEquiv (Sum.inr r))) := by
    simp only [intEvenOddEquiv_inr]
    exact h2'
  calc
    ∑' k : ℤ, f k = ∑' i : ℤ ⊕ ℤ, f (intEvenOddEquiv i) := (intEvenOddEquiv.tsum_eq f).symm
    _ = (∑' r : ℤ, f (intEvenOddEquiv (Sum.inl r))) +
          ∑' r : ℤ, f (intEvenOddEquiv (Sum.inr r)) :=
        Summable.tsum_sum (f := fun i ↦ f (intEvenOddEquiv i)) h1 h2
    _ = (∑' r : ℤ, f (2 * r)) + ∑' r : ℤ, f (2 * r + 1) := by
        simp only [intEvenOddEquiv_inl, intEvenOddEquiv_inr]

/-- **Mallat (1989) Pointwise Frequency-Domain QMF Theorem**: if `φHat : ℝ → ℂ` and `2π`-periodic
`m₀ : ℝ → ℂ` satisfy the two-scale refinement equation `φHat(2ξ) = m₀(ξ) φHat(ξ)` and the
partition-of-unity / orthonormal-translates criterion `∑' k : ℤ, ‖φHat(ξ + 2πk)‖^2 = 1`, then
`‖m₀(ω)‖^2 + ‖m₀(ω + π)‖^2 = 1`. -/
theorem mallat_qmf_of_refinement_pointwise {φHat m₀ : ℝ → ℂ}
    (hm₀ : Function.Periodic m₀ (2 * Real.pi))
    (href : ∀ ξ : ℝ, φHat (2 * ξ) = m₀ ξ * φHat ξ)
    {ω : ℝ}
    (hsum2 : Summable (fun k : ℤ ↦ ‖φHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2))
    (hpu2 : ∑' k : ℤ, ‖φHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1)
    (hpu0 : ∑' k : ℤ, ‖φHat (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1)
    (hpuPi : ∑' k : ℤ, ‖φHat (ω + Real.pi + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1) :
    ‖m₀ ω‖ ^ 2 + ‖m₀ (ω + Real.pi)‖ ^ 2 = 1 := by
  have hsplit := tsum_int_even_odd hsum2
  have heven_val :
      (∑' r : ℤ, ‖φHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))‖ ^ 2) = ‖m₀ ω‖ ^ 2 := by
    have hterm : ∀ r : ℤ,
        ‖φHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))‖ ^ 2 =
          ‖m₀ ω‖ ^ 2 * ‖φHat (ω + 2 * Real.pi * (r : ℝ))‖ ^ 2 := fun r ↦ by
      have harg : 2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ) =
          2 * (ω + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
      have hper : m₀ (ω + 2 * Real.pi * (r : ℝ)) = m₀ ω := by
        simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₀.int_mul r ω
      rw [harg, href, hper, norm_mul, mul_pow]
    simp_rw [hterm, tsum_mul_left, hpu0, mul_one]
  have hodd_val :
      (∑' r : ℤ, ‖φHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))‖ ^ 2) =
        ‖m₀ (ω + Real.pi)‖ ^ 2 := by
    have hterm : ∀ r : ℤ,
        ‖φHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))‖ ^ 2 =
          ‖m₀ (ω + Real.pi)‖ ^ 2 * ‖φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))‖ ^ 2 := fun r ↦ by
      have harg : 2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ) =
          2 * (ω + Real.pi + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
      have hper : m₀ (ω + Real.pi + 2 * Real.pi * (r : ℝ)) = m₀ (ω + Real.pi) := by
        simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₀.int_mul r (ω + Real.pi)
      rw [harg, href, hper, norm_mul, mul_pow]
    simp_rw [hterm, tsum_mul_left, hpuPi, mul_one]
  rw [hsplit, heven_val, hodd_val] at hpu2
  exact hpu2

/-- **Mallat (1989) Almost-Everywhere Frequency-Domain QMF Theorem**: if `m₀` is `2π`-periodic,
`φHat(2ω) = m₀(ω) φHat(ω)` a.e., and `∑' k : ℤ, ‖φHat(ω + 2πk)‖^2 = 1` a.e. (with a.e.
summability), then `‖m₀(ω)‖^2 + ‖m₀(ω + π)‖^2 = 1` almost everywhere on `ℝ`. -/
theorem mallat_qmf_of_refinement_ae {φHat m₀ : ℝ → ℂ}
    (hm₀ : Function.Periodic m₀ (2 * Real.pi))
    (href : ∀ᵐ ω ∂volume, φHat (2 * ω) = m₀ ω * φHat ω)
    (hsum : ∀ᵐ ω ∂volume, Summable (fun k : ℤ ↦ ‖φHat (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2))
    (hpu : ∀ᵐ ω ∂volume, ∑' k : ℤ, ‖φHat (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1) :
    ∀ᵐ ω ∂volume, ‖m₀ ω‖ ^ 2 + ‖m₀ (ω + Real.pi)‖ ^ 2 = 1 := by
  have h2 : ∀ᵐ ω ∂volume, Summable (fun k : ℤ ↦ ‖φHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero).ae hsum
  have hpu2 : ∀ᵐ ω ∂volume, ∑' k : ℤ, ‖φHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1 :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) two_ne_zero).ae hpu
  have hpuPi : ∀ᵐ ω ∂volume, ∑' k : ℤ, ‖φHat (ω + Real.pi + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1 :=
    (measurePreserving_add_right volume Real.pi).quasiMeasurePreserving.ae hpu
  have href_all : ∀ᵐ ω ∂volume, ∀ r : ℤ,
      φHat (2 * (ω + 2 * Real.pi * (r : ℝ))) = m₀ ω * φHat (ω + 2 * Real.pi * (r : ℝ)) := by
    refine ae_all_iff.mpr fun r ↦ ?_
    filter_upwards [(measurePreserving_add_right volume
      (2 * Real.pi * (r : ℝ))).quasiMeasurePreserving.ae href] with ω hω
    have hper : m₀ (ω + 2 * Real.pi * (r : ℝ)) = m₀ ω := by
      simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₀.int_mul r ω
    simpa [hper] using hω
  have href_pi_all : ∀ᵐ ω ∂volume, ∀ r : ℤ,
      φHat (2 * (ω + Real.pi + 2 * Real.pi * (r : ℝ))) =
        m₀ (ω + Real.pi) * φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ)) := by
    refine ae_all_iff.mpr fun r ↦ ?_
    filter_upwards [(measurePreserving_add_right volume
      (Real.pi + 2 * Real.pi * (r : ℝ))).quasiMeasurePreserving.ae href] with ω hω
    have hper : m₀ (ω + (Real.pi + 2 * Real.pi * (r : ℝ))) = m₀ (ω + Real.pi) := by
      rw [← add_assoc]
      simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₀.int_mul r (ω + Real.pi)
    simpa [add_assoc, hper] using hω
  filter_upwards [h2, hpu2, hpu, hpuPi, href_all, href_pi_all] with ω hsum2 h2pu h0pu hPipu he ho
  have hsplit := tsum_int_even_odd hsum2
  have heven_val :
      (∑' r : ℤ, ‖φHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))‖ ^ 2) = ‖m₀ ω‖ ^ 2 := by
    have hterm : ∀ r : ℤ,
        ‖φHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))‖ ^ 2 =
          ‖m₀ ω‖ ^ 2 * ‖φHat (ω + 2 * Real.pi * (r : ℝ))‖ ^ 2 := fun r ↦ by
      have harg : 2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ) =
          2 * (ω + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
      rw [harg, he r, norm_mul, mul_pow]
    simp_rw [hterm, tsum_mul_left, h0pu, mul_one]
  have hodd_val :
      (∑' r : ℤ, ‖φHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))‖ ^ 2) =
        ‖m₀ (ω + Real.pi)‖ ^ 2 := by
    have hterm : ∀ r : ℤ,
        ‖φHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))‖ ^ 2 =
          ‖m₀ (ω + Real.pi)‖ ^ 2 * ‖φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))‖ ^ 2 := fun r ↦ by
      have harg : 2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ) =
          2 * (ω + Real.pi + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
      rw [harg, ho r, norm_mul, mul_pow]
    simp_rw [hterm, tsum_mul_left, hPipu, mul_one]
  rw [hsplit, heven_val, hodd_val] at h2pu
  exact h2pu

/-- **Mallat (1989) `L²(ℝ, ℂ)` Scaling-Filter QMF Theorem**: if `φ ∈ L²(ℝ, ℂ)` has orthonormal
integer translates and satisfies `angSpectrum φ (2 * ω) = m₀ ω * angSpectrum φ ω` a.e. for a
`2π`-periodic `m₀`, then `‖m₀ ω‖^2 + ‖m₀ (ω + π)‖^2 = 1` almost everywhere on `ℝ`. -/
theorem mallat_l2_qmf_of_orthonormal_translates {φ : Lp ℂ 2 (volume : Measure ℝ)} {m₀ : ℝ → ℂ}
    (horth : Orthonormal ℂ (fun n : ℤ ↦ translateLp (n : ℝ) φ))
    (hm₀ : Function.Periodic m₀ (2 * Real.pi))
    (href : ∀ᵐ ω ∂volume, angSpectrum φ (2 * ω) = m₀ ω * angSpectrum φ ω) :
    ∀ᵐ ω ∂volume, ‖m₀ ω‖ ^ 2 + ‖m₀ (ω + Real.pi)‖ ^ 2 = 1 := by
  have hpu : ∀ᵐ ω ∂volume, spectralNormSqPeriodizationAng φ ω = 1 :=
    (orthonormal_translateLp_iff_spectralPeriodization φ).mp horth
  have hsum_int : Integrable (fun ω : ℝ ↦ star (angSpectrum φ ω) * angSpectrum φ ω) volume :=
    integrable_angSpectrum_prod φ φ
  have hsum_ae : ∀ᵐ ω ∂volume,
      Summable (fun k : ℤ ↦ ‖angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2) := by
    have hI :
        ∀ᵐ ω ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
          Summable (fun k : ℤ ↦ ‖angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2) := by
      have hlt :
          ∫⁻ ω in Set.Ioc 0 (2 * Real.pi),
              ∑' k : ℤ, ‖star (angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))) *
                angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume ≠ ⊤ := by
        have hae : ∀ k : ℤ, AEMeasurable
            (fun ω ↦ ‖star (angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))) *
              angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ₑ)
            (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k ↦
          ((hsum_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving
            ).restrict).aemeasurable.enorm
        rw [lintegral_tsum hae]
        have hmp : ∀ k : ℤ,
            ∫⁻ ω in Set.Ioc 0 (2 * Real.pi),
                ‖star (angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))) *
                  angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ₑ ∂volume =
              ∫⁻ x in Set.Ioc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * ((k : ℝ) + 1)),
                ‖star (angSpectrum φ x) * angSpectrum φ x‖ₑ ∂volume := fun k ↦ by
          have hm := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi * (k : ℝ))
          have hemb := (MeasurableEquiv.addRight (2 * Real.pi * (k : ℝ))).measurableEmbedding
          rw [← hm.setLIntegral_comp_preimage_emb hemb
              (fun x ↦ ‖star (angSpectrum φ x) * angSpectrum φ x‖ₑ),
            preimage_add_two_pi_Ioc]
        simp_rw [hmp]
        rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwiseDisjoint_Ioc_two_pi,
          iUnion_Ioc_two_pi, setLIntegral_univ]
        exact (hasFiniteIntegral_iff_enorm.mp hsum_int.2).ne
      have hae : ∀ k : ℤ, AEMeasurable
          (fun ω ↦ ‖star (angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))) *
            angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ₑ)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun k ↦
        ((hsum_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))).quasiMeasurePreserving
          ).restrict).aemeasurable.enorm
      filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hlt] with ω hω
      have hnn : Summable (fun k : ℤ ↦ ‖star (angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))) *
          angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖) :=
        tsum_enorm_ne_top_iff_summable_norm.mp hω.ne
      refine hnn.congr fun k ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul', norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    refine ae_of_ae_restrict_Ioc_two_pi (fun ω m ↦ ?_) hI
    rw [← (Equiv.addLeft m).summable_iff
      (f := fun k : ℤ ↦ ‖angSpectrum φ (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2)]
    refine summable_congr fun k ↦ ?_
    dsimp [Equiv.coe_addLeft]
    congr 3
    push_cast; ring
  exact mallat_qmf_of_refinement_ae hm₀ href hsum_ae hpu

/-- Canonical mirror high-pass wavelet filter `m_1(ω) = e^{-iω} conj(m_0(ω + π))`. -/
noncomputable def mirrorHighPass (m₀ : ℝ → ℂ) (ω : ℝ) : ℂ :=
  Complex.exp (-(ω : ℂ) * Complex.I) * star (m₀ (ω + Real.pi))

/-- `2π`-periodicity of `mirrorHighPass m₀` when `m₀` is `2π`-periodic. -/
theorem mirrorHighPass_periodic {m₀ : ℝ → ℂ} (hm₀ : Function.Periodic m₀ (2 * Real.pi)) :
    Function.Periodic (mirrorHighPass m₀) (2 * Real.pi) := by
  intro ω
  simp only [mirrorHighPass]
  have hexp :
      Complex.exp (-((ω + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(ω : ℂ) * Complex.I) := by
    rw [show -((ω + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(ω : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg : ω + 2 * Real.pi + Real.pi = (ω + Real.pi) + 2 * Real.pi := by ring
  rw [hexp, harg, hm₀ (ω + Real.pi)]

/-- The `2 × 2` Mallat QMF modulation matrix
`M(ω) = [[m_0(ω), m_0(ω + π)], [m_1(ω), m_1(ω + π)]]`. -/
noncomputable def qmfModulationMatrix (m₀ m₁ : ℝ → ℂ) (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![m₀ ω, m₀ (ω + Real.pi); m₁ ω, m₁ (ω + Real.pi)]

/-- Unitarity characterization for `qmfModulationMatrix m₀ m₁ ω`:
`M(ω) * M(ω)ᴴ = 1` iff both filter pairs satisfy the QMF norm identity and cross-orthogonality. -/
theorem qmfModulationMatrix_unitary_iff (m₀ m₁ : ℝ → ℂ) (ω : ℝ) :
    qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ = 1 ↔
      ‖m₀ ω‖ ^ 2 + ‖m₀ (ω + Real.pi)‖ ^ 2 = 1 ∧
        ‖m₁ ω‖ ^ 2 + ‖m₁ (ω + Real.pi)‖ ^ 2 = 1 ∧
        m₀ ω * star (m₁ ω) + m₀ (ω + Real.pi) * star (m₁ (ω + Real.pi)) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have e00 :
      (qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ) 0 0 =
        ((‖m₀ ω‖ ^ 2 + ‖m₀ (ω + Real.pi)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.star_def, RCLike.mul_conj]
    push_cast; rfl
  have e11 :
      (qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ) 1 1 =
        ((‖m₁ ω‖ ^ 2 + ‖m₁ (ω + Real.pi)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.star_def, RCLike.mul_conj]
    push_cast; rfl
  have e01 :
      (qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ) 0 1 =
        m₀ ω * star (m₁ ω) + m₀ (ω + Real.pi) * star (m₁ (ω + Real.pi)) := by
    simp only [qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e10 :
      (qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ) 1 0 =
        star (m₀ ω * star (m₁ ω) + m₀ (ω + Real.pi) * star (m₁ (ω + Real.pi))) := by
    simp only [qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_add, star_mul', star_star]
    ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have c := congr_fun (congr_fun h 0) 0
      rw [e00, Matrix.one_apply_eq] at c
      exact Complex.ofReal_injective (by simpa using c)
    · have c := congr_fun (congr_fun h 1) 1
      rw [e11, Matrix.one_apply_eq] at c
      exact Complex.ofReal_injective (by simpa using c)
    · have c := congr_fun (congr_fun h 0) 1
      rw [e01, Matrix.one_apply_ne h01] at c
      exact c
  · rintro ⟨hm0, hm1, hcr⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [e00, hm0]
    · change (qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ) 0 1 =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
      rw [e01, Matrix.one_apply_ne h01, hcr]
    · change (qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ) 1 0 =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
      rw [e10, Matrix.one_apply_ne h10, hcr, star_zero]
    · simp [e11, hm1]

/-- **Unitarity of the Canonical `2 × 2` Mirror Modulation Matrix**: whenever `m₀` is `2π`-periodic
and satisfies QMF at `ω`, `M(ω) = qmfModulationMatrix m₀ (mirrorHighPass m₀) ω` satisfies both
`M(ω) * M(ω)ᴴ = 1` and `M(ω)ᴴ * M(ω) = 1`, with determinant `-exp(-iω)` (`‖det M(ω)‖ = 1`). -/
theorem mirrorHighPass_modulationMatrix_unitary {m₀ : ℝ → ℂ} {ω : ℝ}
    (hm₀ : Function.Periodic m₀ (2 * Real.pi))
    (hqmf : ‖m₀ ω‖ ^ 2 + ‖m₀ (ω + Real.pi)‖ ^ 2 = 1) :
    qmfModulationMatrix m₀ (mirrorHighPass m₀) ω *
        (qmfModulationMatrix m₀ (mirrorHighPass m₀) ω)ᴴ = 1 ∧
      (qmfModulationMatrix m₀ (mirrorHighPass m₀) ω)ᴴ *
        qmfModulationMatrix m₀ (mirrorHighPass m₀) ω = 1 ∧
      (qmfModulationMatrix m₀ (mirrorHighPass m₀) ω).det =
        -Complex.exp (-(ω : ℂ) * Complex.I) ∧
      ‖(qmfModulationMatrix m₀ (mirrorHighPass m₀) ω).det‖ = 1 := by
  have h2pi : ω + Real.pi + Real.pi = ω + 2 * Real.pi := by ring
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := fun t ↦ by
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hstar_exp : ∀ t : ℝ, star (Complex.exp (-(t : ℂ) * Complex.I)) =
      Complex.exp ((t : ℂ) * Complex.I) := fun t ↦ by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I]
  have hshift_exp : Complex.exp (((ω + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((ω : ℂ) * Complex.I) := by
    rw [show ((ω + Real.pi : ℝ) : ℂ) * Complex.I =
        (ω : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hshift_neg : Complex.exp (-((ω + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-(ω : ℂ) * Complex.I) := by
    rw [show -((ω + Real.pi : ℝ) : ℂ) * Complex.I =
        -(ω : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hmul_right :
      qmfModulationMatrix m₀ (mirrorHighPass m₀) ω *
          (qmfModulationMatrix m₀ (mirrorHighPass m₀) ω)ᴴ = 1 := by
    rw [qmfModulationMatrix_unitary_iff]
    refine ⟨hqmf, ?_, ?_⟩
    · simp only [mirrorHighPass, norm_mul, hnorm_exp, one_mul, norm_star, h2pi, hm₀ ω]
      linarith
    · simp only [mirrorHighPass, star_mul', star_star, hstar_exp, h2pi, hm₀ ω, hshift_exp]
      ring
  have hmul_left :
      (qmfModulationMatrix m₀ (mirrorHighPass m₀) ω)ᴴ *
          qmfModulationMatrix m₀ (mirrorHighPass m₀) ω = 1 :=
    mul_eq_one_comm.mp hmul_right
  have hdet :
      (qmfModulationMatrix m₀ (mirrorHighPass m₀) ω).det =
        -Complex.exp (-(ω : ℂ) * Complex.I) := by
    rw [qmfModulationMatrix, Matrix.det_fin_two_of]
    simp only [mirrorHighPass, h2pi, hm₀ ω, hshift_neg]
    have hqmfC :
        m₀ ω * star (m₀ ω) + m₀ (ω + Real.pi) * star (m₀ (ω + Real.pi)) = 1 := by
      rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj]
      simpa using congrArg Complex.ofReal hqmf
    linear_combination -Complex.exp (-(ω : ℂ) * Complex.I) * hqmfC
  have hdet_norm : ‖(qmfModulationMatrix m₀ (mirrorHighPass m₀) ω).det‖ = 1 := by
    rw [hdet, norm_neg, hnorm_exp]
  exact ⟨hmul_right, hmul_left, hdet, hdet_norm⟩

/-- Two-channel energy preservation (losslessness) of any unitary `2 × 2` modulation matrix
`M = qmfModulationMatrix m₀ m₁ ω`: `‖(M *ᵥ v) 0‖^2 + ‖(M *ᵥ v) 1‖^2 = ‖v 0‖^2 + ‖v 1‖^2`. -/
theorem qmfModulationMatrix_energy_preserving {m₀ m₁ : ℝ → ℂ} {ω : ℝ}
    (hunit : qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ = 1)
    (v : Fin 2 → ℂ) :
    ‖(qmfModulationMatrix m₀ m₁ ω *ᵥ v) 0‖ ^ 2 + ‖(qmfModulationMatrix m₀ m₁ ω *ᵥ v) 1‖ ^ 2 =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  let M := qmfModulationMatrix m₀ m₁ ω
  have hleft : Mᴴ * M = 1 := mul_eq_one_comm.mp hunit
  have h00 : star (m₀ ω) * m₀ ω + star (m₁ ω) * m₁ ω = 1 := by
    have c := congr_fun (congr_fun hleft 0) 0
    simpa [M, qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] using c
  have h11 : star (m₀ (ω + Real.pi)) * m₀ (ω + Real.pi) +
      star (m₁ (ω + Real.pi)) * m₁ (ω + Real.pi) = 1 := by
    have c := congr_fun (congr_fun hleft 1) 1
    simpa [M, qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] using c
  have h01 : star (m₀ ω) * m₀ (ω + Real.pi) + star (m₁ ω) * m₁ (ω + Real.pi) = 0 := by
    have c := congr_fun (congr_fun hleft 0) 1
    simpa [M, qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] using c
  have h10 : star (m₀ (ω + Real.pi)) * m₀ ω + star (m₁ (ω + Real.pi)) * m₁ ω = 0 := by
    have c := congr_fun (congr_fun hleft 1) 0
    simpa [M, qmfModulationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] using c
  have hmv0 : (M *ᵥ v) 0 = m₀ ω * v 0 + m₀ (ω + Real.pi) * v 1 := by
    simp [M, qmfModulationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmv1 : (M *ᵥ v) 1 = m₁ ω * v 0 + m₁ (ω + Real.pi) * v 1 := by
    simp [M, qmfModulationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine Complex.ofReal_injective ?_
  push_cast
  have hsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
    simp [RCLike.star_def, RCLike.mul_conj]
  simp_rw [hsq]
  rw [hmv0, hmv1]
  simp only [star_add, star_mul']
  linear_combination (v 0 * star (v 0)) * h00 + (v 1 * star (v 1)) * h11 +
    (star (v 0) * v 1) * h01 + (v 0 * star (v 1)) * h10

/-- **Mallat (1989) Wavelet Spectral Orthonormality & Cross-Orthogonality**: if `ψHat` satisfies
`ψHat(2ξ) = m₁(ξ) φHat(ξ)` alongside `φHat(2ξ) = m₀(ξ) φHat(ξ)` with `2π`-periodic `m₀, m₁`,
unit spectral periodization of `φHat`, and unitary `2 × 2` modulation matrix `M(ω)`, then `ψHat`
also satisfies the partition-of-unity criterion at `2ω` and is spectrally orthogonal to `φHat`. -/
theorem mallat_wavelet_spectral_orthogonality {φHat ψHat m₀ m₁ : ℝ → ℂ} {ω : ℝ}
    (hm₀ : Function.Periodic m₀ (2 * Real.pi))
    (hm₁ : Function.Periodic m₁ (2 * Real.pi))
    (href0 : ∀ ξ : ℝ, φHat (2 * ξ) = m₀ ξ * φHat ξ)
    (href1 : ∀ ξ : ℝ, ψHat (2 * ξ) = m₁ ξ * φHat ξ)
    (hsum_ψ : Summable (fun k : ℤ ↦ ‖ψHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2))
    (hsum_cross :
      Summable (fun k : ℤ ↦
        star (φHat (2 * ω + 2 * Real.pi * (k : ℝ))) *
          ψHat (2 * ω + 2 * Real.pi * (k : ℝ))))
    (hpu0 : ∑' k : ℤ, ‖φHat (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1)
    (hpuPi : ∑' k : ℤ, ‖φHat (ω + Real.pi + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1)
    (hunit : qmfModulationMatrix m₀ m₁ ω * (qmfModulationMatrix m₀ m₁ ω)ᴴ = 1) :
    ∑' k : ℤ, ‖ψHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1 ∧
      ∑' k : ℤ,
        star (φHat (2 * ω + 2 * Real.pi * (k : ℝ))) *
          ψHat (2 * ω + 2 * Real.pi * (k : ℝ)) = 0 := by
  have hmat := (qmfModulationMatrix_unitary_iff m₀ m₁ ω).mp hunit
  have hnorm_ψ : ∑' k : ℤ, ‖ψHat (2 * ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1 := by
    have hsplit := tsum_int_even_odd hsum_ψ
    have hev_val :
        (∑' r : ℤ, ‖ψHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))‖ ^ 2) = ‖m₁ ω‖ ^ 2 := by
      have ht : ∀ r : ℤ,
          ‖ψHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))‖ ^ 2 =
            ‖m₁ ω‖ ^ 2 * ‖φHat (ω + 2 * Real.pi * (r : ℝ))‖ ^ 2 := fun r ↦ by
        have harg : 2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ) =
            2 * (ω + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
        have hper : m₁ (ω + 2 * Real.pi * (r : ℝ)) = m₁ ω := by
          simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₁.int_mul r ω
        rw [harg, href1, hper, norm_mul, mul_pow]
      simp_rw [ht, tsum_mul_left, hpu0, mul_one]
    have hod_val :
        (∑' r : ℤ, ‖ψHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))‖ ^ 2) =
          ‖m₁ (ω + Real.pi)‖ ^ 2 := by
      have ht : ∀ r : ℤ,
          ‖ψHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))‖ ^ 2 =
            ‖m₁ (ω + Real.pi)‖ ^ 2 * ‖φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))‖ ^ 2 := fun r ↦ by
        have harg : 2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ) =
            2 * (ω + Real.pi + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
        have hper : m₁ (ω + Real.pi + 2 * Real.pi * (r : ℝ)) = m₁ (ω + Real.pi) := by
          simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₁.int_mul r (ω + Real.pi)
        rw [harg, href1, hper, norm_mul, mul_pow]
      simp_rw [ht, tsum_mul_left, hpuPi, mul_one]
    rw [hsplit, hev_val, hod_val, hmat.2.1]
  have hcross :
      ∑' k : ℤ,
        star (φHat (2 * ω + 2 * Real.pi * (k : ℝ))) *
          ψHat (2 * ω + 2 * Real.pi * (k : ℝ)) = 0 := by
    have hsplit := tsum_int_even_odd hsum_cross
    have hsqC : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hev_val :
        (∑' r : ℤ,
            star (φHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) *
              ψHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) =
          star (m₀ ω) * m₁ ω := by
      have ht : ∀ r : ℤ,
          star (φHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ))) *
              ψHat (2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ)) =
            (star (m₀ ω) * m₁ ω) * ((‖φHat (ω + 2 * Real.pi * (r : ℝ))‖ ^ 2 : ℝ) : ℂ) := fun r ↦ by
        have harg : 2 * ω + 2 * Real.pi * ((2 * r : ℤ) : ℝ) =
            2 * (ω + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
        have hp0 : m₀ (ω + 2 * Real.pi * (r : ℝ)) = m₀ ω := by
          simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₀.int_mul r ω
        have hp1 : m₁ (ω + 2 * Real.pi * (r : ℝ)) = m₁ ω := by
          simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₁.int_mul r ω
        rw [harg, href0, href1, hp0, hp1, star_mul']
        calc
          star (m₀ ω) * star (φHat (ω + 2 * Real.pi * (r : ℝ))) *
              (m₁ ω * φHat (ω + 2 * Real.pi * (r : ℝ)))
            = (star (m₀ ω) * m₁ ω) *
                (star (φHat (ω + 2 * Real.pi * (r : ℝ))) *
                  φHat (ω + 2 * Real.pi * (r : ℝ))) := by ring
          _ = (star (m₀ ω) * m₁ ω) * ((‖φHat (ω + 2 * Real.pi * (r : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
              rw [hsqC]
      simp_rw [ht, tsum_mul_left, ← Complex.ofReal_tsum, hpu0, Complex.ofReal_one, mul_one]
    have hod_val :
        (∑' r : ℤ,
            star (φHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) *
              ψHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) =
          star (m₀ (ω + Real.pi)) * m₁ (ω + Real.pi) := by
      have ht : ∀ r : ℤ,
          star (φHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ))) *
              ψHat (2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ)) =
            (star (m₀ (ω + Real.pi)) * m₁ (ω + Real.pi)) *
              ((‖φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))‖ ^ 2 : ℝ) : ℂ) := fun r ↦ by
        have harg : 2 * ω + 2 * Real.pi * ((2 * r + 1 : ℤ) : ℝ) =
            2 * (ω + Real.pi + 2 * Real.pi * (r : ℝ)) := by push_cast; ring
        have hp0 : m₀ (ω + Real.pi + 2 * Real.pi * (r : ℝ)) = m₀ (ω + Real.pi) := by
          simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₀.int_mul r (ω + Real.pi)
        have hp1 : m₁ (ω + Real.pi + 2 * Real.pi * (r : ℝ)) = m₁ (ω + Real.pi) := by
          simpa only [mul_comm (r : ℝ) (2 * Real.pi)] using hm₁.int_mul r (ω + Real.pi)
        rw [harg, href0, href1, hp0, hp1, star_mul']
        calc
          star (m₀ (ω + Real.pi)) * star (φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))) *
              (m₁ (ω + Real.pi) * φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ)))
            = (star (m₀ (ω + Real.pi)) * m₁ (ω + Real.pi)) *
                (star (φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))) *
                  φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))) := by ring
          _ = (star (m₀ (ω + Real.pi)) * m₁ (ω + Real.pi)) *
                ((‖φHat (ω + Real.pi + 2 * Real.pi * (r : ℝ))‖ ^ 2 : ℝ) : ℂ) := by rw [hsqC]
      simp_rw [ht, tsum_mul_left, ← Complex.ofReal_tsum, hpuPi, Complex.ofReal_one, mul_one]
    have hconj := congrArg star hmat.2.2
    simp only [star_add, star_mul', star_star, star_zero] at hconj
    rw [hsplit, hev_val, hod_val, hconj]
  exact ⟨hnorm_ψ, hcross⟩

/-- Concrete `D4` specialization: `qmfModulationMatrix d4ScalingFilter (mirrorHighPass d4ScalingFilter) ω`
and `qmfModulationMatrix d4ScalingFilter d4WaveletFilter ω` are both unitary at every `ω : ℝ`. -/
theorem d4_modulationMatrix_unitary (ω : ℝ) :
    qmfModulationMatrix d4ScalingFilter (mirrorHighPass d4ScalingFilter) ω *
        (qmfModulationMatrix d4ScalingFilter (mirrorHighPass d4ScalingFilter) ω)ᴴ = 1 ∧
      qmfModulationMatrix d4ScalingFilter d4WaveletFilter ω *
        (qmfModulationMatrix d4ScalingFilter d4WaveletFilter ω)ᴴ = 1 := by
  have h1 := (mirrorHighPass_modulationMatrix_unitary d4ScalingFilter_periodic
    (d4ScalingFilter_qmf ω)).1
  have h2 :
      qmfModulationMatrix d4ScalingFilter d4WaveletFilter ω *
          (qmfModulationMatrix d4ScalingFilter d4WaveletFilter ω)ᴴ = 1 := by
    rw [qmfModulationMatrix_unitary_iff]
    have hq := d4ScalingFilter_qmf ω
    have hnorm3 : ∀ t : ℝ, ‖-Complex.exp (-(3 : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := fun t ↦ by
      rw [norm_neg, show -(3 : ℂ) * (t : ℂ) * Complex.I = ((-3 * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hstar3 : ∀ t : ℝ,
        star (-Complex.exp (-(3 : ℂ) * (t : ℂ) * Complex.I)) =
          -Complex.exp ((3 : ℂ) * (t : ℂ) * Complex.I) := fun t ↦ by
      rw [star_neg, RCLike.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I, map_ofNat]
    have h2pi : ω + Real.pi + Real.pi = ω + 2 * Real.pi := by ring
    have hsh3 :
        Complex.exp ((3 : ℂ) * ((ω + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp ((3 : ℂ) * (ω : ℂ) * Complex.I) := by
      rw [show (3 : ℂ) * ((ω + Real.pi : ℝ) : ℂ) * Complex.I =
          (3 : ℂ) * (ω : ℂ) * Complex.I +
            ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_pi_mul_I, mul_neg_one]
    refine ⟨hq, ?_, ?_⟩
    · simp only [d4WaveletFilter_eq_mirror, norm_mul, hnorm3, one_mul, norm_star, h2pi,
        d4ScalingFilter_periodic ω]
      linarith
    · simp only [d4WaveletFilter_eq_mirror, star_mul', star_star, hstar3, h2pi,
        d4ScalingFilter_periodic ω, hsh3]
      ring
  exact ⟨h1, h2⟩

/-- Fourier transform of the centered cubic B-spline `β^3`:
`cubicBSplineFourier ω = Real.sinc (ω / 2) ^ 4`. -/
noncomputable def cubicBSplineFourier (ω : ℝ) : ℝ :=
  Real.sinc (ω / 2) ^ 4

/-- At `ω = 0`, `cubicBSplineFourier 0 = 1`. -/
@[simp]
theorem cubicBSplineFourier_zero : cubicBSplineFourier 0 = 1 := by
  simp [cubicBSplineFourier]

/-- Exact value `Real.sinc (3 * π / 4) = 2 * √2 / (3 * π)`. -/
theorem sinc_three_pi_div_four :
    Real.sinc (3 * Real.pi / 4) = 2 * Real.sqrt 2 / (3 * Real.pi) := by
  have hne : 3 * Real.pi / 4 ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero hne,
    show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_four]
  ring

/-- Exact closed form `Real.sinc (3 * π / 4) ^ 4 = 64 / (81 * π^4)` and
`cubicBSplineFourier (3 * π / 2) = 64 / (81 * π^4)`. -/
theorem sinc_pow_four_three_pi_div_four :
    Real.sinc (3 * Real.pi / 4) ^ 4 = 64 / (81 * Real.pi ^ 4) ∧
      cubicBSplineFourier (3 * Real.pi / 2) = 64 / (81 * Real.pi ^ 4) := by
  have h1 : Real.sinc (3 * Real.pi / 4) ^ 4 = 64 / (81 * Real.pi ^ 4) := by
    rw [sinc_three_pi_div_four, div_pow, mul_pow, mul_pow]
    have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [h2]
        _ = 4 := by norm_num
    rw [hsq2]
    ring
  have h2 : cubicBSplineFourier (3 * Real.pi / 2) = 64 / (81 * Real.pi ^ 4) := by
    rw [cubicBSplineFourier, show (3 * Real.pi / 2) / 2 = 3 * Real.pi / 4 by ring]
    exact h1
  exact ⟨h1, h2⟩

/-- **Battle–Lemarié Cubic-Spline `sinc^4(3π/4)` Admissibility Bracket Check**:
verifies `8111 / 1000000 < sinc^4(3π/4) < 8113 / 1000000` (and `1 / 124 < sinc^4(3π/4) < 1 / 123`)
using `3.1415 < π < 3.1416`. -/
theorem cubicBSpline_sinc4_admissibility_bracket :
    (8111 / 1000000 : ℝ) < Real.sinc (3 * Real.pi / 4) ^ 4 ∧
      Real.sinc (3 * Real.pi / 4) ^ 4 < (8113 / 1000000 : ℝ) ∧
      (1 / 124 : ℝ) < cubicBSplineFourier (3 * Real.pi / 2) ∧
      cubicBSplineFourier (3 * Real.pi / 2) < (1 / 123 : ℝ) := by
  have hval := sinc_pow_four_three_pi_div_four
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi4_lo : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi4_hi : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hlo : 64 / (81 * (3.1416 : ℝ) ^ 4) < 64 / (81 * Real.pi ^ 4) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have hhi : 64 / (81 * Real.pi ^ 4) < 64 / (81 * (3.1415 : ℝ) ^ 4) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have hnum_lo : (8111 / 1000000 : ℝ) < 64 / (81 * (3.1416 : ℝ) ^ 4) := by norm_num
  have hnum_hi : 64 / (81 * (3.1415 : ℝ) ^ 4) < (8113 / 1000000 : ℝ) := by norm_num
  have h124 : (1 / 124 : ℝ) < (8111 / 1000000 : ℝ) := by norm_num
  have h123 : (8113 / 1000000 : ℝ) < (1 / 123 : ℝ) := by norm_num
  rw [hval.1, hval.2]
  exact ⟨hnum_lo.trans hlo, hhi.trans hnum_hi, h124.trans (hnum_lo.trans hlo),
    (hhi.trans hnum_hi).trans h123⟩

/-- Periodized squared Fourier sum (Gram symbol) of the cubic B-spline:
`cubicBSplineGram ω = ∑' k : ℤ, Real.sinc ((ω + 2πk) / 2)^8`. -/
noncomputable def cubicBSplineGram (ω : ℝ) : ℝ :=
  ∑' k : ℤ, Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2) ^ 8

/-- Summability of the cubic B-spline Gram series `∑' k : ℤ, sinc((ω + 2πk)/2)^8` for all `ω : ℝ`. -/
theorem cubicBSplineGram_summable (ω : ℝ) :
    Summable (fun k : ℤ ↦ Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2) ^ 8) := by
  have hsum_nat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hsum_int : Summable (fun k : ℤ ↦ (2 / Real.pi) ^ 8 * ((1 : ℝ) / (k.natAbs : ℝ) ^ 2)) := by
    refine Summable.mul_left _ ?_
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hsum_nat, by simp⟩
  let M : ℕ := Nat.ceil (|ω| / Real.pi) + 2
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ ↦
      (2 / Real.pi) ^ 8 * ((1 : ℝ) / (k.natAbs : ℝ) ^ 2)) hsum_int ?_
  filter_upwards [(Set.finite_Icc (-(M : ℤ)) M).compl_mem_cofinite] with k hk
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hk
  have hkM : M < k.natAbs := by
    by_cases hk0 : 0 ≤ k
    · have := hk (by omega)
      omega
    · have hk_neg : k < -(M : ℤ) := by
        by_contra h
        push Not at h
        exact absurd (hk h) (by omega)
      omega
  have hk_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < k.natAbs)
  have hω_le : |ω| ≤ Real.pi * (M : ℝ) := by
    have hc : |ω| / Real.pi ≤ (Nat.ceil (|ω| / Real.pi) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil (|ω| / Real.pi) : ℝ) ≤ (M : ℝ) :=
      by exact_mod_cast (by omega : Nat.ceil (|ω| / Real.pi) ≤ M)
    rw [mul_comm]
    exact (div_le_iff₀ Real.pi_pos).mp (hc.trans hm)
  have habs_k : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rcases Int.natAbs_eq k with h | h
    · nth_rw 1 [h]
      rw [Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg k.natAbs)
    · nth_rw 1 [h]
      rw [Int.cast_neg, Int.cast_natCast, abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg k.natAbs)
  have harg_lb : (Real.pi / 2) * (k.natAbs : ℝ) ≤ |(ω + 2 * Real.pi * (k : ℝ)) / 2| := by
    have htri : 2 * Real.pi * (k.natAbs : ℝ) - |ω| ≤ |ω + 2 * Real.pi * (k : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub (2 * Real.pi * (k : ℝ)) (-ω)
      rw [sub_neg_eq_add, add_comm (2 * Real.pi * (k : ℝ)) ω, abs_mul, abs_mul,
        abs_two, abs_of_pos Real.pi_pos, habs_k, abs_neg] at h1
      exact h1
    have hM_le : (M : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hkM.le
    rw [abs_div, abs_two]
    nlinarith [Real.pi_pos]
  have harg_pos : 0 < |(ω + 2 * Real.pi * (k : ℝ)) / 2| :=
    lt_of_lt_of_le (by positivity) harg_lb
  have harg_ne : (ω + 2 * Real.pi * (k : ℝ)) / 2 ≠ 0 := abs_pos.mp harg_pos
  have hsinc_le :
      |Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2)| ≤ 2 / (Real.pi * (k.natAbs : ℝ)) := by
    rw [Real.sinc_of_ne_zero harg_ne, abs_div]
    calc
      |Real.sin ((ω + 2 * Real.pi * (k : ℝ)) / 2)| / |(ω + 2 * Real.pi * (k : ℝ)) / 2|
        ≤ 1 / |(ω + 2 * Real.pi * (k : ℝ)) / 2| :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) harg_pos.le
      _ ≤ 1 / ((Real.pi / 2) * (k.natAbs : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) harg_lb
      _ = 2 / (Real.pi * (k.natAbs : ℝ)) := by ring
  rw [Real.norm_eq_abs, abs_pow]
  have hp8 :
      |Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2)| ^ 8 ≤
        (2 / (Real.pi * (k.natAbs : ℝ))) ^ 8 :=
    pow_le_pow_left₀ (abs_nonneg _) hsinc_le 8
  have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
  have hk_pow : (1 : ℝ) / (k.natAbs : ℝ) ^ 8 ≤ (1 : ℝ) / (k.natAbs : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hk1 (by decide))
  calc
    |Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2)| ^ 8
      ≤ (2 / (Real.pi * (k.natAbs : ℝ))) ^ 8 := hp8
    _ = (2 / Real.pi) ^ 8 * ((1 : ℝ) / (k.natAbs : ℝ) ^ 8) := by ring
    _ ≤ (2 / Real.pi) ^ 8 * ((1 : ℝ) / (k.natAbs : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hk_pow (by positivity)

/-- `2π`-periodicity of `cubicBSplineGram`. -/
theorem cubicBSplineGram_periodic : Function.Periodic cubicBSplineGram (2 * Real.pi) := by
  intro ω
  simp only [cubicBSplineGram]
  rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp [Equiv.coe_addRight]
  congr 2
  push_cast; ring

/-- Uniform positive Riesz lower bound `(2 / π)^8 ≤ cubicBSplineGram ω` for every `ω : ℝ`. -/
theorem cubicBSplineGram_riesz_lower_bound (ω : ℝ) :
    (2 / Real.pi) ^ 8 ≤ cubicBSplineGram ω := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊ω / (2 * Real.pi) + 1 / 2⌋
  let ω' : ℝ := ω + 2 * Real.pi * (-m : ℝ)
  have hper : cubicBSplineGram ω = cubicBSplineGram ω' := by
    have harg : ω + ((-m : ℤ) : ℝ) * (2 * Real.pi) = ω' := by
      dsimp [ω']; push_cast; ring
    rw [← harg]
    exact (cubicBSplineGram_periodic.int_mul (-m) ω).symm
  have hfloor : (m : ℝ) ≤ ω / (2 * Real.pi) + 1 / 2 ∧ ω / (2 * Real.pi) + 1 / 2 < (m : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hω'_abs : |ω'| ≤ Real.pi := by
    rw [abs_le]
    have h1 : -Real.pi ≤ ω - 2 * Real.pi * (m : ℝ) := by
      have := (le_div_iff₀' h2pi).mp (by linarith [hfloor.2] : (m : ℝ) - 1 / 2 ≤ ω / (2 * Real.pi))
      linarith
    have h2 : ω - 2 * Real.pi * (m : ℝ) ≤ Real.pi := by
      have := (div_le_iff₀' h2pi).mp (by linarith [hfloor.1] : ω / (2 * Real.pi) ≤ (m : ℝ) + 1 / 2)
      linarith
    simpa [ω', neg_mul, add_comm Real.pi ω] using And.intro h1 h2
  have hsinc_lb : 2 / Real.pi ≤ Real.sinc (ω' / 2) := by
    by_cases h0 : ω' = 0
    · rw [h0, zero_div, Real.sinc_zero]
      have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
      exact (div_le_one Real.pi_pos).mpr hpi.le
    · have hhalf_pos : 0 < |ω' / 2| := abs_pos.mpr (div_ne_zero h0 two_ne_zero)
      have hhalf_le : |ω' / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_two]; linarith
      have hsin_lb := Real.mul_le_sin hhalf_pos.le hhalf_le
      have hsinc_eq : Real.sinc (ω' / 2) = Real.sin |ω' / 2| / |ω' / 2| := by
        rcases le_or_gt 0 (ω' / 2) with hp | hn
        · rw [Real.sinc_of_ne_zero (div_ne_zero h0 two_ne_zero), abs_of_nonneg hp]
        · rw [Real.sinc_of_ne_zero (div_ne_zero h0 two_ne_zero), abs_of_neg hn, Real.sin_neg,
            neg_div_neg_eq]
      rw [hsinc_eq, le_div_iff₀ hhalf_pos]
      exact hsin_lb
  have hpow_lb : (2 / Real.pi) ^ 8 ≤ Real.sinc (ω' / 2) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hsinc_lb 8
  have hle_tsum : Real.sinc (ω' / 2) ^ 8 ≤ cubicBSplineGram ω' := by
    have h0 := (cubicBSplineGram_summable ω').le_tsum (0 : ℤ) (fun _ _ ↦ by positivity)
    simpa [cubicBSplineGram] using h0
  rw [hper]
  exact hpow_lb.trans hle_tsum

/-- Strict positivity `0 < cubicBSplineGram ω` for all `ω : ℝ`. -/
theorem cubicBSplineGram_pos (ω : ℝ) : 0 < cubicBSplineGram ω :=
  lt_of_lt_of_le (by positivity) (cubicBSplineGram_riesz_lower_bound ω)

/-- Orthonormalized Battle–Lemarié cubic-spline scaling spectrum:
`φ̂_BL(ω) = sinc(ω / 2)^4 / √(cubicBSplineGram ω)`. -/
noncomputable def battleLemarieScalingHat (ω : ℝ) : ℂ :=
  ((Real.sinc (ω / 2) ^ 4 / Real.sqrt (cubicBSplineGram ω) : ℝ) : ℂ)

/-- Battle–Lemarié cubic-spline QMF low-pass filter:
`m_{0,BL}(ω) = cos^4(ω / 2) * √(cubicBSplineGram ω / cubicBSplineGram (2 * ω))`. -/
noncomputable def battleLemarieLowPass (ω : ℝ) : ℂ :=
  ((Real.cos (ω / 2) ^ 4 * Real.sqrt (cubicBSplineGram ω / cubicBSplineGram (2 * ω)) : ℝ) : ℂ)

/-- `2π`-periodicity of `battleLemarieLowPass`. -/
theorem battleLemarieLowPass_periodic : Function.Periodic battleLemarieLowPass (2 * Real.pi) := by
  intro ω
  simp only [battleLemarieLowPass]
  have hcos : Real.cos ((ω + 2 * Real.pi) / 2) = -Real.cos (ω / 2) := by
    rw [show (ω + 2 * Real.pi) / 2 = ω / 2 + Real.pi by ring, Real.cos_add_pi]
  have hcos4 : Real.cos ((ω + 2 * Real.pi) / 2) ^ 4 = Real.cos (ω / 2) ^ 4 := by
    rw [hcos, show (-Real.cos (ω / 2)) ^ 4 = Real.cos (ω / 2) ^ 4 by ring]
  have hg1 : cubicBSplineGram (ω + 2 * Real.pi) = cubicBSplineGram ω :=
    cubicBSplineGram_periodic ω
  have hg2 : cubicBSplineGram (2 * (ω + 2 * Real.pi)) = cubicBSplineGram (2 * ω) := by
    rw [show 2 * (ω + 2 * Real.pi) = 2 * ω + 2 * Real.pi + 2 * Real.pi by ring,
      cubicBSplineGram_periodic, cubicBSplineGram_periodic]
  rw [hcos4, hg1, hg2]

/-- Partition-of-unity / orthonormal-translates criterion for `battleLemarieScalingHat`:
`∑' k : ℤ, ‖battleLemarieScalingHat (ω + 2πk)‖^2 = 1` for every `ω : ℝ`. -/
theorem battleLemarieScalingHat_partition_of_unity (ω : ℝ) :
    ∑' k : ℤ, ‖battleLemarieScalingHat (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 = 1 := by
  have hg_pos : 0 < cubicBSplineGram ω := cubicBSplineGram_pos ω
  have hterm : ∀ k : ℤ,
      ‖battleLemarieScalingHat (ω + 2 * Real.pi * (k : ℝ))‖ ^ 2 =
        (cubicBSplineGram ω)⁻¹ * Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2) ^ 8 := fun k ↦ by
    have hper : cubicBSplineGram (ω + 2 * Real.pi * (k : ℝ)) = cubicBSplineGram ω := by
      simpa only [mul_comm (k : ℝ) (2 * Real.pi)] using cubicBSplineGram_periodic.int_mul k ω
    rw [battleLemarieScalingHat, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hper,
      Real.sq_sqrt hg_pos.le, div_eq_inv_mul,
      show (Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2) ^ 4) ^ 2 =
        Real.sinc ((ω + 2 * Real.pi * (k : ℝ)) / 2) ^ 8 by ring]
  simp_rw [hterm, tsum_mul_left]
  change (cubicBSplineGram ω)⁻¹ * cubicBSplineGram ω = 1
  exact inv_mul_cancel₀ hg_pos.ne'

/-- Exact two-scale refinement identity for the orthonormalized Battle–Lemarié cubic spline:
`battleLemarieScalingHat (2 * ω) = battleLemarieLowPass ω * battleLemarieScalingHat ω` for all `ω : ℝ`. -/
theorem battleLemarieScalingHat_refinement (ω : ℝ) :
    battleLemarieScalingHat (2 * ω) = battleLemarieLowPass ω * battleLemarieScalingHat ω := by
  have hsinc_dbl : Real.sinc ω = Real.cos (ω / 2) * Real.sinc (ω / 2) := by
    by_cases h0 : ω = 0
    · simp [h0]
    · have hhalf : ω / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
      rw [Real.sinc_of_ne_zero h0, Real.sinc_of_ne_zero hhalf]
      have hsin2 : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
        simpa [two_mul] using Real.sin_two_mul (ω / 2)
      rw [hsin2]
      field_simp [h0, hhalf]
  have hg1 : 0 < cubicBSplineGram ω := cubicBSplineGram_pos ω
  have hg2 : 0 < cubicBSplineGram (2 * ω) := cubicBSplineGram_pos (2 * ω)
  simp only [battleLemarieScalingHat, battleLemarieLowPass, ← Complex.ofReal_mul]
  congr 1
  rw [show 2 * ω / 2 = ω by ring, hsinc_dbl, mul_pow, Real.sqrt_div hg1.le]
  have hsq : Real.sqrt (cubicBSplineGram ω) ≠ 0 := Real.sqrt_ne_zero'.mpr hg1
  field_simp [hsq]

/-- **Battle–Lemarié Cubic-Spline QMF & `2 × 2` Unitary Modulation Matrix**:
`battleLemarieLowPass` satisfies `|m₀(ω)|^2 + |m₀(ω + π)|^2 = 1` for every `ω : ℝ` and induces
a unitary `2 × 2` modulation matrix with `mirrorHighPass battleLemarieLowPass`. -/
theorem battleLemarieLowPass_qmf_and_unitary (ω : ℝ) :
    ‖battleLemarieLowPass ω‖ ^ 2 + ‖battleLemarieLowPass (ω + Real.pi)‖ ^ 2 = 1 ∧
      qmfModulationMatrix battleLemarieLowPass (mirrorHighPass battleLemarieLowPass) ω *
        (qmfModulationMatrix battleLemarieLowPass (mirrorHighPass battleLemarieLowPass) ω)ᴴ = 1 := by
  have hsinc_summable : ∀ ξ : ℝ,
      Summable (fun k : ℤ ↦ ‖battleLemarieScalingHat (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2) := by
    intro ξ
    have hg_pos : 0 < cubicBSplineGram ξ := cubicBSplineGram_pos ξ
    have hcongr :
        (fun k : ℤ ↦ ‖battleLemarieScalingHat (ξ + 2 * Real.pi * (k : ℝ))‖ ^ 2) =
          fun k : ℤ ↦ (cubicBSplineGram ξ)⁻¹ *
            Real.sinc ((ξ + 2 * Real.pi * (k : ℝ)) / 2) ^ 8 := by
      ext k
      have hper : cubicBSplineGram (ξ + 2 * Real.pi * (k : ℝ)) = cubicBSplineGram ξ := by
        simpa only [mul_comm (k : ℝ) (2 * Real.pi)] using cubicBSplineGram_periodic.int_mul k ξ
      rw [battleLemarieScalingHat, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hper,
        Real.sq_sqrt hg_pos.le, div_eq_inv_mul,
        show (Real.sinc ((ξ + 2 * Real.pi * (k : ℝ)) / 2) ^ 4) ^ 2 =
          Real.sinc ((ξ + 2 * Real.pi * (k : ℝ)) / 2) ^ 8 by ring]
    rw [hcongr]
    exact (cubicBSplineGram_summable ξ).mul_left _
  have hqmf : ‖battleLemarieLowPass ω‖ ^ 2 + ‖battleLemarieLowPass (ω + Real.pi)‖ ^ 2 = 1 :=
    mallat_qmf_of_refinement_pointwise battleLemarieLowPass_periodic
      battleLemarieScalingHat_refinement (hsinc_summable (2 * ω))
      (battleLemarieScalingHat_partition_of_unity (2 * ω))
      (battleLemarieScalingHat_partition_of_unity ω)
      (battleLemarieScalingHat_partition_of_unity (ω + Real.pi))
  exact ⟨hqmf, (mirrorHighPass_modulationMatrix_unitary battleLemarieLowPass_periodic hqmf).1⟩

end MallatMRA

end PNP.DaubechiesCompactWaveletBezoutCore







