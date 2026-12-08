/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Interval
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lawton Transfer-Operator Orthonormality Criterion & Cohen's `d = 3` Counterexample

This module formalizes Lawton's necessary and sufficient spectral condition for compactly
supported orthonormal scaling functions (W. M. Lawton, *Necessary and sufficient conditions for
constructing orthonormal wavelet bases*, *J. Math. Phys.* 32(1):57–61, 1991,
`doi:10.1063/1.529093`), together with Cohen's non-vanishing frequency sufficiency condition
(A. Cohen, *Ondelettes, analyses multirésolutions et filtres miroirs en quadrature*, *Ann. Inst.
H. Poincaré Anal. Non Linéaire* 7(5):439–459, 1990), explicit `λ = 1` simplicity for Haar and
Daubechies `D4`, and Cohen's explicit `d = 3` non-orthogonal QMF counterexample.

## Main Results

1. **Scaling Filters, Autocorrelation, and QMF (`Section 1`):**
   - Finite-support scaling filters `c : ℤ → ℂ` on `[0, N]` with trigonometric symbol
     `scalingSymbol N c ω = ∑ k ∈ [0, N], c_k e^{-i k ω}` and autocorrelation
     `filterAutocorr N c m = ∑ k ∈ [0, N], c_k conj(c_{k - m})`.
   - Exact Fourier expansion `‖m_0(ω)‖^2 = ∑ m ∈ [-N, N], a_m e^{-i m ω}` and the QMF
     equivalence `|m_0(ω)|^2 + |m_0(ω + π)|^2 = 1 ↔ ∀ r, a_{2r} = (1/2) δ_{r, 0}`.
2. **Finite-Dimensional Transfer Operator `lawtonTransfer` (`Section 2`):**
   - Defines `(lawtonTransfer M a u) n = 2 * ∑ k ∈ [-M, M], a_{2n - k} u_k` on
     `EM M := Finset.Icc (-M : ℤ) M → ℂ` and its `ℤ`-indexed extension `lawtonTransferZ`.
   - Proves support invariance `supp(T u) ⊆ [-M, M]` for `M ≥ N`, fixed-vector invariance
     `T e_0 = e_0` under QMF, sum preservation `∑ n, (T u)_n = ∑ n, u_n`, Hermitian symmetry
     preservation, and the Fourier positivity identity
     `(T U)(ω) = |m_0(ω/2)|^2 U(ω/2) + |m_0(ω/2 + π)|^2 U(ω/2 + π)`.
3. **Refinable `L²(ℝ)` Functions, Parseval/Poisson, and Lawton's Equivalence (`Section 3`):**
   - Formalizes `RefinableCompactL2 N c`, automatic support shrinking to `[0, N]`, autocorrelation
     `phiAutocorr φ n = ∫ φ(x) conj(φ(x - n)) dx`, fixed-point equation `T g_φ = g_φ`, and
     the compactly supported Parseval/Poisson identity
     `∑_n g_φ(n) e^{-inω} = ∑' r, |φ̂(ω + 2π r)|^2`.
   - Proves both directions of Lawton's criterion: simplicity of `λ = 1` implies `g_φ = e_0`,
     and conversely `g_φ = e_0` implies `ker(T_M - I) = span {e_0}`.
4. **Cohen's Sufficiency & Haar / `D4` Simplicity (`Section 4`–`Section 5`):**
   - Proves `m_0(ω) ≠ 0` on `[-π/2, π/2]` implies `IsSimpleUnitEigenvalue M a` (and hence
     orthonormality of integer translates), verifying simplicity for Haar and Daubechies `D4`
     both via Cohen's criterion and via direct finite-dimensional elimination.
5. **Explicit `d = 3` Cohen Counterexample (`Section 6`):**
   - For `m_0(ω) = (1 + e^{-3iω})/2` (`c_0 = c_3 = 1/2`), proves QMF holds while
     `lawtonTransfer` fixes both `e_0` and `v_2 = e_{-2} + 2 e_{-1} + 2 e_1 + e_2`, constructs
     the stretched box `φ = (1/3) • 1_{[0, 3]}` satisfying `φ(x) = φ(2x) + φ(2x - 3)` a.e.,
     computes `3 * ∫ φ(x) φ(x - n) dx = (e_0 + (1/3) v_2)_n`, and proves non-orthogonality.
-/

set_option autoImplicit false

namespace PNP.LawtonTransferOperatorOrthonormalityCore

open scoped BigOperators ComplexConjugate Real
open MeasureTheory

/-! ## Section 1: Scaling Filters, Symbols, Autocorrelation, and QMF -/

/-- A scaling filter `c : ℤ → ℂ` is supported on the integer interval `[0, N]`. -/
def HasFilterSupport (N : ℕ) (c : ℤ → ℂ) : Prop :=
  ∀ k : ℤ, k ∉ Finset.Icc (0 : ℤ) N → c k = 0

/-- A normalized finite-support scaling filter has support in `[0, N]` and tap sum `1`. -/
def IsNormalizedFilter (N : ℕ) (c : ℤ → ℂ) : Prop :=
  HasFilterSupport N c ∧ ∑ k ∈ Finset.Icc (0 : ℤ) N, c k = 1

/-- The discrete-time Fourier symbol `m_0(ω) = ∑_{k=0}^N c_k e^{-i k ω}` of `c`. -/
noncomputable def scalingSymbol (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) N, c k * Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ))

/-- The filter autocorrelation `a_m = ∑_{k=0}^N c_k conj(c_{k - m})`. -/
def filterAutocorr (N : ℕ) (c : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) N, c k * star (c (k - m))

/-- The quadrature mirror filter (QMF) condition `|m_0(ω)|^2 + |m_0(ω + π)|^2 = 1`. -/
def SatisfiesQMF (N : ℕ) (c : ℤ → ℂ) : Prop :=
  ∀ ω : ℝ, ‖scalingSymbol N c ω‖ ^ 2 + ‖scalingSymbol N c (ω + Real.pi)‖ ^ 2 = 1

/-- At frequency `0`, a normalized scaling filter satisfies `m_0(0) = 1`. -/
theorem scalingSymbol_zero_eq_one {N : ℕ} {c : ℤ → ℂ} (hc : IsNormalizedFilter N c) :
    scalingSymbol N c 0 = 1 := by
  simp [scalingSymbol, hc.2]

/-- The scaling symbol `m_0` is `2π`-periodic in frequency. -/
theorem scalingSymbol_add_two_pi (N : ℕ) (c : ℤ → ℂ) (ω : ℝ) :
    scalingSymbol N c (ω + 2 * Real.pi) = scalingSymbol N c ω := by
  unfold scalingSymbol
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h : -Complex.I * (k : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (k : ℂ) * (ω : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The scaling symbol `m_0` is continuous in frequency. -/
theorem continuous_scalingSymbol (N : ℕ) (c : ℤ → ℂ) : Continuous (scalingSymbol N c) := by
  unfold scalingSymbol
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul continuous_const ?_
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- If `c` is supported on `[0, N]`, then `filterAutocorr N c` is supported on `[-N, N]`. -/
theorem filterAutocorr_eq_zero_of_not_mem_Icc {N : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c)
    {m : ℤ} (hm : m ∉ Finset.Icc (-N : ℤ) N) :
    filterAutocorr N c m = 0 := by
  unfold filterAutocorr
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk hm
  have hkm : k - m ∉ Finset.Icc (0 : ℤ) N := by
    rw [Finset.mem_Icc]
    omega
  simp [hc (k - m) hkm]

/-- The filter autocorrelation satisfies Hermitian symmetry `a_{-m} = conj(a_m)`. -/
theorem filterAutocorr_neg {N : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c) (m : ℤ) :
    filterAutocorr N c (-m) = star (filterAutocorr N c m) := by
  unfold filterAutocorr
  rw [star_sum]
  simp only [star_mul, star_star, sub_neg_eq_add]
  have hshift : ∑ k ∈ Finset.Icc (0 : ℤ) N, c k * star (c (k + m)) =
      ∑ j ∈ Finset.Icc m (N + m), c (j - m) * star (c j) := by
    refine Finset.sum_bij (fun k _ => k + m) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro _ _ _ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - m, Finset.mem_Icc.mpr (by omega), by ring⟩
    · intro k _; ring_nf
  rw [hshift]
  let U := Finset.Icc (0 : ℤ) N ∪ Finset.Icc m (N + m)
  have h1 : ∑ j ∈ Finset.Icc m (N + m), c (j - m) * star (c j) = ∑ j ∈ U, star (c j) * c (j - m) := by
    rw [Finset.sum_congr rfl fun j _ => mul_comm _ _]
    refine Finset.sum_subset Finset.subset_union_right fun j _ hj => ?_
    have hj' : j - m ∉ Finset.Icc (0 : ℤ) N := by rw [Finset.mem_Icc] at hj ⊢; omega
    simp [hc (j - m) hj']
  have h2 : ∑ j ∈ Finset.Icc (0 : ℤ) N, star (c j) * c (j - m) = ∑ j ∈ U, star (c j) * c (j - m) :=
    Finset.sum_subset Finset.subset_union_left fun j _ hj => by simp [hc j hj]
  rw [h1, ← h2]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Complex squared modulus expansion `‖m_0(ω)‖^2 = ∑_{m=-N}^N a_m e^{-i m ω}`. -/
theorem normSq_scalingSymbol_eq_sum_filterAutocorr {N : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c)
    (ω : ℝ) :
    (‖scalingSymbol N c ω‖ ^ 2 : ℂ) =
      ∑ m ∈ Finset.Icc (-N : ℤ) N,
        filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := by
  have hnorm : (‖scalingSymbol N c ω‖ ^ 2 : ℂ) = scalingSymbol N c ω * star (scalingSymbol N c ω) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm, scalingSymbol, star_sum, Finset.sum_mul]
  have hexp_star : ∀ j : ℤ,
      star (Complex.exp (-Complex.I * (j : ℂ) * (ω : ℂ))) = Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ)) := by
    intro j; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hterm : ∀ k j : ℤ,
      c k * Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ)) *
          (star (c j) * Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ))) =
        c k * star (c j) * Complex.exp (-Complex.I * ((k - j : ℤ) : ℂ) * (ω : ℂ)) := by
    intro k j
    have hexp :
        Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ)) * Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ)) =
          Complex.exp (-Complex.I * ((k - j : ℤ) : ℂ) * (ω : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c k * Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ)) *
          (star (c j) * Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ)))
        = c k * star (c j) *
            (Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ)) *
              Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ))) := by ring
      _ = c k * star (c j) * Complex.exp (-Complex.I * ((k - j : ℤ) : ℂ) * (ω : ℂ)) := by rw [hexp]
  have hrew : ∀ k : ℤ,
      c k * Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ)) *
          ∑ x ∈ Finset.Icc (0 : ℤ) N, star (c x * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) =
        ∑ j ∈ Finset.Icc (0 : ℤ) N,
          c k * star (c j) * Complex.exp (-Complex.I * ((k - j : ℤ) : ℂ) * (ω : ℂ)) := by
    intro k; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, hexp_star, mul_comm (Complex.exp (Complex.I * (j : ℂ) * (ω : ℂ))) (star (c j)), hterm]
  simp_rw [hrew]
  have hinner : ∀ k ∈ Finset.Icc (0 : ℤ) N,
      ∑ j ∈ Finset.Icc (0 : ℤ) N, c k * star (c j) * Complex.exp (-Complex.I * ((k - j : ℤ) : ℂ) * (ω : ℂ)) =
        ∑ m ∈ Finset.Icc (-N : ℤ) N, c k * star (c (k - m)) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hbij : ∑ j ∈ Finset.Icc (0 : ℤ) N,
          c k * star (c j) * Complex.exp (-Complex.I * ((k - j : ℤ) : ℂ) * (ω : ℂ)) =
        ∑ m ∈ Finset.Icc (k - N) k,
          c k * star (c (k - m)) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := by
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨k - m, Finset.mem_Icc.mpr (by omega), by ring⟩
      · intro j _; ring_nf
    rw [hbij]
    let U := Finset.Icc (k - N) k ∪ Finset.Icc (-N : ℤ) N
    have h1 : ∑ m ∈ Finset.Icc (k - N) k,
          c k * star (c (k - m)) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) =
        ∑ m ∈ U, c k * star (c (k - m)) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hm => ?_
      have hkm : k - m ∉ Finset.Icc (0 : ℤ) N := by rw [Finset.mem_Icc] at hm ⊢; omega
      simp [hc (k - m) hkm]
    have h2 : ∑ m ∈ Finset.Icc (-N : ℤ) N,
          c k * star (c (k - m)) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) =
        ∑ m ∈ U, c k * star (c (k - m)) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hm => ?_
      have hkm : k - m ∉ Finset.Icc (0 : ℤ) N := by rw [Finset.mem_Icc] at hm ⊢; omega
      simp [hc (k - m) hkm]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => by rw [filterAutocorr, Finset.sum_mul]

/-- The QMF sum `|m_0(ω)|^2 + |m_0(ω + π)|^2` isolates the even autocorrelation taps
`2 * ∑ r, a_{2r} e^{-2 i r ω}`. -/
theorem normSq_scalingSymbol_add_pi {N : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c) (ω : ℝ) :
    (‖scalingSymbol N c ω‖ ^ 2 + ‖scalingSymbol N c (ω + Real.pi)‖ ^ 2 : ℂ) =
      2 * ∑ r ∈ Finset.Icc (-N : ℤ) N,
        filterAutocorr N c (2 * r) * Complex.exp (-2 * Complex.I * (r : ℂ) * (ω : ℂ)) := by
  have h1 := normSq_scalingSymbol_eq_sum_filterAutocorr hc ω
  have h2 := normSq_scalingSymbol_eq_sum_filterAutocorr hc (ω + Real.pi)
  have hsum : (‖scalingSymbol N c ω‖ ^ 2 + ‖scalingSymbol N c (ω + Real.pi)‖ ^ 2 : ℂ) =
      (‖scalingSymbol N c ω‖ ^ 2 : ℂ) + (‖scalingSymbol N c (ω + Real.pi)‖ ^ 2 : ℂ) := by
    ring
  rw [hsum, h1, h2, ← Finset.sum_add_distrib]
  have hpair : ∀ m : ℤ,
      filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) +
        filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * ((ω + Real.pi : ℝ) : ℂ)) =
      if m % 2 = 0 then
        2 * (filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)))
      else 0 := by
    intro m
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · simp only [hm, ↓reduceIte]
      obtain ⟨r, rfl⟩ : ∃ r : ℤ, m = 2 * r := ⟨m / 2, by omega⟩
      have harg : -Complex.I * ((2 * r : ℤ) : ℂ) * ((ω + Real.pi : ℝ) : ℂ) =
          -Complex.I * ((2 * r : ℤ) : ℂ) * (ω : ℂ) + ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      ring
    · simp only [hm, one_ne_zero, ↓reduceIte]
      obtain ⟨r, rfl⟩ : ∃ r : ℤ, m = 2 * r + 1 := ⟨m / 2, by omega⟩
      have harg : -Complex.I * ((2 * r + 1 : ℤ) : ℂ) * ((ω + Real.pi : ℝ) : ℂ) =
          -Complex.I * ((2 * r + 1 : ℤ) : ℂ) * (ω : ℂ) +
            ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-(Real.pi * Complex.I)) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
  simp_rw [hpair]
  have hfilter : ∑ m ∈ Finset.Icc (-N : ℤ) N,
        (if m % 2 = 0 then
          2 * (filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)))
        else 0) =
      2 * ∑ r ∈ (Finset.Icc (-N : ℤ) N).filter (fun r => 2 * r ∈ Finset.Icc (-N : ℤ) N),
        filterAutocorr N c (2 * r) * Complex.exp (-2 * Complex.I * (r : ℂ) * (ω : ℂ)) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun m hm => m / 2) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_filter] at hm₁ hm₂
      omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hr2 := Finset.mem_Icc.mp hr.2
      refine ⟨2 * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
        by omega⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      have h2m : 2 * (m / 2) = m := by omega
      rw [h2m]
      have hexp_eq : Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) =
          Complex.exp (-2 * Complex.I * ((m / 2 : ℤ) : ℂ) * (ω : ℂ)) := by
        congr 1
        have h2mC : (2 : ℂ) * ((m / 2 : ℤ) : ℂ) = (m : ℂ) := by exact_mod_cast h2m
        calc -Complex.I * (m : ℂ) * (ω : ℂ)
            = -Complex.I * ((2 : ℂ) * ((m / 2 : ℤ) : ℂ)) * (ω : ℂ) := by rw [h2mC]
          _ = -2 * Complex.I * ((m / 2 : ℤ) : ℂ) * (ω : ℂ) := by ring
      rw [hexp_eq]
  rw [hfilter]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
  rw [Finset.mem_filter] at hnot
  have h2r : 2 * r ∉ Finset.Icc (-N : ℤ) N := fun h => hnot ⟨hr, h⟩
  simp [filterAutocorr_eq_zero_of_not_mem_Icc hc h2r]

/-- QMF holds if and only if the even-indexed autocorrelation taps satisfy
`a_{2r} = (1/2) δ_{r, 0}`. -/
theorem satisfiesQMF_iff_filterAutocorr_even {N : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c) :
    SatisfiesQMF N c ↔
      ∀ r : ℤ, filterAutocorr N c (2 * r) = if r = 0 then (1 / 2 : ℂ) else 0 := by
  constructor
  · intro hqmf r
    by_cases hr : r ∈ Finset.Icc (-N : ℤ) N
    · have hid : ∀ x : ℝ,
          ∑ j ∈ Finset.Icc (-N : ℤ) N,
              (2 * filterAutocorr N c (2 * j)) * fourier (-j) (x : AddCircle (1 : ℝ)) =
            fourier (0 : ℤ) (x : AddCircle (1 : ℝ)) := by
        intro x
        have hx := normSq_scalingSymbol_add_pi hc (Real.pi * x)
        have hq := hqmf (Real.pi * x)
        have hqC : (‖scalingSymbol N c (Real.pi * x)‖ ^ 2 +
            ‖scalingSymbol N c (Real.pi * x + Real.pi)‖ ^ 2 : ℂ) = 1 := by
          exact_mod_cast hq
        rw [hqC] at hx
        rw [fourier_zero, hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fourier_coe_apply]
        have harg : -2 * Complex.I * (j : ℂ) * ((Real.pi * x : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) * (x : ℂ) / (1 : ℂ) := by
          push_cast
          ring
        rw [harg]
        simp only [div_one, Complex.ofReal_one]
        ring
      let f : C(AddCircle (1 : ℝ), ℂ) :=
        ∑ j ∈ Finset.Icc (-N : ℤ) N,
          (2 * filterAutocorr N c (2 * j)) • fourier (-j)
      have hf_eq : f = fourier (0 : ℤ) := by
        ext z
        induction z using QuotientAddGroup.induction_on with
        | H x =>
          simp only [f, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          exact hid x
      have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      have hfc := congr_arg (fun g : C(AddCircle (1 : ℝ), ℂ) => fourierCoeff g (-r)) hf_eq
      have hLHS : fourierCoeff f (-r) = 2 * filterAutocorr N c (2 * r) := by
        have hcoe : (⇑f : AddCircle (1 : ℝ) → ℂ) =
            ∑ j ∈ Finset.Icc (-N : ℤ) N,
              fun x : AddCircle (1 : ℝ) => ((2 * filterAutocorr N c (2 * j)) • fourier (T := (1 : ℝ)) (-j)) x := by
          ext x
          simp [f]
        rw [hcoe, fourierCoeff.sum, Finset.sum_apply]
        · have hterm : ∀ j : ℤ,
              fourierCoeff (fun x : AddCircle (1 : ℝ) =>
                  ((2 * filterAutocorr N c (2 * j)) • fourier (T := (1 : ℝ)) (-j)) x) (-r) =
                (2 * filterAutocorr N c (2 * j)) * (if (-r : ℤ) = -j then (1 : ℂ) else 0) := by
            intro j
            rw [show (fun x : AddCircle (1 : ℝ) =>
                  ((2 * filterAutocorr N c (2 * j)) • fourier (T := (1 : ℝ)) (-j)) x) =
                ((2 * filterAutocorr N c (2 * j)) • ⇑(fourier (T := (1 : ℝ)) (-j))) by rfl]
            rw [fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul, Pi.single_apply]
          calc ∑ j ∈ Finset.Icc (-N : ℤ) N,
                fourierCoeff (fun x : AddCircle (1 : ℝ) =>
                  ((2 * filterAutocorr N c (2 * j)) • fourier (T := (1 : ℝ)) (-j)) x) (-r)
              = ∑ j ∈ Finset.Icc (-N : ℤ) N,
                  (2 * filterAutocorr N c (2 * j)) * (if (-r : ℤ) = -j then (1 : ℂ) else 0) :=
                Finset.sum_congr rfl fun j _ => hterm j
            _ = 2 * filterAutocorr N c (2 * r) := by
                rw [Finset.sum_eq_single r]
                · simp
                · intro j _ hj
                  have hne : (-r : ℤ) ≠ -j := fun h => hj (by omega)
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
                · intro hnot
                  exact absurd hr hnot
        · intro j _
          exact Continuous.integrable_of_hasCompactSupport
            (ContinuousMap.continuous ((2 * filterAutocorr N c (2 * j)) • fourier (T := (1 : ℝ)) (-j)))
            (HasCompactSupport.of_compactSpace _)
      have hRHS : fourierCoeff (fourier (0 : ℤ) : C(AddCircle (1 : ℝ), ℂ)) (-r) =
          if r = 0 then (1 : ℂ) else 0 := by
        rw [fourierCoeff_fourier, Pi.single_apply]
        by_cases h0 : r = 0
        · simp [h0]
        · have hne : (-r : ℤ) ≠ 0 := by omega
          simp [h0, hne]
      rw [hLHS, hRHS] at hfc
      split_ifs with h0
      · subst h0
        simp only [↓reduceIte] at hfc
        linear_combination hfc / 2
      · simp only [h0, ↓reduceIte] at hfc
        linear_combination hfc / 2
    · have hr0 : r ≠ 0 := by
        intro h0
        subst h0
        apply hr
        simp
      have h2r : 2 * r ∉ Finset.Icc (-N : ℤ) N := by
        rw [Finset.mem_Icc] at hr ⊢
        omega
      simp only [hr0, ↓reduceIte]
      exact filterAutocorr_eq_zero_of_not_mem_Icc hc h2r
  · intro heven ω
    have hx := normSq_scalingSymbol_add_pi hc ω
    have hsum : ∑ r ∈ Finset.Icc (-N : ℤ) N,
          filterAutocorr N c (2 * r) * Complex.exp (-2 * Complex.I * (r : ℂ) * (ω : ℂ)) =
        (1 / 2 : ℂ) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · have h0 := heven 0
        simpa using h0
      · intro r _ hr
        simp [heven r, hr]
      · intro h0
        exfalso
        apply h0
        simp
    rw [hsum] at hx
    have hC : ((‖scalingSymbol N c ω‖ ^ 2 + ‖scalingSymbol N c (ω + Real.pi)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast at hx ⊢
      rw [hx]
      norm_num
    exact Complex.ofReal_injective hC

/-- A normalized scaling filter satisfying QMF vanishes at `ω = π`. -/
theorem scalingSymbol_pi_eq_zero {N : ℕ} {c : ℤ → ℂ} (hc : IsNormalizedFilter N c)
    (hqmf : SatisfiesQMF N c) :
    scalingSymbol N c Real.pi = 0 := by
  have h := hqmf 0
  rw [zero_add, scalingSymbol_zero_eq_one hc, norm_one, one_pow] at h
  have hnorm : ‖scalingSymbol N c Real.pi‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-! ## Section 2: Finite-Dimensional Space `E_M` and Lawton Transfer Operator -/

/-- Membership in `[-M, M]` is closed under negation. -/
theorem negMemIcc {M : ℕ} {n : ℤ} (hn : n ∈ Finset.Icc (-M : ℤ) M) :
    -n ∈ Finset.Icc (-M : ℤ) M := by
  rw [Finset.mem_Icc] at hn ⊢
  omega

/-- `0` always belongs to `[-M, M]`. -/
theorem zeroMemIcc (M : ℕ) : (0 : ℤ) ∈ Finset.Icc (-M : ℤ) M := by
  rw [Finset.mem_Icc]
  omega

/-- Finite-dimensional space `E_M = (Finset.Icc (-M : ℤ) M → ℂ)` of sequences supported on `[-M, M]`. -/
abbrev EM (M : ℕ) : Type := Finset.Icc (-M : ℤ) M → ℂ

/-- Standard unit basis vector `e_j : ℤ → ℂ` on the integers. -/
def eZ (j : ℤ) : ℤ → ℂ := fun n => if n = j then 1 else 0

/-- Standard unit basis vector `e_j` inside `E_M`. -/
def eVec (M : ℕ) (j : ℤ) : EM M := fun n => if n.1 = j then 1 else 0

/-- The canonical identity vector `e_0 ∈ E_M`. -/
abbrev e0 (M : ℕ) : EM M := eVec M 0

/-- Zero-extension of `u : E_M` to `ℤ → ℂ`. -/
def embedEM (M : ℕ) (u : EM M) : ℤ → ℂ :=
  fun n => if h : n ∈ Finset.Icc (-M : ℤ) M then u ⟨n, h⟩ else 0

/-- Restriction of a `ℤ → ℂ` sequence to `E_M`. -/
def restrictEM (M : ℕ) (u : ℤ → ℂ) : EM M :=
  fun n => u n.1

/-- Extending and restricting recovers `u : E_M`. -/
@[simp]
theorem restrictEM_embedEM (M : ℕ) (u : EM M) : restrictEM M (embedEM M u) = u := by
  ext n
  simp [restrictEM, embedEM, n.2]

/-- `embedEM M (eVec M j) = eZ j` whenever `j ∈ [-M, M]`. -/
theorem embedEM_eVec {M : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (-M : ℤ) M) :
    embedEM M (eVec M j) = eZ j := by
  ext n
  by_cases hn : n ∈ Finset.Icc (-M : ℤ) M
  · simp [embedEM, eVec, eZ, hn]
  · have hne : n ≠ j := fun h => hn (h ▸ hj)
    simp [embedEM, eZ, hn, hne]

/-- The `ℤ`-indexed Lawton transfer operator `(T u)_n = 2 ∑_{k=-M}^M a_{2n - k} u_k`. -/
def lawtonTransferZ (M : ℕ) (a u : ℤ → ℂ) (n : ℤ) : ℂ :=
  2 * ∑ k ∈ Finset.Icc (-M : ℤ) M, a (2 * n - k) * u k

/-- The finite-dimensional `ℂ`-linear Lawton transfer operator on `E_M`. -/
def lawtonTransfer (M : ℕ) (a : ℤ → ℂ) : EM M →ₗ[ℂ] EM M where
  toFun u n := 2 * ∑ k : Finset.Icc (-M : ℤ) M, a (2 * n.1 - k.1) * u k
  map_add' u v := by
    ext n
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ k : Finset.Icc (-M : ℤ) M, a (2 * n.1 - k.1) * (c * u k) =
        c * ∑ k : Finset.Icc (-M : ℤ) M, a (2 * n.1 - k.1) * u k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    ring

/-- On `[-M, M]`, `lawtonTransferZ` agrees with `lawtonTransfer`. -/
theorem lawtonTransferZ_embedEM (M : ℕ) (a : ℤ → ℂ) (u : EM M) {n : ℤ}
    (hn : n ∈ Finset.Icc (-M : ℤ) M) :
    lawtonTransferZ M a (embedEM M u) n = lawtonTransfer M a u ⟨n, hn⟩ := by
  simp only [lawtonTransferZ, lawtonTransfer, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.Icc (-M : ℤ) M) (fun k => a (2 * n - k) * embedEM M u k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [embedEM, k.2]

/-- If `supp(a) ⊆ [-N, N]` and `M ≥ N`, then `supp(lawtonTransferZ M a u) ⊆ [-M, M]`. -/
theorem lawtonTransferZ_supp_subset {N M : ℕ} {a : ℤ → ℂ}
    (ha : ∀ m : ℤ, m ∉ Finset.Icc (-N : ℤ) N → a m = 0) (hNM : N ≤ M)
    (u : ℤ → ℂ) {n : ℤ} (hn : n ∉ Finset.Icc (-M : ℤ) M) :
    lawtonTransferZ M a u n = 0 := by
  unfold lawtonTransferZ
  rw [Finset.mem_Icc] at hn
  have hzero : ∑ k ∈ Finset.Icc (-M : ℤ) M, a (2 * n - k) * u k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hnot : 2 * n - k ∉ Finset.Icc (-N : ℤ) N := by
      rw [Finset.mem_Icc]
      omega
    simp [ha (2 * n - k) hnot]
  rw [hzero, mul_zero]

/-- Under `supp(a) ⊆ [-N, N]` and `M ≥ N`, `embedEM` intertwines `lawtonTransfer` and `lawtonTransferZ`. -/
theorem embedEM_lawtonTransfer {N M : ℕ} {a : ℤ → ℂ}
    (ha : ∀ m : ℤ, m ∉ Finset.Icc (-N : ℤ) N → a m = 0) (hNM : N ≤ M) (u : EM M) :
    embedEM M (lawtonTransfer M a u) = lawtonTransferZ M a (embedEM M u) := by
  ext n
  by_cases hn : n ∈ Finset.Icc (-M : ℤ) M
  · simp [embedEM, hn, lawtonTransferZ_embedEM]
  · simp [embedEM, hn, (lawtonTransferZ_supp_subset ha hNM (embedEM M u) hn).symm]

/-- Under the even-tap QMF condition `a_{2r} = (1/2) δ_{r, 0}`, `lawtonTransfer` fixes `e_0`. -/
theorem lawtonTransfer_e0 (M : ℕ) {a : ℤ → ℂ}
    (ha : ∀ r : ℤ, a (2 * r) = if r = 0 then (1 / 2 : ℂ) else 0) :
    lawtonTransfer M a (e0 M) = e0 M := by
  ext n
  simp only [lawtonTransfer, LinearMap.coe_mk, AddHom.coe_mk, e0, eVec]
  rw [Finset.sum_eq_single ⟨0, zeroMemIcc M⟩]
  · simp only [sub_zero, ha n.1]
    split_ifs <;> ring
  · intro k _ hk
    have hne : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Under `a_{2r} = (1/2) δ_{r, 0}`, `lawtonTransferZ` fixes `eZ 0` on all of `ℤ`. -/
theorem lawtonTransferZ_e0 (M : ℕ) {a : ℤ → ℂ}
    (ha : ∀ r : ℤ, a (2 * r) = if r = 0 then (1 / 2 : ℂ) else 0) :
    lawtonTransferZ M a (eZ 0) = eZ 0 := by
  ext n
  simp only [lawtonTransferZ, eZ]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp only [sub_zero, ↓reduceIte, mul_one, ha n]
    split_ifs <;> ring
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact absurd (zeroMemIcc M) hnot

/-- Conjugate-reflection involution `u*(n) = conj(u(-n))` on `E_M`. -/
def hermitianConjEM (M : ℕ) (u : EM M) : EM M :=
  fun n => star (u ⟨-n.1, negMemIcc n.2⟩)

/-- Hermitian symmetry predicate `u(-n) = conj(u(n))` on `E_M`. -/
def IsHermitianEM (M : ℕ) (u : EM M) : Prop :=
  hermitianConjEM M u = u

/-- Hermitian symmetry predicate `u(-n) = conj(u(n))` on `ℤ → ℂ`. -/
def IsHermitianZ (u : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, u (-n) = star (u n)

/-- `hermitianConjEM` is an involution on `E_M`. -/
@[simp]
theorem hermitianConjEM_hermitianConjEM (M : ℕ) (u : EM M) :
    hermitianConjEM M (hermitianConjEM M u) = u := by
  ext n
  simp [hermitianConjEM]

/-- When `a` is Hermitian (`a(-m) = conj(a(m))`), `lawtonTransfer` commutes with `hermitianConjEM`. -/
theorem lawtonTransfer_hermitianConjEM (M : ℕ) {a : ℤ → ℂ} (ha : ∀ m : ℤ, a (-m) = star (a m))
    (u : EM M) :
    lawtonTransfer M a (hermitianConjEM M u) = hermitianConjEM M (lawtonTransfer M a u) := by
  ext n
  simp only [lawtonTransfer, LinearMap.coe_mk, AddHom.coe_mk, hermitianConjEM, star_mul, star_sum,
    show (star (2 : ℂ) = 2) by simp, mul_comm _ (2 : ℂ)]
  congr 1
  refine Finset.sum_bij (fun (k : Finset.Icc (-M : ℤ) M) _ =>
      (⟨-k.1, negMemIcc k.2⟩ : Finset.Icc (-M : ℤ) M)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h
    ext
    have hval := congrArg Subtype.val h
    dsimp at hval
    omega
  · intro k _
    exact ⟨⟨-k.1, negMemIcc k.2⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩
  · intro k _
    dsimp
    have hneg : 2 * (-n.1) - (-k.1) = -(2 * n.1 - k.1) := by ring
    rw [hneg, ha (2 * n.1 - k.1)]
    simp [mul_comm]

/-- When `a` is Hermitian, `lawtonTransfer` preserves Hermitian symmetry `IsHermitianEM`. -/
theorem lawtonTransfer_preserves_hermitian (M : ℕ) {a : ℤ → ℂ} (ha : ∀ m : ℤ, a (-m) = star (a m))
    {u : EM M} (hu : IsHermitianEM M u) :
    IsHermitianEM M (lawtonTransfer M a u) := by
  unfold IsHermitianEM at hu ⊢
  rw [← lawtonTransfer_hermitianConjEM M ha u, hu]

/-- Every fixed vector of a Hermitian-commuting transfer operator splits into real-linear
combinations of two Hermitian fixed vectors. -/
theorem fixed_hermitian_decomposition (M : ℕ) {a : ℤ → ℂ}
    (ha : ∀ m : ℤ, a (-m) = star (a m)) {u : EM M} (hu : lawtonTransfer M a u = u) :
    ∃ uH uS : EM M,
      IsHermitianEM M uH ∧ IsHermitianEM M uS ∧
      lawtonTransfer M a uH = uH ∧ lawtonTransfer M a uS = uS ∧
      u = uH + Complex.I • uS := by
  let uH : EM M := (1 / 2 : ℂ) • (u + hermitianConjEM M u)
  let uS : EM M := (-(Complex.I / 2)) • (u - hermitianConjEM M u)
  have hconj_fix : lawtonTransfer M a (hermitianConjEM M u) = hermitianConjEM M u := by
    rw [lawtonTransfer_hermitianConjEM M ha u, hu]
  refine ⟨uH, uS, ?_, ?_, ?_, ?_, ?_⟩
  · ext n
    have hnn : (⟨-(-n.1), negMemIcc (negMemIcc n.2)⟩ : Finset.Icc (-M : ℤ) M) = n :=
      Subtype.ext (by simp)
    simp only [uH, hermitianConjEM, Pi.smul_apply, Pi.add_apply, smul_eq_mul, star_mul,
      star_add, star_star, hnn]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hhalf]
    ring
  · ext n
    have hnn : (⟨-(-n.1), negMemIcc (negMemIcc n.2)⟩ : Finset.Icc (-M : ℤ) M) = n :=
      Subtype.ext (by simp)
    simp only [uS, hermitianConjEM, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, star_mul,
      star_sub, star_star, hnn]
    have hcoeff : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp
      ring
    rw [hcoeff]
    ring
  · simp only [uH, map_smul, map_add, hu, hconj_fix]
  · simp only [uS, map_smul, map_sub, hu, hconj_fix]
  · ext n
    simp only [uH, uS, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc u n
        = (1 / 2 : ℂ) * (u n + hermitianConjEM M u n) -
            (Complex.I * Complex.I) * ((u n - hermitianConjEM M u n) / 2) := by
          rw [Complex.I_mul_I]
          ring
      _ = (1 / 2 : ℂ) * (u n + hermitianConjEM M u n) +
            Complex.I * (-(Complex.I / 2) * (u n - hermitianConjEM M u n)) := by
          ring

/-- The trigonometric polynomial `U(ω) = ∑_{n=-M}^M u_n e^{-i n ω}` of `u : E_M`. -/
noncomputable def trigPolyEM (M : ℕ) (u : EM M) (ω : ℝ) : ℂ :=
  ∑ n : Finset.Icc (-M : ℤ) M, u n * Complex.exp (-Complex.I * (n.1 : ℂ) * (ω : ℂ))

/-- The trigonometric polynomial `U(ω) = ∑_{n=-M}^M u_n e^{-i n ω}` of `u : ℤ → ℂ`. -/
noncomputable def trigPolyZ (M : ℕ) (u : ℤ → ℂ) (ω : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-M : ℤ) M, u n * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ))

/-- `trigPolyEM` and `trigPolyZ` agree via `embedEM` and `restrictEM`. -/
theorem trigPolyEM_eq_trigPolyZ (M : ℕ) (u : EM M) (ω : ℝ) :
    trigPolyEM M u ω = trigPolyZ M (embedEM M u) ω := by
  unfold trigPolyEM trigPolyZ
  rw [← Finset.sum_coe_sort (Finset.Icc (-M : ℤ) M)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [embedEM, n.2]

/-- `trigPolyEM M u` is continuous on `ℝ`. -/
theorem continuous_trigPolyEM (M : ℕ) (u : EM M) : Continuous (trigPolyEM M u) := by
  unfold trigPolyEM
  refine continuous_finsetSum _ fun n _ => ?_
  refine Continuous.mul continuous_const ?_
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- `trigPolyEM M u` is `2π`-periodic. -/
theorem trigPolyEM_add_two_pi (M : ℕ) (u : EM M) (ω : ℝ) :
    trigPolyEM M u (ω + 2 * Real.pi) = trigPolyEM M u ω := by
  unfold trigPolyEM
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have h : -Complex.I * (n.1 : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (n.1 : ℂ) * (ω : ℂ) + ((-n.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `trigPolyZ M u` is `2π`-periodic. -/
theorem trigPolyZ_add_two_pi (M : ℕ) (u : ℤ → ℂ) (ω : ℝ) :
    trigPolyZ M u (ω + 2 * Real.pi) = trigPolyZ M u ω := by
  unfold trigPolyZ
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have h : -Complex.I * (n : ℂ) * ((ω + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (n : ℂ) * (ω : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `trigPolyEM M (e0 M) ω = 1` everywhere. -/
@[simp]
theorem trigPolyEM_e0 (M : ℕ) (ω : ℝ) : trigPolyEM M (e0 M) ω = 1 := by
  unfold trigPolyEM e0 eVec
  rw [Finset.sum_eq_single ⟨0, zeroMemIcc M⟩]
  · simp
  · intro n _ hn
    have hne : n.1 ≠ 0 := fun h => hn (Subtype.ext h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- `trigPolyEM M` is linear in `u`. -/
theorem trigPolyEM_add (M : ℕ) (u v : EM M) (ω : ℝ) :
    trigPolyEM M (u + v) ω = trigPolyEM M u ω + trigPolyEM M v ω := by
  simp only [trigPolyEM, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `trigPolyEM M` preserves subtraction. -/
theorem trigPolyEM_sub (M : ℕ) (u v : EM M) (ω : ℝ) :
    trigPolyEM M (u - v) ω = trigPolyEM M u ω - trigPolyEM M v ω := by
  simp only [trigPolyEM, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `trigPolyEM M` preserves scalar multiplication. -/
theorem trigPolyEM_smul (M : ℕ) (c : ℂ) (u : EM M) (ω : ℝ) :
    trigPolyEM M (c • u) ω = c * trigPolyEM M u ω := by
  simp only [trigPolyEM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- If `u` is Hermitian on `E_M`, its trigonometric polynomial `U(ω)` is real-valued. -/
theorem trigPolyEM_hermitian_im_eq_zero (M : ℕ) {u : EM M} (hu : IsHermitianEM M u) (ω : ℝ) :
    (trigPolyEM M u ω).im = 0 := by
  have hstar : star (trigPolyEM M u ω) = trigPolyEM M u ω := by
    unfold trigPolyEM
    rw [star_sum]
    refine Finset.sum_bij (fun n _ => ⟨-n.1, negMemIcc n.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro n₁ _ n₂ _ h; ext; have hv := congrArg Subtype.val h; dsimp at hv; omega
    · intro n _; exact ⟨⟨-n.1, negMemIcc n.2⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩
    · intro n _
      rw [star_mul]
      have hcoef : star (u n) = u ⟨-n.1, negMemIcc n.2⟩ := by
        simpa [hermitianConjEM] using congrFun hu ⟨-n.1, negMemIcc n.2⟩
      have hexp : star (Complex.exp (-Complex.I * (n.1 : ℂ) * (ω : ℂ))) =
          Complex.exp (-Complex.I * ((-n.1 : ℤ) : ℂ) * (ω : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
      rw [hcoef, hexp, mul_comm]
  have him : -(trigPolyEM M u ω).im = (trigPolyEM M u ω).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hstar
  linarith

/-- Fourier transfer identity:
`(T U)(ω) = |m_0(ω/2)|^2 U(ω/2) + |m_0(ω/2 + π)|^2 U(ω/2 + π)`. -/
theorem trigPolyEM_lawtonTransfer {N M : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c) (hNM : N ≤ M)
    (u : EM M) (ω : ℝ) :
    trigPolyEM M (lawtonTransfer M (filterAutocorr N c) u) ω =
      (‖scalingSymbol N c (ω / 2)‖ ^ 2 : ℂ) * trigPolyEM M u (ω / 2) +
        (‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 : ℂ) *
          trigPolyEM M u (ω / 2 + Real.pi) := by
  have hL : trigPolyEM M (lawtonTransfer M (filterAutocorr N c) u) ω =
      ∑ k : Finset.Icc (-M : ℤ) M,
        u k * (2 * ∑ n : Finset.Icc (-M : ℤ) M,
          filterAutocorr N c (2 * n.1 - k.1) * Complex.exp (-Complex.I * (n.1 : ℂ) * (ω : ℂ))) := by
    unfold trigPolyEM lawtonTransfer
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hstep : ∀ n : Finset.Icc (-M : ℤ) M,
        2 * (∑ k : Finset.Icc (-M : ℤ) M, filterAutocorr N c (2 * n.1 - k.1) * u k) *
            Complex.exp (-Complex.I * (n.1 : ℂ) * (ω : ℂ)) =
          ∑ k : Finset.Icc (-M : ℤ) M,
            2 * (u k * (filterAutocorr N c (2 * n.1 - k.1) *
              Complex.exp (-Complex.I * (n.1 : ℂ) * (ω : ℂ)))) := by
      intro n
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hR : (‖scalingSymbol N c (ω / 2)‖ ^ 2 : ℂ) * trigPolyEM M u (ω / 2) +
        (‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 : ℂ) * trigPolyEM M u (ω / 2 + Real.pi) =
      ∑ k : Finset.Icc (-M : ℤ) M,
        u k * ∑ m ∈ Finset.Icc (-N : ℤ) N,
          filterAutocorr N c m *
            (Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ))) := by
    rw [normSq_scalingSymbol_eq_sum_filterAutocorr hc (ω / 2),
      normSq_scalingSymbol_eq_sum_filterAutocorr hc (ω / 2 + Real.pi)]
    unfold trigPolyEM
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp1 : Complex.exp (-Complex.I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k.1 : ℂ) * ((ω / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp (-Complex.I * (m : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k.1 : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) *
            (u k * Complex.exp (-Complex.I * (k.1 : ℂ) * ((ω / 2 : ℝ) : ℂ))) +
          filterAutocorr N c m * Complex.exp (-Complex.I * (m : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)) *
            (u k * Complex.exp (-Complex.I * (k.1 : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)))
        = u k * (filterAutocorr N c m *
            (Complex.exp (-Complex.I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (k.1 : ℂ) * ((ω / 2 : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * (m : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (k.1 : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)))) := by ring
      _ = u k * (filterAutocorr N c m *
            (Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ)))) := by
          rw [hexp1, hexp2]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hsplit : ∀ m : ℤ,
      filterAutocorr N c m *
          (Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((m + k.1 : ℤ) : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ))) =
        if (m + k.1) % 2 = 0 then
          2 * (filterAutocorr N c m *
            Complex.exp (-Complex.I * (((m + k.1) / 2 : ℤ) : ℂ) * (ω : ℂ)))
        else 0 := by
    intro m
    rcases Int.emod_two_eq_zero_or_one (m + k.1) with hmk | hmk
    · simp only [hmk, ↓reduceIte]
      obtain ⟨n, hn⟩ : ∃ n : ℤ, m + k.1 = 2 * n := ⟨(m + k.1) / 2, by omega⟩
      have hdiv : (m + k.1) / 2 = n := by omega
      rw [hdiv, hn]
      have ha1 : -Complex.I * ((2 * n : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) =
          -Complex.I * (n : ℂ) * (ω : ℂ) := by
        push_cast
        ring
      have ha2 : -Complex.I * ((2 * n : ℤ) : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ) =
          -Complex.I * (n : ℂ) * (ω : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [ha1, ha2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      ring
    · simp only [hmk, one_ne_zero, ↓reduceIte]
      obtain ⟨n, hn⟩ : ∃ n : ℤ, m + k.1 = 2 * n + 1 := ⟨(m + k.1) / 2, by omega⟩
      rw [hn]
      have ha2 : -Complex.I * ((2 * n + 1 : ℤ) : ℂ) * ((ω / 2 + Real.pi : ℝ) : ℂ) =
          -Complex.I * ((2 * n + 1 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) +
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-(Real.pi * Complex.I)) := by
        push_cast
        ring
      rw [ha2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
  simp_rw [hsplit]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_coe_sort (Finset.Icc (-M : ℤ) M)
    (fun n => filterAutocorr N c (2 * n - k.1) * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)))]
  have hsub : ∑ n ∈ Finset.Icc (-M : ℤ) M,
        filterAutocorr N c (2 * n - k.1) * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) =
      ∑ n ∈ (Finset.Icc (-M : ℤ) M).filter (fun n => 2 * n - k.1 ∈ Finset.Icc (-N : ℤ) N),
        filterAutocorr N c (2 * n - k.1) * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn => ?_
    rw [Finset.mem_filter] at hn
    have hnot : 2 * n - k.1 ∉ Finset.Icc (-N : ℤ) N := fun h => hn ⟨‹_›, h⟩
    simp [filterAutocorr_eq_zero_of_not_mem_Icc hc hnot]
  rw [hsub]
  refine Finset.sum_bij (fun n _ => 2 * n - k.1) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    refine Finset.mem_filter.mpr ⟨hn.2, ?_⟩
    omega
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hk := Finset.mem_Icc.mp k.2
    refine ⟨(m + k.1) / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · omega
  · intro n _
    have hdiv : (2 * n - k.1 + k.1) / 2 = n := by omega
    rw [hdiv]

/-- Fourier positivity preservation: if `u` is Hermitian with non-negative Fourier symbol
`U(θ) ≥ 0`, then `((T u)(ω)).re ≥ 0` everywhere. -/
theorem trigPolyEM_lawtonTransfer_nonneg {N M : ℕ} {c : ℤ → ℂ} (hc : HasFilterSupport N c)
    (hNM : N ≤ M) {u : EM M} (hu : IsHermitianEM M u)
    (hpos : ∀ θ : ℝ, 0 ≤ (trigPolyEM M u θ).re) (ω : ℝ) :
    0 ≤ (trigPolyEM M (lawtonTransfer M (filterAutocorr N c) u) ω).re := by
  rw [trigPolyEM_lawtonTransfer hc hNM u ω]
  have him1 := trigPolyEM_hermitian_im_eq_zero M hu (ω / 2)
  have him2 := trigPolyEM_hermitian_im_eq_zero M hu (ω / 2 + Real.pi)
  have hre : ((‖scalingSymbol N c (ω / 2)‖ ^ 2 : ℂ) * trigPolyEM M u (ω / 2) +
        (‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 : ℂ) *
          trigPolyEM M u (ω / 2 + Real.pi)).re =
      ‖scalingSymbol N c (ω / 2)‖ ^ 2 * (trigPolyEM M u (ω / 2)).re +
        ‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 * (trigPolyEM M u (ω / 2 + Real.pi)).re := by
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, him1, him2, zero_mul, sub_zero]
  rw [hre]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hpos (ω / 2)))
    (mul_nonneg (sq_nonneg _) (hpos (ω / 2 + Real.pi)))

/-- Under normalization `∑ c_k = 1` and QMF, `lawtonTransfer` preserves the coordinate sum
`∑ n, (T u)_n = ∑ n, u_n`. -/
theorem sum_lawtonTransfer {N M : ℕ} {c : ℤ → ℂ} (hc : IsNormalizedFilter N c)
    (hqmf : SatisfiesQMF N c) (hNM : N ≤ M) (u : EM M) :
    ∑ n : Finset.Icc (-M : ℤ) M, lawtonTransfer M (filterAutocorr N c) u n =
      ∑ n : Finset.Icc (-M : ℤ) M, u n := by
  have h0 := trigPolyEM_lawtonTransfer hc.1 hNM u 0
  have hL : trigPolyEM M (lawtonTransfer M (filterAutocorr N c) u) 0 =
      ∑ n : Finset.Icc (-M : ℤ) M, lawtonTransfer M (filterAutocorr N c) u n := by
    simp [trigPolyEM]
  have hR0 : trigPolyEM M u (0 / 2) = ∑ n : Finset.Icc (-M : ℤ) M, u n := by
    simp [trigPolyEM]
  have hm0 : scalingSymbol N c (0 / 2) = 1 := by
    rw [zero_div]
    exact scalingSymbol_zero_eq_one hc
  have hmpi : scalingSymbol N c (0 / 2 + Real.pi) = 0 := by
    rw [zero_div, zero_add]
    exact scalingSymbol_pi_eq_zero hc hqmf
  rw [hL, hR0, hm0, hmpi] at h0
  simpa using h0

/-- A trigonometric polynomial on `[-M, M]` vanishes identically iff all coefficients vanish. -/
theorem trigPolyEM_eq_zero_iff (M : ℕ) (u : EM M) :
    (∀ ω : ℝ, trigPolyEM M u ω = 0) ↔ u = 0 := by
  constructor
  · intro hzero
    have hid : ∀ x : ℝ,
        ∑ n ∈ Finset.Icc (-M : ℤ) M,
            embedEM M u n * fourier (-n) (x : AddCircle (1 : ℝ)) = 0 := by
      intro x
      have hx := hzero (2 * Real.pi * x)
      rw [trigPolyEM_eq_trigPolyZ] at hx
      rw [← hx]
      unfold trigPolyZ
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fourier_coe_apply]
      congr 2
      push_cast
      ring
    let f : C(AddCircle (1 : ℝ), ℂ) :=
      ∑ n ∈ Finset.Icc (-M : ℤ) M, embedEM M u n • fourier (-n)
    have hf_eq : f = 0 := by
      ext z
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        simp only [f, ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_zero,
          Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        exact hid x
    ext m
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have hfc := congr_arg (fun g : C(AddCircle (1 : ℝ), ℂ) => fourierCoeff g (-m.1)) hf_eq
    have hcoe : (⇑f : AddCircle (1 : ℝ) → ℂ) =
        ∑ n ∈ Finset.Icc (-M : ℤ) M,
          (fun x : AddCircle (1 : ℝ) => (embedEM M u n • fourier (T := (1 : ℝ)) (-n)) x) := by
      ext x
      simp [f]
    have hLHS : fourierCoeff f (-m.1) = u m := by
      rw [hcoe, fourierCoeff.sum, Finset.sum_apply]
      · have hterm : ∀ n : ℤ,
            fourierCoeff
              (fun x : AddCircle (1 : ℝ) => (embedEM M u n • fourier (T := (1 : ℝ)) (-n)) x)
              (-m.1) =
              embedEM M u n * (if (-m.1 : ℤ) = -n then (1 : ℂ) else 0) := by
          intro n
          rw [show (fun x : AddCircle (1 : ℝ) =>
                (embedEM M u n • fourier (T := (1 : ℝ)) (-n)) x) =
              (embedEM M u n • ⇑(fourier (T := (1 : ℝ)) (-n))) by rfl]
          rw [fourierCoeff.const_smul, fourierCoeff_fourier, smul_eq_mul, Pi.single_apply]
        calc ∑ n ∈ Finset.Icc (-M : ℤ) M,
              fourierCoeff
                (fun x : AddCircle (1 : ℝ) => (embedEM M u n • fourier (T := (1 : ℝ)) (-n)) x)
                (-m.1)
            = ∑ n ∈ Finset.Icc (-M : ℤ) M,
                embedEM M u n * (if (-m.1 : ℤ) = -n then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun n _ => hterm n
          _ = u m := by
              rw [Finset.sum_eq_single m.1]
              · simp [embedEM, m.2]
              · intro n _ hn
                have hne : (-m.1 : ℤ) ≠ -n := fun h => hn (by omega)
                rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
              · intro hnot
                exact absurd m.2 hnot
      · intro n _
        exact Continuous.integrable_of_hasCompactSupport
          (ContinuousMap.continuous (embedEM M u n • fourier (T := (1 : ℝ)) (-n)))
          (HasCompactSupport.of_compactSpace _)
    have hRHS : fourierCoeff (0 : C(AddCircle (1 : ℝ), ℂ)) (-m.1) = 0 := by
      simp [fourierCoeff]
    rw [hLHS, hRHS] at hfc
    exact hfc
  · rintro rfl ω
    simp [trigPolyEM]

/-- A non-zero trigonometric polynomial on `[-M, M]` has finitely many zeros in `[0, 2π)`. -/
theorem trigPolyEM_roots_finite (M : ℕ) {u : EM M} (hu : u ≠ 0) :
    { ω ∈ Set.Ico 0 (2 * Real.pi) | trigPolyEM M u ω = 0 }.Finite := by
  let P : Polynomial ℂ :=
    ∑ j ∈ Finset.range (2 * M + 1),
      Polynomial.C (embedEM M u ((j : ℤ) - M)) * Polynomial.X ^ j
  have hP_ne : P ≠ 0 := by
    by_contra hP0
    have hu0 : u = 0 := by
      ext n
      have hn := Finset.mem_Icc.mp n.2
      let j : ℕ := (n.1 + M).toNat
      have hj_lt : j < 2 * M + 1 := by omega
      have hj_eq : (j : ℤ) - M = n.1 := by omega
      have hcoeff : P.coeff j = u n := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp [hj_eq, embedEM, n.2]
        · intro i _ hi
          simp [hi.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hj_lt) hnot
      rw [hP0, Polynomial.coeff_zero] at hcoeff
      exact hcoeff.symm
    exact hu hu0
  have heval : ∀ ω : ℝ,
      Complex.exp (-Complex.I * (M : ℂ) * (ω : ℂ)) * trigPolyEM M u ω =
        Polynomial.eval (Complex.exp (-Complex.I * (ω : ℂ))) P := by
    intro ω
    unfold trigPolyEM
    rw [Finset.mul_sum, Polynomial.eval_finsetSum]
    have hcoe : (∑ n : Finset.Icc (-M : ℤ) M,
        Complex.exp (-Complex.I * (M : ℂ) * (ω : ℂ)) *
          (u n * Complex.exp (-Complex.I * (n.1 : ℂ) * (ω : ℂ)))) =
      ∑ n ∈ Finset.Icc (-M : ℤ) M,
        Complex.exp (-Complex.I * (M : ℂ) * (ω : ℂ)) *
          (embedEM M u n * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ))) := by
      rw [← Finset.sum_coe_sort (Finset.Icc (-M : ℤ) M)
        (fun n => Complex.exp (-Complex.I * (M : ℂ) * (ω : ℂ)) *
          (embedEM M u n * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ))))]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [embedEM, n.2]
    rw [hcoe]
    refine Finset.sum_bij (fun n _ => (n + M).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    · intro n₁ hn₁ n₂ hn₂ h
      rw [Finset.mem_Icc] at hn₁ hn₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - M, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hj_eq : (((n + M).toNat : ℤ) - M) = n := by omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hj_eq]
      rw [← Complex.exp_nat_mul]
      have hnat : ((n + M).toNat : ℂ) = ((n + M : ℤ) : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      calc Complex.exp (-Complex.I * (M : ℂ) * (ω : ℂ)) *
            (embedEM M u n * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)))
          = embedEM M u n *
              (Complex.exp (-Complex.I * (M : ℂ) * (ω : ℂ)) *
                Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ))) := by ring
        _ = embedEM M u n * Complex.exp (-Complex.I * ((n + M : ℤ) : ℂ) * (ω : ℂ)) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
        _ = embedEM M u n *
              Complex.exp (((n + M).toNat : ℂ) * (-Complex.I * (ω : ℂ))) := by
            rw [hnat]
            congr 2
            ring
  have hinj : Set.InjOn (fun ω : ℝ => Complex.exp (-Complex.I * (ω : ℂ)))
      (Set.Ico 0 (2 * Real.pi)) := by
    intro ω₁ h₁ ω₂ h₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have him : -ω₁ = -ω₂ + (k : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hk
      simpa [Complex.add_im, Complex.mul_im] using h
    have hk0 : k = 0 := by
      rcases h₁ with ⟨h1l, h1u⟩
      rcases h₂ with ⟨h2l, h2u⟩
      have hlt : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
      have hgt : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [hk0] at him
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    linarith
  let g : Set.Ico 0 (2 * Real.pi) → ℂ := fun x => Complex.exp (-Complex.I * (x.1 : ℂ))
  have hginj : Function.Injective g := fun x y h => Subtype.ext (hinj x.2 y.2 h)
  have hpre : (g ⁻¹' (P.roots.toFinset : Set ℂ)).Finite :=
    (Finset.finite_toSet P.roots.toFinset).preimage (fun x _ y _ h => hginj h)
  have hsub : { ω ∈ Set.Ico 0 (2 * Real.pi) | trigPolyEM M u ω = 0 } ⊆
      Subtype.val '' (g ⁻¹' (P.roots.toFinset : Set ℂ)) := by
    intro ω hω
    refine ⟨⟨ω, hω.1⟩, ?_, rfl⟩
    simp only [g, Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots',
      ne_eq, Polynomial.IsRoot.def]
    refine ⟨hP_ne, ?_⟩
    rw [← heval ω, hω.2, mul_zero]
  exact (hpre.image Subtype.val).subset hsub

/-! ## Section 3: Compactly Supported Refinable `L²(ℝ)` Functions and Lawton's Criterion -/

private lemma periodic_add_int_mul {f : ℝ → ℂ} {T : ℝ} (hT : ∀ θ : ℝ, f (θ + T) = f θ)
    (k : ℤ) (θ : ℝ) : f (θ + T * k) = f θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk : θ + T * (((k : ℤ) + 1 : ℤ) : ℝ) = (θ + T * ((k : ℕ) : ℝ)) + T := by
      push_cast
      ring
    rw [hk, hT]
    simpa using ih
  | pred k ih =>
    have h := hT (θ + T * ((-(k : ℤ) - 1 : ℤ) : ℝ))
    have hk1 : θ + T * ((-(k : ℤ) - 1 : ℤ) : ℝ) + T = θ + -(T * ((k : ℤ) : ℝ)) := by
      push_cast
      ring
    rw [hk1] at h
    have hih : f (θ + -(T * ((k : ℤ) : ℝ))) = f θ := by simpa using ih
    rw [hih] at h
    simpa using h.symm

private lemma qmp_two_mul_sub (k : ℝ) :
    Measure.QuasiMeasurePreserving (fun x : ℝ => 2 * x - k) volume volume := by
  have qmp1 : Measure.QuasiMeasurePreserving (fun x : ℝ => (2 : ℝ) • x) volume volume := by
    refine ⟨measurable_const_smul (2 : ℝ), ?_⟩
    have hmap : Measure.map (fun x : ℝ => (2 : ℝ) • x) (volume : Measure ℝ) =
        ENNReal.ofReal |(2⁻¹ : ℝ)| • (volume : Measure ℝ) := by
      simpa [Module.finrank_self, pow_one] using
        Measure.map_addHaar_smul (volume : Measure ℝ) two_ne_zero
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  have qmp2 : Measure.QuasiMeasurePreserving (fun y : ℝ => y - k) volume volume :=
    (measurePreserving_sub_right (volume : Measure ℝ) k).quasiMeasurePreserving
  simpa [Function.comp_def, smul_eq_mul] using qmp2.comp qmp1

/-- A compactly supported `L²(ℝ)` scaling function satisfying the two-scale refinement equation
`φ(x) = 2 ∑_{k=0}^N c_k φ(2x - k)` almost everywhere. -/
structure RefinableCompactL2 (N : ℕ) (c : ℤ → ℂ) where
  -- The underlying scaling function `ℝ → ℂ`.
  φ : ℝ → ℂ
  -- Square-integrability `φ ∈ L²(ℝ)`.
  memLp_two : MemLp φ 2 volume
  -- Compact support bound radius `R` (`supp φ ⊆ [-R, R]`).
  support_radius : ℕ
  -- Almost-everywhere vanishing outside `[-support_radius, support_radius]`.
  supp_ae : ∀ᵐ x ∂volume, x ∉ Set.Icc (-(support_radius : ℝ)) support_radius → φ x = 0
  -- Almost-everywhere two-scale dilation identity `φ(x) = 2 ∑_{k=0}^N c_k φ(2x - k)`.
  refinement_ae : ∀ᵐ x ∂volume, φ x = 2 * ∑ k ∈ Finset.Icc (0 : ℤ) N, c k * φ (2 * x - k)

/-- Translating an `L²(ℝ)` function preserves `MemLp · 2 volume`. -/
theorem memLp_two_translate {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (t : ℝ) :
    MemLp (fun x => φ (x - t)) 2 volume :=
  hφ.comp_measurePreserving (measurePreserving_sub_right volume t)

/-- Conjugating and translating an `L²(ℝ)` function preserves `MemLp · 2 volume`. -/
theorem memLp_two_star_translate {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (t : ℝ) :
    MemLp (fun x => star (φ (x - t))) 2 volume := by
  have htr := memLp_two_translate hφ t
  have hcomp := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' htr
  simpa [Function.comp_def, Complex.conjCLE_apply] using hcomp

/-- Scaling by `2` and translating an `L²(ℝ)` function preserves `MemLp · 2 volume`. -/
theorem memLp_two_two_mul_sub {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (t : ℝ) :
    MemLp (fun x : ℝ => φ (2 * x - t)) 2 volume := by
  let s : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 (2 : ℝ) two_ne_zero)).toMeasurableEquiv
  have hs : ∀ x : ℝ, s x = 2 * x := fun x => by simp [s, smul_eq_mul]
  have hs_eq : (⇑s : ℝ → ℝ) = fun x : ℝ => 2 * x := funext hs
  have hmap : Measure.map s (volume : Measure ℝ) =
      ENNReal.ofReal |(2⁻¹ : ℝ)| • (volume : Measure ℝ) := by
    rw [hs_eq]
    simpa [Module.finrank_self, pow_one] using
      Measure.map_addHaar_smul (volume : Measure ℝ) two_ne_zero
  have h2x : MemLp (fun x : ℝ => φ (2 * x)) 2 volume := by
    have hm : MemLp (φ ∘ s) 2 volume := by
      rw [← s.memLp_map_measure_iff, hmap]
      exact hφ.smul_measure (by simp)
    simpa [Function.comp_def, hs] using hm
  have hshift := h2x.comp_measurePreserving (measurePreserving_sub_right volume (t / 2))
  have hfun : (fun x : ℝ => φ (2 * x - t)) = (fun x => φ (2 * x)) ∘ (fun x => x - t / 2) := by
    ext x
    simp [mul_sub, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [hfun]
  exact hshift

/-- Any compactly supported `L²(ℝ)` refinable function is supported almost everywhere in `[0, N]`. -/
theorem RefinableCompactL2.supp_Icc_ae {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c) :
    ∀ᵐ x ∂volume, x ∉ Set.Icc (0 : ℝ) N → φ.φ x = 0 := by
  let R : ℝ := max (φ.support_radius : ℝ) N
  have hR_nonneg : 0 ≤ R := le_max_of_le_right (Nat.cast_nonneg N)
  have hstep : ∀ m : ℕ,
      ∀ᵐ x ∂volume, x ∉ Set.Icc (-R / 2 ^ m) ((N : ℝ) + R / 2 ^ m) → φ.φ x = 0 := by
    intro m
    induction m with
    | zero =>
      filter_upwards [φ.supp_ae] with x hx hnot
      apply hx
      intro hin
      apply hnot
      simp only [pow_zero, div_one, Set.mem_Icc] at hin ⊢
      have hsr : (φ.support_radius : ℝ) ≤ R := le_max_left _ _
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      exact ⟨by linarith, by linarith⟩
    | succ m ih =>
      have hqmp : ∀ k ∈ Finset.Icc (0 : ℤ) N,
          ∀ᵐ x ∂volume, (2 * x - (k : ℝ)) ∉ Set.Icc (-R / 2 ^ m) ((N : ℝ) + R / 2 ^ m) →
            φ.φ (2 * x - k) = 0 :=
        fun k _ => (qmp_two_mul_sub (k : ℝ)).ae ih
      have hqmp' : ∀ᵐ x ∂volume, ∀ k ∈ Finset.Icc (0 : ℤ) N,
          (2 * x - (k : ℝ)) ∉ Set.Icc (-R / 2 ^ m) ((N : ℝ) + R / 2 ^ m) →
            φ.φ (2 * x - k) = 0 :=
        (ae_ball_iff (Finset.countable_toSet (Finset.Icc (0 : ℤ) N))).mpr hqmp
      filter_upwards [φ.refinement_ae, hqmp'] with x href hall hnot
      rw [href]
      have hsum0 : ∑ k ∈ Finset.Icc (0 : ℤ) N, c k * φ.φ (2 * x - k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkI := Finset.mem_Icc.mp hk
        have hnot_k : (2 * x - (k : ℝ)) ∉ Set.Icc (-R / 2 ^ m) ((N : ℝ) + R / 2 ^ m) := by
          simp only [Set.mem_Icc, not_and, not_le] at hnot ⊢
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkI.1
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkI.2
          rcases lt_or_ge x (-R / 2 ^ (m + 1)) with hx1 | hx1
          · intro _
            have hpow : (2 : ℝ) * (-R / 2 ^ (m + 1)) = -R / 2 ^ m := by
              rw [pow_succ]
              ring
            linarith
          · have hx2 : (N : ℝ) + R / 2 ^ (m + 1) < x := hnot hx1
            intro _
            have hpow : (2 : ℝ) * ((N : ℝ) + R / 2 ^ (m + 1)) = 2 * (N : ℝ) + R / 2 ^ m := by
              rw [pow_succ]
              ring
            linarith
        simp [hall k hk hnot_k]
      rw [hsum0, mul_zero]
  have hstep' := ae_all_iff.mpr hstep
  filter_upwards [hstep'] with x hx hnot
  rcases lt_or_ge x 0 with hx0 | hx0
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (neg_pos.mpr hx0) (by linarith : (0 : ℝ) < R + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    apply hx m
    rw [Set.mem_Icc, not_and, not_le]
    intro hlo
    exfalso
    have hpow : (1 / 2 : ℝ) ^ m * (R + 1) = (R + 1) / 2 ^ m := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    have hlt : R / 2 ^ m < -x := by
      have hpos : (0 : ℝ) < R + 1 := by linarith
      have hm1 : (1 / 2 : ℝ) ^ m * (R + 1) < -x := (lt_div_iff₀ hpos).mp hm
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hle : R / 2 ^ m ≤ (R + 1) / 2 ^ m := by gcongr; linarith
      linarith
    rw [neg_div] at hlo
    linarith
  · have hxN : (N : ℝ) < x := by
      simp only [Set.mem_Icc, not_and, not_le] at hnot
      exact hnot hx0
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (div_pos (sub_pos.mpr hxN) (by linarith : (0 : ℝ) < R + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    apply hx m
    rw [Set.mem_Icc, not_and, not_le]
    intro _
    have hpow : (1 / 2 : ℝ) ^ m * (R + 1) = (R + 1) / 2 ^ m := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    have hlt : R / 2 ^ m < x - N := by
      have hpos : (0 : ℝ) < R + 1 := by linarith
      have hm1 : (1 / 2 : ℝ) ^ m * (R + 1) < x - N := (lt_div_iff₀ hpos).mp hm
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hle : R / 2 ^ m ≤ (R + 1) / 2 ^ m := by gcongr; linarith
      linarith
    linarith

/-- A compactly supported `L²(ℝ)` function is integrable on `ℝ`. -/
theorem RefinableCompactL2.integrable {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c) :
    Integrable φ.φ volume := by
  let s : Set ℝ := Set.Icc (-(φ.support_radius : ℝ)) φ.support_radius
  have hs_meas : MeasurableSet s := measurableSet_Icc
  have hs_fin : volume s ≠ ⊤ := by
    simp [s, Real.volume_Icc]
  have hmem_ind : MemLp (s.indicator φ.φ) 2 volume := by
    refine φ.memLp_two.ae_eq ?_
    filter_upwards [φ.supp_ae] with x hx
    by_cases hxs : x ∈ s
    · simp [Set.indicator_of_mem hxs]
    · simp [Set.indicator_of_notMem hxs, (hx hxs).symm]
  have h1 : MemLp (s.indicator φ.φ) 1 volume := by
    refine hmem_ind.mono_exponent_of_measure_support_ne_top (s := s) ?_ hs_fin (by norm_num)
    intro x hx
    simp [Set.indicator_of_notMem hx]
  have hint_ind : Integrable (s.indicator φ.φ) volume := memLp_one_iff_integrable.mp h1
  refine hint_ind.congr ?_
  filter_upwards [φ.supp_ae] with x hx
  by_cases hxs : x ∈ s
  · simp [Set.indicator_of_mem hxs]
  · simp [Set.indicator_of_notMem hxs, (hx hxs).symm]

/-- The Fourier-integrand `x ↦ φ(x) e^{-i x ω}` is integrable on `ℝ`. -/
theorem RefinableCompactL2.integrable_mul_exp {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c)
    (ω : ℝ) :
    Integrable (fun x : ℝ => φ.φ x * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) volume :=
    (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  have hint := φ.integrable.bdd_mul (c := 1) hmeas (ae_of_all _ fun x => by
    have hre : (-Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero])
  exact hint.congr (ae_of_all _ fun x => mul_comm _ _)

/-- For every `n : ℤ`, `x ↦ φ(x) * conj(φ(x - n))` is integrable on `ℝ`. -/
theorem RefinableCompactL2.integrable_autocorr {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c)
    (n : ℤ) :
    Integrable (fun x : ℝ => φ.φ x * star (φ.φ (x - n))) volume :=
  φ.memLp_two.integrable_mul (memLp_two_star_translate φ.memLp_two n)

/-- Autocorrelation sequence `g_φ(n) = ∫ φ(x) conj(φ(x - n)) dx` of `φ : ℝ → ℂ`.
In the sesquilinear-in-first-argument inner product of `L²(ℝ)`, this equals
`⟪φ(· - n), φ⟫_ℂ = ⟪φ, φ(· + n)⟫_ℂ`. -/
noncomputable def phiAutocorr (φ : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x : ℝ, φ x * star (φ (x - n))

/-- The autocorrelation `phiAutocorr φ n` equals the `L²(ℝ)` inner product `⟪φ(· - n), φ⟫_ℂ`. -/
theorem phiAutocorr_eq_L2_inner {φ : ℝ → ℂ} (hφ : MemLp φ 2 volume) (n : ℤ) :
    phiAutocorr φ n =
      @inner ℂ (Lp ℂ 2 volume) _
        ((memLp_two_translate hφ n).toLp (fun x => φ (x - n))) (hφ.toLp φ) := by
  rw [MeasureTheory.L2.inner_def]
  unfold phiAutocorr
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_translate hφ n).coeFn_toLp, hφ.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply', Complex.star_def, mul_comm]

/-- The autocorrelation `phiAutocorr` is Hermitian: `g_φ(-n) = conj(g_φ(n))`. -/
theorem phiAutocorr_hermitian {φ : ℝ → ℂ} (_hφ : MemLp φ 2 volume) (n : ℤ) :
    phiAutocorr φ (-n) = star (phiAutocorr φ n) := by
  unfold phiAutocorr
  have htr : ∫ x : ℝ, φ x * star (φ (x - ((-n : ℤ) : ℝ))) =
      ∫ y : ℝ, φ (y - n) * star (φ y) := by
    rw [← integral_sub_right_eq_self (fun x : ℝ => φ x * star (φ (x - ((-n : ℤ) : ℝ)))) (n : ℝ)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    push_cast
    ring_nf
  rw [htr, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [mul_comm]

/-- For compactly supported `φ` (`supp φ ⊆ [0, N]`), `g_φ(n) = 0` for `n ≠ 0` with `N ≤ |n|`. -/
theorem RefinableCompactL2.phiAutocorr_eq_zero_of_abs_ge {N : ℕ} {c : ℤ → ℂ}
    (φ : RefinableCompactL2 N c) {n : ℤ} (hn0 : n ≠ 0) (hn : (N : ℤ) ≤ |n|) :
    phiAutocorr φ.φ n = 0 := by
  unfold phiAutocorr
  refine integral_eq_zero_of_ae ?_
  have htr := (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving.ae
    φ.supp_Icc_ae
  have h0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  have hN : ∀ᵐ x ∂volume, x ≠ (N : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [φ.supp_Icc_ae, htr, h0, hN] with x hx1 hx2 hx0 hxN
  by_cases h1 : x ∈ Set.Icc (0 : ℝ) N
  · by_cases h2 : (x - n) ∈ Set.Icc (0 : ℝ) N
    · exfalso
      rw [Set.mem_Icc] at h1 h2
      rcases lt_or_gt_of_ne hn0 with hneg | hpos
      · rw [abs_of_neg hneg] at hn
        have hle : (n : ℝ) ≤ -(N : ℝ) := by
          have : n ≤ -(N : ℤ) := by omega
          exact_mod_cast this
        have hx_zero : x = 0 := by linarith
        exact hx0 hx_zero
      · rw [abs_of_pos hpos] at hn
        have hge : (N : ℝ) ≤ (n : ℝ) := by
          have : (N : ℤ) ≤ n := by omega
          exact_mod_cast this
        have hx_N : x = (N : ℝ) := by linarith
        exact hxN hx_N
    · simp [hx2 h2]
  · simp [hx1 h1]

/-- For `M ≥ N`, `phiAutocorr φ.φ` vanishes outside `[-M, M]`. -/
theorem RefinableCompactL2.phiAutocorr_eq_zero_of_not_mem_Icc {N M : ℕ} {c : ℤ → ℂ}
    (φ : RefinableCompactL2 N c) (hNM : N ≤ M) {n : ℤ}
    (hn : n ∉ Finset.Icc (-M : ℤ) M) :
    phiAutocorr φ.φ n = 0 := by
  rw [Finset.mem_Icc] at hn
  rcases le_or_gt 0 n with hn0 | hn0
  · refine φ.phiAutocorr_eq_zero_of_abs_ge (by omega) ?_
    rw [abs_of_nonneg hn0]
    omega
  · refine φ.phiAutocorr_eq_zero_of_abs_ge (by omega) ?_
    rw [abs_of_neg hn0]
    omega

/-- The transfer operator fixes `phiAutocorr φ.φ` on `ℤ`: `lawtonTransferZ M a g_φ = g_φ`. -/
theorem RefinableCompactL2.lawtonTransferZ_phiAutocorr {N M : ℕ} {c : ℤ → ℂ}
    (hc : HasFilterSupport N c) (φ : RefinableCompactL2 N c) (hNM : N ≤ M) :
    lawtonTransferZ M (filterAutocorr N c) (phiAutocorr φ.φ) = phiAutocorr φ.φ := by
  ext n
  symm
  have href1 : ∀ᵐ x ∂volume, φ.φ x = 2 * ∑ j ∈ Finset.Icc (0 : ℤ) N, c j * φ.φ (2 * x - j) :=
    φ.refinement_ae
  have href2 : ∀ᵐ x ∂volume,
      φ.φ (x - n) = 2 * ∑ l ∈ Finset.Icc (0 : ℤ) N, c l * φ.φ (2 * (x - n) - l) :=
    (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving.ae
      φ.refinement_ae
  have hint_prod : ∀ j l : ℤ,
      Integrable (fun x : ℝ => φ.φ (2 * x - j) * star (φ.φ (2 * (x - n) - l))) volume := by
    intro j l
    have h1 := memLp_two_two_mul_sub φ.memLp_two (j : ℝ)
    have h2_pre := memLp_two_two_mul_sub φ.memLp_two ((2 * n + l : ℤ) : ℝ)
    have h2 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' h2_pre
    have h2' : MemLp (fun x : ℝ => star (φ.φ (2 * (x - n) - l))) 2 volume := by
      have hfun : (fun x : ℝ => star (φ.φ (2 * (x - n) - l))) =
          (fun x : ℝ => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (φ.φ (2 * x - ((2 * n + l : ℤ) : ℝ)))) := by
        ext x
        have harg : 2 * (x - (n : ℝ)) - (l : ℝ) = 2 * x - ((2 * n + l : ℤ) : ℝ) := by
          push_cast; ring
        change star (φ.φ (2 * (x - n) - l)) = star (φ.φ (2 * x - ((2 * n + l : ℤ) : ℝ)))
        rw [harg]
      rw [hfun]
      exact h2
    exact h1.integrable_mul h2'
  have hsingle_int : ∀ j l : ℤ,
      ∫ x : ℝ, φ.φ (2 * x - j) * star (φ.φ (2 * (x - n) - l)) =
        (1 / 2 : ℂ) * phiAutocorr φ.φ (2 * n + l - j) := by
    intro j l
    let g : ℝ → ℂ := fun y => φ.φ (y - j) * star (φ.φ (y - ((2 * n + l : ℤ) : ℝ)))
    have hcomp : (fun x : ℝ => φ.φ (2 * x - j) * star (φ.φ (2 * (x - n) - l))) =
        fun x => g (2 * x) := by
      ext x
      simp only [g]
      congr 2
      congr 1
      push_cast
      ring
    rw [hcomp, Measure.integral_comp_mul_left g 2]
    have hinv : |(2⁻¹ : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [hinv, Complex.real_smul]
    have hshift : ∫ y : ℝ, g y = phiAutocorr φ.φ (2 * n + l - j) := by
      rw [← integral_add_right_eq_self g (j : ℝ)]
      unfold phiAutocorr
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [g]
      congr 2
      · ring
      · congr 1
        push_cast
        ring
    rw [hshift]
    push_cast
    ring
  have hcalc : phiAutocorr φ.φ n =
      2 * ∑ j ∈ Finset.Icc (0 : ℤ) N, ∑ l ∈ Finset.Icc (0 : ℤ) N,
        c j * star (c l) * phiAutocorr φ.φ (2 * n + l - j) := by
    unfold phiAutocorr
    have hae : (fun x : ℝ => φ.φ x * star (φ.φ (x - n))) =ᵐ[volume]
        fun x : ℝ =>
          ∑ j ∈ Finset.Icc (0 : ℤ) N, ∑ l ∈ Finset.Icc (0 : ℤ) N,
            (4 : ℂ) * (c j * star (c l)) *
              (φ.φ (2 * x - j) * star (φ.φ (2 * (x - n) - l))) := by
      filter_upwards [href1, href2] with x h1 h2
      rw [h1, h2, star_mul, show star (2 : ℂ) = 2 by simp, star_sum]
      simp_rw [star_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [integral_congr_ae hae, integral_finsetSum]
    · have hinner : ∀ j ∈ Finset.Icc (0 : ℤ) N,
          ∫ x : ℝ, ∑ l ∈ Finset.Icc (0 : ℤ) N,
              (4 : ℂ) * (c j * star (c l)) *
                (φ.φ (2 * x - j) * star (φ.φ (2 * (x - n) - l))) =
            ∑ l ∈ Finset.Icc (0 : ℤ) N,
              2 * (c j * star (c l) * phiAutocorr φ.φ (2 * n + l - j)) := by
        intro j _
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [integral_const_mul, hsingle_int j l]
          ring
        · intro l _
          exact (hint_prod j l).const_mul _
      rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      simp [phiAutocorr]
    · intro j _
      exact integrable_finsetSum _ fun l _ => (hint_prod j l).const_mul _
  rw [hcalc]
  unfold lawtonTransferZ filterAutocorr
  congr 1
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let s1 := (Finset.Icc (0 : ℤ) N).image (fun l => 2 * n + l - j)
  let s2 := Finset.Icc (-M : ℤ) M
  let U := s1 ∪ s2
  have hs1 : ∑ l ∈ Finset.Icc (0 : ℤ) N,
        c j * star (c l) * phiAutocorr φ.φ (2 * n + l - j) =
      ∑ k ∈ s1, c j * star (c (j + k - 2 * n)) * phiAutocorr φ.φ k := by
    symm
    refine Finset.sum_bij (fun k _ => j + k - 2 * n) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [s1, Finset.mem_image] at hk
      obtain ⟨l, hl, rfl⟩ := hk
      convert hl using 1
      ring
    · intro k₁ _ k₂ _ h
      omega
    · intro l hl
      refine ⟨2 * n + l - j, Finset.mem_image.mpr ⟨l, hl, rfl⟩, by ring⟩
    · intro k _
      ring_nf
  have hs1U : ∑ k ∈ s1, c j * star (c (j + k - 2 * n)) * phiAutocorr φ.φ k =
      ∑ k ∈ U, c j * star (c (j + k - 2 * n)) * phiAutocorr φ.φ k := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hk => ?_
    have hl : j + k - 2 * n ∉ Finset.Icc (0 : ℤ) N := by
      intro hmem
      apply hk
      exact Finset.mem_image.mpr ⟨j + k - 2 * n, hmem, by ring⟩
    simp [hc (j + k - 2 * n) hl]
  have hs2U : ∑ k ∈ s2, c j * star (c (j - (2 * n - k))) * phiAutocorr φ.φ k =
      ∑ k ∈ U, c j * star (c (j + k - 2 * n)) * phiAutocorr φ.φ k := by
    have heq : ∑ k ∈ s2, c j * star (c (j - (2 * n - k))) * phiAutocorr φ.φ k =
        ∑ k ∈ s2, c j * star (c (j + k - 2 * n)) * phiAutocorr φ.φ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring_nf
    rw [heq]
    refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
    simp [φ.phiAutocorr_eq_zero_of_not_mem_Icc hNM hk]
  rw [hs1, hs1U, ← hs2U]

/-- On `E_M`, `lawtonTransfer` fixes `restrictEM M (phiAutocorr φ.φ)`. -/
theorem RefinableCompactL2.lawtonTransfer_phiAutocorr {N M : ℕ} {c : ℤ → ℂ}
    (hc : HasFilterSupport N c) (φ : RefinableCompactL2 N c) (hNM : N ≤ M) :
    lawtonTransfer M (filterAutocorr N c) (restrictEM M (phiAutocorr φ.φ)) =
      restrictEM M (phiAutocorr φ.φ) := by
  have hembed : embedEM M (restrictEM M (phiAutocorr φ.φ)) = phiAutocorr φ.φ := by
    ext n
    by_cases hn : n ∈ Finset.Icc (-M : ℤ) M
    · simp [embedEM, restrictEM, hn]
    · simp [embedEM, hn, (φ.phiAutocorr_eq_zero_of_not_mem_Icc hNM hn).symm]
  ext n
  rw [← lawtonTransferZ_embedEM M (filterAutocorr N c) _ n.2, hembed,
    φ.lawtonTransferZ_phiAutocorr hc hNM]
  rfl

/-- Continuous Fourier transform `φ̂(ω) = ∫ φ(x) e^{-i x ω} dx`. -/
noncomputable def phiHat (φ : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, φ x * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))

/-- `phiHat φ.φ` is continuous in frequency `ω`. -/
theorem RefinableCompactL2.continuous_phiHat {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c) :
    Continuous (phiHat φ.φ) := by
  unfold phiHat
  refine continuous_of_dominated (fun (ω : ℝ) => (φ.integrable_mul_exp ω).aestronglyMeasurable)
    (bound := fun x => ‖φ.φ x‖) ?_ φ.integrable.norm ?_
  · intro ω
    refine ae_of_all _ fun x => ?_
    have hre : (-Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  · refine ae_of_all _ fun x => ?_
    fun_prop

/-- Frequency-domain refinement identity `φ̂(ω) = m_0(ω/2) φ̂(ω/2)`. -/
theorem RefinableCompactL2.phiHat_scaling {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c)
    (ω : ℝ) :
    phiHat φ.φ ω = scalingSymbol N c (ω / 2) * phiHat φ.φ (ω / 2) := by
  unfold phiHat
  have hae : (fun x : ℝ => φ.φ x * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) =ᵐ[volume]
      fun x : ℝ =>
        ∑ k ∈ Finset.Icc (0 : ℤ) N,
          2 * c k * (φ.φ (2 * x - k) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) := by
    filter_upwards [φ.refinement_ae] with x hx
    rw [hx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hint_term : ∀ k : ℤ,
      Integrable (fun x : ℝ => φ.φ (2 * x - k) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)))
        volume := by
    intro k
    let g : ℝ → ℂ := fun y => φ.φ (y - k) * Complex.exp (-Complex.I * ((y / 2 : ℝ) : ℂ) * (ω : ℂ))
    have hcomp : (fun x : ℝ => φ.φ (2 * x - k) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) =
        fun x => g (2 * x) := by ext x; simp only [g]; congr 3; push_cast; ring
    have hint_g : Integrable g volume := by
      have htr : Integrable (fun y : ℝ => φ.φ (y - k)) volume :=
        (measurePreserving_add_right (volume : Measure ℝ) (-(k : ℝ))).integrable_comp_emb
          (Homeomorph.addRight (-(k : ℝ))).toMeasurableEquiv.measurableEmbedding |>.mpr
          φ.integrable |>.congr (ae_of_all _ fun y => by simp [sub_eq_add_neg])
      have hcont_exp : Continuous
          (fun y : ℝ => Complex.exp (-Complex.I * ((y / 2 : ℝ) : ℂ) * (ω : ℂ))) := by fun_prop
      have hint_mul := htr.bdd_mul (c := 1) hcont_exp.aestronglyMeasurable
        (ae_of_all _ fun y => by
          have hre : (-Complex.I * ((y / 2 : ℝ) : ℂ) * (ω : ℂ)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero])
      exact hint_mul.congr (ae_of_all _ fun y => mul_comm _ _)
    rw [hcomp]
    exact hint_g.comp_mul_left' two_ne_zero
  rw [integral_congr_ae hae, integral_finsetSum]
  · unfold scalingSymbol
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    let g : ℝ → ℂ := fun y => φ.φ y * Complex.exp (-Complex.I * ((y + k : ℝ) : ℂ) * ((ω / 2 : ℝ) : ℂ))
    have hshift : ∫ x : ℝ, φ.φ (2 * x - k) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) =
        (1 / 2 : ℂ) * ∫ y : ℝ, g y := by
      let h : ℝ → ℂ := fun y => φ.φ (y - k) * Complex.exp (-Complex.I * ((y / 2 : ℝ) : ℂ) * (ω : ℂ))
      have hcomp : (fun x : ℝ => φ.φ (2 * x - k) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) =
          fun x => h (2 * x) := by ext x; simp only [h]; congr 3; push_cast; ring
      rw [hcomp, Measure.integral_comp_mul_left h 2]
      have hinv : |(2⁻¹ : ℝ)| = (1 / 2 : ℝ) := by norm_num
      rw [hinv, Complex.real_smul]
      congr 1
      · push_cast; ring
      · rw [← integral_add_right_eq_self h (k : ℝ)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [h, g]; congr 1; · congr 1; ring
        · congr 1; push_cast; ring
    rw [hshift]
    have hexp_fac : ∫ y : ℝ, g y =
        Complex.exp (-Complex.I * (k : ℂ) * ((ω / 2 : ℝ) : ℂ)) *
          ∫ y : ℝ, φ.φ y * Complex.exp (-Complex.I * (y : ℂ) * ((ω / 2 : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [g]
      have hexp : Complex.exp (-Complex.I * ((y + k : ℝ) : ℂ) * ((ω / 2 : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * ((ω / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (y : ℂ) * ((ω / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hexp_fac]
    ring
  · intro k _
    exact (hint_term k).const_mul _

/-- Iterated scaling product `φ̂(ω) = (∏_{j=0}^{K-1} m_0(ω / 2^{j+1})) φ̂(ω / 2^K)`. -/
theorem RefinableCompactL2.phiHat_iter {N : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c)
    (ω : ℝ) :
    ∀ K : ℕ,
      phiHat φ.φ ω =
        (∏ j ∈ Finset.range K, scalingSymbol N c (ω / (2 ^ (j + 1)))) *
          phiHat φ.φ (ω / 2 ^ K) := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    rw [φ.phiHat_scaling (ω / 2 ^ K)]
    congr 2 <;> · rw [pow_succ]; ring

/-- Under normalization and QMF, `φ̂(2π r) = 0` for every non-zero integer `r : ℤ`. -/
theorem RefinableCompactL2.phiHat_two_pi_mul_eq_zero {N : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (φ : RefinableCompactL2 N c) :
    ∀ r : ℤ, r ≠ 0 → phiHat φ.φ (2 * Real.pi * r) = 0 := by
  have haux : ∀ n : ℕ, ∀ r : ℤ, r ≠ 0 → r.natAbs ≤ n →
      phiHat φ.φ (2 * Real.pi * r) = 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr hle
      exfalso
      exact hr (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
    | succ n ih =>
      intro r hr hle
      rcases Int.emod_two_eq_zero_or_one r with hmod | hmod
      · obtain ⟨q, rfl⟩ : ∃ q : ℤ, r = 2 * q := ⟨r / 2, by omega⟩
        have hq0 : q ≠ 0 := by omega
        have hqn : q.natAbs ≤ n := by
          have : (2 * q).natAbs = 2 * q.natAbs := by simp [Int.natAbs_mul]
          omega
        have hsc := φ.phiHat_scaling (2 * Real.pi * (2 * q : ℤ))
        have hhalf : 2 * Real.pi * ((2 * q : ℤ) : ℝ) / 2 = 2 * Real.pi * (q : ℝ) := by
          push_cast
          ring
        rw [hsc, hhalf, ih q hq0 hqn, mul_zero]
      · obtain ⟨q, rfl⟩ : ∃ q : ℤ, r = 2 * q + 1 := ⟨r / 2, by omega⟩
        have hsc := φ.phiHat_scaling (2 * Real.pi * ((2 * q + 1 : ℤ) : ℝ))
        have hhalf : 2 * Real.pi * ((2 * q + 1 : ℤ) : ℝ) / 2 =
            Real.pi + 2 * Real.pi * (q : ℝ) := by
          push_cast
          ring
        have hper : ∀ k : ℤ, scalingSymbol N c (Real.pi + 2 * Real.pi * k) =
            scalingSymbol N c Real.pi :=
          fun k => periodic_add_int_mul (scalingSymbol_add_two_pi N c) k Real.pi
        rw [hsc, hhalf, hper q, scalingSymbol_pi_eq_zero hc hqmf, zero_mul]
  intro r hr
  exact haux r.natAbs r hr le_rfl

private lemma sum_Icc_unit_integral_eq_whole {R : ℕ} {f : ℝ → ℂ} (hf : Integrable f volume)
    (hsupp : ∀ᵐ x ∂volume, x ∉ Set.Icc (-(R : ℝ)) R → f x = 0) :
    ∑ k ∈ Finset.Icc (-(R + 1 : ℤ)) (R + 1), ∫ x in (k : ℝ)..(k + 1 : ℝ), f x =
      ∫ x : ℝ, f x := by
  let a : ℕ → ℝ := fun j => -(R : ℝ) - 1 + (j : ℝ)
  have hsum_adj : (∑ k ∈ Finset.Icc (-(R + 1 : ℤ)) (R + 1), ∫ x in (k : ℝ)..(k + 1 : ℝ), f x) =
      ∑ j ∈ Finset.range (2 * R + 3), ∫ y in a j..a (j + 1), f y := by
    refine Finset.sum_bij (fun k _ => (k + R + 1).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (R + 1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hjk : ((k + R + 1).toNat : ℝ) = (k : ℝ) + (R : ℝ) + 1 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k + R + 1)
      have ha1 : a (k + R + 1).toNat = (k : ℝ) := by simp only [a]; linarith
      have ha2 : a ((k + R + 1).toNat + 1) = (k : ℝ) + 1 := by
        simp only [a, Nat.cast_add, Nat.cast_one]; linarith
      rw [ha1, ha2]
  rw [hsum_adj, intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hf.intervalIntegrable)]
  have ha0 : a 0 = -(R : ℝ) - 1 := by simp [a]
  have haN : a (2 * R + 3) = (R : ℝ) + 2 := by
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [ha0, haN, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with y hy
  by_cases hymem : y ∈ Set.Ioc (-(R : ℝ) - 1) ((R : ℝ) + 2)
  · rw [Set.indicator_of_mem hymem]
  · have hnotR : y ∉ Set.Icc (-(R : ℝ)) R := by
      intro h; apply hymem; rw [Set.mem_Icc] at h; exact ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_notMem hymem, hy hnotR]

/-- Compactly supported Parseval / Poisson identity:
`∑_{n=-M}^M g_φ(n) e^{-inω} = ∑' r : ℤ, ‖φ̂(ω + 2π r)‖^2`. -/
theorem RefinableCompactL2.parseval_poisson {N M : ℕ} {c : ℤ → ℂ} (φ : RefinableCompactL2 N c)
    (hNM : N ≤ M) (ω : ℝ) :
    HasSum (fun r : ℤ => ‖phiHat φ.φ (ω + 2 * Real.pi * r)‖ ^ 2)
      (trigPolyZ M (phiAutocorr φ.φ) ω).re ∧
      (trigPolyZ M (phiAutocorr φ.φ) ω).im = 0 := by
  let R : ℕ := max φ.support_radius N
  have hsupp_R : ∀ᵐ x ∂volume, x ∉ Set.Icc (-(R : ℝ)) R → φ.φ x = 0 := by
    filter_upwards [φ.supp_ae] with x hx hnot
    apply hx
    intro hin
    apply hnot
    simp only [Set.mem_Icc] at hin ⊢
    have hle : (φ.support_radius : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_left _ _
    exact ⟨by linarith, by linarith⟩
  let sIdx : Finset ℤ := Finset.Icc (-(R + 1 : ℤ)) (R + 1)
  let F : ℝ → ℂ := fun x =>
    ∑ k ∈ sIdx, φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))
  have hterm_memLp : ∀ k : ℤ,
      MemLp (fun x : ℝ => φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)))
        2 volume := by
    intro k
    have htr : MemLp (fun x : ℝ => φ.φ (x + k)) 2 volume :=
      φ.memLp_two.comp_measurePreserving (measurePreserving_add_right volume (k : ℝ))
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ => Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))) volume :=
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    refine MemLp.mono' htr.norm (htr.aestronglyMeasurable.mul hmeas) (ae_of_all _ fun x => ?_)
    have hre : (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hF_memLp : MemLp F 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hF_eq : F = ∑ k ∈ sIdx, fun x : ℝ =>
        φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)) := by
      ext x
      simp [F]
    have hF_all : MemLp F 2 volume := by
      rw [hF_eq]
      exact memLp_finsetSum' sIdx fun k _ => hterm_memLp k
    exact hF_all.restrict (Set.Ioc (0 : ℝ) 1)
  have hparseval := hasSum_sq_fourierCoeffOn (zero_lt_one) hF_memLp
  have hfc_eq : ∀ r : ℤ, fourierCoeffOn zero_lt_one F r = phiHat φ.φ (ω + 2 * Real.pi * r) := by
    intro r
    rw [fourierCoeffOn_eq_integral]
    simp_rw [smul_eq_mul, fourier_coe_apply]
    simp only [sub_zero, div_one, Complex.ofReal_one, one_smul]
    have hint_k : ∀ k : ℤ,
        IntervalIntegrable
          (fun x : ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
              (φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))))
          volume 0 1 := by
      intro k
      have htr : Integrable (fun x : ℝ => φ.φ (x + k)) volume := by
        have hm := (measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)).integrable_comp_emb
          (Homeomorph.addRight (k : ℝ)).toMeasurableEquiv.measurableEmbedding |>.mpr φ.integrable
        simpa [Function.comp_def] using hm
      have hint_all : Integrable
          (fun x : ℝ =>
            Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
              (φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))))
          volume := by
        have hcont1 : Continuous
            (fun x : ℝ => Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))) := by fun_prop
        have hm1 : Integrable (fun x : ℝ => φ.φ (x + k) *
            Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))) volume := by
          have h := htr.bdd_mul (c := 1) hcont1.aestronglyMeasurable
            (ae_of_all _ fun x => by
              have hre : (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)).re = 0 := by simp
              rw [Complex.norm_exp, hre, Real.exp_zero])
          exact h.congr (ae_of_all _ fun x => mul_comm _ _)
        have hcont2 : Continuous
            (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ))) := by
          fun_prop
        exact hm1.bdd_mul (c := 1) hcont2.aestronglyMeasurable (ae_of_all _ fun x => by
          have hre : (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)).re = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero])
      exact hint_all.intervalIntegrable
    have hsum_eq : (∫ x in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) * F x) =
        ∑ k ∈ sIdx, ∫ x in (0 : ℝ)..1,
          φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) *
            ((ω + 2 * Real.pi * r : ℝ) : ℂ)) := by
      have hsmul : ∀ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) * F x =
          ∑ k ∈ sIdx, Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
            (φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))) := by
        intro x
        dsimp only [F]
        rw [Finset.mul_sum]
      simp_rw [hsmul]
      rw [intervalIntegral.integral_finsetSum fun k _ => hint_k k]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hexp_k : Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
          Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)) =
          Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * ((ω + 2 * Real.pi * r : ℝ) : ℂ)) := by
        calc Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
              Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))
            = Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
                Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (k : ℤ)) := by
              rw [show (2 * Real.pi * Complex.I * (-r : ℤ) * (k : ℤ) : ℂ) =
                  ((-r * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
              rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
          _ = Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * ((ω + 2 * Real.pi * r : ℝ) : ℂ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              push_cast
              ring
      calc Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
            (φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)))
          = φ.φ (x + k) *
              (Complex.exp (2 * Real.pi * Complex.I * (-r : ℤ) * (x : ℂ)) *
                Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ))) := by ring
        _ = φ.φ (x + k) *
              Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) *
                ((ω + 2 * Real.pi * r : ℝ) : ℂ)) := by rw [hexp_k]
    rw [hsum_eq]
    let g : ℝ → ℂ := fun y =>
      φ.φ y * Complex.exp (-Complex.I * (y : ℂ) * ((ω + 2 * Real.pi * r : ℝ) : ℂ))
    have hg_int : Integrable g volume := φ.integrable_mul_exp (ω + 2 * Real.pi * r)
    have hshift : ∀ k : ℤ,
        (∫ x in (0 : ℝ)..1, g (x + k)) = ∫ y in (k : ℝ)..(k + 1 : ℝ), g y := by
      intro k
      have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (1 : ℝ)) g (k : ℝ)
      simp only [zero_add, add_comm (1 : ℝ)] at h
      exact h
    simp_rw [show ∀ k : ℤ,
        (∫ x in (0 : ℝ)..1, φ.φ (x + k) *
          Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * ((ω + 2 * Real.pi * r : ℝ) : ℂ))) =
        ∫ x in (0 : ℝ)..1, g (x + k) from fun _ => rfl, hshift]
    have hg_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc (-(R : ℝ)) R → g y = 0 := by
      filter_upwards [hsupp_R] with y hy hn
      simp [g, hy hn]
    exact sum_Icc_unit_integral_eq_whole hg_int hg_supp
  have hnorm_eq : ((1 - 0 : ℝ)⁻¹ • ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2) =
      (trigPolyZ M (phiAutocorr φ.φ) ω).re ∧
      (trigPolyZ M (phiAutocorr φ.φ) ω).im = 0 := by
    have hreal_cast : (((∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2) : ℝ) : ℂ) =
        ∫ x in (0 : ℝ)..1, F x * star (F x) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hF_prod : (∫ x in (0 : ℝ)..1, F x * star (F x)) =
        trigPolyZ M (phiAutocorr φ.φ) ω := by
      have hint_kl : ∀ k l : ℤ,
          Integrable (fun x : ℝ => φ.φ (x + k) * star (φ.φ (x + l))) volume := by
        intro k l
        have h1 : MemLp (fun x : ℝ => φ.φ (x + k)) 2 volume :=
          φ.memLp_two.comp_measurePreserving (measurePreserving_add_right volume (k : ℝ))
        have h2 : MemLp (fun x : ℝ => star (φ.φ (x + l))) 2 volume := by
          have h2pre : MemLp (fun x : ℝ => φ.φ (x + l)) 2 volume :=
            φ.memLp_two.comp_measurePreserving (measurePreserving_add_right volume (l : ℝ))
          simpa [Function.comp_def, Complex.conjCLE_apply] using
            (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' h2pre
        exact h1.integrable_mul h2
      have hhexp_kl : ∀ k l : ℤ, ∀ x : ℝ,
          Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)) *
              star (Complex.exp (-Complex.I * ((x + l : ℝ) : ℂ) * (ω : ℂ))) =
            Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) := by
        intro k l x
        rw [Complex.star_def, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (-Complex.I * ((x + l : ℝ) : ℂ) * (ω : ℂ)) =
            Complex.I * ((x + l : ℝ) : ℂ) * (ω : ℂ) := by
          simp [Complex.conj_ofReal]
        rw [hconj, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hF_expand : (∫ x in (0 : ℝ)..1, F x * star (F x)) =
          ∑ k ∈ sIdx, ∑ l ∈ sIdx,
            Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) *
              ∫ x in (0 : ℝ)..1, φ.φ (x + k) * star (φ.φ (x + l)) := by
        have hpt : ∀ x : ℝ, F x * star (F x) =
            ∑ k ∈ sIdx, ∑ l ∈ sIdx,
              Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) *
                (φ.φ (x + k) * star (φ.φ (x + l))) := by
          intro x
          dsimp only [F]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [star_mul]
          calc φ.φ (x + k) * Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)) *
                (star (Complex.exp (-Complex.I * ((x + l : ℝ) : ℂ) * (ω : ℂ))) *
                  star (φ.φ (x + l)))
              = (Complex.exp (-Complex.I * ((x + k : ℝ) : ℂ) * (ω : ℂ)) *
                  star (Complex.exp (-Complex.I * ((x + l : ℝ) : ℂ) * (ω : ℂ)))) *
                  (φ.φ (x + k) * star (φ.φ (x + l))) := by ring
            _ = Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) *
                  (φ.φ (x + k) * star (φ.φ (x + l))) := by rw [hhexp_kl]
        simp_rw [hpt]
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [intervalIntegral.integral_const_mul]
          · intro l _
            exact ((hint_kl k l).const_mul _).intervalIntegrable
        · intro k _
          exact (integrable_finsetSum sIdx fun l _ => (hint_kl k l).const_mul _).intervalIntegrable
      rw [hF_expand]
      have hterm_n : ∀ k l : ℤ,
          (∫ x in (0 : ℝ)..1, φ.φ (x + k) * star (φ.φ (x + l))) =
            ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (k - l : ℤ))) := by
        intro k l
        have hcomp : (fun x : ℝ => φ.φ (x + k) * star (φ.φ (x + l))) =
            fun x => (fun y : ℝ => φ.φ y * star (φ.φ (y - (k - l : ℤ)))) (x + k) := by
          ext x
          have harg : x + (l : ℝ) = x + (k : ℝ) - ((k - l : ℤ) : ℝ) := by push_cast; ring
          simp only [harg]
        rw [hcomp]
        simpa [zero_add, add_comm (1 : ℝ)] using intervalIntegral.integral_comp_add_right
          (a := (0 : ℝ)) (b := (1 : ℝ))
          (f := fun y : ℝ => φ.φ y * star (φ.φ (y - (k - l : ℤ)))) (k : ℝ)
      simp_rw [hterm_n]
      let B : ℕ := max M (2 * R + 2)
      have hreidx : ∀ k ∈ sIdx,
          (∑ l ∈ sIdx, Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) *
              ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (k - l : ℤ)))) =
            ∑ n ∈ Finset.Icc (-B : ℤ) B,
              Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) *
                (if k - n ∈ sIdx then
                  ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ)))
                else 0) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hbij : (∑ l ∈ sIdx, Complex.exp (-Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) *
              ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (k - l : ℤ)))) =
            ∑ n ∈ sIdx.image (fun l => k - l),
              Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) *
                ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ))) := by
          refine Finset.sum_bij (fun l _ => k - l) ?_ ?_ ?_ ?_
          · intro l hl; exact Finset.mem_image_of_mem _ hl
          · intro l₁ _ l₂ _ h; omega
          · intro n hn
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
            exact ⟨l, hl, rfl⟩
          · intro l _; rfl
        rw [hbij]
        have hsubB : sIdx.image (fun l => k - l) ⊆ Finset.Icc (-B : ℤ) B := by
          intro n hn
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
          rw [Finset.mem_Icc] at hl ⊢
          have hRB : (2 * R + 2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_max_right M (2 * R + 2)
          omega
        have hif : ∀ n : ℤ,
            Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) *
              (if k - n ∈ sIdx then
                ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ)))
              else 0) =
              if k - n ∈ sIdx then
                Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) *
                  ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ)))
              else 0 := fun n => by split_ifs <;> simp
        simp_rw [hif]
        rw [← Finset.sum_filter (s := Finset.Icc (-B : ℤ) B) (p := fun n => k - n ∈ sIdx)]
        refine Finset.sum_bij (fun n _ => n) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hn
          refine Finset.mem_filter.mpr ⟨hsubB hn, ?_⟩
          simpa using hl
        · intro _ _ _ _ h; exact h
        · intro n hn
          rw [Finset.mem_filter] at hn
          refine ⟨n, Finset.mem_image.mpr ⟨k - n, hn.2, by ring⟩, rfl⟩
        · intro _ _; rfl
      rw [Finset.sum_congr rfl hreidx, Finset.sum_comm]
      have hdrop : ∀ n ∈ Finset.Icc (-B : ℤ) B,
          (∑ k ∈ sIdx, Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) *
              (if k - n ∈ sIdx then
                ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ)))
              else 0)) =
            phiAutocorr φ.φ n * Complex.exp (-Complex.I * (n : ℂ) * (ω : ℂ)) := by
        intro n _
        rw [← Finset.mul_sum, mul_comm (Complex.exp _)]
        congr 1
        have hzero_out : ∀ k ∈ sIdx,
            (if k - n ∈ sIdx then
              ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ)))
            else 0) =
              ∫ y in (k : ℝ)..(k + 1 : ℝ), φ.φ y * star (φ.φ (y - (n : ℤ))) := by
          intro k _
          split_ifs with hkn
          · rfl
          · symm
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_eq_zero_of_ae_eq_zero ?_
            have htr := (measurePreserving_sub_right (volume : Measure ℝ)
              (n : ℝ)).quasiMeasurePreserving.ae hsupp_R
            filter_upwards [htr] with y hy hy_mem
            have hnotR : (y - (n : ℝ)) ∉ Set.Icc (-(R : ℝ)) R := by
              rw [Set.mem_Ioc] at hy_mem
              rw [Set.mem_Icc]
              simp only [sIdx, Finset.mem_Icc] at hkn
              rcases hy_mem with ⟨hyl, hyu⟩
              intro ⟨h1, h2⟩
              have h1Z : (k : ℤ) - n < -(R + 1 : ℤ) ∨ (R + 1 : ℤ) < (k : ℤ) - n := by omega
              rcases h1Z with hlt | hgt
              · have hle : (k : ℝ) - (n : ℝ) ≤ -((R + 2 : ℤ) : ℝ) := by
                  exact_mod_cast (by omega : k - n ≤ -(R + 2 : ℤ))
                push_cast at hle
                linarith
              · have hge : ((R + 2 : ℤ) : ℝ) ≤ (k : ℝ) - (n : ℝ) := by
                  exact_mod_cast (by omega : (R + 2 : ℤ) ≤ k - n)
                push_cast at hge
                linarith
            simp [hy hnotR]
        rw [Finset.sum_congr rfl hzero_out]
        have hauto_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc (-(R : ℝ)) R →
            φ.φ y * star (φ.φ (y - (n : ℤ))) = 0 := by
          filter_upwards [hsupp_R] with y hy hn
          simp [hy hn]
        exact sum_Icc_unit_integral_eq_whole (φ.integrable_autocorr n) hauto_supp
      rw [Finset.sum_congr rfl hdrop]
      unfold trigPolyZ
      symm
      refine Finset.sum_subset ?_ fun n _ hn => ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn ⊢
        have hMB : (M : ℤ) ≤ (B : ℤ) := by exact_mod_cast le_max_left M (2 * R + 2)
        omega
      · simp [φ.phiAutocorr_eq_zero_of_not_mem_Icc hNM hn]
    rw [hF_prod] at hreal_cast
    have hre : ((1 - 0 : ℝ)⁻¹ • ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2) =
        (trigPolyZ M (phiAutocorr φ.φ) ω).re := by
      simp only [sub_zero, inv_one, one_smul]
      have h := congrArg Complex.re hreal_cast
      simpa using h
    have him : (trigPolyZ M (phiAutocorr φ.φ) ω).im = 0 := by
      have h := congrArg Complex.im hreal_cast
      simpa using h.symm
    exact ⟨hre, him⟩
  have hhasSum : HasSum (fun r : ℤ => ‖phiHat φ.φ (ω + 2 * Real.pi * r)‖ ^ 2)
      (trigPolyZ M (phiAutocorr φ.φ) ω).re := by
    rw [← hnorm_eq.1]
    simpa [hfc_eq] using hparseval
  exact ⟨hhasSum, hnorm_eq.2⟩

/-- Under normalization and QMF, the sum of autocorrelation values equals `‖∫ φ‖^2`. -/
theorem RefinableCompactL2.sum_phiAutocorr_eq_normSq_integral {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (φ : RefinableCompactL2 N c)
    (hNM : N ≤ M) :
    ∑ n ∈ Finset.Icc (-M : ℤ) M, phiAutocorr φ.φ n = ((‖∫ x : ℝ, φ.φ x‖ ^ 2 : ℝ) : ℂ) := by
  have hpp := φ.parseval_poisson hNM 0
  have hsingle : HasSum (fun r : ℤ => ‖phiHat φ.φ (0 + 2 * Real.pi * r)‖ ^ 2)
      (‖phiHat φ.φ 0‖ ^ 2) := by
    simpa using hasSum_single (0 : ℤ)
      (f := fun r : ℤ => ‖phiHat φ.φ (0 + 2 * Real.pi * r)‖ ^ 2) fun r hr => by
      simp only [zero_add, φ.phiHat_two_pi_mul_eq_zero hc hqmf r hr, norm_zero, sq, mul_zero]
  have hre : (trigPolyZ M (phiAutocorr φ.φ) 0).re = ‖phiHat φ.φ 0‖ ^ 2 :=
    hpp.1.unique hsingle
  have hC : trigPolyZ M (phiAutocorr φ.φ) 0 = ((‖phiHat φ.φ 0‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact hre
    · rw [Complex.ofReal_im]
      exact hpp.2
  have hsum_eq : trigPolyZ M (phiAutocorr φ.φ) 0 =
      ∑ n ∈ Finset.Icc (-M : ℤ) M, phiAutocorr φ.φ n := by
    simp [trigPolyZ]
  have h0_eq : phiHat φ.φ 0 = ∫ x : ℝ, φ.φ x := by
    simp [phiHat]
  rw [hsum_eq, h0_eq] at hC
  exact hC

/-- Lawton's simple-unit-eigenvalue property on `E_M`: every fixed vector `T_M u = u` is a
scalar multiple of `e_0`. -/
def IsSimpleUnitEigenvalue (M : ℕ) (a : ℤ → ℂ) : Prop :=
  ∀ u : EM M, lawtonTransfer M a u = u → u = u ⟨0, zeroMemIcc M⟩ • e0 M

/-- Equivalence between `IsSimpleUnitEigenvalue` and `ker (T_M - I) = span {e_0}`. -/
theorem isSimpleUnitEigenvalue_iff_ker_eq_span (M : ℕ) {a : ℤ → ℂ}
    (he0 : lawtonTransfer M a (e0 M) = e0 M) :
    IsSimpleUnitEigenvalue M a ↔
      LinearMap.ker (lawtonTransfer M a - LinearMap.id) = Submodule.span ℂ {e0 M} := by
  constructor
  · intro hsimp
    ext u
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro hu
      rw [hsimp u hu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · intro hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [map_smul, he0]
  · intro hker u hu
    have hmem : u ∈ LinearMap.ker (lawtonTransfer M a - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hu, sub_self]
    rw [hker, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, rfl⟩ := hmem
    have hc : (c • e0 M) ⟨0, zeroMemIcc M⟩ = c := by simp [e0, eVec]
    rw [hc]

/-- Lawton sufficiency (`L²`-normalized): if `λ = 1` is simple and `g_φ(0) = 1`, then integer
translates of `φ` are orthonormal (`g_φ = e_0`). -/
theorem lawton_orthonormal_of_simple_of_normSq_one {N M : ℕ} {c : ℤ → ℂ}
    (hc : HasFilterSupport N c) (hNM : N ≤ M)
    (hsimp : IsSimpleUnitEigenvalue M (filterAutocorr N c))
    (φ : RefinableCompactL2 N c) (hnorm : phiAutocorr φ.φ 0 = 1) :
    ∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n := by
  have hfix := φ.lawtonTransfer_phiAutocorr hc hNM
  have hcol := hsimp (restrictEM M (phiAutocorr φ.φ)) hfix
  have h0 : restrictEM M (phiAutocorr φ.φ) ⟨0, zeroMemIcc M⟩ = 1 := by
    simpa [restrictEM] using hnorm
  rw [h0, one_smul] at hcol
  intro n
  by_cases hn : n ∈ Finset.Icc (-M : ℤ) M
  · have hn_eq := congrFun hcol ⟨n, hn⟩
    simpa [restrictEM, e0, eVec, eZ] using hn_eq
  · have hne : n ≠ 0 := fun h0 => hn (h0 ▸ zeroMemIcc M)
    rw [φ.phiAutocorr_eq_zero_of_not_mem_Icc hNM hn, eZ, ite_eq_right_iff.mpr (fun h => absurd h hne)]

/-- Lawton sufficiency (sum-normalized): if `λ = 1` is simple and `∑ g_φ(n) = 1`, then integer
translates of `φ` are orthonormal (`g_φ = e_0`). -/
theorem lawton_orthonormal_of_simple_of_sum_one {N M : ℕ} {c : ℤ → ℂ}
    (hc : HasFilterSupport N c) (hNM : N ≤ M)
    (hsimp : IsSimpleUnitEigenvalue M (filterAutocorr N c))
    (φ : RefinableCompactL2 N c)
    (hsum : ∑ n ∈ Finset.Icc (-M : ℤ) M, phiAutocorr φ.φ n = 1) :
    ∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n := by
  have hfix := φ.lawtonTransfer_phiAutocorr hc hNM
  have hcol := hsimp (restrictEM M (phiAutocorr φ.φ)) hfix
  have hsum_eq : ∑ n ∈ Finset.Icc (-M : ℤ) M, phiAutocorr φ.φ n =
      phiAutocorr φ.φ 0 := by
    calc ∑ n ∈ Finset.Icc (-M : ℤ) M, phiAutocorr φ.φ n
        = ∑ n : Finset.Icc (-M : ℤ) M, restrictEM M (phiAutocorr φ.φ) n := by
          rw [← Finset.sum_coe_sort (Finset.Icc (-M : ℤ) M) (phiAutocorr φ.φ)]
          rfl
      _ = ∑ n : Finset.Icc (-M : ℤ) M,
            (restrictEM M (phiAutocorr φ.φ) ⟨0, zeroMemIcc M⟩ • e0 M) n := by
          rw [← hcol]
      _ = phiAutocorr φ.φ 0 := by
          simp only [Pi.smul_apply, smul_eq_mul, e0, eVec, restrictEM]
          rw [Finset.sum_eq_single ⟨0, zeroMemIcc M⟩]
          · simp
          · intro n _ hn
            have hne : n.1 ≠ 0 := fun h => hn (Subtype.ext h)
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
  have hnorm : phiAutocorr φ.φ 0 = 1 := hsum_eq.symm.trans hsum
  exact lawton_orthonormal_of_simple_of_normSq_one hc hNM hsimp φ hnorm

/-- Lawton sufficiency (integral-normalized): if `λ = 1` is simple, `∑ c_k = 1`, QMF holds,
and `∫ φ = 1`, then integer translates of `φ` are orthonormal (`g_φ = e_0`). -/
theorem lawton_orthonormal_of_simple_of_integral_one {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (hNM : N ≤ M)
    (hsimp : IsSimpleUnitEigenvalue M (filterAutocorr N c))
    (φ : RefinableCompactL2 N c) (hint : ∫ x : ℝ, φ.φ x = 1) :
    ∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n := by
  have hsum := φ.sum_phiAutocorr_eq_normSq_integral hc hqmf hNM
  rw [hint, norm_one, one_pow, Complex.ofReal_one] at hsum
  exact lawton_orthonormal_of_simple_of_sum_one hc.1 hNM hsimp φ hsum

private lemma exists_herm_nonneg_from_neg_min {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c)
    {z : EM M} (hz_herm : IsHermitianEM M z)
    (hz_fix : lawtonTransfer M (filterAutocorr N c) z = z)
    (hz_0 : (trigPolyEM M z 0).re = 0)
    (hmod_Icc : ∀ ω : ℝ, ∃ ω' ∈ Set.Ico 0 (2 * Real.pi),
      trigPolyEM M z ω = trigPolyEM M z ω')
    {ω_min : ℝ}
    (hmin : IsMinOn (fun ω : ℝ => (trigPolyEM M z ω).re) (Set.Icc 0 (2 * Real.pi)) ω_min)
    (hmin_lt : (trigPolyEM M z ω_min).re < 0) :
    ∃ u : EM M,
      IsHermitianEM M u ∧ lawtonTransfer M (filterAutocorr N c) u = u ∧
        u ≠ 0 ∧ (∀ ω : ℝ, 0 ≤ (trigPolyEM M u ω).re) ∧
        (trigPolyEM M u 0).re > 0 ∧
        ∃ ω₀ ∈ Set.Ico 0 (2 * Real.pi), trigPolyEM M u ω₀ = 0 := by
  have he0_fix : lawtonTransfer M (filterAutocorr N c) (e0 M) = e0 M :=
    lawtonTransfer_e0 M ((satisfiesQMF_iff_filterAutocorr_even hc.1).mp hqmf)
  let m_val : ℝ := (trigPolyEM M z ω_min).re
  let u : EM M := z - (m_val : ℂ) • e0 M
  have hu_herm : IsHermitianEM M u := by
    ext n
    simp only [u, hermitianConjEM, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul]
    have hz_n : star (z ⟨-n.1, negMemIcc n.2⟩) = z n := by
      simpa [hermitianConjEM] using congrFun hz_herm n
    have hm_star : star (m_val : ℂ) = (m_val : ℂ) := by simp
    have he0_sym : star (e0 M ⟨-n.1, negMemIcc n.2⟩) = e0 M n := by simp [e0, eVec]
    rw [hz_n, hm_star, he0_sym, mul_comm]
  have hu_fix : lawtonTransfer M (filterAutocorr N c) u = u := by
    simp [u, map_sub, hz_fix, he0_fix]
  have hu_0 : (trigPolyEM M u 0).re > 0 := by
    simp only [u, trigPolyEM_sub, trigPolyEM_smul, trigPolyEM_e0, hz_0, mul_one,
      Complex.sub_re, Complex.ofReal_re]
    linarith
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0] at hu_0; simp [trigPolyEM] at hu_0
  have hu_nonneg : ∀ ω : ℝ, 0 ≤ (trigPolyEM M u ω).re := by
    intro ω
    obtain ⟨ω', hω', hper⟩ := hmod_Icc ω
    have hre : (trigPolyEM M u ω).re = (trigPolyEM M z ω').re - m_val := by
      simp only [u, trigPolyEM_sub, trigPolyEM_smul, trigPolyEM_e0, hper, mul_one,
        Complex.sub_re, Complex.ofReal_re]
    rw [hre]
    have hle : (trigPolyEM M z ω_min).re ≤ (trigPolyEM M z ω').re :=
      hmin (Set.Ico_subset_Icc_self hω')
    change 0 ≤ (trigPolyEM M z ω').re - m_val
    linarith
  obtain ⟨ω₀, hω₀, hper₀⟩ := hmod_Icc ω_min
  have hω₀_zero : trigPolyEM M u ω₀ = 0 := by
    apply Complex.ext
    · have h1 : (trigPolyEM M u ω₀).re = (trigPolyEM M z ω_min).re - m_val := by
        simp only [u, trigPolyEM_sub, trigPolyEM_smul, trigPolyEM_e0, hper₀, mul_one,
          Complex.sub_re, Complex.ofReal_re]
      simp [h1, m_val]
    · exact trigPolyEM_hermitian_im_eq_zero M hu_herm ω₀
  exact ⟨u, hu_herm, hu_fix, hu_ne, hu_nonneg, hu_0, ω₀, hω₀, hω₀_zero⟩

private lemma exists_herm_nonneg_unit_zero {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (_hNM : N ≤ M)
    {v : EM M} (hv_herm : IsHermitianEM M v)
    (hv_fix : lawtonTransfer M (filterAutocorr N c) v = v)
    (hw_ne : v - v ⟨0, zeroMemIcc M⟩ • e0 M ≠ 0) :
    ∃ u : EM M,
      IsHermitianEM M u ∧ lawtonTransfer M (filterAutocorr N c) u = u ∧
        u ≠ 0 ∧ (∀ ω : ℝ, 0 ≤ (trigPolyEM M u ω).re) ∧
        (trigPolyEM M u 0).re > 0 ∧
        ∃ ω₀ ∈ Set.Ico 0 (2 * Real.pi), trigPolyEM M u ω₀ = 0 := by
  let w : EM M := v - v ⟨0, zeroMemIcc M⟩ • e0 M
  have he0_fix : lawtonTransfer M (filterAutocorr N c) (e0 M) = e0 M :=
    lawtonTransfer_e0 M ((satisfiesQMF_iff_filterAutocorr_even hc.1).mp hqmf)
  have hw_fix : lawtonTransfer M (filterAutocorr N c) w = w := by
    simp [w, map_sub, map_smul, hv_fix, he0_fix]
  have hv0_im : (v ⟨0, zeroMemIcc M⟩).im = 0 := by
    have h := congrFun hv_herm ⟨0, zeroMemIcc M⟩
    simp only [hermitianConjEM, neg_zero] at h
    have him : -(v ⟨0, zeroMemIcc M⟩).im = (v ⟨0, zeroMemIcc M⟩).im := by
      simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im h
    linarith
  have hw_herm : IsHermitianEM M w := by
    ext n; simp only [w, hermitianConjEM, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul]
    have hv_n : star (v ⟨-n.1, negMemIcc n.2⟩) = v n := by simpa [hermitianConjEM] using congrFun hv_herm n
    have hv0_star : star (v ⟨0, zeroMemIcc M⟩) = v ⟨0, zeroMemIcc M⟩ := by apply Complex.ext <;> simp [hv0_im]
    have he0_sym : star (e0 M ⟨-n.1, negMemIcc n.2⟩) = e0 M n := by simp [e0, eVec]
    rw [hv_n, hv0_star, he0_sym, mul_comm]
  let c0 : ℂ := trigPolyEM M w 0
  have hc0_im : c0.im = 0 := trigPolyEM_hermitian_im_eq_zero M hw_herm 0
  let w0 : EM M := w - c0 • e0 M
  have hw0_ne : w0 ≠ 0 := by
    intro h0; have hweq : w = c0 • e0 M := sub_eq_zero.mp h0
    have hc00 : c0 = 0 := by
      have h1 : (c0 • e0 M) ⟨0, zeroMemIcc M⟩ = c0 := by simp [e0, eVec]
      rw [← h1, ← hweq]; simp [w, e0, eVec]
    rw [hc00, zero_smul] at hweq; exact hw_ne hweq
  have hw0_herm : IsHermitianEM M w0 := by
    ext n; simp only [w0, hermitianConjEM, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul]
    have hw_n : star (w ⟨-n.1, negMemIcc n.2⟩) = w n := by simpa [hermitianConjEM] using congrFun hw_herm n
    have hc0_star : star c0 = c0 := by apply Complex.ext <;> simp [hc0_im]
    have he0_sym : star (e0 M ⟨-n.1, negMemIcc n.2⟩) = e0 M n := by simp [e0, eVec]
    rw [hw_n, hc0_star, he0_sym, mul_comm]
  have hw0_fix : lawtonTransfer M (filterAutocorr N c) w0 = w0 := by
    simp [w0, map_sub, map_smul, hw_fix, he0_fix]
  have hw0_0 : (trigPolyEM M w0 0).re = 0 := by simp [w0, trigPolyEM_sub, trigPolyEM_smul, trigPolyEM_e0, c0]
  have hcont : ContinuousOn (fun ω : ℝ => (trigPolyEM M w0 ω).re) (Set.Icc 0 (2 * Real.pi)) :=
    (Complex.continuous_re.comp (continuous_trigPolyEM M w0)).continuousOn
  obtain ⟨ω_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩ hcont
  obtain ⟨ω_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩ hcont
  have hmin_le0 : (trigPolyEM M w0 ω_min).re ≤ 0 := hw0_0 ▸ hmin (Set.left_mem_Icc.mpr (by positivity))
  have hmax_ge0 : 0 ≤ (trigPolyEM M w0 ω_max).re := hw0_0 ▸ hmax (Set.left_mem_Icc.mpr (by positivity))
  have hmod_Icc : ∀ ω : ℝ, ∃ ω' ∈ Set.Ico 0 (2 * Real.pi), trigPolyEM M w0 ω = trigPolyEM M w0 ω' := by
    intro ω; let k : ℤ := ⌊ω / (2 * Real.pi)⌋; have hpi : 0 < 2 * Real.pi := by positivity
    refine ⟨ω - 2 * Real.pi * k, ⟨?_, ?_⟩, ?_⟩
    · have := (le_div_iff₀ hpi).mp (Int.floor_le (ω / (2 * Real.pi))); linarith
    · have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (ω / (2 * Real.pi))); linarith
    · have heq := periodic_add_int_mul (trigPolyEM_add_two_pi M w0) k (ω - 2 * Real.pi * k)
      rw [sub_add_cancel] at heq; exact heq
  rcases lt_or_eq_of_le hmin_le0 with hmin_lt | hmin_eq
  · exact exists_herm_nonneg_from_neg_min hc hqmf hw0_herm hw0_fix hw0_0 hmod_Icc hmin hmin_lt
  · have hmax_gt : 0 < (trigPolyEM M w0 ω_max).re := by
      rcases lt_or_eq_of_le hmax_ge0 with hlt | heq
      · exact hlt
      · exfalso; apply hw0_ne; rw [← trigPolyEM_eq_zero_iff]; intro ω
        obtain ⟨ω', hω', hper⟩ := hmod_Icc ω
        apply Complex.ext
        · rw [hper, Complex.zero_re]
          have h1 : (trigPolyEM M w0 ω_min).re ≤ (trigPolyEM M w0 ω').re :=
            hmin (Set.Ico_subset_Icc_self hω')
          have h2 : (trigPolyEM M w0 ω').re ≤ (trigPolyEM M w0 ω_max).re :=
            hmax (Set.Ico_subset_Icc_self hω')
          linarith
        · exact trigPolyEM_hermitian_im_eq_zero M hw0_herm ω
    have hneg_poly : ∀ ω : ℝ, trigPolyEM M (-w0) ω = -trigPolyEM M w0 ω := fun ω => by simp [trigPolyEM]
    have hneg_herm : IsHermitianEM M (-w0) := by
      ext n; simp only [hermitianConjEM, Pi.neg_apply, star_neg]
      exact congrArg Neg.neg (by simpa [hermitianConjEM] using congrFun hw0_herm n)
    have hneg_fix : lawtonTransfer M (filterAutocorr N c) (-w0) = -w0 := by rw [map_neg, hw0_fix]
    have hneg_0 : (trigPolyEM M (-w0) 0).re = 0 := by simp [hneg_poly, hw0_0]
    have hneg_mod : ∀ ω : ℝ, ∃ ω' ∈ Set.Ico 0 (2 * Real.pi),
        trigPolyEM M (-w0) ω = trigPolyEM M (-w0) ω' := fun ω => by
      obtain ⟨ω', hω', hper⟩ := hmod_Icc ω; exact ⟨ω', hω', by simp [hneg_poly, hper]⟩
    have hneg_min : IsMinOn (fun ω : ℝ => (trigPolyEM M (-w0) ω).re) (Set.Icc 0 (2 * Real.pi)) ω_max :=
      fun ω hω => by simp only [hneg_poly, Complex.neg_re, neg_le_neg_iff]; exact hmax hω
    exact exists_herm_nonneg_from_neg_min hc hqmf hneg_herm hneg_fix hneg_0 hneg_mod hneg_min
      (by simp [hneg_poly, hmax_gt])

private lemma herm_fixed_const_of_orthonormal {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (hNM : N ≤ M)
    (φ : RefinableCompactL2 N c) (horth : ∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n)
    {v : EM M} (hv_herm : IsHermitianEM M v)
    (hv_fix : lawtonTransfer M (filterAutocorr N c) v = v) :
    v = v ⟨0, zeroMemIcc M⟩ • e0 M := by
  by_contra hne
  have hw_ne : v - v ⟨0, zeroMemIcc M⟩ • e0 M ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨u, hu_herm, hu_fix, hu_ne, hu_nonneg, hu_0, ω₀, hω₀, hω₀_zero⟩ :=
    exists_herm_nonneg_unit_zero hc hqmf hNM hv_herm hv_fix hw_ne
  let Z : Set ℝ := { ω ∈ Set.Ico 0 (2 * Real.pi) | trigPolyEM M u ω = 0 }
  have hZ_fin : Z.Finite := trigPolyEM_roots_finite M hu_ne
  have hZ_ne : Z.Nonempty := ⟨ω₀, hω₀, hω₀_zero⟩
  have h0_notZ : (0 : ℝ) ∉ Z := by
    intro h0
    have hre0 := congrArg Complex.re h0.2
    simp only [Complex.zero_re] at hre0
    linarith
  let S : Finset ℝ := hZ_fin.toFinset.image (fun z => min z (2 * Real.pi - z))
  have hS_ne : S.Nonempty := by
    refine ⟨min ω₀ (2 * Real.pi - ω₀), Finset.mem_image.mpr ⟨ω₀, ?_, rfl⟩⟩
    exact hZ_fin.mem_toFinset.mpr ⟨hω₀, hω₀_zero⟩
  let ε : ℝ := S.min' hS_ne
  have hε_pos : 0 < ε := by
    change 0 < S.min' hS_ne
    have hmem := S.min'_mem hS_ne
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hmem
    have hzZ : z ∈ Z := hZ_fin.mem_toFinset.mp hz
    have hz_pos : 0 < z := lt_of_le_of_ne hzZ.1.1 (fun h => h0_notZ (h ▸ hzZ))
    have hz_lt : z < 2 * Real.pi := hzZ.1.2
    rw [← hzeq]
    exact lt_min hz_pos (sub_pos.mpr hz_lt)
  have hε_le : ∀ z ∈ Z, ε ≤ z ∧ ε ≤ 2 * Real.pi - z := by
    intro z hz
    have hmem : min z (2 * Real.pi - z) ∈ S :=
      Finset.mem_image.mpr ⟨z, hZ_fin.mem_toFinset.mpr hz, rfl⟩
    have hmin_le : ε ≤ min z (2 * Real.pi - z) := S.min'_le _ hmem
    exact ⟨le_trans hmin_le (min_le_left _ _), le_trans hmin_le (min_le_right _ _)⟩
  have hstep_P : ∀ ω ∈ Z,
      (scalingSymbol N c (ω / 2) = 0 ∨ ω / 2 ∈ Z) ∧
        (scalingSymbol N c (ω / 2 + Real.pi) = 0 ∨ ω / 2 + Real.pi ∈ Z) := by
    intro ω hω
    have htr := trigPolyEM_lawtonTransfer hc.1 hNM u ω
    rw [hu_fix, hω.2] at htr
    have him1 := trigPolyEM_hermitian_im_eq_zero M hu_herm (ω / 2)
    have him2 := trigPolyEM_hermitian_im_eq_zero M hu_herm (ω / 2 + Real.pi)
    have hre : ‖scalingSymbol N c (ω / 2)‖ ^ 2 * (trigPolyEM M u (ω / 2)).re +
        ‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 * (trigPolyEM M u (ω / 2 + Real.pi)).re = 0 := by
      have h := congrArg Complex.re htr.symm
      simpa [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, him1, him2] using h
    have ht1 : 0 ≤ ‖scalingSymbol N c (ω / 2)‖ ^ 2 * (trigPolyEM M u (ω / 2)).re :=
      mul_nonneg (sq_nonneg _) (hu_nonneg _)
    have ht2 : 0 ≤ ‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 *
        (trigPolyEM M u (ω / 2 + Real.pi)).re :=
      mul_nonneg (sq_nonneg _) (hu_nonneg _)
    have hz1 : ‖scalingSymbol N c (ω / 2)‖ ^ 2 * (trigPolyEM M u (ω / 2)).re = 0 := by linarith
    have hz2 : ‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 *
        (trigPolyEM M u (ω / 2 + Real.pi)).re = 0 := by linarith
    constructor
    · rcases mul_eq_zero.mp hz1 with hm | hU
      · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp hm))
      · refine Or.inr ⟨⟨by linarith [hω.1.1], by linarith [hω.1.2, Real.pi_pos]⟩, ?_⟩
        exact Complex.ext (by simpa using hU) him1
    · rcases mul_eq_zero.mp hz2 with hm | hU
      · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp hm))
      · refine Or.inr ⟨⟨by linarith [hω.1.1, Real.pi_pos], by linarith [hω.1.2]⟩, ?_⟩
        exact Complex.ext (by simpa using hU) him2
  have hkill_phiHat : ∀ r : ℤ, phiHat φ.φ (ω₀ + 2 * Real.pi * r) = 0 := by
    intro r
    let ξ : ℝ := ω₀ + 2 * Real.pi * r
    have hω₀_pos : 0 < ω₀ := lt_of_le_of_ne hω₀.1 (fun h => h0_notZ (h ▸ ⟨hω₀, hω₀_zero⟩))
    have hξ_ne : ξ ≠ 0 := by
      rcases le_or_gt (0 : ℤ) r with hr0 | hr0
      · have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
        have hpos : 0 < ξ := by nlinarith [Real.pi_pos]
        exact hpos.ne'
      · have hrR : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
        have hneg : ξ < 0 := by nlinarith [Real.pi_pos, hω₀.2]
        exact hneg.ne
    have hind : ∀ k : ℕ,
        (∃ j < k, scalingSymbol N c (ξ / 2 ^ (j + 1)) = 0) ∨
          (∃ ω_k ∈ Z, ∃ r_k : ℤ, ξ / 2 ^ k = ω_k + 2 * Real.pi * r_k) := by
      intro k
      induction k with
      | zero =>
        exact Or.inr ⟨ω₀, ⟨hω₀, hω₀_zero⟩, r, by simp [ξ]⟩
      | succ k ih =>
        rcases ih with ⟨j, hj, hzm⟩ | ⟨ωk, hωkZ, rk, hxi⟩
        · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hzm⟩
        · have hhalf : ξ / 2 ^ (k + 1) = ωk / 2 + Real.pi * rk := by
            rw [pow_succ, ← div_div, hxi]
            ring
          have hm_per : ∀ (m : ℤ) (θ : ℝ),
              scalingSymbol N c (θ + 2 * Real.pi * m) = scalingSymbol N c θ :=
            fun m θ => periodic_add_int_mul (scalingSymbol_add_two_pi N c) m θ
          have hsp := hstep_P ωk hωkZ
          rcases Int.emod_two_eq_zero_or_one rk with hmod | hmod
          · obtain ⟨q, rfl⟩ : ∃ q : ℤ, rk = 2 * q := ⟨rk / 2, by omega⟩
            have hxi' : ξ / 2 ^ (k + 1) = ωk / 2 + 2 * Real.pi * q := by
              rw [hhalf]; push_cast; ring
            rcases hsp.1 with hm0 | hZ'
            · refine Or.inl ⟨k, Nat.lt_succ_self k, ?_⟩
              rw [hxi', hm_per q (ωk / 2), hm0]
            · exact Or.inr ⟨ωk / 2, hZ', q, hxi'⟩
          · obtain ⟨q, rfl⟩ : ∃ q : ℤ, rk = 2 * q + 1 := ⟨rk / 2, by omega⟩
            have hxi' : ξ / 2 ^ (k + 1) = (ωk / 2 + Real.pi) + 2 * Real.pi * q := by
              rw [hhalf]; push_cast; ring
            rcases hsp.2 with hm0 | hZ'
            · refine Or.inl ⟨k, Nat.lt_succ_self k, ?_⟩
              rw [hxi', hm_per q (ωk / 2 + Real.pi), hm0]
            · exact Or.inr ⟨ωk / 2 + Real.pi, hZ', q, hxi'⟩
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (|ξ| + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hK_lt : |ξ| / 2 ^ K < ε := by
      have hpos : (0 : ℝ) < |ξ| + 1 := by positivity
      have hm1 : (1 / 2 : ℝ) ^ K * (|ξ| + 1) < ε := (lt_div_iff₀ hpos).mp hK
      have hpow : (1 / 2 : ℝ) ^ K * (|ξ| + 1) = (|ξ| + 1) / 2 ^ K := by
        rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
      have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hle : |ξ| / 2 ^ K ≤ (|ξ| + 1) / 2 ^ K := by gcongr; linarith
      linarith
    rcases hind K with ⟨j, hj, hzm⟩ | ⟨ωK, hωKZ, rK, hxi⟩
    · rw [φ.phiHat_iter ξ K]
      have hprod0 : ∏ j ∈ Finset.range K, scalingSymbol N c (ξ / 2 ^ (j + 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj) hzm
      rw [hprod0, zero_mul]
    · exfalso
      have hbd := hε_le ωK hωKZ
      have habs : |ωK + 2 * Real.pi * rK| < ε := by
        rw [← hxi, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ K)]
        exact hK_lt
      have hle_lt := abs_lt.mp habs
      rcases le_or_gt (1 : ℤ) rK with hr1 | hr1
      · have hrR : (1 : ℝ) ≤ (rK : ℝ) := by exact_mod_cast hr1
        have : ε ≤ ωK + 2 * Real.pi * rK := by nlinarith [Real.pi_pos, hbd.1]
        linarith
      · rcases eq_or_lt_of_le (by omega : rK ≤ 0) with rfl | hr0
        · simp only [Int.cast_zero, mul_zero, add_zero] at hle_lt
          linarith [hbd.1]
        · rcases eq_or_lt_of_le (by omega : rK ≤ -1) with rfl | hr2
          · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hle_lt
            linarith [hbd.2]
          · have hrR : (rK : ℝ) ≤ -2 := by exact_mod_cast (by omega : rK ≤ -2)
            have : ωK + 2 * Real.pi * rK ≤ -ε := by nlinarith [Real.pi_pos, hbd.2, hωKZ.1.2]
            linarith
  have hpp := φ.parseval_poisson hNM ω₀
  have hsum0 : HasSum (fun r : ℤ => ‖phiHat φ.φ (ω₀ + 2 * Real.pi * r)‖ ^ 2) 0 := by
    simp only [hkill_phiHat, norm_zero, sq, mul_zero]
    exact hasSum_zero
  have hG0 : (trigPolyZ M (phiAutocorr φ.φ) ω₀).re = 0 := hpp.1.unique hsum0
  have hG_one : (trigPolyZ M (phiAutocorr φ.φ) ω₀).re = 1 := by
    have hsum1 : trigPolyZ M (phiAutocorr φ.φ) ω₀ = 1 := by
      unfold trigPolyZ
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [horth 0, eZ]
      · intro n _ hn
        simp [horth n, eZ, hn]
      · intro hnot
        exact absurd (zeroMemIcc M) hnot
    simp [hsum1]
  linarith

/-- Lawton necessity: if `φ` has orthonormal integer translates (`g_φ = e_0`), then `λ = 1` is a
simple eigenvalue of `lawtonTransfer M (filterAutocorr N c)`. -/
theorem lawton_simple_of_orthonormal {N M : ℕ} {c : ℤ → ℂ} (hc : IsNormalizedFilter N c)
    (hqmf : SatisfiesQMF N c) (hNM : N ≤ M) (φ : RefinableCompactL2 N c)
    (horth : ∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n) :
    IsSimpleUnitEigenvalue M (filterAutocorr N c) := by
  intro u hu
  obtain ⟨uH, uS, huH_herm, huS_herm, huH_fix, huS_fix, rfl⟩ :=
    fixed_hermitian_decomposition M (filterAutocorr_neg hc.1) hu
  have h1 := herm_fixed_const_of_orthonormal hc hqmf hNM φ horth huH_herm huH_fix
  have h2 := herm_fixed_const_of_orthonormal hc hqmf hNM φ horth huS_herm huS_fix
  ext n
  have h1n := congrFun h1 n
  have h2n := congrFun h2 n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, eVec] at h1n h2n ⊢
  rw [h1n, h2n]
  ring

/-- Lawton's 1991 necessary and sufficient condition: for a compactly supported `L²(ℝ)`
refinable function with `∫ φ = 1`, `∑ c_k = 1`, and QMF, integer translates are orthonormal
if and only if `λ = 1` is a simple eigenvalue of `lawtonTransfer M (filterAutocorr N c)`. -/
theorem lawton_orthonormality_iff_simple {N M : ℕ} {c : ℤ → ℂ} (hc : IsNormalizedFilter N c)
    (hqmf : SatisfiesQMF N c) (hNM : N ≤ M) (φ : RefinableCompactL2 N c)
    (hint : ∫ x : ℝ, φ.φ x = 1) :
    (∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n) ↔
      IsSimpleUnitEigenvalue M (filterAutocorr N c) :=
  ⟨lawton_simple_of_orthonormal hc hqmf hNM φ,
    fun hsimp => lawton_orthonormal_of_simple_of_integral_one hc hqmf hNM hsimp φ hint⟩

/-!
## Section 4: Cohen's Sufficiency Criterion (`m_0 ≠ 0` on `[-π/2, π/2]`)
-/

private lemma cohen_herm_fixed_const_of_nonzero_halfPi {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (hNM : N ≤ M)
    (hcohen : ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol N c ω ≠ 0)
    {v : EM M} (hv_herm : IsHermitianEM M v)
    (hv_fix : lawtonTransfer M (filterAutocorr N c) v = v) :
    v = v ⟨0, zeroMemIcc M⟩ • e0 M := by
  by_contra hne
  have hw_ne : v - v ⟨0, zeroMemIcc M⟩ • e0 M ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨u, hu_herm, hu_fix, hu_ne, hu_nonneg, hu_0, ω₀, hω₀, hω₀_zero⟩ :=
    exists_herm_nonneg_unit_zero hc hqmf hNM hv_herm hv_fix hw_ne
  let Z : Set ℝ := { ω ∈ Set.Ico 0 (2 * Real.pi) | trigPolyEM M u ω = 0 }
  have hZ_fin : Z.Finite := trigPolyEM_roots_finite M hu_ne
  have h0_notZ : (0 : ℝ) ∉ Z := fun h0 => by
    have hre0 := congrArg Complex.re h0.2
    simp only [Complex.zero_re] at hre0; linarith
  let step : ℝ → ℝ := fun ω => if ω ≤ Real.pi then ω / 2 else ω / 2 + Real.pi
  have hstepZ : ∀ ω ∈ Z, step ω ∈ Z := by
    intro ω hω
    have hω_pos : 0 < ω := lt_of_le_of_ne hω.1.1 (fun h => h0_notZ (h ▸ hω))
    have htr := trigPolyEM_lawtonTransfer hc.1 hNM u ω
    rw [hu_fix, hω.2] at htr
    have him1 := trigPolyEM_hermitian_im_eq_zero M hu_herm (ω / 2)
    have him2 := trigPolyEM_hermitian_im_eq_zero M hu_herm (ω / 2 + Real.pi)
    have hre : ‖scalingSymbol N c (ω / 2)‖ ^ 2 * (trigPolyEM M u (ω / 2)).re +
        ‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 * (trigPolyEM M u (ω / 2 + Real.pi)).re = 0 := by
      have h := congrArg Complex.re htr.symm
      simpa [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, him1, him2] using h
    have ht1 := mul_nonneg (sq_nonneg ‖scalingSymbol N c (ω / 2)‖) (hu_nonneg (ω / 2))
    have ht2 := mul_nonneg (sq_nonneg ‖scalingSymbol N c (ω / 2 + Real.pi)‖)
      (hu_nonneg (ω / 2 + Real.pi))
    rcases le_or_gt ω Real.pi with hle | hgt
    · have hz1 : ‖scalingSymbol N c (ω / 2)‖ ^ 2 * (trigPolyEM M u (ω / 2)).re = 0 := by linarith
      have hm_ne : scalingSymbol N c (ω / 2) ≠ 0 :=
        hcohen (ω / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
      have hU_re : (trigPolyEM M u (ω / 2)).re = 0 :=
        (mul_eq_zero.mp hz1).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm_ne))
      simp only [step, hle, ↓reduceIte]
      exact ⟨⟨by linarith, by linarith [hω.1.2, Real.pi_pos]⟩, Complex.ext (by simpa using hU_re) him1⟩
    · have hz2 : ‖scalingSymbol N c (ω / 2 + Real.pi)‖ ^ 2 *
          (trigPolyEM M u (ω / 2 + Real.pi)).re = 0 := by linarith
      have hm_per : scalingSymbol N c (ω / 2 + Real.pi) =
          scalingSymbol N c (ω / 2 - Real.pi) := by
        rw [show ω / 2 + Real.pi = (ω / 2 - Real.pi) + 2 * Real.pi by ring,
          scalingSymbol_add_two_pi]
      have hm_ne : scalingSymbol N c (ω / 2 + Real.pi) ≠ 0 := by
        rw [hm_per]
        exact hcohen (ω / 2 - Real.pi) ⟨by linarith, by linarith [hω.1.2]⟩
      have hU_re : (trigPolyEM M u (ω / 2 + Real.pi)).re = 0 :=
        (mul_eq_zero.mp hz2).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm_ne))
      simp only [step, not_le_of_gt hgt, ↓reduceIte]
      exact ⟨⟨by linarith [Real.pi_pos], by linarith [hω.1.2]⟩,
        Complex.ext (by simpa using hU_re) him2⟩
  let seq : ℕ → ℝ := fun k => step^[k] ω₀
  have hseq : ∀ k : ℕ,
      seq k ∈ Z ∧ min (seq k) (2 * Real.pi - seq k) = min ω₀ (2 * Real.pi - ω₀) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => exact ⟨⟨hω₀, hω₀_zero⟩, by simp [seq]⟩
    | succ k ih =>
      have hsucc : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k ω₀
      rw [hsucc]
      refine ⟨hstepZ _ ih.1, ?_⟩
      rcases le_or_gt (seq k) Real.pi with hle | hgt
      · have hmin1 : min (seq k) (2 * Real.pi - seq k) = seq k := min_eq_left (by linarith)
        have hmin2 : min (seq k / 2) (2 * Real.pi - seq k / 2) = seq k / 2 :=
          min_eq_left (by linarith [Real.pi_pos])
        simp only [step, hle, ↓reduceIte, hmin2]
        rw [← hmin1, ih.2, pow_succ, div_div]
      · have hmin1 : min (seq k) (2 * Real.pi - seq k) = 2 * Real.pi - seq k :=
          min_eq_right (by linarith)
        have hmin2 : min (seq k / 2 + Real.pi) (2 * Real.pi - (seq k / 2 + Real.pi)) =
            (2 * Real.pi - seq k) / 2 := by rw [min_eq_right (by linarith [Real.pi_pos])]; ring
        simp only [step, not_le_of_gt hgt, ↓reduceIte, hmin2]
        rw [← hmin1, ih.2, pow_succ, div_div]
  have hω₀_pos : 0 < ω₀ := lt_of_le_of_ne hω₀.1 (fun h => h0_notZ (h ▸ ⟨hω₀, hω₀_zero⟩))
  have hd_pos : 0 < min ω₀ (2 * Real.pi - ω₀) := lt_min hω₀_pos (sub_pos.mpr hω₀.2)
  have hanti : StrictAnti (fun k : ℕ => min ω₀ (2 * Real.pi - ω₀) / (2 : ℝ) ^ k) :=
    fun a b hab => div_lt_div_of_pos_left hd_pos (by positivity)
      ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hab)
  have hinj : Function.Injective seq := by
    intro a b hab
    have hcomp : min (seq a) (2 * Real.pi - seq a) = min (seq b) (2 * Real.pi - seq b) :=
      congrArg (fun x => min x (2 * Real.pi - x)) hab
    rw [(hseq a).2, (hseq b).2] at hcomp
    exact hanti.injective hcomp
  exact (Set.infinite_range_of_injective hinj) (hZ_fin.subset (fun _ ⟨k, hk⟩ => hk ▸ (hseq k).1))

/-- Cohen's simple-eigenvalue sufficiency: if `∑ c_k = 1`, QMF holds, and `m_0(ω) ≠ 0` on
`[-π/2, π/2]`, then `λ = 1` is a simple eigenvalue of `lawtonTransfer M (filterAutocorr N c)` for
every `M ≥ N`. -/
theorem cohen_simpleUnitEigenvalue_of_nonzero_halfPi {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (hNM : N ≤ M)
    (hcohen : ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol N c ω ≠ 0) :
    IsSimpleUnitEigenvalue M (filterAutocorr N c) := by
  intro u hu
  obtain ⟨uH, uS, huH_herm, huS_herm, huH_fix, huS_fix, rfl⟩ :=
    fixed_hermitian_decomposition M (filterAutocorr_neg hc.1) hu
  have h1 := cohen_herm_fixed_const_of_nonzero_halfPi hc hqmf hNM hcohen huH_herm huH_fix
  have h2 := cohen_herm_fixed_const_of_nonzero_halfPi hc hqmf hNM hcohen huS_herm huS_fix
  ext n
  have h1n := congrFun h1 n
  have h2n := congrFun h2 n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, eVec] at h1n h2n ⊢
  rw [h1n, h2n]
  ring

/-- Cohen's orthonormality sufficiency: if `∑ c_k = 1`, QMF holds, `m_0 ≠ 0` on `[-π/2, π/2]`,
and `φ` is a compactly supported `L²(ℝ)` refinable function with `∫ φ = 1`, then integer
translates of `φ` are orthonormal (`g_φ = e_0`). -/
theorem cohen_orthonormal_of_nonzero_halfPi {N M : ℕ} {c : ℤ → ℂ}
    (hc : IsNormalizedFilter N c) (hqmf : SatisfiesQMF N c) (hNM : N ≤ M)
    (hcohen : ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol N c ω ≠ 0)
    (φ : RefinableCompactL2 N c) (hint : ∫ x : ℝ, φ.φ x = 1) :
    ∀ n : ℤ, phiAutocorr φ.φ n = eZ 0 n :=
  lawton_orthonormal_of_simple_of_integral_one hc hqmf hNM
    (cohen_simpleUnitEigenvalue_of_nonzero_halfPi hc hqmf hNM hcohen) φ hint

/-- Under Cohen's nonvanishing condition on `[-π/2, π/2]` and `∫ φ ≠ 0`, the continuous
Fourier transform `φ̂` is nowhere zero on `[-π, π]`. -/
theorem RefinableCompactL2.cohen_phiHat_ne_zero_Icc {N : ℕ} {c : ℤ → ℂ}
    (φ : RefinableCompactL2 N c) (hint : ∫ x : ℝ, φ.φ x ≠ 0)
    (hcohen : ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol N c ω ≠ 0) :
    ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, phiHat φ.φ ω ≠ 0 := by
  have h0_ne : phiHat φ.φ 0 ≠ 0 := by
    simpa [phiHat] using hint
  have h0_pos : 0 < ‖phiHat φ.φ 0‖ / 2 := half_pos (norm_pos_iff.mpr h0_ne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp φ.continuous_phiHat.continuousAt _ h0_pos
  intro ω hω
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / (|ω| + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hK_lt : |ω / (2 : ℝ) ^ K| < δ := by
    have hpos : (0 : ℝ) < |ω| + 1 := by positivity
    have hm1 : (1 / 2 : ℝ) ^ K * (|ω| + 1) < δ := (lt_div_iff₀ hpos).mp hK
    have hpow : (1 / 2 : ℝ) ^ K * (|ω| + 1) = (|ω| + 1) / (2 : ℝ) ^ K := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hle : |ω| / (2 : ℝ) ^ K ≤ (|ω| + 1) / (2 : ℝ) ^ K := by gcongr; linarith
    rw [abs_div, abs_of_pos h2K]
    exact lt_of_le_of_lt hle (hpow ▸ hm1)
  have hsmall_ne : phiHat φ.φ (ω / (2 : ℝ) ^ K) ≠ 0 := by
    have hdist : dist (phiHat φ.φ (ω / (2 : ℝ) ^ K)) (phiHat φ.φ 0) < ‖phiHat φ.φ 0‖ / 2 :=
      hδ (by rw [Real.dist_eq, sub_zero]; exact hK_lt)
    rw [Complex.dist_eq] at hdist
    intro hzero
    rw [hzero, zero_sub, norm_neg] at hdist
    linarith [norm_nonneg (phiHat φ.φ 0)]
  rw [φ.phiHat_iter ω K]
  refine mul_ne_zero ?_ hsmall_ne
  rw [Finset.prod_ne_zero_iff]
  intro j _
  refine hcohen (ω / (2 : ℝ) ^ (j + 1)) ?_
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hdiv : |ω| / (2 : ℝ) ^ (j + 1) ≤ Real.pi / 2 := by
    have hω_abs : |ω| ≤ Real.pi := abs_le.mpr hω
    rw [div_le_div_iff₀ h2pos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hdiv' : |ω / (2 : ℝ) ^ (j + 1)| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos h2pos]; exact hdiv
  exact abs_le.mp hdiv'

/-- Under Cohen's nonvanishing condition on `[-π/2, π/2]` and `∫ φ ≠ 0`, the autocorrelation
Fourier symbol `G_φ(ω) = ∑ g_φ(n) e^{-inω}` is strictly positive everywhere on `ℝ`. -/
theorem RefinableCompactL2.cohen_trigPoly_pos_of_integral_ne_zero {N M : ℕ} {c : ℤ → ℂ}
    (φ : RefinableCompactL2 N c) (hNM : N ≤ M) (hint : ∫ x : ℝ, φ.φ x ≠ 0)
    (hcohen : ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol N c ω ≠ 0)
    (ω : ℝ) : 0 < (trigPolyZ M (phiAutocorr φ.φ) ω).re := by
  let k : ℤ := ⌊(ω + Real.pi) / (2 * Real.pi)⌋
  let ω' : ℝ := ω - 2 * Real.pi * k
  have hpi : 0 < 2 * Real.pi := by positivity
  have hω'_mem : ω' ∈ Set.Icc (-Real.pi) Real.pi := by
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ ω + Real.pi := (le_div_iff₀ hpi).mp (Int.floor_le _)
    have h2 : ω + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
    exact ⟨by linarith, by linarith⟩
  have hper : trigPolyZ M (phiAutocorr φ.φ) ω = trigPolyZ M (phiAutocorr φ.φ) ω' := by
    have hp := periodic_add_int_mul (trigPolyZ_add_two_pi M (phiAutocorr φ.φ)) k ω'
    simpa [ω', sub_add_cancel] using hp
  rw [hper]
  have hpp := φ.parseval_poisson hNM ω'
  have hle : ‖phiHat φ.φ ω'‖ ^ 2 ≤ (trigPolyZ M (phiAutocorr φ.φ) ω').re := by
    simpa using sum_le_hasSum ({0} : Finset ℤ) (fun _ _ => sq_nonneg _) hpp.1
  have hpos : 0 < ‖phiHat φ.φ ω'‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (φ.cohen_phiHat_ne_zero_Icc hint hcohen ω' hω'_mem))
  linarith

/-!
## Section 5: Verification of Haar (`N = 1`) and Daubechies `D4` (`N = 3`)
-/

/-- The Haar scaling filter (`N = 1`): `c_0 = c_1 = 1/2`, zero elsewhere. -/
noncomputable def haarFilter (k : ℤ) : ℂ :=
  if k = 0 ∨ k = 1 then (1 / 2 : ℂ) else 0

/-- `haarFilter` is supported on `[0, 1]`. -/
theorem haar_hasFilterSupport : HasFilterSupport 1 haarFilter := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hne : ¬(k = 0 ∨ k = 1) := by omega
  simp [haarFilter, hne]

/-- `haarFilter` is normalized (`∑ c_k = 1`). -/
theorem haar_isNormalizedFilter : IsNormalizedFilter 1 haarFilter := by
  refine ⟨haar_hasFilterSupport, ?_⟩
  have hI : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  rw [Nat.cast_one, hI]
  norm_num [haarFilter]

/-- Exact autocorrelation of the Haar scaling filter: `a_0 = 1/2`, `a_{±1} = 1/4`, else `0`. -/
theorem haar_filterAutocorr (m : ℤ) :
    filterAutocorr 1 haarFilter m =
      if m = 0 then (1 / 2 : ℂ) else if m = 1 ∨ m = -1 then (1 / 4 : ℂ) else 0 := by
  have hI : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  unfold filterAutocorr
  rw [Nat.cast_one, hI]
  by_cases hm0 : m = 0
  · subst hm0; simp [haarFilter, map_ofNat]; norm_num
  · by_cases hm1 : m = 1
    · subst hm1; simp [haarFilter, map_ofNat]; norm_num
    · by_cases hmn1 : m = -1
      · subst hmn1; simp [haarFilter, map_ofNat]; norm_num
      · simp [hm0, hm1, hmn1, haarFilter]
        split_ifs <;> norm_num at * <;> omega

/-- `haarFilter` satisfies the QMF identity. -/
theorem haar_satisfiesQMF : SatisfiesQMF 1 haarFilter := by
  rw [satisfiesQMF_iff_filterAutocorr_even haar_hasFilterSupport]
  intro r
  rw [haar_filterAutocorr]
  by_cases hr : r = 0
  · subst hr; norm_num
  · have h1 : (2 * r : ℤ) ≠ 0 := by omega
    have h2 : ¬(2 * r = (1 : ℤ) ∨ 2 * r = -1) := by omega
    simp [hr, h1, h2]

/-- Closed form `m_0(ω) = (1 + e^{-iω}) / 2` for the Haar scaling symbol. -/
theorem haar_scalingSymbol_eq (ω : ℝ) :
    scalingSymbol 1 haarFilter ω = (1 + Complex.exp (-Complex.I * (ω : ℂ))) / 2 := by
  have hI : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  unfold scalingSymbol
  rw [Nat.cast_one, hI]
  simp [haarFilter]
  ring

/-- The Haar scaling symbol does not vanish on `[-π/2, π/2]`. -/
theorem haar_nonzero_halfPi :
    ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol 1 haarFilter ω ≠ 0 := by
  intro ω hω hzero
  rw [haar_scalingSymbol_eq] at hzero
  have hre := congrArg Complex.re hzero
  have hexp : (Complex.exp (-Complex.I * (ω : ℂ))).re = Real.cos ω := by
    rw [show -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hcos : 0 ≤ Real.cos ω := Real.cos_nonneg_of_mem_Icc hω
  simp only [Complex.zero_re, Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hexp] at hre
  linarith

/-- For every `M ≥ 1`, `λ = 1` is a simple eigenvalue of the Haar transfer operator. -/
theorem haar_isSimpleUnitEigenvalue (M : ℕ) (hM : 1 ≤ M) :
    IsSimpleUnitEigenvalue M (filterAutocorr 1 haarFilter) :=
  cohen_simpleUnitEigenvalue_of_nonzero_halfPi haar_isNormalizedFilter haar_satisfiesQMF hM
    haar_nonzero_halfPi

/-- Direct matrix proof that `λ = 1` is a simple eigenvalue of the Haar transfer operator on `E_1`. -/
theorem haar_isSimpleUnitEigenvalue_M1 :
    IsSimpleUnitEigenvalue 1 (filterAutocorr 1 haarFilter) := by
  intro u hu
  have hrow : ∀ (n : ℤ) (hn : n ∈ Finset.Icc (-1 : ℤ) 1),
      2 * (filterAutocorr 1 haarFilter (2 * n + 1) * u ⟨-1, by decide⟩ +
        filterAutocorr 1 haarFilter (2 * n) * u ⟨0, by decide⟩ +
        filterAutocorr 1 haarFilter (2 * n - 1) * u ⟨1, by decide⟩) = u ⟨n, hn⟩ := by
    intro n hn
    have htz := (lawtonTransferZ_embedEM 1 (filterAutocorr 1 haarFilter) u hn).trans
      (congrFun hu ⟨n, hn⟩)
    unfold lawtonTransferZ at htz
    have hsum : ∀ f : ℤ → ℂ, ∑ m ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), f m = f (-1) + f 0 + f 1 := by
      intro f
      rw [show Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum] at htz
    have hm1 : embedEM 1 u (-1) = u ⟨-1, by decide⟩ := by simp [embedEM]
    have h0 : embedEM 1 u 0 = u ⟨0, by decide⟩ := by simp [embedEM]
    have hp1 : embedEM 1 u 1 = u ⟨1, by decide⟩ := by simp [embedEM]
    rw [hm1, h0, hp1] at htz
    simpa [sub_neg_eq_add, sub_zero, add_assoc] using htz
  have hn1 := hrow (-1) (by decide)
  have hp1 := hrow 1 (by decide)
  simp only [haar_filterAutocorr] at hn1 hp1
  norm_num at hn1 hp1
  have hu_n1 : u ⟨-1, by decide⟩ = 0 := by linear_combination (-2 : ℂ) * hn1
  have hu_p1 : u ⟨1, by decide⟩ = 0 := by linear_combination (-2 : ℂ) * hp1
  ext ⟨n, hn⟩
  have hn' : n = -1 ∨ n = 0 ∨ n = 1 := by rw [Finset.mem_Icc] at hn; omega
  rcases hn' with rfl | rfl | rfl <;> simp [hu_n1, hu_p1, e0, eVec]

/-- The Haar scaling function `1_{[0, 1)}`. -/
noncomputable def haarPhiFun (x : ℝ) : ℂ :=
  Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℂ)) x

/-- The Haar scaling function bundled as `RefinableCompactL2 1 haarFilter`. -/
noncomputable def haarPhiRefinable : RefinableCompactL2 1 haarFilter where
  φ := haarPhiFun
  memLp_two := memLp_indicator_const 2 measurableSet_Ico (1 : ℂ) (Or.inr (by simp [Real.volume_Ico]))
  support_radius := 1
  supp_ae := ae_of_all _ fun x hx => by
    unfold haarPhiFun
    rw [Set.indicator_of_notMem]
    exact fun hm => hx ⟨by linarith [hm.1], by simp [hm.2.le]⟩
  refinement_ae := ae_of_all _ fun x => by
    have hI : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    rw [Nat.cast_one, hI]
    simp [haarFilter]
    norm_num [haarPhiFun]
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) (1 / 2)
    · have hA : (2 * x) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hB : (2 * x - 1) ∉ Set.Ico (0 : ℝ) 1 := fun h => by linarith [h.1, h1.2]
      have hX : x ∈ Set.Ico (0 : ℝ) 1 := ⟨h1.1, by linarith [h1.2]⟩
      simp [Set.indicator_of_mem hX, Set.indicator_of_mem hA, Set.indicator_of_notMem hB]
    · by_cases h2 : x ∈ Set.Ico (1 / 2 : ℝ) 1
      · have hA : (2 * x) ∉ Set.Ico (0 : ℝ) 1 := fun h => by linarith [h.2, h2.1]
        have hB : (2 * x - 1) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
        have hX : x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [h2.1], h2.2⟩
        simp [Set.indicator_of_mem hX, Set.indicator_of_notMem hA, Set.indicator_of_mem hB]
      · have hX : x ∉ Set.Ico (0 : ℝ) 1 := fun h => by
          rcases lt_or_ge x (1 / 2) with hlt | hge; exact h1 ⟨h.1, hlt⟩; exact h2 ⟨hge, h.2⟩
        have hA : (2 * x) ∉ Set.Ico (0 : ℝ) 1 := fun h => h1 ⟨by linarith [h.1], by linarith [h.2]⟩
        have hB : (2 * x - 1) ∉ Set.Ico (0 : ℝ) 1 :=
          fun h => h2 ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [Set.indicator_of_notMem hX, Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]

/-- The Haar scaling function has integral `1`. -/
theorem haarPhi_integral_eq_one : ∫ x : ℝ, haarPhiRefinable.φ x = 1 := by
  change ∫ x : ℝ, Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ => (1 : ℂ)) x = 1
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico]; norm_num

/-- Integer translates of the Haar scaling function `1_{[0, 1)}` are orthonormal. -/
theorem haarPhi_orthonormal : ∀ n : ℤ, phiAutocorr haarPhiRefinable.φ n = eZ 0 n :=
  cohen_orthonormal_of_nonzero_halfPi haar_isNormalizedFilter haar_satisfiesQMF le_rfl
    haar_nonzero_halfPi haarPhiRefinable haarPhi_integral_eq_one

/-- Real coefficients of the Daubechies `D4` scaling filter (`N = 3`). -/
noncomputable def d4Real (k : ℤ) : ℝ :=
  if k = 0 then (1 + Real.sqrt 3) / 8
  else if k = 1 then (3 + Real.sqrt 3) / 8
  else if k = 2 then (3 - Real.sqrt 3) / 8
  else if k = 3 then (1 - Real.sqrt 3) / 8
  else 0

/-- Complexified Daubechies `D4` scaling filter (`N = 3`). -/
noncomputable def d4Filter (k : ℤ) : ℂ :=
  (d4Real k : ℂ)

/-- `d4Filter` is supported on `[0, 3]`. -/
theorem d4_hasFilterSupport : HasFilterSupport 3 d4Filter := by
  intro k hk; rw [Finset.mem_Icc] at hk
  have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by omega
  simp [d4Filter, d4Real, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

/-- `d4Filter` is normalized (`∑ c_k = 1`). -/
theorem d4_isNormalizedFilter : IsNormalizedFilter 3 d4Filter := by
  refine ⟨d4_hasFilterSupport, ?_⟩
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  have hR : ∑ k ∈ Finset.Icc (0 : ℤ) 3, d4Real k = 1 := by
    rw [hI]; simp [d4Real]; ring
  have hC : ∑ k ∈ Finset.Icc (0 : ℤ) (3 : ℕ), d4Filter k =
      ((∑ k ∈ Finset.Icc (0 : ℤ) 3, d4Real k : ℝ) : ℂ) := by
    unfold d4Filter; push_cast; rfl
  rw [hC, hR, Complex.ofReal_one]

private lemma d4Real_autocorr (m : ℤ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) 3, d4Real k * d4Real (k - m) =
      if m = 0 then (1 / 2 : ℝ)
      else if m = 1 ∨ m = -1 then (9 / 32 : ℝ)
      else if m = 3 ∨ m = -3 then (-1 / 32 : ℝ)
      else 0 := by
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hm : -3 ≤ m ∧ m ≤ 3
  · rw [hI]
    rcases hm with ⟨hm_lo, hm_hi⟩
    interval_cases m <;>
      · simp [d4Real]
        nlinarith [hsq]
  · have hzero : ∀ k ∈ Finset.Icc (0 : ℤ) 3, d4Real (k - m) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hne : k - m ≠ 0 ∧ k - m ≠ 1 ∧ k - m ≠ 2 ∧ k - m ≠ 3 := by omega
      simp [d4Real, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
    have hsum0 : ∑ k ∈ Finset.Icc (0 : ℤ) 3, d4Real k * d4Real (k - m) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hzero k hk, mul_zero]
    have hnot : m ≠ 0 ∧ ¬(m = 1 ∨ m = -1) ∧ ¬(m = 3 ∨ m = -3) := by omega
    simp [hsum0, hnot.1, hnot.2.1, hnot.2.2]

/-- Exact rational autocorrelation of Daubechies `D4`:
`a_0 = 1/2`, `a_{±1} = 9/32`, `a_{±2} = 0`, `a_{±3} = -1/32`. -/
theorem d4_filterAutocorr (m : ℤ) :
    filterAutocorr 3 d4Filter m =
      if m = 0 then (1 / 2 : ℂ)
      else if m = 1 ∨ m = -1 then (9 / 32 : ℂ)
      else if m = 3 ∨ m = -3 then (-1 / 32 : ℂ)
      else 0 := by
  unfold filterAutocorr d4Filter
  rw [Nat.cast_ofNat]
  have hcast : (∑ k ∈ Finset.Icc (0 : ℤ) 3, (d4Real k : ℂ) * star (d4Real (k - m) : ℂ)) =
      ((∑ k ∈ Finset.Icc (0 : ℤ) 3, d4Real k * d4Real (k - m) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hcast, d4Real_autocorr m]
  split_ifs <;> norm_num

/-- Daubechies `D4` satisfies the QMF identity. -/
theorem d4_satisfiesQMF : SatisfiesQMF 3 d4Filter := by
  rw [satisfiesQMF_iff_filterAutocorr_even d4_hasFilterSupport]
  intro r
  rw [d4_filterAutocorr]
  by_cases hr : r = 0
  · subst hr; norm_num
  · have h1 : (2 * r : ℤ) ≠ 0 := by omega
    have h2 : ¬(2 * r = (1 : ℤ) ∨ 2 * r = -1) := by omega
    have h3 : ¬(2 * r = (3 : ℤ) ∨ 2 * r = -3) := by omega
    simp [hr, h1, h2, h3]

/-- Exact trigonometric identity for Daubechies `D4`:
`|m_0(ω)|^2 = cos^4(ω/2) (1 + 2 sin^2(ω/2))`. -/
theorem d4_normSq_scalingSymbol_eq (ω : ℝ) :
    ‖scalingSymbol 3 d4Filter ω‖ ^ 2 =
      Real.cos (ω / 2) ^ 4 * (1 + 2 * Real.sin (ω / 2) ^ 2) := by
  have hnorm := normSq_scalingSymbol_eq_sum_filterAutocorr d4_hasFilterSupport ω
  have hre := congrArg Complex.re hnorm
  have hI : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  have hexp_re : ∀ m : ℤ, (Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))).re =
      Real.cos ((m : ℝ) * ω) := fun m => by
    rw [show -Complex.I * (m : ℂ) * (ω : ℂ) = ((-(m : ℝ) * ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re,
      show (-(m : ℝ) * ω) = -((m : ℝ) * ω) by ring, Real.cos_neg]
  have hc : ∀ (m : ℤ) (a : ℝ),
      ((a : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))).re = a * Real.cos ((m : ℝ) * ω) :=
    fun m a => by rw [Complex.re_ofReal_mul, hexp_re m]
  have ha0 : filterAutocorr 3 d4Filter 0 = ((1 / 2 : ℝ) : ℂ) := by rw [d4_filterAutocorr]; norm_num
  have ha1 : filterAutocorr 3 d4Filter 1 = ((9 / 32 : ℝ) : ℂ) := by rw [d4_filterAutocorr]; norm_num
  have han1 : filterAutocorr 3 d4Filter (-1) = ((9 / 32 : ℝ) : ℂ) := by
    rw [d4_filterAutocorr]; norm_num
  have ha2 : filterAutocorr 3 d4Filter 2 = ((0 : ℝ) : ℂ) := by rw [d4_filterAutocorr]; norm_num
  have han2 : filterAutocorr 3 d4Filter (-2) = ((0 : ℝ) : ℂ) := by rw [d4_filterAutocorr]; norm_num
  have ha3 : filterAutocorr 3 d4Filter 3 = ((-1 / 32 : ℝ) : ℂ) := by
    rw [d4_filterAutocorr]; norm_num
  have han3 : filterAutocorr 3 d4Filter (-3) = ((-1 / 32 : ℝ) : ℂ) := by
    rw [d4_filterAutocorr]; norm_num
  have htrig : (∑ m ∈ Finset.Icc (-3 : ℤ) 3,
        filterAutocorr 3 d4Filter m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))).re =
      1 / 2 + (9 / 16 : ℝ) * Real.cos ω - (1 / 16 : ℝ) * Real.cos (3 * ω) := by
    rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Int.reduceNeg, ha0, ha1, han1, ha2, han2, ha3, han3, Complex.add_re,
      hc (-3), hc (-2), hc (-1), hc 0, hc 1, hc 2, hc 3]
    norm_num
    linarith [Real.cos_neg ω, Real.cos_neg (3 * ω)]
  have hnorm_re : (‖scalingSymbol 3 d4Filter ω‖ ^ 2 : ℝ) =
      1 / 2 + (9 / 16 : ℝ) * Real.cos ω - (1 / 16 : ℝ) * Real.cos (3 * ω) := by
    have hre' : ((‖scalingSymbol 3 d4Filter ω‖ ^ 2 : ℝ) : ℂ).re =
        (∑ m ∈ Finset.Icc (-3 : ℤ) 3,
          filterAutocorr 3 d4Filter m * Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))).re := by
      simpa [Nat.cast_ofNat] using hre
    rw [Complex.ofReal_re, htrig] at hre'
    exact hre'
  rw [hnorm_re]
  have hω2 : ω = 2 * (ω / 2) := by ring
  have hc2 : Real.cos ω = 2 * Real.cos (ω / 2) ^ 2 - 1 := by
    nth_rw 1 [hω2]; exact Real.cos_two_mul (ω / 2)
  have hc3 : Real.cos (3 * ω) = 4 * Real.cos ω ^ 3 - 3 * Real.cos ω := Real.cos_three_mul ω
  have hsc : Real.sin (ω / 2) ^ 2 + Real.cos (ω / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω / 2)
  rw [hc3, hc2]
  linear_combination -(Real.cos (ω / 2) ^ 4 * (2 * hsc))

/-- The Daubechies `D4` scaling symbol does not vanish on `[-π/2, π/2]`. -/
theorem d4_nonzero_halfPi :
    ∀ ω ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), scalingSymbol 3 d4Filter ω ≠ 0 := by
  intro ω hω hzero
  have hpos_sq : 0 < ‖scalingSymbol 3 d4Filter ω‖ ^ 2 := by
    rw [d4_normSq_scalingSymbol_eq]
    have hcos : 0 < Real.cos (ω / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2, Real.pi_pos]⟩
    have hfac : 0 < 1 + 2 * Real.sin (ω / 2) ^ 2 := by positivity
    positivity
  rw [hzero, norm_zero, sq, mul_zero] at hpos_sq
  exact lt_irrefl 0 hpos_sq

/-- For every `M ≥ 3`, `λ = 1` is a simple eigenvalue of the Daubechies `D4` transfer operator. -/
theorem d4_isSimpleUnitEigenvalue (M : ℕ) (hM : 3 ≤ M) :
    IsSimpleUnitEigenvalue M (filterAutocorr 3 d4Filter) :=
  cohen_simpleUnitEigenvalue_of_nonzero_halfPi d4_isNormalizedFilter d4_satisfiesQMF hM
    d4_nonzero_halfPi

/-- Direct finite-matrix elimination showing `λ = 1` is simple for Daubechies `D4` on `E_3`. -/
theorem d4_isSimpleUnitEigenvalue_M3 :
    IsSimpleUnitEigenvalue 3 (filterAutocorr 3 d4Filter) := by
  intro u hu
  let a := filterAutocorr 3 d4Filter
  have hrow : ∀ (n : ℤ) (hn : n ∈ Finset.Icc (-3 : ℤ) 3),
      2 * (a (2 * n + 3) * u ⟨-3, by decide⟩ + a (2 * n + 2) * u ⟨-2, by decide⟩ +
        a (2 * n + 1) * u ⟨-1, by decide⟩ + a (2 * n) * u ⟨0, by decide⟩ +
        a (2 * n - 1) * u ⟨1, by decide⟩ + a (2 * n - 2) * u ⟨2, by decide⟩ +
        a (2 * n - 3) * u ⟨3, by decide⟩) = u ⟨n, hn⟩ := by
    intro n hn
    have htz := (lawtonTransferZ_embedEM 3 a u hn).trans (congrFun hu ⟨n, hn⟩)
    unfold lawtonTransferZ at htz
    have hsum : ∀ f : ℤ → ℂ, ∑ m ∈ Finset.Icc (-(3 : ℕ) : ℤ) (3 : ℕ), f m =
        f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
      intro f
      rw [show Finset.Icc (-(3 : ℕ) : ℤ) (3 : ℕ) = {-3, -2, -1, 0, 1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum] at htz
    have hm3 : embedEM 3 u (-3) = u ⟨-3, by decide⟩ := by simp [embedEM]
    have hm2 : embedEM 3 u (-2) = u ⟨-2, by decide⟩ := by simp [embedEM]
    have hm1 : embedEM 3 u (-1) = u ⟨-1, by decide⟩ := by simp [embedEM]
    have h0 : embedEM 3 u 0 = u ⟨0, by decide⟩ := by simp [embedEM]
    have hp1 : embedEM 3 u 1 = u ⟨1, by decide⟩ := by simp [embedEM]
    have hp2 : embedEM 3 u 2 = u ⟨2, by decide⟩ := by simp [embedEM]
    have hp3 : embedEM 3 u 3 = u ⟨3, by decide⟩ := by simp [embedEM]
    rw [hm3, hm2, hm1, h0, hp1, hp2, hp3] at htz
    simpa [sub_neg_eq_add, sub_zero, add_assoc] using htz
  have hm3 := hrow (-3) (by decide); have hm2 := hrow (-2) (by decide)
  have hm1 := hrow (-1) (by decide); have hp1 := hrow 1 (by decide)
  have hp2 := hrow 2 (by decide); have hp3 := hrow 3 (by decide)
  simp only [a, d4_filterAutocorr] at hm3 hm2 hm1 hp1 hp2 hp3
  norm_num at hm3 hm2 hm1 hp1 hp2 hp3
  have um3 : u ⟨-3, by decide⟩ = 0 := by linear_combination -(16 / 17 : ℂ) * hm3
  have up3 : u ⟨3, by decide⟩ = 0 := by linear_combination -(16 / 17 : ℂ) * hp3
  have um2 : u ⟨-2, by decide⟩ = -(1 / 16 : ℂ) * u ⟨-1, by decide⟩ := by
    linear_combination -hm2 + (9 / 16 : ℂ) * um3
  have up2 : u ⟨2, by decide⟩ = -(1 / 16 : ℂ) * u ⟨1, by decide⟩ := by
    linear_combination -hp2 + (9 / 16 : ℂ) * up3
  have rel_m1 : (1 / 2 : ℂ) * u ⟨-1, by decide⟩ + (1 / 16 : ℂ) * u ⟨1, by decide⟩ = 0 := by
    linear_combination -hm1 + um2 + (9 / 16 : ℂ) * um3
  have rel_p1 : (1 / 16 : ℂ) * u ⟨-1, by decide⟩ + (1 / 2 : ℂ) * u ⟨1, by decide⟩ = 0 := by
    linear_combination -hp1 + up2 + (9 / 16 : ℂ) * up3
  have um1 : u ⟨-1, by decide⟩ = 0 := by
    linear_combination (128 / 63 : ℂ) * rel_m1 - (16 / 63 : ℂ) * rel_p1
  have up1 : u ⟨1, by decide⟩ = 0 := by
    linear_combination (128 / 63 : ℂ) * rel_p1 - (16 / 63 : ℂ) * rel_m1
  rw [um1, mul_zero] at um2; rw [up1, mul_zero] at up2
  ext ⟨n, hn⟩
  have hn' : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
    rw [Finset.mem_Icc] at hn; omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [um3, um2, um1, up1, up2, up3, e0, eVec]

/-!
## Section 6: Explicit `d = 3` Cohen Counterexample
-/

/-- The `d = 3` stretched-Haar scaling filter (`c_0 = c_3 = 1/2`, zero elsewhere). -/
noncomputable def cohen3Filter (k : ℤ) : ℂ :=
  if k = 0 ∨ k = 3 then (1 / 2 : ℂ) else 0

/-- `cohen3Filter` is supported on `[0, 3]`. -/
theorem cohen3_hasFilterSupport : HasFilterSupport 3 cohen3Filter := by
  intro k hk; rw [Finset.mem_Icc] at hk
  have hne : ¬(k = 0 ∨ k = 3) := by omega
  simp [cohen3Filter, hne]

/-- `cohen3Filter` is normalized (`∑ c_k = 1`). -/
theorem cohen3_isNormalizedFilter : IsNormalizedFilter 3 cohen3Filter := by
  refine ⟨cohen3_hasFilterSupport, ?_⟩
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  rw [Nat.cast_ofNat, hI]; norm_num [cohen3Filter]

/-- Closed form `m_0(ω) = (1 + e^{-3iω}) / 2` for `cohen3Filter`. -/
theorem cohen3_scalingSymbol_eq (ω : ℝ) :
    scalingSymbol 3 cohen3Filter ω = (1 + Complex.exp (-3 * Complex.I * (ω : ℂ))) / 2 := by
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  unfold scalingSymbol
  rw [Nat.cast_ofNat, hI]
  simp [cohen3Filter]
  ring_nf

/-- Cohen's condition fails for `cohen3Filter`: `m_0(π/3) = 0` with `π/3 ∈ [-π/2, π/2]`. -/
theorem cohen3_scalingSymbol_zero :
    (Real.pi / 3) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      scalingSymbol 3 cohen3Filter (Real.pi / 3) = 0 := by
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  rw [cohen3_scalingSymbol_eq]
  have hexp : Complex.exp (-3 * Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) = -1 := by
    rw [show -3 * Complex.I * ((Real.pi / 3 : ℝ) : ℂ) = (-Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  rw [hexp]; norm_num

/-- Exact autocorrelation of `cohen3Filter`: `a_0 = 1/2`, `a_{±3} = 1/4`, else `0`. -/
theorem cohen3_filterAutocorr (m : ℤ) :
    filterAutocorr 3 cohen3Filter m =
      if m = 0 then (1 / 2 : ℂ) else if m = 3 ∨ m = -3 then (1 / 4 : ℂ) else 0 := by
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  unfold filterAutocorr
  rw [Nat.cast_ofNat, hI]
  by_cases hm0 : m = 0
  · subst hm0; simp [cohen3Filter, map_ofNat]; norm_num
  · by_cases hm3 : m = 3
    · subst hm3; simp [cohen3Filter, map_ofNat]; norm_num
    · by_cases hmn3 : m = -3
      · subst hmn3; simp [cohen3Filter, map_ofNat]; norm_num
      · simp [hm0, hm3, hmn3, cohen3Filter]
        split_ifs <;> norm_num at * <;> omega

/-- `cohen3Filter` satisfies the QMF identity `|m_0(ω)|^2 + |m_0(ω + π)|^2 = 1`. -/
theorem cohen3_satisfiesQMF : SatisfiesQMF 3 cohen3Filter := by
  rw [satisfiesQMF_iff_filterAutocorr_even cohen3_hasFilterSupport]
  intro r
  rw [cohen3_filterAutocorr]
  by_cases hr : r = 0
  · subst hr; norm_num
  · have h1 : (2 * r : ℤ) ≠ 0 := by omega
    have h2 : ¬(2 * r = (3 : ℤ) ∨ 2 * r = -3) := by omega
    simp [hr, h1, h2]

/-- Second linearly independent unit-eigenvector coordinates for `cohen3Filter`:
`v_2 = e_{-2} + 2 e_{-1} + 2 e_1 + e_2` on `ℤ`. -/
def cohen3SecondVecZ (n : ℤ) : ℂ :=
  if n = -2 ∨ n = 2 then 1 else if n = -1 ∨ n = 1 then 2 else 0

/-- Second unit eigenvector `v_2 ∈ E_M` for `cohen3Filter` (`M ≥ 2`). -/
def cohen3SecondVec (M : ℕ) : EM M :=
  restrictEM M cohen3SecondVecZ

/-- `e_0` is fixed by the `cohen3Filter` transfer operator. -/
theorem cohen3_lawtonTransfer_fixes_e0 (M : ℕ) :
    lawtonTransfer M (filterAutocorr 3 cohen3Filter) (e0 M) = e0 M :=
  lawtonTransfer_e0 M ((satisfiesQMF_iff_filterAutocorr_even cohen3_hasFilterSupport).mp
    cohen3_satisfiesQMF)

/-- `cohen3SecondVec M` is fixed by the `cohen3Filter` transfer operator for all `M ≥ 2`. -/
theorem cohen3_lawtonTransfer_fixes_secondVec {M : ℕ} (hM : 2 ≤ M) :
    lawtonTransfer M (filterAutocorr 3 cohen3Filter) (cohen3SecondVec M) = cohen3SecondVec M := by
  have hext : embedEM M (cohen3SecondVec M) = cohen3SecondVecZ := by
    ext k
    by_cases hk : k ∈ Finset.Icc (-M : ℤ) M
    · simp [embedEM, cohen3SecondVec, restrictEM, hk]
    · have hk2 : ¬(k = -2 ∨ k = 2) ∧ ¬(k = -1 ∨ k = 1) := by
        rw [Finset.mem_Icc] at hk; omega
      simp [embedEM, hk, cohen3SecondVecZ, hk2.1, hk2.2]
  ext ⟨n, hn⟩
  rw [← lawtonTransferZ_embedEM M (filterAutocorr 3 cohen3Filter) (cohen3SecondVec M) hn, hext]
  unfold lawtonTransferZ
  have hsupport : ∀ k ∈ Finset.Icc (-M : ℤ) M,
      filterAutocorr 3 cohen3Filter (2 * n - k) * cohen3SecondVecZ k =
        if k ∈ ({-2, -1, 1, 2} : Finset ℤ) then
          filterAutocorr 3 cohen3Filter (2 * n - k) * cohen3SecondVecZ k else 0 := by
    intro k _
    split_ifs with hmem
    · rfl
    · have hk : ¬(k = -2 ∨ k = 2) ∧ ¬(k = -1 ∨ k = 1) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
      simp [cohen3SecondVecZ, hk.1, hk.2]
  rw [Finset.sum_congr rfl hsupport, ← Finset.sum_filter]
  have hfilt : (Finset.Icc (-M : ℤ) M).filter (fun k => k ∈ ({-2, -1, 1, 2} : Finset ℤ)) =
      {-2, -1, 1, 2} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hfilt]
  simp only [cohen3_filterAutocorr, cohen3SecondVecZ, cohen3SecondVec, restrictEM]
  norm_num
  rcases eq_or_ne n (-2) with rfl | hn2
  · norm_num
  · rcases eq_or_ne n (-1) with rfl | hn1
    · norm_num
    · rcases eq_or_ne n 1 with rfl | hp1'
      · norm_num
      · rcases eq_or_ne n 2 with rfl | hp2'
        · norm_num
        · rcases eq_or_ne n 0 with rfl | hn0
          · norm_num
          · have hbig : (3 : ℤ) ≤ n ∨ n ≤ -3 := by omega
            have hm_nz : ∀ m ∈ ({2 * n + 2, 2 * n + 1, 2 * n - 1, 2 * n - 2} : Finset ℤ),
                m ≠ 0 ∧ ¬(m = 3 ∨ m = -3) := by
              intro m hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              omega
            have hp2 := hm_nz (2 * n + 2) (by simp)
            have hp1 := hm_nz (2 * n + 1) (by simp)
            have hm1 := hm_nz (2 * n - 1) (by simp)
            have hm2 := hm_nz (2 * n - 2) (by simp)
            simp [hn2, hn1, hp1', hp2', hp2.1, hp2.2, hp1.1, hp1.2, hm1.1, hm1.2, hm2.1, hm2.2]

/-- `cohen3SecondVec M` is nonzero for `M ≥ 1`. -/
theorem cohen3SecondVec_ne_zero {M : ℕ} (hM : 1 ≤ M) : cohen3SecondVec M ≠ 0 := by
  intro h0
  have h1 := congrFun h0 ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  simp [cohen3SecondVec, restrictEM, cohen3SecondVecZ] at h1

/-- `{e0 M, cohen3SecondVec M}` is linearly independent in `E_M` (`M ≥ 1`). -/
theorem cohen3_e0_secondVec_linearIndependent {M : ℕ} (hM : 1 ≤ M) :
    LinearIndependent ℂ ![e0 M, cohen3SecondVec M] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg ⟨0, zeroMemIcc M⟩
  have h1 := congrFun hg ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e0, eVec,
    cohen3SecondVec, restrictEM, cohen3SecondVecZ] at h0 h1
  norm_num at h0 h1
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- The unit eigenspace `ker (T_M - I)` of `cohen3Filter` has dimension `≥ 2` for `M ≥ 2`. -/
theorem cohen3_unit_eigenspace_finrank_ge_two {M : ℕ} (hM : 2 ≤ M) :
    2 ≤ Module.finrank ℂ
      (LinearMap.ker (lawtonTransfer M (filterAutocorr 3 cohen3Filter) - LinearMap.id)) := by
  have he0K : e0 M ∈ LinearMap.ker (lawtonTransfer M (filterAutocorr 3 cohen3Filter) - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, cohen3_lawtonTransfer_fixes_e0 M,
      sub_self]
  have hv2K : cohen3SecondVec M ∈
      LinearMap.ker (lawtonTransfer M (filterAutocorr 3 cohen3Filter) - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      cohen3_lawtonTransfer_fixes_secondVec hM, sub_self]
  have hle : Submodule.span ℂ (Set.range ![e0 M, cohen3SecondVec M]) ≤
      LinearMap.ker (lawtonTransfer M (filterAutocorr 3 cohen3Filter) - LinearMap.id) := by
    rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact he0K
    · exact hv2K
  have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range ![e0 M, cohen3SecondVec M])) = 2 := by
    rw [finrank_span_eq_card (cohen3_e0_secondVec_linearIndependent (by omega : 1 ≤ M))]
    norm_num
  exact hcard ▸ Submodule.finrank_mono hle

/-- `cohen3Filter` violates Lawton's simple-unit-eigenvalue condition for all `M ≥ 2`. -/
theorem cohen3_not_isSimpleUnitEigenvalue {M : ℕ} (hM : 2 ≤ M) :
    ¬ IsSimpleUnitEigenvalue M (filterAutocorr 3 cohen3Filter) := by
  intro hsimp
  have hfix := cohen3_lawtonTransfer_fixes_secondVec hM
  have hcol := hsimp (cohen3SecondVec M) hfix
  have h0 : cohen3SecondVec M ⟨0, zeroMemIcc M⟩ = 0 := by
    simp [cohen3SecondVec, restrictEM, cohen3SecondVecZ]
  rw [h0, zero_smul] at hcol
  exact cohen3SecondVec_ne_zero (by omega : 1 ≤ M) hcol

/-- Real-valued stretched box function `(1/3) · 1_{[0, 3]}`. -/
noncomputable def cohen3BoxReal (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 3) (fun _ => (1 / 3 : ℝ)) x

/-- Complex-valued stretched box function `(1/3) · 1_{[0, 3]}` for `cohen3Filter`. -/
noncomputable def cohen3Box (x : ℝ) : ℂ :=
  (cohen3BoxReal x : ℂ)

/-- Half-open companion `(1/3) · 1_{[0, 3)}` satisfying the dilation identity pointwise
everywhere on `ℝ`. -/
noncomputable def cohen3BoxIco (x : ℝ) : ℂ :=
  ((Set.indicator (Set.Ico (0 : ℝ) 3) (fun _ => (1 / 3 : ℝ)) x : ℝ) : ℂ)

/-- Pointwise everywhere except `x = 3/2`, `cohen3Box` satisfies the two-scale refinement equation
`φ(x) = φ(2x) + φ(2x - 3)`. -/
theorem cohen3Box_dilation_ne_three_halves {x : ℝ} (hx : x ≠ 3 / 2) :
    cohen3Box x =
      2 * ∑ k ∈ Finset.Icc (0 : ℤ) 3, cohen3Filter k * cohen3Box (2 * x - k) := by
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  rw [hI]
  have hsumR : cohen3BoxReal x = cohen3BoxReal (2 * x) + cohen3BoxReal (2 * x - 3) := by
    unfold cohen3BoxReal
    by_cases h1 : x ∈ Set.Icc (0 : ℝ) (3 / 2)
    · have hxlt : x < 3 / 2 := lt_of_le_of_ne h1.2 hx
      have hA : (2 * x) ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith [h1.1], by linarith⟩
      have hB : (2 * x - 3) ∉ Set.Icc (0 : ℝ) 3 := fun h => by linarith [h.1, hxlt]
      have hX : x ∈ Set.Icc (0 : ℝ) 3 := ⟨h1.1, by linarith⟩
      simp [Set.indicator_of_mem hX, Set.indicator_of_mem hA, Set.indicator_of_notMem hB]
    · by_cases h2 : x ∈ Set.Icc (3 / 2 : ℝ) 3
      · have hxgt : 3 / 2 < x := lt_of_le_of_ne h2.1 hx.symm
        have hA : (2 * x) ∉ Set.Icc (0 : ℝ) 3 := fun h => by linarith [h.2, hxgt]
        have hB : (2 * x - 3) ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith, by linarith [h2.2]⟩
        have hX : x ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith, h2.2⟩
        simp [Set.indicator_of_mem hX, Set.indicator_of_notMem hA, Set.indicator_of_mem hB]
      · have hX : x ∉ Set.Icc (0 : ℝ) 3 := fun h => by
          rcases le_or_gt x (3 / 2) with hle | hgt; exact h1 ⟨h.1, hle⟩; exact h2 ⟨hgt.le, h.2⟩
        have hA : (2 * x) ∉ Set.Icc (0 : ℝ) 3 := fun h => h1 ⟨by linarith [h.1], by linarith [h.2]⟩
        have hB : (2 * x - 3) ∉ Set.Icc (0 : ℝ) 3 :=
          fun h => h2 ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [Set.indicator_of_notMem hX, Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]
  simp [cohen3Filter]
  norm_num [cohen3Box, hsumR]
  ring

/-- Almost everywhere on `ℝ`, `cohen3Box` satisfies the two-scale refinement equation. -/
theorem cohen3Box_dilation_ae :
    ∀ᵐ x ∂volume, cohen3Box x =
      2 * ∑ k ∈ Finset.Icc (0 : ℤ) 3, cohen3Filter k * cohen3Box (2 * x - k) := by
  have hne : ∀ᵐ x ∂volume, x ≠ (3 / 2 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  exact cohen3Box_dilation_ne_three_halves hx

/-- Half-open companion `cohen3BoxIco` satisfies the dilation identity pointwise everywhere. -/
theorem cohen3BoxIco_dilation_everywhere (x : ℝ) :
    cohen3BoxIco x =
      2 * ∑ k ∈ Finset.Icc (0 : ℤ) 3, cohen3Filter k * cohen3BoxIco (2 * x - k) := by
  have hI : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
  rw [hI]
  let f : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) 3) (fun _ => (1 / 3 : ℝ))
  have hsumR : f x = f (2 * x) + f (2 * x - 3) := by
    dsimp only [f]
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) (3 / 2)
    · have hA : (2 * x) ∈ Set.Ico (0 : ℝ) 3 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hB : (2 * x - 3) ∉ Set.Ico (0 : ℝ) 3 := fun h => by linarith [h.1, h1.2]
      have hX : x ∈ Set.Ico (0 : ℝ) 3 := ⟨h1.1, by linarith [h1.2]⟩
      simp [Set.indicator_of_mem hX, Set.indicator_of_mem hA, Set.indicator_of_notMem hB]
    · by_cases h2 : x ∈ Set.Ico (3 / 2 : ℝ) 3
      · have hA : (2 * x) ∉ Set.Ico (0 : ℝ) 3 := fun h => by linarith [h.2, h2.1]
        have hB : (2 * x - 3) ∈ Set.Ico (0 : ℝ) 3 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
        have hX : x ∈ Set.Ico (0 : ℝ) 3 := ⟨by linarith [h2.1], h2.2⟩
        simp [Set.indicator_of_mem hX, Set.indicator_of_notMem hA, Set.indicator_of_mem hB]
      · have hX : x ∉ Set.Ico (0 : ℝ) 3 := fun h => by
          rcases lt_or_ge x (3 / 2) with hlt | hge; exact h1 ⟨h.1, hlt⟩; exact h2 ⟨hge, h.2⟩
        have hA : (2 * x) ∉ Set.Ico (0 : ℝ) 3 := fun h => h1 ⟨by linarith [h.1], by linarith [h.2]⟩
        have hB : (2 * x - 3) ∉ Set.Ico (0 : ℝ) 3 :=
          fun h => h2 ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [Set.indicator_of_notMem hX, Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]
  change (f x : ℂ) = 2 * ∑ k ∈ ({0, 1, 2, 3} : Finset ℤ), cohen3Filter k * (f (2 * x - k) : ℂ)
  simp [cohen3Filter]
  norm_num [hsumR]
  ring

/-- `cohen3Box` and `cohen3BoxIco` agree almost everywhere. -/
theorem cohen3Box_ae_eq_Ico : cohen3Box =ᵐ[volume] cohen3BoxIco := by
  have hne : ∀ᵐ x ∂volume, x ≠ (3 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx
  unfold cohen3Box cohen3BoxReal cohen3BoxIco
  by_cases hmem : x ∈ Set.Ico (0 : ℝ) 3
  · have hcc : x ∈ Set.Icc (0 : ℝ) 3 := ⟨hmem.1, hmem.2.le⟩
    simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hcc]
  · have hcc : x ∉ Set.Icc (0 : ℝ) 3 := by
      intro h; exact hmem ⟨h.1, lt_of_le_of_ne h.2 hx⟩
    simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hcc]

/-- `cohen3Box` bundled as `RefinableCompactL2 3 cohen3Filter`. -/
noncomputable def cohen3BoxRefinable : RefinableCompactL2 3 cohen3Filter where
  φ := cohen3Box
  memLp_two := by
    have heq : cohen3Box = Set.indicator (Set.Icc (0 : ℝ) 3) (fun _ => (1 / 3 : ℂ)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 3
      · simp [cohen3Box, cohen3BoxReal, Set.indicator_of_mem hx]
      · simp [cohen3Box, cohen3BoxReal, Set.indicator_of_notMem hx]
    rw [heq]
    exact memLp_indicator_const 2 measurableSet_Icc (1 / 3 : ℂ)
      (Or.inr (by simp [Real.volume_Icc]))
  support_radius := 3
  supp_ae := ae_of_all _ fun x hx => by
    have hnot : x ∉ Set.Icc (0 : ℝ) 3 := by
      intro h; exact hx ⟨by linarith [h.1], h.2⟩
    simp [cohen3Box, cohen3BoxReal, Set.indicator_of_notMem hnot]
  refinement_ae := cohen3Box_dilation_ae

/-- `cohen3Box` has total integral `1`. -/
theorem cohen3Box_integral_eq_one : ∫ x : ℝ, cohen3Box x = 1 := by
  have heq : cohen3Box = Set.indicator (Set.Icc (0 : ℝ) 3) (fun _ => (1 / 3 : ℂ)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 3
    · simp [cohen3Box, cohen3BoxReal, Set.indicator_of_mem hx]
    · simp [cohen3Box, cohen3BoxReal, Set.indicator_of_notMem hx]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  norm_num

/-- Exact autocorrelation values of `cohen3Box`: `g(0) = 1/3`, `g(±1) = 2/9`, `g(±2) = 1/9`,
and `g(n) = 0` for `|n| ≥ 3`. -/
theorem cohen3Box_autocorr (n : ℤ) :
    phiAutocorr cohen3Box n =
      if n = 0 then (1 / 3 : ℂ)
      else if n = -1 ∨ n = 1 then (2 / 9 : ℂ)
      else if n = -2 ∨ n = 2 then (1 / 9 : ℂ)
      else 0 := by
  have heq : (fun x : ℝ => cohen3Box x * star (cohen3Box (x - n))) =
      Set.indicator (Set.Icc (max (0 : ℝ) n) (min (3 : ℝ) (n + 3))) (fun _ => (1 / 9 : ℂ)) := by
    ext x
    have hmem_iff : x ∈ Set.Icc (0 : ℝ) 3 ∧ (x - n) ∈ Set.Icc (0 : ℝ) 3 ↔
        x ∈ Set.Icc (max (0 : ℝ) n) (min (3 : ℝ) (n + 3)) := by
      rw [← Set.Icc_inter_Icc, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Icc, Set.mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
    by_cases h1 : x ∈ Set.Icc (0 : ℝ) 3
    · by_cases h2 : (x - n) ∈ Set.Icc (0 : ℝ) 3
      · have hm := hmem_iff.mp ⟨h1, h2⟩
        simp [cohen3Box, cohen3BoxReal, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem hm]
        norm_num
      · have hnm : x ∉ Set.Icc (max (0 : ℝ) n) (min (3 : ℝ) (n + 3)) :=
          fun hm => h2 (hmem_iff.mpr hm).2
        simp [cohen3Box, cohen3BoxReal, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem hnm]
    · have hnm : x ∉ Set.Icc (max (0 : ℝ) n) (min (3 : ℝ) (n + 3)) :=
        fun hm => h1 (hmem_iff.mpr hm).1
      simp [cohen3Box, cohen3BoxReal, Set.indicator_of_notMem h1, Set.indicator_of_notMem hnm]
  unfold phiAutocorr
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  by_cases hn : -2 ≤ n ∧ n ≤ 2
  · rcases hn with ⟨hlo, hhi⟩
    interval_cases n <;> norm_num [Complex.real_smul]
  · have hle0 : min (3 : ℝ) (n + 3) - max (0 : ℝ) n ≤ 0 := by
      have hZ : n ≤ -3 ∨ 3 ≤ n := by omega
      rcases hZ with hneg | hpos
      · have h1 : (n : ℝ) + 3 ≤ 0 := by exact_mod_cast (by omega : n + 3 ≤ 0)
        linarith [min_le_right (3 : ℝ) (n + 3), le_max_left (0 : ℝ) n]
      · have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        linarith [min_le_left (3 : ℝ) (n + 3), le_max_right (0 : ℝ) n]
    have hmax0 : max (min (3 : ℝ) (n + 3) - max (0 : ℝ) n) 0 = 0 := max_eq_right hle0
    have hnot : n ≠ 0 ∧ ¬(n = -1 ∨ n = 1) ∧ ¬(n = -2 ∨ n = 2) := by omega
    simp [hmax0, hnot.1, hnot.2.1, hnot.2.2]

/-- Exact linear-combination formula: `3 * g_φ(n) = (e_0 + (1/3) v_2)(n)` (`1` at `0`, `2/3` at
`±1`, `1/3` at `±2`, `0` for `|n| ≥ 3`). -/
theorem cohen3Box_normAutocorr_eq (n : ℤ) :
    3 * phiAutocorr cohen3Box n = eZ 0 n + (1 / 3 : ℂ) * cohen3SecondVecZ n := by
  rw [cohen3Box_autocorr n]
  unfold eZ cohen3SecondVecZ
  by_cases h0 : n = 0
  · subst h0; norm_num
  · by_cases h1 : n = -1 ∨ n = 1
    · rcases h1 with rfl | rfl <;> norm_num
    · by_cases h2 : n = -2 ∨ n = 2
      · rcases h2 with rfl | rfl <;> norm_num
      · simp [h0, h1, h2]

/-- The `cohen3Filter` transfer operator fixes the non-orthogonal autocorrelation sequence
`restrictEM M (phiAutocorr cohen3Box)` for every `M ≥ 3`. -/
theorem cohen3_lawtonTransfer_fixes_boxAutocorr {M : ℕ} (hNM : 3 ≤ M) :
    lawtonTransfer M (filterAutocorr 3 cohen3Filter) (restrictEM M (phiAutocorr cohen3Box)) =
      restrictEM M (phiAutocorr cohen3Box) :=
  cohen3BoxRefinable.lawtonTransfer_phiAutocorr cohen3_hasFilterSupport hNM

/-- Integer translates of `cohen3Box` are not orthogonal (`g_φ(1) = 2/9 ≠ 0`, normalized
`3 * g_φ(1) = 2/3 ≠ 0`). -/
theorem cohen3Box_translates_not_orthogonal :
    ∃ n : ℤ, n ≠ 0 ∧ phiAutocorr cohen3Box n ≠ 0 :=
  ⟨1, one_ne_zero, by rw [cohen3Box_autocorr 1]; norm_num⟩

end PNP.LawtonTransferOperatorOrthonormalityCore
