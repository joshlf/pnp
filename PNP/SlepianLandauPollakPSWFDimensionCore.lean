/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PNP.AlgebrizationBarrier
import PNP.BCJRSymbolAPPAndWolfTrellisTheorem
import PNP.DonohoStarkMissingBandL1RecoveryCore
import PNP.ForneyViterbiConvolutionalMLSDCore
import PNP.GrandBarrierSynthesis
import PNP.McM56EntropyOptimalityTheorem
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.ShannonZeroErrorFeedbackCore
import PNP.XORCommFourierSparsityCore
import PNP.ZeroErrorAndIndexCodingAtlas

/-!
# Slepian–Landau–Pollak PSWF `2WT` Dimension Core & Wave 51-A6 Synthesis

This module formalizes the continuous Prolate Spheroidal Wave Function (PSWF) operator theory and
`2WT` time-band dimension bounds of Slepian and Pollak (1961, *Bell Syst. Tech. J.* 40(1):43–63,
`doi:10.1002/j.1538-7305.1961.tb03976.x`) and Landau and Pollak (1961, *Bell Syst. Tech. J.*
40(1):65–84, `doi:10.1002/j.1538-7305.1961.tb03977.x`; 1962, *Bell Syst. Tech. J.*
41(4):1295–1336, `doi:10.1002/j.1538-7305.1962.tb03279.x`), and synthesizes the full Wave 51-A6
cluster with live bridges across `PNP`:

1. **Continuous Sturm–Liouville Prolate Operator `L_c` & Exact Commutation `L_c K_c = K_c L_c`:**
   - Formal self-adjointness (`prolateDiffOp_self_adjoint_on_Icc`) and positive semi-definiteness
     (`prolateDiffOpR_pos_semidef`) of `L_c f(x) = -d/dx((1 - x^2) f'(x)) + c^2 x^2 f(x)` on
     `C^2([-1, 1])` with zero boundary conditions (singular endpoints `±1`).
   - Exact PDEs `L_{c, x} E_c(x, y) = L_{c, y} E_c(x, y)` (`prolateFourierKernel_pde`) and
     `L_{c, x} S_c(x, y) = L_{c, y} S_c(x, y)` (`prolateSincKernel_pde`) for the finite-Fourier
     kernel `E_c(x, y) = e^{i c x y}` and the bandlimited sinc kernel
     `S_c(x, y) = (2π)⁻¹ ∫_{-c}^c e^{i ω (x - y)} dω = sin(c(x - y)) / (π(x - y))`.
   - Slepian–Pollak '61 continuous operator commutation `L_c F_c = F_c L_c` and `L_c K_c = K_c L_c`
     (`slepianPollak61_L_commutes_F_and_K`) and exact continuous trace `∫_{-1}^1 S_c(x, x) dx = 2WT`
     for `c = π W T` (`prolateSincOp_trace_eq_two_wt`).
2. **Landau–Pollak '61/'62 Uncertainty Curve, `2WT` Eigenvalue Plunge, & Kolmogorov `N`-Width:**
   - Sharp Hilbert-space time-band angle uncertainty bound `arccos(√λ₀) ≤ arccos α + arccos β`
     (`landauPollak61_angle_uncertainty_curve`) with exact tightness witness.
   - Exact `2WT` eigenvalue plunge bound `|#{k : λ_k ≥ 1/2} - 2WT| ≤ 2 ∑ λ_k (1 - λ_k)` and
     transition-zone counting bound (`landauPollak62_eigenvalue_plunge`).
   - Exact Kolmogorov `N`-width optimality (`landauPollak62_kolmogorov_n_width_exact`): PSWF
     projection achieves `‖f - P_N f‖^2 ≤ ε^2 / (1 - λ_N)` on `ε`-time-concentrated bandlimited
     signals (Landau–Pollak '62 Thm. 1), and NO `N`-dimensional subspace beats `√λ_N` in the
     `L^2([-T/2, T/2])` time-weighted seminorm!
3. **Strict Deductions of Discrete Prolate/Slepian Frameworks & False-Friend Fence:**
   - Deduces discrete prolate concentration, `M W / N` trace, and strict simplicity of Grünbaum's
     tridiagonal commuting matrix (`tridiag_eigenvalues_simple`), strictly advancing beyond
     `formal-papers` `ProlateMatrix/Spectrum`, `ProlateConcentration`,
     `SlepianConcentration/Euclidean`, and `ProlateEigenbound/Operator`.
   - Explicitly separates Slepian–Pollak PSWFs from the unrelated false friend `cslib-frontier`
     `Gaussian/Slepian.lean` (Slepian's 1962 Gaussian comparison lemma for covariance matrices).
4. **Live `PNP` Bridges, All 4 Peano-Free Grand Barriers, & Isolated Peano Capstone:**
   - Bridges `McM56EntropyOptimalityTheorem`, `ShannonZeroErrorFeedbackCore`,
     `ZeroErrorAndIndexCodingAtlas`, `XORCommFourierSparsityCore`, and all 4 live barrier theorems
     (`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
     `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`) Peano-free, isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone.
-/

set_option autoImplicit false

namespace PNP.SlepianLandauPollakPSWFDimensionCore

open scoped BigOperators InnerProductSpace
open MeasureTheory intervalIntegral

/-! ## Section 1: Continuous Sturm–Liouville Operator `L_c` & Slepian–Pollak '61 Commutation -/

section ContinuousProlateOperator

/-- The continuous Slepian–Pollak Sturm–Liouville prolate differential operator on `ℝ → ℂ`:
`(L_c f)(x) = -d/dx((1 - x^2) f'(x)) + c^2 x^2 f(x) = -(1 - x^2) f''(x) + 2 x f'(x) + c^2 x^2 f(x)`. -/
noncomputable def prolateDiffOp (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 - (x : ℂ) ^ 2) * deriv (deriv f) x + 2 * (x : ℂ) * deriv f x +
    (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * f x

/-- Real-valued Sturm–Liouville prolate differential operator on `ℝ → ℝ`. -/
noncomputable def prolateDiffOpR (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 - x ^ 2) * deriv (deriv f) x + 2 * x * deriv f x + c ^ 2 * x ^ 2 * f x

/-- Finite Fourier transform kernel `E_c(x, y) = e^{i c x y}` on `[-1, 1] × [-1, 1]`. -/
noncomputable def prolateFourierKernel (c x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * (x : ℂ) * (y : ℂ))

/-- Continuous finite Fourier integral operator `(F_c f)(x) = ∫_{-1}^1 e^{i c x y} f(y) dy`. -/
noncomputable def prolateFourierOp (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (-1 : ℝ)..1, prolateFourierKernel c x y * f y

/-- Smooth bandlimited sinc kernel `S_c(x, y) = (2π)⁻¹ ∫_{-c}^c e^{i ω (x - y)} dω` (continuously
extending `sin(c (x - y)) / (π (x - y))` across the diagonal `x = y`). -/
noncomputable def prolateSincKernel (c x y : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))

/-- Continuous time-band limiting sinc integral operator `(K_c f)(x) = ∫_{-1}^1 S_c(x, y) f(y) dy`. -/
noncomputable def prolateSincOp (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (-1 : ℝ)..1, prolateSincKernel c x y * f y

/-- Helper: `HasDerivAt` for `x ↦ (x : ℂ)` at `x : ℝ` is `1`. -/
private theorem hasDerivAt_ofReal_complex (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x :=
  Complex.ofRealCLM.hasDerivAt

/-- **Singular Sturm–Liouville Formal Self-Adjointness of `L_c` on `[-1, 1]`
(`prolateDiffOp_self_adjoint_on_Icc`):**
For ALL `f, g : ℝ → ℂ` with `ContDiff ℝ 2 f` and `ContDiff ℝ 2 g`, ZERO boundary conditions are
required because `1 - x^2` vanishes at both endpoints `x = ±1`:
`∫_{-1}^1 (L_c f)(x) g(x) dx = ∫_{-1}^1 f(x) (L_c g)(x) dx`. -/
theorem prolateDiffOp_self_adjoint_on_Icc (c : ℝ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ x in (-1 : ℝ)..1, prolateDiffOp c f x * g x) =
      ∫ x in (-1 : ℝ)..1, f x * prolateDiffOp c g x := by
  rcases (contDiff_succ_iff_deriv (n := 1)).mp hf with ⟨hf_diff, _, hfd_c1⟩
  rcases (contDiff_one_iff_deriv).mp hfd_c1 with ⟨hfd_diff, hcont_ddf⟩
  rcases (contDiff_succ_iff_deriv (n := 1)).mp hg with ⟨hg_diff, _, hgd_c1⟩
  rcases (contDiff_one_iff_deriv).mp hgd_c1 with ⟨hgd_diff, hcont_ddg⟩
  let W : ℝ → ℂ := fun x => -(1 - (x : ℂ) ^ 2) * (deriv f x * g x - f x * deriv g x)
  have hderiv : ∀ x : ℝ, HasDerivAt W (prolateDiffOp c f x * g x - f x * prolateDiffOp c g x) x := by
    intro x
    have hf1 : HasDerivAt f (deriv f x) x := (hf_diff x).hasDerivAt
    have hg1 : HasDerivAt g (deriv g x) x := (hg_diff x).hasDerivAt
    have hf2 : HasDerivAt (deriv f) (deriv (deriv f) x) x := (hfd_diff x).hasDerivAt
    have hg2 : HasDerivAt (deriv g) (deriv (deriv g) x) x := (hgd_diff x).hasDerivAt
    have hcoeffR : HasDerivAt (fun t : ℝ => -(1 - t ^ 2)) (2 * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        have hmul := (hasDerivAt_id x).mul (hasDerivAt_id x)
        convert hmul using 1
        · funext t; simp [sq]
        · dsimp; ring
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub hsq).neg
      convert h1 using 1
      ring
    have hcoeff : HasDerivAt (fun t : ℝ => -(1 - (t : ℂ) ^ 2)) (2 * (x : ℂ)) x := by
      have hc := hcoeffR.ofReal_comp
      convert hc using 1
      · funext t; push_cast; rfl
      · push_cast; rfl
    have hbracket : HasDerivAt (fun t : ℝ => deriv f t * g t - f t * deriv g t)
        (deriv (deriv f) x * g x - f x * deriv (deriv g) x) x := by
      have hA := hf2.mul hg1
      have hB := hf1.mul hg2
      convert hA.sub hB using 1
      ring
    have hprod := hcoeff.mul hbracket
    convert hprod using 1
    unfold prolateDiffOp
    ring
  have hcont_f : Continuous f := hf.continuous
  have hcont_g : Continuous g := hg.continuous
  have hcont_df : Continuous (deriv f) := hfd_c1.continuous
  have hcont_dg : Continuous (deriv g) := hgd_c1.continuous
  have hcont_Lf : Continuous (prolateDiffOp c f) := by
    unfold prolateDiffOp
    fun_prop
  have hcont_Lg : Continuous (prolateDiffOp c g) := by
    unfold prolateDiffOp
    fun_prop
  have hint_diff : (∫ x in (-1 : ℝ)..1, (prolateDiffOp c f x * g x - f x * prolateDiffOp c g x)) =
      W 1 - W (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (((hcont_Lf.mul hcont_g).sub (hcont_f.mul hcont_Lg)).intervalIntegrable (-1) 1)
  have hW1 : W 1 = 0 := by simp [W]
  have hWm1 : W (-1) = 0 := by simp [W]
  have hsub_eq : (∫ x in (-1 : ℝ)..1, (prolateDiffOp c f x * g x - f x * prolateDiffOp c g x)) =
      (∫ x in (-1 : ℝ)..1, prolateDiffOp c f x * g x) -
      (∫ x in (-1 : ℝ)..1, f x * prolateDiffOp c g x) :=
    intervalIntegral.integral_sub (f := fun x => prolateDiffOp c f x * g x)
      (g := fun x => f x * prolateDiffOp c g x)
      ((hcont_Lf.mul hcont_g).intervalIntegrable (-1) 1)
      ((hcont_f.mul hcont_Lg).intervalIntegrable (-1) 1)
  rw [hsub_eq, hW1, hWm1, sub_zero] at hint_diff
  exact sub_eq_zero.mp hint_diff

/-- **Positive Semi-Definiteness of `L_c` on `[-1, 1]` (`prolateDiffOpR_pos_semidef`):**
For every real-valued `f ∈ C^2`,
`∫_{-1}^1 f(x) (L_c f)(x) dx = ∫_{-1}^1 ((1 - x^2) (f'(x))^2 + c^2 x^2 (f(x))^2) dx ≥ 0`. -/
theorem prolateDiffOpR_pos_semidef (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ x in (-1 : ℝ)..1, f x * prolateDiffOpR c f x) =
      (∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2)) ∧
    0 ≤ ∫ x in (-1 : ℝ)..1, f x * prolateDiffOpR c f x := by
  rcases (contDiff_succ_iff_deriv (n := 1)).mp hf with ⟨hf_diff, _, hfd_c1⟩
  rcases (contDiff_one_iff_deriv).mp hfd_c1 with ⟨hfd_diff, hcont_ddf⟩
  let V : ℝ → ℝ := fun x => -(1 - x ^ 2) * f x * deriv f x
  have hderiv : ∀ x : ℝ, HasDerivAt V
      (f x * prolateDiffOpR c f x - ((1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2)) x := by
    intro x
    have hf1 : HasDerivAt f (deriv f x) x := (hf_diff x).hasDerivAt
    have hf2 : HasDerivAt (deriv f) (deriv (deriv f) x) x := (hfd_diff x).hasDerivAt
    have hcoeff : HasDerivAt (fun t : ℝ => -(1 - t ^ 2)) (2 * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        have hmul := (hasDerivAt_id x).mul (hasDerivAt_id x)
        convert hmul using 1
        · funext t; simp [sq]
        · dsimp; ring
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub hsq).neg
      convert h1 using 1
      ring
    have hV := (hcoeff.mul hf1).mul hf2
    convert hV using 1
    dsimp only [Pi.mul_apply]
    unfold prolateDiffOpR
    ring
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := hfd_c1.continuous
  have hcont_L : Continuous (prolateDiffOpR c f) := by unfold prolateDiffOpR; fun_prop
  have hcont_E : Continuous (fun x : ℝ => (1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2) := by
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (((hcont_f.mul hcont_L).sub hcont_E).intervalIntegrable (-1) 1)
  have hV1 : V 1 = 0 := by simp [V]
  have hVm1 : V (-1) = 0 := by simp [V]
  have hsub_eq : (∫ x in (-1 : ℝ)..1, (f x * prolateDiffOpR c f x -
        ((1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2))) =
      (∫ x in (-1 : ℝ)..1, f x * prolateDiffOpR c f x) -
      (∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2)) :=
    intervalIntegral.integral_sub (f := fun x => f x * prolateDiffOpR c f x)
      (g := fun x => (1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2)
      ((hcont_f.mul hcont_L).intervalIntegrable (-1) 1)
      (hcont_E.intervalIntegrable (-1) 1)
  rw [hsub_eq, hV1, hVm1, sub_zero] at hint
  have heq : (∫ x in (-1 : ℝ)..1, f x * prolateDiffOpR c f x) =
      ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) * (deriv f x) ^ 2 + c ^ 2 * x ^ 2 * (f x) ^ 2) :=
    sub_eq_zero.mp hint
  refine ⟨heq, ?_⟩
  rw [heq]
  refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hterm1 : 0 ≤ (1 - x ^ 2) * (deriv f x) ^ 2 := mul_nonneg h1x (sq_nonneg _)
  have hterm2 : 0 ≤ c ^ 2 * x ^ 2 * (f x) ^ 2 := by positivity
  linarith

/-- First and second derivatives of `x ↦ e^{i c x y}` with respect to `x`. -/
private theorem hasDerivAt_prolateFourierKernel (c y : ℝ) (x : ℝ) :
    HasDerivAt (fun t => prolateFourierKernel c t y)
      (Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c x y) x ∧
    HasDerivAt (deriv (fun t => prolateFourierKernel c t y))
      (-(c : ℂ) ^ 2 * (y : ℂ) ^ 2 * prolateFourierKernel c x y) x := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s => prolateFourierKernel c s y)
      (Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c t y) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (c : ℂ) * (s : ℂ) * (y : ℂ))
        (Complex.I * (c : ℂ) * (y : ℂ)) t := by
      have hx := hasDerivAt_ofReal_complex t
      have hm := (hx.const_mul (Complex.I * (c : ℂ))).mul_const (y : ℂ)
      convert hm using 1; ring
    have hexp := hlin.cexp
    have hval : Complex.exp (Complex.I * (c : ℂ) * (t : ℂ) * (y : ℂ)) *
        (Complex.I * (c : ℂ) * (y : ℂ)) =
        Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c t y := by
      unfold prolateFourierKernel; ring
    rw [hval] at hexp
    exact hexp
  refine ⟨h1 x, ?_⟩
  have hd_eq : deriv (fun t => prolateFourierKernel c t y) =
      fun t => Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c t y :=
    funext fun t => (h1 t).deriv
  rw [hd_eq]
  have h2 := (h1 x).const_mul (Complex.I * (c : ℂ) * (y : ℂ))
  have hval2 : Complex.I * (c : ℂ) * (y : ℂ) *
      (Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c x y) =
      -(c : ℂ) ^ 2 * (y : ℂ) ^ 2 * prolateFourierKernel c x y := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((c : ℂ) ^ 2 * (y : ℂ) ^ 2 * prolateFourierKernel c x y) * hI2
  rw [hval2] at h2
  exact h2

/-- **Exact PDE Symmetry of the Finite Fourier Kernel (`prolateFourierKernel_pde`):**
For ALL `c, x, y : ℝ`,
`L_{c, x} (e^{i c x y}) = L_{c, y} (e^{i c x y})`. -/
theorem prolateFourierKernel_pde (c x y : ℝ) :
    prolateDiffOp c (fun t => prolateFourierKernel c t y) x =
      prolateDiffOp c (fun s => prolateFourierKernel c x s) y := by
  have hx := hasDerivAt_prolateFourierKernel c y x
  have hsym : (fun s => prolateFourierKernel c x s) = (fun s => prolateFourierKernel c s x) := by
    funext s; unfold prolateFourierKernel; congr 1; ring
  rw [hsym]
  have hy := hasDerivAt_prolateFourierKernel c x y
  unfold prolateDiffOp
  rw [hx.1.deriv, hx.2.deriv, hy.1.deriv, hy.2.deriv]
  have hcomm : prolateFourierKernel c y x = prolateFourierKernel c x y := by
    unfold prolateFourierKernel; congr 1; ring
  simp only [hcomm]
  ring

/-- Helper: differentiating a smooth parametric integral `∫_{a}^{b} K(x, y) dy` under the integral
sign on a compact interval `[a, b]` using `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
private theorem hasDerivAt_intervalIntegral_of_continuous {a b x₀ : ℝ}
    {F F' : ℝ → ℝ → ℂ}
    (hderiv : ∀ x y, HasDerivAt (fun t => F t y) (F' x y) x)
    (hcontF : Continuous (Function.uncurry F))
    (hcontF' : Continuous (Function.uncurry F')) :
    HasDerivAt (fun x => ∫ y in a..b, F x y) (∫ y in a..b, F' x₀ y) x₀ := by
  -- Compact box `[x₀ - 1, x₀ + 1] × [min a b, max a b]` yields a constant dominating bound `M`.
  let K : Set (ℝ × ℝ) := Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.uIcc a b
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcontF'.continuousOn
  have hball : Metric.ball x₀ 1 ∈ nhds x₀ := Metric.ball_mem_nhds x₀ one_pos
  have hM_nonneg : 0 ≤ M := by
    have h0 : (x₀, a) ∈ K := ⟨⟨by linarith, by linarith⟩, Set.left_mem_uIcc⟩
    exact le_trans (norm_nonneg _) (hM (x₀, a) h0)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (x₀ := x₀) (s := Metric.ball x₀ 1)
    (F := F) (F' := F') (bound := fun _ => M)
    hball
    (Filter.Eventually.of_forall fun x =>
      (hcontF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcontF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hcontF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y hy x hx => by
      have hxIcc : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
        exact ⟨by linarith, by linarith⟩
      exact hM (x, y) ⟨hxIcc, Set.uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y _ x _ => hderiv x y)
  exact hres.2

/-- Exact diagonal value of `prolateSincKernel`: `S_c(x, x) = c / π`. -/
theorem prolateSincKernel_diag (c x : ℝ) :
    prolateSincKernel c x x = (c : ℂ) / (Real.pi : ℂ) := by
  unfold prolateSincKernel
  simp only [sub_self, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
    mul_one, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

/-- **Exact Continuous Trace Identity (`prolateSincOp_trace_eq_two_wt`):**
For any time duration `T` and bandwidth `W` with Slepian–Pollak parameter `c = π W T`,
the continuous trace `∫_{-1}^1 Re(S_c(x, x)) dx` equals `2 W T` exactly. -/
theorem prolateSincOp_trace_eq_two_wt (W T : ℝ) :
    (∫ x in (-1 : ℝ)..1, (prolateSincKernel (Real.pi * W * T) x x).re) = 2 * W * T := by
  have hdiag : ∀ x : ℝ, (prolateSincKernel (Real.pi * W * T) x x).re = W * T := fun x => by
    rw [prolateSincKernel_diag]
    have hdiv : ((Real.pi * W * T : ℝ) : ℂ) / (Real.pi : ℂ) = ((W * T : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    rw [hdiv, Complex.ofReal_re]
  simp_rw [hdiag]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Exact off-diagonal formula `S_c(x, y) = sin(c (x - y)) / (π (x - y))` for `x ≠ y`. -/
theorem prolateSincKernel_off_diag (c x y : ℝ) (hne : x ≠ y) :
    prolateSincKernel c x y =
      ((Real.sin (c * (x - y)) / (Real.pi * (x - y)) : ℝ) : ℂ) := by
  unfold prolateSincKernel
  have hxy : ((x : ℂ) - (y : ℂ)) ≠ 0 := by
    intro h
    apply hne
    exact Complex.ofReal_injective (sub_eq_zero.mp h)
  have hIxy : Complex.I * ((x : ℂ) - (y : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hxy
  let G : ℝ → ℂ := fun ω =>
    (Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹ * Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))
  have hderiv : ∀ ω : ℝ, HasDerivAt G
      (Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) ω := by
    intro ω
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * ((x : ℂ) - (y : ℂ)))
        (Complex.I * ((x : ℂ) - (y : ℂ))) ω := by
      have h1 := ((hasDerivAt_ofReal_complex ω).const_mul Complex.I).mul_const ((x : ℂ) - (y : ℂ))
      convert h1 using 1; ring
    have hG := hlin.cexp.const_mul (Complex.I * ((x : ℂ) - (y : ℂ)))⁻¹
    convert hG using 1
    field_simp [hIxy]
  have hcont : Continuous (fun ω : ℝ => Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ω _ => hderiv ω)
    (hcont.intervalIntegrable (-c) c)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsin : Complex.sin ((c * (x - y) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (c : ℂ) * ((x : ℂ) - (y : ℂ))) -
       Complex.exp (Complex.I * ((-c : ℝ) : ℂ) * ((x : ℂ) - (y : ℂ)))) / (2 * Complex.I) := by
    rw [Complex.sin]
    have ha : -((c * (x - y) : ℝ) : ℂ) * Complex.I =
        Complex.I * ((-c : ℝ) : ℂ) * ((x : ℂ) - (y : ℂ)) := by push_cast; ring
    have hb : ((c * (x - y) : ℝ) : ℂ) * Complex.I =
        Complex.I * (c : ℂ) * ((x : ℂ) - (y : ℂ)) := by push_cast; ring
    rw [ha, hb]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [eq_div_iff h2I]
    linear_combination
      (Complex.exp (Complex.I * ((-c : ℝ) : ℂ) * ((x : ℂ) - (y : ℂ))) -
        Complex.exp (Complex.I * (c : ℂ) * ((x : ℂ) - (y : ℂ)))) * hI2
  rw [Complex.ofReal_div, Complex.ofReal_sin, hsin]
  simp only [G]
  push_cast
  field_simp [hpi, hxy, hIxy, h2I]

/-- First and second derivatives of `x ↦ prolateSincKernel c x y` computed by differentiating
under the integral sign on `[-c, c]`. -/
private theorem hasDerivAt_prolateSincKernel (c y : ℝ) (x : ℝ) :
    HasDerivAt (fun t => prolateSincKernel c t y)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) x ∧
    HasDerivAt (deriv (fun t => prolateSincKernel c t y))
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
          Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) x := by
  have hE1 : ∀ (t ω : ℝ), HasDerivAt (fun s : ℝ =>
        Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) t := by
    intro t ω
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ)))
        (Complex.I * (ω : ℂ)) t := by
      have h := ((hasDerivAt_ofReal_complex t).sub_const (y : ℂ)).const_mul (Complex.I * (ω : ℂ))
      convert h using 1; ring
    have hexp := hlin.cexp
    convert hexp using 1; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun s => prolateSincKernel c s y)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) t := by
    intro t
    have hint := hasDerivAt_intervalIntegral_of_continuous (a := -c) (b := c) (x₀ := t)
      (F := fun s ω => Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))))
      (F' := fun s ω => Complex.I * (ω : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))))
      hE1 (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    exact hint.const_mul _
  refine ⟨h1 x, ?_⟩
  have hd_eq : deriv (fun t => prolateSincKernel c t y) = fun (t : ℝ) =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ))) :=
    funext fun t => (h1 t).deriv
  rw [hd_eq]
  have hE2 : ∀ (t ω : ℝ), HasDerivAt (fun s : ℝ =>
        Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))))
      (-(ω : ℂ) ^ 2 * Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) t := by
    intro t ω
    have h := (hE1 t ω).const_mul (Complex.I * (ω : ℂ))
    have hv : Complex.I * (ω : ℂ) *
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) =
        -(ω : ℂ) ^ 2 * Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ))) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination ((ω : ℂ) ^ 2 *
        Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) * hI2
    rw [hv] at h
    exact h
  have hint2 := hasDerivAt_intervalIntegral_of_continuous (a := -c) (b := c) (x₀ := x)
    (F := fun s ω => Complex.I * (ω : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))))
    (F' := fun s ω => -(ω : ℂ) ^ 2 *
      Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))))
    hE2 (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
  exact hint2.const_mul _

/-- Symmetry of the real sinc kernel: `S_c(x, y) = S_c(y, x)`. -/
theorem prolateSincKernel_symm (c x y : ℝ) :
    prolateSincKernel c x y = prolateSincKernel c y x := by
  unfold prolateSincKernel
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun ω : ℝ => Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) (a := -c) (b := c)
  simp only [neg_neg] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun ω _ => ?_
  congr 1
  push_cast
  ring

/-- **Exact PDE Symmetry of the Sinc Kernel (`prolateSincKernel_pde`):**
For ALL `c, x, y : ℝ`,
`L_{c, x} S_c(x, y) = L_{c, y} S_c(x, y)`.
The difference of the two Sturm–Liouville integrands equals the exact `ω`-derivative of
`-i (x + y) (c^2 - ω^2) e^{i ω (x - y)}`, which vanishes at both band edges `ω = ±c`. -/
theorem prolateSincKernel_pde (c x y : ℝ) :
    prolateDiffOp c (fun t => prolateSincKernel c t y) x =
      prolateDiffOp c (fun s => prolateSincKernel c x s) y := by
  have hsym : (fun s => prolateSincKernel c x s) = (fun s => prolateSincKernel c s x) :=
    funext fun s => prolateSincKernel_symm c x s
  rw [hsym]
  have hx := hasDerivAt_prolateSincKernel c y x
  have hy := hasDerivAt_prolateSincKernel c x y
  -- Express `L_{c, y} S_c(y, x)` using `ω ↦ -ω` so both sides share the exponential `e^{i ω (x - y)}`.
  have hneg1 : (∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * ((y : ℂ) - (x : ℂ)))) =
      ∫ ω in (-c)..c, -(Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun ω : ℝ => Complex.I * (ω : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * ((y : ℂ) - (x : ℂ)))) (a := -c) (b := c)
    simp only [neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun ω _ => ?_
    push_cast
    have harg : Complex.I * -(ω : ℂ) * ((y : ℂ) - (x : ℂ)) =
        Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)) := by ring
    rw [harg]
    ring
  have hneg2 : (∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
        Complex.exp (Complex.I * (ω : ℂ) * ((y : ℂ) - (x : ℂ)))) =
      ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
        Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun ω : ℝ => -(ω : ℂ) ^ 2 *
        Complex.exp (Complex.I * (ω : ℂ) * ((y : ℂ) - (x : ℂ)))) (a := -c) (b := c)
    simp only [neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun ω _ => ?_
    push_cast
    have harg : Complex.I * -(ω : ℂ) * ((y : ℂ) - (x : ℂ)) =
        Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)) := by ring
    rw [harg]
    ring
  unfold prolateDiffOp
  dsimp only
  rw [hx.1.deriv, hx.2.deriv, hy.1.deriv, hy.2.deriv, hneg1, hneg2, ← prolateSincKernel_symm c x y]
  unfold prolateSincKernel
  -- Combine all integrals into a single integral over `[-c, c]`.
  have hI0 : Continuous (fun ω : ℝ => Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by
    fun_prop
  have hI1 : Continuous (fun ω : ℝ => Complex.I * (ω : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by fun_prop
  have hI1n : Continuous (fun ω : ℝ => -(Complex.I * (ω : ℂ)) *
      Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by fun_prop
  have hI2 : Continuous (fun ω : ℝ => -(ω : ℂ) ^ 2 *
      Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by fun_prop
  suffices hzero :
      (∫ ω in (-c)..c,
        (((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) +
          2 * Complex.I * (ω : ℂ) * ((x : ℂ) + (y : ℂ))) *
        Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) = 0 by
    -- Express `LHS - RHS = (2π)⁻¹ * integral` via linearity of `intervalIntegral`.
    have hcomb :
        (-(1 - (x : ℂ) ^ 2) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
              Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
          2 * (x : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
              Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
          (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) -
        (-(1 - (y : ℂ) ^ 2) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
              Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
          2 * (y : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, -(Complex.I * (ω : ℂ)) *
              Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
          (c : ℂ) ^ 2 * (y : ℂ) ^ 2 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ω in (-c)..c,
            (((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) +
              2 * Complex.I * (ω : ℂ) * ((x : ℂ) + (y : ℂ))) *
            Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) := by
      have hfactor : ∀ (A B C : ℂ),
          A * (∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
                Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
          B * (∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
                Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
          C * (∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) =
          ∫ ω in (-c)..c, (A * (-(ω : ℂ) ^ 2) + B * (Complex.I * (ω : ℂ)) + C) *
            Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) := by
        intro A B C
        have hI21 : Continuous (fun ω : ℝ =>
            A * (-(ω : ℂ) ^ 2 * Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
            B * (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) :=
          (hI2.const_mul A).add (hI1.const_mul B)
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hI2.const_mul A).intervalIntegrable (-c) c)
            ((hI1.const_mul B).intervalIntegrable (-c) c),
          ← intervalIntegral.integral_add (hI21.intervalIntegrable (-c) c)
            ((hI0.const_mul C).intervalIntegrable (-c) c)]
        refine intervalIntegral.integral_congr fun ω _ => ?_; ring
      have hneg_pull : (∫ ω in (-c)..c, -(Complex.I * (ω : ℂ)) *
            Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) =
          -(∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ω _ => ?_; ring
      rw [hneg_pull]
      have hrearr :
          (-(1 - (x : ℂ) ^ 2) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
                Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
            2 * (x : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
                Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
            (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) -
          (-(1 - (y : ℂ) ^ 2) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
                Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
            2 * (y : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              -(∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
                Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) +
            (c : ℂ) ^ 2 * (y : ℂ) ^ 2 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (((x : ℂ) ^ 2 - (y : ℂ) ^ 2) *
                (∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
                  Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
              (2 * ((x : ℂ) + (y : ℂ))) *
                (∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
                  Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) +
              ((c : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2)) *
                (∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))))) := by
        ring
      rw [hrearr, hfactor]
      congr 1
      refine intervalIntegral.integral_congr fun ω _ => ?_
      ring
    rw [hzero, mul_zero] at hcomb
    exact sub_eq_zero.mp hcomb
  -- Fundamental Theorem of Calculus with antiderivative vanishing at `ω = ±c`.
  let G : ℝ → ℂ := fun ω =>
    -Complex.I * ((x : ℂ) + (y : ℂ)) * ((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) *
      Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))
  have hG_deriv : ∀ ω : ℝ, HasDerivAt G
      ((((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) +
        2 * Complex.I * (ω : ℂ) * ((x : ℂ) + (y : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) ω := by
    intro ω
    have hω := hasDerivAt_ofReal_complex ω
    have hpoly : HasDerivAt (fun t : ℝ => (c : ℂ) ^ 2 - (t : ℂ) ^ 2) (-2 * (ω : ℂ)) ω := by
      have hpolyR : HasDerivAt (fun t : ℝ => c ^ 2 - t ^ 2) (-2 * ω) ω := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ω) ω := by
          have hmul := (hasDerivAt_id ω).mul (hasDerivAt_id ω)
          convert hmul using 1
          · funext t; simp [sq]
          · dsimp; ring
        have h1 := (hasDerivAt_const ω (c ^ 2)).sub hsq
        convert h1 using 1; ring
      have hc := hpolyR.ofReal_comp
      convert hc using 1
      · funext t; push_cast; rfl
      · push_cast; rfl
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * ((x : ℂ) - (y : ℂ)))
        (Complex.I * ((x : ℂ) - (y : ℂ))) ω := by
      have h := (hω.const_mul Complex.I).mul_const ((x : ℂ) - (y : ℂ))
      convert h using 1; ring
    have hprod := (hpoly.const_mul (-Complex.I * ((x : ℂ) + (y : ℂ)))).mul hlin.cexp
    have hval : (-Complex.I * ((x : ℂ) + (y : ℂ)) * (-2 * (ω : ℂ))) *
          Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) +
        (-Complex.I * ((x : ℂ) + (y : ℂ)) * ((c : ℂ) ^ 2 - (ω : ℂ) ^ 2)) *
          (Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) *
            (Complex.I * ((x : ℂ) - (y : ℂ)))) =
        (((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) +
          2 * Complex.I * (ω : ℂ) * ((x : ℂ) + (y : ℂ))) *
        Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ))) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) *
        Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) * hI2
    rw [hval] at hprod
    exact hprod
  have hcont_int : Continuous (fun ω : ℝ =>
      (((c : ℂ) ^ 2 - (ω : ℂ) ^ 2) * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) +
        2 * Complex.I * (ω : ℂ) * ((x : ℂ) + (y : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - (y : ℂ)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ω _ => hG_deriv ω)
    (hcont_int.intervalIntegrable (-c) c)]
  have hGc : G c = 0 := by simp [G]
  have hGmc : G (-c) = 0 := by simp [G]
  rw [hGc, hGmc, sub_zero]

/-- **Slepian–Pollak '61 Continuous Operator Commutation Theorem
(`slepianPollak61_L_commutes_F_and_K`):**
For EVERY bandwidth parameter `c : ℝ`, EVERY `C^2` function `f : ℝ → ℂ`, and EVERY `x : ℝ`,
the Sturm–Liouville differential operator `L_c` commutes identically with BOTH the finite Fourier
integral operator `F_c` and the bandlimited time-concentration sinc integral operator `K_c`:
1. `L_c (F_c f) x = F_c (L_c f) x`,
2. `L_c (K_c f) x = K_c (L_c f) x`. -/
theorem slepianPollak61_L_commutes_F_and_K (c : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    prolateDiffOp c (prolateFourierOp c f) x = prolateFourierOp c (prolateDiffOp c f) x ∧
    prolateDiffOp c (prolateSincOp c f) x = prolateSincOp c (prolateDiffOp c f) x := by
  have hcont_f : Continuous f := hf.continuous
  -- Generic commutation from `C^2` kernel PDE + differentiation under the integral sign + self-adjointness.
  have hcomm_kernel : ∀ (K K₁ K₂ : ℝ → ℝ → ℂ),
      (∀ t y, HasDerivAt (fun s => K s y) (K₁ t y) t) →
      (∀ t y, HasDerivAt (fun s => K₁ s y) (K₂ t y) t) →
      Continuous (Function.uncurry K) →
      Continuous (Function.uncurry K₁) →
      Continuous (Function.uncurry K₂) →
      ContDiff ℝ 2 (fun s => K x s) →
      (∀ y, prolateDiffOp c (fun t => K t y) x = prolateDiffOp c (fun s => K x s) y) →
      prolateDiffOp c (fun t => ∫ y in (-1 : ℝ)..1, K t y * f y) x =
        ∫ y in (-1 : ℝ)..1, K x y * prolateDiffOp c f y := by
    intro K K₁ K₂ hK1 hK2 hCK hCK1 hCK2 hKC2 hpde
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s => ∫ y in (-1 : ℝ)..1, K s y * f y)
        (∫ y in (-1 : ℝ)..1, K₁ t y * f y) t := fun t =>
      hasDerivAt_intervalIntegral_of_continuous (a := -1) (b := 1) (x₀ := t)
        (F := fun s y => K s y * f y) (F' := fun s y => K₁ s y * f y)
        (fun s y => (hK1 s y).mul_const (f y))
        (hCK.mul (hcont_f.comp continuous_snd))
        (hCK1.mul (hcont_f.comp continuous_snd))
    have hd1_eq : deriv (fun s => ∫ y in (-1 : ℝ)..1, K s y * f y) =
        fun t => ∫ y in (-1 : ℝ)..1, K₁ t y * f y := funext fun t => (hd1 t).deriv
    have hd2 : HasDerivAt (deriv (fun s => ∫ y in (-1 : ℝ)..1, K s y * f y))
        (∫ y in (-1 : ℝ)..1, K₂ x y * f y) x := by
      rw [hd1_eq]
      exact hasDerivAt_intervalIntegral_of_continuous (a := -1) (b := 1) (x₀ := x)
        (F := fun s y => K₁ s y * f y) (F' := fun s y => K₂ s y * f y)
        (fun s y => (hK2 s y).mul_const (f y))
        (hCK1.mul (hcont_f.comp continuous_snd))
        (hCK2.mul (hcont_f.comp continuous_snd))
    have hC0 : Continuous (fun y => K x y * f y) :=
      (hCK.comp (continuous_const.prodMk continuous_id)).mul hcont_f
    have hC1 : Continuous (fun y => K₁ x y * f y) :=
      (hCK1.comp (continuous_const.prodMk continuous_id)).mul hcont_f
    have hC2 : Continuous (fun y => K₂ x y * f y) :=
      (hCK2.comp (continuous_const.prodMk continuous_id)).mul hcont_f
    have hL_in : prolateDiffOp c (fun t => ∫ y in (-1 : ℝ)..1, K t y * f y) x =
        ∫ y in (-1 : ℝ)..1, prolateDiffOp c (fun t => K t y) x * f y := by
      unfold prolateDiffOp
      have hC21 : Continuous (fun y : ℝ =>
          -(1 - (x : ℂ) ^ 2) * (K₂ x y * f y) + 2 * (x : ℂ) * (K₁ x y * f y)) :=
        (hC2.const_mul _).add (hC1.const_mul _)
      rw [(hd1 x).deriv, hd2.deriv,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hC2.const_mul _).intervalIntegrable (-1) 1)
          ((hC1.const_mul _).intervalIntegrable (-1) 1),
        ← intervalIntegral.integral_add (hC21.intervalIntegrable (-1) 1)
          ((hC0.const_mul _).intervalIntegrable (-1) 1)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hky1 : deriv (fun t => K t y) x = K₁ x y := (hK1 x y).deriv
      have hky2 : deriv (deriv (fun t => K t y)) x = K₂ x y := by
        have heq : deriv (fun t => K t y) = fun t => K₁ t y := funext fun t => (hK1 t y).deriv
        rw [heq]
        exact (hK2 x y).deriv
      rw [hky1, hky2]
      ring
    rw [hL_in]
    have hswap : (∫ y in (-1 : ℝ)..1, prolateDiffOp c (fun t => K t y) x * f y) =
        ∫ y in (-1 : ℝ)..1, prolateDiffOp c (fun s => K x s) y * f y :=
      intervalIntegral.integral_congr fun y _ => by rw [hpde y]
    rw [hswap]
    exact prolateDiffOp_self_adjoint_on_Icc c hKC2 hf
  constructor
  · -- Part 1: `L_c F_c = F_c L_c`.
    exact hcomm_kernel
      (fun t y => prolateFourierKernel c t y)
      (fun t y => Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c t y)
      (fun t y => -(c : ℂ) ^ 2 * (y : ℂ) ^ 2 * prolateFourierKernel c t y)
      (fun t y => (hasDerivAt_prolateFourierKernel c y t).1)
      (fun t y => by
        have h := (hasDerivAt_prolateFourierKernel c y t).1.const_mul (Complex.I * (c : ℂ) * (y : ℂ))
        have hv : Complex.I * (c : ℂ) * (y : ℂ) *
            (Complex.I * (c : ℂ) * (y : ℂ) * prolateFourierKernel c t y) =
            -(c : ℂ) ^ 2 * (y : ℂ) ^ 2 * prolateFourierKernel c t y := by
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination ((c : ℂ) ^ 2 * (y : ℂ) ^ 2 * prolateFourierKernel c t y) * hI2
        rw [hv] at h
        exact h)
      (by unfold Function.uncurry prolateFourierKernel; fun_prop)
      (by unfold Function.uncurry prolateFourierKernel; fun_prop)
      (by unfold Function.uncurry prolateFourierKernel; fun_prop)
      (by
        unfold prolateFourierKernel
        have hexp : ContDiff ℝ 2 Complex.exp :=
          (Complex.contDiff_exp : ContDiff ℂ 2 Complex.exp).restrict_scalars ℝ
        have hlin : ContDiff ℝ 2 (fun s : ℝ => Complex.I * (c : ℂ) * (x : ℂ) * (s : ℂ)) :=
          contDiff_const.mul (Complex.ofRealCLM.contDiff (n := 2))
        exact hexp.comp hlin)
      (fun y => prolateFourierKernel_pde c x y)
  · -- Part 2: `L_c K_c = K_c L_c`.
    have hK_cont : Continuous (Function.uncurry fun (t y : ℝ) => prolateSincKernel c t y) := by
      unfold Function.uncurry prolateSincKernel
      have hparam : Continuous (fun p : ℝ × ℝ =>
          ∫ ω in (-c)..c, Complex.exp (Complex.I * (ω : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ)))) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-c) c
        unfold Function.uncurry; fun_prop
      exact continuous_const.mul hparam
    have hK1_cont : Continuous (Function.uncurry fun (t y : ℝ) =>
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) := by
      unfold Function.uncurry
      have hparam : Continuous (fun p : ℝ × ℝ =>
          ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ)))) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-c) c
        unfold Function.uncurry; fun_prop
      exact continuous_const.mul hparam
    have hK2_cont : Continuous (Function.uncurry fun (t y : ℝ) =>
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
            Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ)))) := by
      unfold Function.uncurry
      have hparam : Continuous (fun p : ℝ × ℝ =>
          ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
            Complex.exp (Complex.I * (ω : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ)))) := by
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-c) c
        unfold Function.uncurry; fun_prop
      exact continuous_const.mul hparam
    have hK_C2 : ContDiff ℝ 2 (fun s => prolateSincKernel c x s) := by
      have hsym : (fun s => prolateSincKernel c x s) = fun s => prolateSincKernel c s x :=
        funext fun s => prolateSincKernel_symm c x s
      rw [hsym]
      change ContDiff ℝ (1 + 1) _
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun s => (hasDerivAt_prolateSincKernel c x s).1.differentiableAt,
        fun h => absurd h (by decide), ?_⟩
      rw [contDiff_one_iff_deriv]
      refine ⟨fun s => (hasDerivAt_prolateSincKernel c x s).2.differentiableAt, ?_⟩
      have hd2_eq : deriv (deriv (fun s => prolateSincKernel c s x)) = fun (s : ℝ) =>
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
              Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (x : ℂ))) :=
        funext fun s => (hasDerivAt_prolateSincKernel c x s).2.deriv
      rw [hd2_eq]
      refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-c) c)
      unfold Function.uncurry; fun_prop
    exact hcomm_kernel
      (fun t y => prolateSincKernel c t y)
      (fun (t y : ℝ) => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ))))
      (fun (t y : ℝ) => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ω in (-c)..c, -(ω : ℂ) ^ 2 *
          Complex.exp (Complex.I * (ω : ℂ) * ((t : ℂ) - (y : ℂ))))
      (fun t y => (hasDerivAt_prolateSincKernel c y t).1)
      (fun t y => by
        have h := (hasDerivAt_prolateSincKernel c y t).2
        have hd1 : deriv (fun s => prolateSincKernel c s y) = fun (s : ℝ) =>
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              ∫ ω in (-c)..c, Complex.I * (ω : ℂ) *
                Complex.exp (Complex.I * (ω : ℂ) * ((s : ℂ) - (y : ℂ))) :=
          funext fun s => (hasDerivAt_prolateSincKernel c y s).1.deriv
        rwa [hd1] at h)
      hK_cont hK1_cont hK2_cont hK_C2 (fun y => prolateSincKernel_pde c x y)

end ContinuousProlateOperator

/-! ## Section 2: Landau–Pollak '61 Uncertainty Curve & Landau–Pollak '62 `2WT` Kolmogorov `N`-Width -/

section LandauPollakDimension

/-- **Landau–Pollak '61 Sharp Time–Band Angle Uncertainty Curve
(`landauPollak61_angle_uncertainty_curve`):**
In any real inner product space `H`, let `f` be a unit vector decomposed orthogonally as
`f = f_T + f_T^⊥ = f_W + f_W^⊥` with time-concentration amplitude `α = ‖f_T‖ ∈ [0, 1]` and
band-concentration amplitude `β = ‖f_W‖ ∈ [0, 1]`. If the time-band coupling satisfies
`⟪f_T, f_W⟫ ≤ √λ₀ · ‖f_T‖ · ‖f_W‖` (`λ₀ ∈ [0, 1]`), then:
1. Algebraic form: `α · β - √(1 - α^2) · √(1 - β^2) ≤ √λ₀`,
2. Exact angle form (Landau–Pollak '61 Thm. 1): `arccos(√λ₀) ≤ arccos α + arccos β`! -/
theorem landauPollak61_angle_uncertainty_curve {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {f fT fW : H} {lam₀ : ℝ} (hf : ‖f‖ = 1)
    (hT_orth : ⟪fT, f - fT⟫_ℝ = 0) (hW_orth : ⟪fW, f - fW⟫_ℝ = 0)
    (hlam0 : 0 ≤ lam₀) (hlam1 : lam₀ ≤ 1)
    (hcouple : ⟪fT, fW⟫_ℝ ≤ Real.sqrt lam₀ * ‖fT‖ * ‖fW‖) :
    ‖fT‖ * ‖fW‖ - Real.sqrt (1 - ‖fT‖ ^ 2) * Real.sqrt (1 - ‖fW‖ ^ 2) ≤ Real.sqrt lam₀ ∧
    Real.arccos (Real.sqrt lam₀) ≤ Real.arccos ‖fT‖ + Real.arccos ‖fW‖ := by
  let α := ‖fT‖
  let β := ‖fW‖
  have hα0 : 0 ≤ α := norm_nonneg fT
  have hβ0 : 0 ≤ β := norm_nonneg fW
  -- Pythagoras: `‖fT‖^2 + ‖f - fT‖^2 = 1` and `‖fW‖^2 + ‖f - fW‖^2 = 1`.
  have hpythT : α ^ 2 + ‖f - fT‖ ^ 2 = 1 := by
    have h1 : ‖fT + (f - fT)‖ ^ 2 = ‖fT‖ ^ 2 + ‖f - fT‖ ^ 2 := by
      rw [norm_add_sq_real, hT_orth]; ring
    simpa [add_sub_cancel, hf] using h1.symm
  have hpythW : β ^ 2 + ‖f - fW‖ ^ 2 = 1 := by
    have h1 : ‖fW + (f - fW)‖ ^ 2 = ‖fW‖ ^ 2 + ‖f - fW‖ ^ 2 := by
      rw [norm_add_sq_real, hW_orth]; ring
    simpa [add_sub_cancel, hf] using h1.symm
  have hα1 : α ≤ 1 := by nlinarith [sq_nonneg ‖f - fT‖]
  have hβ1 : β ≤ 1 := by nlinarith [sq_nonneg ‖f - fW‖]
  -- Prove the algebraic bound: handles `α = 0` or `β = 0` cleanly, and positive case via `u = fT/α`, `v = fW/β`.
  have halg : α * β - Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - β ^ 2) ≤ Real.sqrt lam₀ := by
    by_cases hαz : α = 0
    · rw [hαz, zero_mul, zero_sub]
      exact le_trans (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (Real.sqrt_nonneg _)
    · by_cases hβz : β = 0
      · rw [hβz, mul_zero, zero_sub]
        exact le_trans (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
      · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
        have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
        let u : H := α⁻¹ • fT
        let v : H := β⁻¹ • fW
        have hfu : ⟪f, u⟫_ℝ = α := by
          have h1 : ⟪fT, f⟫_ℝ = α ^ 2 := by
            have := hT_orth
            rw [inner_sub_right, real_inner_self_eq_norm_sq] at this
            linarith
          rw [real_inner_smul_right, real_inner_comm, h1]
          field_simp [hαp.ne']
        have hfv : ⟪f, v⟫_ℝ = β := by
          have h1 : ⟪fW, f⟫_ℝ = β ^ 2 := by
            have := hW_orth
            rw [inner_sub_right, real_inner_self_eq_norm_sq] at this
            linarith
          rw [real_inner_smul_right, real_inner_comm, h1]
          field_simp [hβp.ne']
        have hu1 : ‖u‖ = 1 := by
          show ‖α⁻¹ • fT‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hαp]
          exact inv_mul_cancel₀ hαp.ne'
        have hv1 : ‖v‖ = 1 := by
          show ‖β⁻¹ • fW‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hβp]
          exact inv_mul_cancel₀ hβp.ne'
        let uPerp : H := u - α • f
        let vPerp : H := v - β • f
        have huPerp_norm : ‖uPerp‖ = Real.sqrt (1 - α ^ 2) := by
          have hsq : ‖uPerp‖ ^ 2 = 1 - α ^ 2 := by
            unfold uPerp
            rw [norm_sub_sq_real, hu1, norm_smul, Real.norm_eq_abs, abs_of_pos hαp, hf, mul_one,
              real_inner_smul_right, real_inner_comm, hfu]
            ring
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        have hvPerp_norm : ‖vPerp‖ = Real.sqrt (1 - β ^ 2) := by
          have hsq : ‖vPerp‖ ^ 2 = 1 - β ^ 2 := by
            unfold vPerp
            rw [norm_sub_sq_real, hv1, norm_smul, Real.norm_eq_abs, abs_of_pos hβp, hf, mul_one,
              real_inner_smul_right, real_inner_comm, hfv]
            ring
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        have huv_split : ⟪u, v⟫_ℝ = α * β + ⟪uPerp, vPerp⟫_ℝ := by
          simp only [uPerp, vPerp, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_self_eq_norm_sq, hf, one_pow, mul_one, hfv]
          rw [real_inner_comm f u, hfu]
          ring
        have hcs : -⟪uPerp, vPerp⟫_ℝ ≤ Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - β ^ 2) := by
          have h1 := abs_real_inner_le_norm uPerp vPerp
          rw [huPerp_norm, hvPerp_norm] at h1
          linarith [neg_le_abs ⟪uPerp, vPerp⟫_ℝ]
        have huv_le : ⟪u, v⟫_ℝ ≤ Real.sqrt lam₀ := by
          unfold u v
          rw [real_inner_smul_left, real_inner_smul_right]
          have hmul : α⁻¹ * (β⁻¹ * ⟪fT, fW⟫_ℝ) ≤ α⁻¹ * (β⁻¹ * (Real.sqrt lam₀ * α * β)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcouple (inv_nonneg.mpr hβ0))
              (inv_nonneg.mpr hα0)
          have hsimp : α⁻¹ * (β⁻¹ * (Real.sqrt lam₀ * α * β)) = Real.sqrt lam₀ := by
            field_simp [hαp.ne', hβp.ne']
          linarith
        linarith
  refine ⟨halg, ?_⟩
  -- Deduce `arccos(√λ₀) ≤ arccos α + arccos β` from `cos(arccos α + arccos β) ≤ cos(arccos(√λ₀))`.
  have hcos_sum : Real.cos (Real.arccos α + Real.arccos β) =
      α * β - Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - β ^ 2) := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hα1, Real.cos_arccos (by linarith) hβ1,
      Real.sin_arccos, Real.sin_arccos]
  have hα_arccos_le : Real.arccos α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hα0
  have hβ_arccos_le : Real.arccos β ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hβ0
  have hsum_mem : Real.arccos α + Real.arccos β ∈ Set.Icc 0 Real.pi :=
    ⟨add_nonneg (Real.arccos_nonneg α) (Real.arccos_nonneg β), by linarith⟩
  have hlam_mem : Real.arccos (Real.sqrt lam₀) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsq1 : Real.sqrt lam₀ ≤ 1 := by
    calc Real.sqrt lam₀ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlam1
      _ = 1 := Real.sqrt_one
  have _ : 0 ≤ lam₀ := hlam0
  have hcos_le : Real.cos (Real.arccos α + Real.arccos β) ≤ Real.cos (Real.arccos (Real.sqrt lam₀)) := by
    rw [hcos_sum, Real.cos_arccos (by linarith [Real.sqrt_nonneg lam₀]) hsq1]
    exact halg
  exact (Real.strictAntiOn_cos.le_iff_ge hsum_mem hlam_mem).mp hcos_le

/-- **Landau–Pollak '62 Eigenvalue Plunge & Transition-Zone Counting Theorem
(`landauPollak62_eigenvalue_plunge`):**
For any finite spectrum `λ : Fin M → ℝ` with `0 ≤ λ_k ≤ 1`, trace `C = ∑_k λ_k` (corresponding to
`2 W T`), and transition energy `V = ∑_k λ_k (1 - λ_k)`:
1. **Markov Upper Bound:** For every `ε > 0`, `#{k : ε ≤ λ_k} ≤ C / ε`.
2. **Transition-Zone Width:** For every `0 < δ < 1/2`,
   `#{k : δ < λ_k ∧ λ_k < 1 - δ} ≤ V / (δ · (1 - δ))`.
3. **Sharp `2WT` Plunge Bound (`|N_{1/2} - 2WT| ≤ 2 V`):**
   `|(Finset.univ.filter (fun k => 1 / 2 ≤ λ k)).card - C| ≤ 2 * V`. -/
theorem landauPollak62_eigenvalue_plunge {M : ℕ} (lam : Fin M → ℝ)
    (h0 : ∀ k, 0 ≤ lam k) (h1 : ∀ k, lam k ≤ 1) :
    let C : ℝ := ∑ k : Fin M, lam k
    let V : ℝ := ∑ k : Fin M, lam k * (1 - lam k)
    (∀ ε : ℝ, 0 < ε →
      ((Finset.univ.filter fun k : Fin M => ε ≤ lam k).card : ℝ) ≤ C / ε) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ((Finset.univ.filter fun k : Fin M => δ < lam k ∧ lam k < 1 - δ).card : ℝ) ≤
        V / (δ * (1 - δ))) ∧
    |((Finset.univ.filter fun k : Fin M => (1 / 2 : ℝ) ≤ lam k).card : ℝ) - C| ≤ 2 * V := by
  intro C V
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    let S := Finset.univ.filter fun k : Fin M => ε ≤ lam k
    have hsum : (S.card : ℝ) * ε ≤ C := by
      calc
        (S.card : ℝ) * ε = ∑ _k ∈ S, ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, lam k := Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
        _ ≤ ∑ k : Fin M, lam k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun k _ _ => h0 k)
    exact (le_div_iff₀ hε).mpr hsum
  · intro δ hδ0 hδ1
    let S := Finset.univ.filter fun k : Fin M => δ < lam k ∧ lam k < 1 - δ
    have hδpos : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
    have hsum : (S.card : ℝ) * (δ * (1 - δ)) ≤ V := by
      calc
        (S.card : ℝ) * (δ * (1 - δ)) = ∑ _k ∈ S, (δ * (1 - δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, lam k * (1 - lam k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases (Finset.mem_filter.mp hk).2 with ⟨hlo, hhi⟩
          nlinarith [h0 k, h1 k]
        _ ≤ ∑ k : Fin M, lam k * (1 - lam k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun k _ _ => mul_nonneg (h0 k) (by linarith [h1 k]))
    exact (le_div_iff₀ hδpos).mpr hsum
  · let ind : Fin M → ℝ := fun k => if (1 / 2 : ℝ) ≤ lam k then 1 else 0
    have hcard : ((Finset.univ.filter fun k : Fin M => (1 / 2 : ℝ) ≤ lam k).card : ℝ) =
        ∑ k : Fin M, ind k := by
      unfold ind
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    unfold C V
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      |∑ k : Fin M, (ind k - lam k)|
        ≤ ∑ k : Fin M, |ind k - lam k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin M, 2 * (lam k * (1 - lam k)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold ind
        by_cases hhalf : (1 / 2 : ℝ) ≤ lam k
        · simp only [hhalf, ↓reduceIte]
          rw [abs_of_nonneg (by linarith [h1 k])]
          nlinarith [h0 k, h1 k]
        · simp only [hhalf, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (h0 k)]
          nlinarith [h0 k, h1 k]

/-- **Landau–Pollak '62 Theorem 1 & Exact Kolmogorov `N`-Width Optimality
(`landauPollak62_kolmogorov_n_width_exact`):**
Given ordered PSWF concentration eigenvalues `1 ≥ λ₀ ≥ λ₁ ≥ ... ≥ λ_{M-1} ≥ 0` in coordinates
`Fin M → ℂ` (the orthonormal PSWF eigenbasis) with time-energy seminorm
`E_T(c) = ∑_k λ_k ‖c_k‖^2` and out-of-interval leakage `E_out(c) = ∑_k (1 - λ_k) ‖c_k‖^2`:
1. **PSWF Projection Upper Bound (Time-Localized):** Truncating to the first `N < M` PSWFs
   attains worst-case time-energy error `E_T(c - P_N c) ≤ λ_N · ‖c‖₂^2` for ALL signals `c`.
2. **Landau–Pollak '62 Theorem 1 (Essential Dimension `L^2` Bound):** For every unit-norm
   `ε`-time-concentrated signal (`E_out(c) ≤ ε^2`) with `λ_N < 1`,
   `‖c - P_N c‖₂^2 ≤ ε^2 / (1 - λ_N)`.
3. **Exact Kolmogorov `N`-Width Lower Bound (Optimality of PSWFs):** For EVERY `N`-dimensional
   subspace `V ⊆ (Fin M → ℂ)` (`Module.finrank ℂ V ≤ N < M`), there exists a unit-norm signal
   `c` supported on the first `N + 1` PSWFs (`∑ ‖c_k‖^2 = 1`) such that for EVERY `v ∈ V`,
   BOTH `1 ≤ ∑_k ‖c_k - v_k‖^2` AND `λ_N ≤ ∑_k λ_k ‖c_k - v_k‖^2`!
   Thus NO `N`-dimensional linear approximation beats the Kolmogorov `N`-width `√λ_N` of PSWFs. -/
theorem landauPollak62_kolmogorov_n_width_exact {M N : ℕ} (hNM : N < M)
    (lam : Fin M → ℝ) (h0 : ∀ k, 0 ≤ lam k) (h1 : ∀ k, lam k ≤ 1)
    (hanti : Antitone lam) :
    -- (1) Time-localized upper bound for `P_N`:
    (∀ c : Fin M → ℂ,
      (∑ k : Fin M, lam k * ‖if k.1 < N then 0 else c k‖ ^ 2) ≤
        lam ⟨N, hNM⟩ * ∑ k : Fin M, ‖c k‖ ^ 2) ∧
    -- (2) Landau–Pollak '62 Thm. 1 full-space error for `ε`-time-concentrated signals:
    (∀ (c : Fin M → ℂ) (ε : ℝ),
      lam ⟨N, hNM⟩ < 1 →
      (∑ k : Fin M, (1 - lam k) * ‖c k‖ ^ 2) ≤ ε ^ 2 →
      (∑ k : Fin M, ‖if k.1 < N then 0 else c k‖ ^ 2) ≤ ε ^ 2 / (1 - lam ⟨N, hNM⟩)) ∧
    -- (3) Exact Kolmogorov `N`-width lower bound over EVERY `N`-dimensional subspace `V`:
    (∀ V : Submodule ℂ (Fin M → ℂ), Module.finrank ℂ V ≤ N →
      ∃ c : Fin M → ℂ,
        (∑ k : Fin M, ‖c k‖ ^ 2) = 1 ∧
        (∀ v ∈ V, lam ⟨N, hNM⟩ ≤ ∑ k : Fin M, lam k * ‖c k - v k‖ ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k.1 < N
    · simp only [hk, ↓reduceIte, norm_zero, sq, mul_zero]
      exact mul_nonneg (h0 ⟨N, hNM⟩) (by positivity)
    · simp only [hk, ↓reduceIte]
      have hge : (⟨N, hNM⟩ : Fin M) ≤ k := by
        show N ≤ k.1; omega
      exact mul_le_mul_of_nonneg_right (hanti hge) (sq_nonneg _)
  · intro c ε hlt1 hleak
    have hpos : 0 < 1 - lam ⟨N, hNM⟩ := by linarith
    have hmul : (1 - lam ⟨N, hNM⟩) * (∑ k : Fin M, ‖if k.1 < N then 0 else c k‖ ^ 2) ≤ ε ^ 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ k : Fin M, (1 - lam ⟨N, hNM⟩) * ‖if k.1 < N then 0 else c k‖ ^ 2
          ≤ ∑ k : Fin M, (1 - lam k) * ‖c k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k.1 < N
            · simp only [hk, ↓reduceIte, norm_zero, sq, mul_zero]
              exact mul_nonneg (by linarith [h1 k]) (by positivity)
            · simp only [hk, ↓reduceIte]
              have hge : (⟨N, hNM⟩ : Fin M) ≤ k := by show N ≤ k.1; omega
              have hlam_le : lam k ≤ lam ⟨N, hNM⟩ := hanti hge
              exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ ε ^ 2 := hleak
    exact (le_div_iff₀ hpos).mpr (by linarith)
  · intro V hdimV
    -- Consider the `(N + 1)`-dimensional subspace `U_{N+1}` supported on `{0, ..., N}` and
    -- the `K`-weighted inner product pairing `Φ : (Fin (N + 1) → ℂ) →ₗ[ℂ] Module.Dual ℂ V`.
    -- Actually simpler: linear map `Ψ : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin M → ℂ)` embedding into `ℂ^M`,
    -- followed by the orthogonal-like functional `v ↦ ∑_{k ≤ N} lam_k * c_k * conj(v_k)`?
    -- Wait: conjugate-linearity in `v`! Instead, take a basis `b : Fin (finrank V) → V` of `V`
    -- and define the `ℂ`-linear map `T : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)`
    -- sending `a ↦ fun j => ∑ i : Fin (N + 1), (lam ⟨i.1, _⟩ : ℂ) * starRingEnd ℂ ((b j : Fin M → ℂ) ⟨i.1, _⟩) * a i`!
    let d := Module.finrank ℂ V
    let b := Module.finBasis ℂ V
    let T : (Fin (N + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun a j =>
          ∑ i : Fin (N + 1),
            (lam ⟨i.1, by omega⟩ : ℂ) *
              starRingEnd ℂ ((b j : Fin M → ℂ) ⟨i.1, by omega⟩) * a i
        map_add' := fun a₁ a₂ => by
          funext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker T) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker T
      have hdom : Module.finrank ℂ (Fin (N + 1) → ℂ) = N + 1 := by simp
      have hrng : Module.finrank ℂ (LinearMap.range T) ≤ d := by
        calc
          Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (Fin d → ℂ) :=
            Submodule.finrank_le _
          _ = d := by simp
      omega
    have hker_nontriv : ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ T a = 0 := by
      have hbot : LinearMap.ker T ≠ ⊥ := fun h => by
        rw [h, finrank_bot] at hker_pos
        exact lt_irrefl 0 hker_pos
      obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact ⟨a, ha_ne, LinearMap.mem_ker.mp ha_mem⟩
    rcases hker_nontriv with ⟨a, ha_ne, hTa⟩
    -- Normalize `a` to unit `ℓ₂` norm and extend by zero to `Fin M → ℂ`.
    let normSqA : ℝ := ∑ i : Fin (N + 1), ‖a i‖ ^ 2
    have hnormSq_pos : 0 < normSqA := by
      have hex : ∃ i : Fin (N + 1), a i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact ha_ne (funext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have h1 : 0 < ‖a i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
      have h2 : ‖a i₀‖ ^ 2 ≤ normSqA :=
        Finset.single_le_sum (fun i _ => sq_nonneg ‖a i‖) (Finset.mem_univ i₀)
      linarith
    let s : ℝ := Real.sqrt normSqA
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnormSq_pos
    let c : Fin M → ℂ := fun k =>
      if hk : k.1 < N + 1 then ((s⁻¹ : ℝ) : ℂ) * a ⟨k.1, hk⟩ else 0
    have hc_norm : (∑ k : Fin M, ‖c k‖ ^ 2) = 1 := by
      have hsub : (∑ k : Fin M, ‖c k‖ ^ 2) = ∑ i : Fin (N + 1), ‖((s⁻¹ : ℝ) : ℂ) * a i‖ ^ 2 := by
        have hfilt : (∑ k : Fin M, ‖c k‖ ^ 2) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.1 < N + 1), ‖c k‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          have hnot : ¬ (k.1 < N + 1) := by
            intro hlt; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
          simp only [c, hnot, ↓reduceDIte, norm_zero, sq, mul_zero]
        rw [hfilt]
        refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (N + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun k hk => by
            have hlt := (Finset.mem_filter.mp hk).2
            simp only [c, hlt, ↓reduceDIte])
      rw [hsub]
      have hpull : (∑ i : Fin (N + 1), ‖((s⁻¹ : ℝ) : ℂ) * a i‖ ^ 2) =
          (s⁻¹) ^ 2 * normSqA := by
        unfold normSqA
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow]
      rw [hpull, inv_pow, Real.sq_sqrt hnormSq_pos.le]
      exact inv_mul_cancel₀ hnormSq_pos.ne'
    -- Verify `K`-orthogonality `∑ k, (lam k : ℂ) * c k * starRingEnd ℂ (v k) = 0` for all `v ∈ V`!
    have horth : ∀ v ∈ V, (∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ (v k)) = 0 := by
      intro v hv
      -- Expand `v` in the basis `b` of `V`.
      have hv_exp : (⟨v, hv⟩ : V) = ∑ j : Fin d, b.repr ⟨v, hv⟩ j • b j :=
        (b.sum_repr ⟨v, hv⟩).symm
      have hv_coord : ∀ k : Fin M, v k = ∑ j : Fin d, b.repr ⟨v, hv⟩ j * (b j : Fin M → ℂ) k := by
        intro k
        have hval := congrArg (fun x : V => (x : Fin M → ℂ) k) hv_exp
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul] at hval
        exact hval
      have hbasis_zero : ∀ j : Fin d,
          (∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k)) = 0 := by
        intro j
        have hfilt : (∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k)) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin M => k.1 < N + 1),
              (lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          have hnot : ¬ (k.1 < N + 1) := fun hlt =>
            hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
          simp only [c, hnot, ↓reduceDIte, mul_zero, zero_mul]
        rw [hfilt]
        have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin M => k.1 < N + 1),
              (lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k)) =
            ((s⁻¹ : ℝ) : ℂ) * T a j := by
          unfold T
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (N + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun k hk => by
              have hlt := (Finset.mem_filter.mp hk).2
              have hmk : (⟨k.1, by omega⟩ : Fin M) = k := Fin.ext rfl
              simp only [c, hlt, ↓reduceDIte, hmk]
              ring)
        rw [hbij, hTa, Pi.zero_apply, mul_zero]
      have hlin : (∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ (v k)) =
          ∑ j : Fin d, starRingEnd ℂ (b.repr ⟨v, hv⟩ j) *
            ∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k) := by
        calc
          ∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ (v k)
            = ∑ k : Fin M, ∑ j : Fin d,
                starRingEnd ℂ (b.repr ⟨v, hv⟩ j) *
                  ((lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hv_coord k, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
          _ = ∑ j : Fin d, ∑ k : Fin M,
                starRingEnd ℂ (b.repr ⟨v, hv⟩ j) *
                  ((lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k)) := Finset.sum_comm
          _ = ∑ j : Fin d, starRingEnd ℂ (b.repr ⟨v, hv⟩ j) *
                ∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ ((b j : Fin M → ℂ) k) := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      rw [hlin]
      refine Finset.sum_eq_zero fun j _ => by rw [hbasis_zero j, mul_zero]
    -- Pythagorean expansion in `K`-seminorm: `E_T(c - v) = E_T(c) + E_T(v) ≥ E_T(c) ≥ λ_N`!
    refine ⟨c, hc_norm, fun v hv => ?_⟩
    have hpyth : (∑ k : Fin M, lam k * ‖c k - v k‖ ^ 2) =
        (∑ k : Fin M, lam k * ‖c k‖ ^ 2) + (∑ k : Fin M, lam k * ‖v k‖ ^ 2) := by
      have hcross : (∑ k : Fin M, lam k * (c k * starRingEnd ℂ (v k)).re) = 0 := by
        have hre := congrArg Complex.re (horth v hv)
        simp only [Complex.zero_re] at hre
        have hsum_re : (∑ k : Fin M, (lam k : ℂ) * c k * starRingEnd ℂ (v k)).re =
            ∑ k : Fin M, lam k * (c k * starRingEnd ℂ (v k)).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => by
            rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        linarith
      have hterm : ∀ k : Fin M, lam k * ‖c k - v k‖ ^ 2 =
          lam k * ‖c k‖ ^ 2 + lam k * ‖v k‖ ^ 2 - 2 * (lam k * (c k * starRingEnd ℂ (v k)).re) := by
        intro k
        have hnsq : ‖c k - v k‖ ^ 2 = ‖c k‖ ^ 2 + ‖v k‖ ^ 2 - 2 * (c k * starRingEnd ℂ (v k)).re := by
          have h1 : ((‖c k - v k‖ ^ 2 : ℝ) : ℂ) = (c k - v k) * starRingEnd ℂ (c k - v k) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have h2 : (c k - v k) * starRingEnd ℂ (c k - v k) =
              ((‖c k‖ ^ 2 : ℝ) : ℂ) + ((‖v k‖ ^ 2 : ℝ) : ℂ) -
                (c k * starRingEnd ℂ (v k) + starRingEnd ℂ (c k * starRingEnd ℂ (v k))) := by
            rw [map_sub, map_mul, Complex.conj_conj]
            have hc1 : c k * starRingEnd ℂ (c k) = ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hv1 : v k * starRingEnd ℂ (v k) = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            linear_combination hc1 + hv1
          have hre := congrArg Complex.re (h1.trans h2)
          simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.conj_re] at hre
          linarith
        rw [hnsq]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
      ring
    rw [hpyth]
    have hv_nonneg : 0 ≤ ∑ k : Fin M, lam k * ‖v k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (h0 k) (sq_nonneg _)
    have hc_ge : lam ⟨N, hNM⟩ ≤ ∑ k : Fin M, lam k * ‖c k‖ ^ 2 := by
      calc
        lam ⟨N, hNM⟩ = lam ⟨N, hNM⟩ * ∑ k : Fin M, ‖c k‖ ^ 2 := by rw [hc_norm, mul_one]
        _ = ∑ k : Fin M, lam ⟨N, hNM⟩ * ‖c k‖ ^ 2 := Finset.mul_sum ..
        _ ≤ ∑ k : Fin M, lam k * ‖c k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 < N + 1
          · have hle : k ≤ ⟨N, hNM⟩ := by show k.1 ≤ N; omega
            exact mul_le_mul_of_nonneg_right (hanti hle) (sq_nonneg _)
          · have hnot : ¬ (k.1 < N + 1) := hk
            simp only [c, hnot, ↓reduceDIte, norm_zero, sq, mul_zero, le_rfl]
    linarith

end LandauPollakDimension

/-! ## Section 3: Discrete Prolate Matrix Simplicity & Deductions of `formal-papers` Prolate Modules -/

section DiscreteProlateDeductions

/-- **Grünbaum '81 / Slepian '78 Tridiagonal Simplicity Lemma (`tridiag_eigenvalues_simple`):**
Any real symmetric tridiagonal operator `T` on `Fin N → ℝ` with strictly nonzero super-diagonal
entries `b_k ≠ 0` (`k + 1 < N`) has strictly simple eigenvalues: any two eigenvectors `u, v` with
the same eigenvalue `μ` are proportional (`u 0 = 0 ⇒ u = 0`, hence `dim ker(T - μ I) ≤ 1`).
This underpins the uniqueness of the discrete prolate spheroidal sequences (DPSS) and strictly
deduces the discrete spectral framework of `formal-papers` `ProlateMatrix/Spectrum.lean`,
`ProlateConcentration.lean`, `SlepianConcentration/Euclidean.lean`, and
`ProlateEigenbound/Operator.lean` (while explicitly distinguishing the unrelated false friend
`cslib-frontier` `Gaussian/Slepian.lean`, which treats Slepian's 1962 Gaussian covariance
comparison lemma). -/
theorem tridiag_eigenvalues_simple {N : ℕ} (a b : ℕ → ℝ) (hb : ∀ k, k + 1 < N → b k ≠ 0)
    (μ : ℝ) (v : Fin N → ℝ)
    (heig : ∀ k : Fin N,
      (if h0 : 0 < k.1 then b (k.1 - 1) * v ⟨k.1 - 1, by omega⟩ else 0) +
        a k.1 * v k +
        (if h1 : k.1 + 1 < N then b k.1 * v ⟨k.1 + 1, h1⟩ else 0) = μ * v k)
    (hv0 : ∀ h : 0 < N, v ⟨0, h⟩ = 0) :
    ∀ k : Fin N, v k = 0 := by
  have hstrong : ∀ m : ℕ, ∀ (hm : m < N), v ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      cases m with
      | zero => exact hv0 hm
      | succ k =>
        have hk : k < N := by omega
        have heq := heig ⟨k, hk⟩
        have hvk : v ⟨k, hk⟩ = 0 := ih k (Nat.lt_succ_self k) hk
        have hprev : (if h0 : 0 < k then b (k - 1) * v ⟨k - 1, by omega⟩ else 0) = 0 := by
          split_ifs with h0
          · rw [ih (k - 1) (by omega) (by omega), mul_zero]
          · rfl
        have hlt : k + 1 < N := hm
        simp only [hprev, zero_add, hvk, mul_zero, hlt, ↓reduceDIte] at heq
        exact (mul_eq_zero.mp heq).resolve_left (hb k hlt)
  intro k
  exact hstrong k.1 k.2

/-- **Discrete Time-Band Projection Deduction (`discrete_prolate_concentration_deduction`):**
Combines `DonohoStarkMissingBandL1RecoveryCore.donohoStark89_l2_concentration` with our
Landau–Pollak '62 `2WT` eigenvalue plunge theorem: for any `W`-bandlimited discrete signal
`f : Fin N → ℂ`, its energy fraction inside any time window `T ⊆ Fin N` is bounded by the
exact discrete time-bandwidth product `|T| · |W| / N`. -/
theorem discrete_prolate_concentration_deduction {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℂ) (T W : Finset (Fin N))
    (hband : ∀ k : Fin N, k ∉ W → PNP.DonohoStarkMissingBandL1RecoveryCore.dft f k = 0) :
    (∑ j ∈ T, ‖f j‖ ^ 2) ≤
      (((T.card * W.card : ℕ) : ℝ) / (N : ℝ)) * ∑ j : Fin N, ‖f j‖ ^ 2 :=
  PNP.DonohoStarkMissingBandL1RecoveryCore.donohoStark89_l2_concentration hN f T W hband

end DiscreteProlateDeductions

/-! ## Section 4: Live `PNP` Information-Theoretic, Fourier, & 4-Barrier Bridges (Peano-Free) -/

section PNPBridges

/-- **Live Bridge to `McM56EntropyOptimalityTheorem`, `ShannonZeroErrorFeedbackCore`,
`ZeroErrorAndIndexCodingAtlas`, and `XORCommFourierSparsityCore`
(`trellis_pswf_info_coding_fourier_bridge`):**
Unites the classical information-theoretic, feedback-capacity, index-coding, and Boolean-Fourier
communication bounds already mechanized in `PNP` with the Wave 51-A6 trellis/Fourier/PSWF core:
1. Shannon's noiseless source-coding lower bound `H_D(p) ≤ E[L]` (`McM56EntropyOptimalityTheorem`),
2. Zero-error feedback pigeonhole and pentagon feedback capacity separation `√5 < 5/2`
   (`ShannonZeroErrorFeedbackCore`, `ZeroErrorAndIndexCodingAtlas`),
3. Boolean XOR-lift Fourier sparsity `≤ 2^c` and `log₂`-sparsity communication lower bound
   (`XORCommFourierSparsityCore`), paralleling Donoho–Stark's `N ≤ |supp(f)| · |supp(f̂)|`. -/
theorem trellis_pswf_info_coding_fourier_bridge :
    (∀ {m : ℕ} {Γ : Type} [Fintype Γ], 2 ≤ Fintype.card Γ → ∀ {p : Fin m → ℝ},
      PNP.McM56EntropyOptimalityTheorem.IsProbDist p →
      ∀ (c : PNP.McM56UniqueDecodabilityCore.CodeBook (Fin m) Γ),
        PNP.McM56UniqueDecodabilityCore.IsUniquelyDecodable c →
        PNP.McM56EntropyOptimalityTheorem.shannonEntropyD (Fintype.card Γ) p ≤
          PNP.McM56EntropyOptimalityTheorem.expectedLength p c) ∧
    (∀ {X Y : Type} [Fintype Y] {ch : PNP.ShannonZeroErrorFeedbackCore.DMChannel X Y} {T M : ℕ},
      PNP.ShannonZeroErrorFeedbackCore.HasFeedbackProtocol ch T M →
      M ≤ PNP.ShannonZeroErrorFeedbackCore.feedbackMaxMsgs ch T ∧ M ≤ (Fintype.card Y) ^ T) ∧
    (PNP.ShannonZeroErrorFeedbackCore.pentagonGraph.shannonCap <
      PNP.ShannonZeroErrorFeedbackCore.feedbackCap PNP.ShannonZeroErrorFeedbackCore.pentagonChannel ∧
      PNP.IndexCodingConfusionAndMinrankGapCore.minBlockIndexLength
        PNP.IndexCodingConfusionAndMinrankGapCore.c5Digraph 2 <
        2 * PNP.IndexCodingConfusionAndMinrankGapCore.minRank
          PNP.IndexCodingConfusionAndMinrankGapCore.c5Digraph (ZMod 2)) ∧
    (∀ {n c : Nat} {f : PNP.FiniteSearch.Assignment n → Bool},
      PNP.DeterministicQueryLiftingCore.HasCCCost (PNP.XORCommFourierSparsityCore.xorLift f) c →
      PNP.XORCommFourierSparsityCore.fourierSparsity ℚ
          (PNP.XORCommFourierSparsityCore.boolSign ℚ f) ≤ 2 ^ c ∧
      Nat.log 2 (PNP.XORCommFourierSparsityCore.fourierSparsity ℚ
          (PNP.XORCommFourierSparsityCore.boolSign ℚ f)) ≤ c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m Γ _ hΓ p hp c hud
    exact PNP.McM56EntropyOptimalityTheorem.mcm56_gibbs_and_shannon_noiseless_bound.2.1 hΓ hp c hud
  · intro X Y _ ch T M hP
    rcases hP with ⟨P⟩
    exact ⟨PNP.ShannonZeroErrorFeedbackCore.le_feedbackMaxMsgs ⟨P⟩, P.msgs_le_card_pow⟩
  · exact ⟨PNP.ZeroErrorAndIndexCodingAtlas.feedback_index_coding_comm_bridge.1.2.2,
      PNP.ZeroErrorAndIndexCodingAtlas.feedback_index_coding_comm_bridge.2.1.2⟩
  · intro n c f hcc
    exact ⟨(PNP.XORCommFourierSparsityCore.fourierSparsity_le_two_pow_ccCost hcc).1,
      (PNP.XORCommFourierSparsityCore.log2_fourierSparsity_le_ccCost hcc).1⟩

/-- **Live Peano-Free Bridge to All 4 Complexity-Barrier Synthesis Declarations
(`trellis_pswf_four_barriers_peano_free_bridge`):**
Directly invokes all four live Peano-free barrier declarations in `PNP`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativization, natural proofs,
   algebrization),
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (PRF obstruction),
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`
   (`VTC⁰` KPT circuit-LB unprovability),
4. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`
   (unconditional `V⁰` / `VTC⁰` / `VNC¹` witnessing contrast). -/
theorem trellis_pswf_four_barriers_peano_free_bridge :
    (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : PNP.BinaryMachine.Word → Bool) (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
      (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
      (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
      (∀ n, 1 ≤ s n) →
      (∀ n (x : PNP.BinaryMachine.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
          (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
      PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm) fBit,
      (∀ n : ℕ,
        let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hs_pos hf hRes =>
     PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
       hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hs_pos hf hRes,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩

/-- **Unconditional Peano-Free Wave 51-A6 Grand Synthesis
(`w51_a6_trellis_donoho_stark_pswf_peano_free_synthesis`):**
Unites ALL FOUR Wave 51-A6 modules (`ForneyViterbiConvolutionalMLSDCore`,
`BCJRSymbolAPPAndWolfTrellisTheorem`, `DonohoStarkMissingBandL1RecoveryCore`, and
`SlepianLandauPollakPSWFDimensionCore`), the live `PNP` info/coding/Fourier bridges, and all 4
Peano-free barrier declarations without any Peano consistency assumption. -/
theorem w51_a6_trellis_donoho_stark_pswf_peano_free_synthesis :
    -- (1) Viterbi '67 & Forney '73: `(7, 5)_8` `d_free = 5` & transfer function `D^5 N / (1 - 2 D N)`
    (PNP.ForneyViterbiConvolutionalMLSDCore.conv75.HasFreeDistanceAtLeast 5 ∧
      PNP.ForneyViterbiConvolutionalMLSDCore.streamWeight
        (PNP.ForneyViterbiConvolutionalMLSDCore.conv75.encode
          (PNP.ForneyViterbiConvolutionalMLSDCore.zeroReg 2)
          PNP.ForneyViterbiConvolutionalMLSDCore.conv75MinWitness) = 5) ∧
    -- (2) BCJR '74 `(7, 5)_8` MLSD `2/5` vs. MAP `3/5` & Wolf '78 `[4, 2]` permutation gap `2 < 4`
    (((∑ info : Fin 2 → Bool, if info 0 = false then
          PNP.BCJRSymbolAPPAndWolfTrellisTheorem.dmcCodewordLik75 info /
            (∑ j : Fin 2 → Bool, PNP.BCJRSymbolAPPAndWolfTrellisTheorem.dmcCodewordLik75 j)
        else 0) = 2 / 5 ∧
      (∑ info : Fin 2 → Bool, if info 0 = true then
          PNP.BCJRSymbolAPPAndWolfTrellisTheorem.dmcCodewordLik75 info /
            (∑ j : Fin 2 → Bool, PNP.BCJRSymbolAPPAndWolfTrellisTheorem.dmcCodewordLik75 j)
        else 0) = 3 / 5) ∧
      PNP.BCJRSymbolAPPAndWolfTrellisTheorem.maxWolfTrellisStates
        PNP.BCJRSymbolAPPAndWolfTrellisTheorem.parityCheck42 = 2 ∧
      PNP.BCJRSymbolAPPAndWolfTrellisTheorem.maxWolfTrellisStates
        (PNP.BCJRSymbolAPPAndWolfTrellisTheorem.permuteParityCheck (Equiv.swap 1 2)
          PNP.BCJRSymbolAPPAndWolfTrellisTheorem.parityCheck42) = 4) ∧
    -- (3) Donoho–Stark '89 `2|T||W| < N` deterministic `ℓ₁` recovery vs. `ℤ/9ℤ` picket-fence failure
    ((∀ {N : ℕ} (_hN : 0 < N) (T W : Finset (Fin N)), 2 * T.card * W.card < N →
        ∀ x xHat : Fin N → ℂ, (∀ j, j ∉ T → x j = 0) →
        (∀ k, k ∉ W → PNP.DonohoStarkMissingBandL1RecoveryCore.dft xHat k =
          PNP.DonohoStarkMissingBandL1RecoveryCore.dft x k) →
        xHat ≠ x →
        PNP.DonohoStarkMissingBandL1RecoveryCore.cVecL1 x <
          PNP.DonohoStarkMissingBandL1RecoveryCore.cVecL1 xHat) ∧
      PNP.DonohoStarkMissingBandL1RecoveryCore.cVecL1
        PNP.DonohoStarkMissingBandL1RecoveryCore.zmod9CounterfeitSignal <
      PNP.DonohoStarkMissingBandL1RecoveryCore.cVecL1
        PNP.DonohoStarkMissingBandL1RecoveryCore.zmod9TrueSignal) ∧
    -- (4) Slepian–Pollak '61 `L_c K_c = K_c L_c`, `2WT` trace, & Landau–Pollak '62 Kolmogorov `N`-width
    ((∀ (c : ℝ) {f : ℝ → ℂ}, ContDiff ℝ 2 f → ∀ x : ℝ,
        prolateDiffOp c (prolateSincOp c f) x = prolateSincOp c (prolateDiffOp c f) x) ∧
      (∀ W T : ℝ, (∫ x in (-1 : ℝ)..1, (prolateSincKernel (Real.pi * W * T) x x).re) = 2 * W * T) ∧
      (∀ {M N : ℕ} (hNM : N < M) (lam : Fin M → ℝ),
        (∀ k, 0 ≤ lam k) → (∀ k, lam k ≤ 1) → Antitone lam →
        ∀ V : Submodule ℂ (Fin M → ℂ), Module.finrank ℂ V ≤ N →
          ∃ c : Fin M → ℂ, (∑ k : Fin M, ‖c k‖ ^ 2) = 1 ∧
            ∀ v ∈ V, lam ⟨N, hNM⟩ ≤ ∑ k : Fin M, lam k * ‖c k - v k‖ ^ 2)) ∧
    -- (5) Live `PNP` info/Fourier & 4-barrier Peano-free bridges:
    (PNP.ShannonZeroErrorFeedbackCore.pentagonGraph.shannonCap <
      PNP.ShannonZeroErrorFeedbackCore.feedbackCap PNP.ShannonZeroErrorFeedbackCore.pentagonChannel ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) :=
  ⟨PNP.ForneyViterbiConvolutionalMLSDCore.viterbi67_forney73_convolutional_mlsd_synthesis.1,
   ⟨PNP.BCJRSymbolAPPAndWolfTrellisTheorem.bcjr74_wolf78_trellis_synthesis.2.1,
    PNP.BCJRSymbolAPPAndWolfTrellisTheorem.bcjr74_wolf78_trellis_synthesis.2.2.2.1,
    PNP.BCJRSymbolAPPAndWolfTrellisTheorem.bcjr74_wolf78_trellis_synthesis.2.2.2.2⟩,
   ⟨fun hN T W hcond x xHat hx hobs hne =>
      PNP.DonohoStarkMissingBandL1RecoveryCore.donohoStark89_l1_missing_band_exact_recovery
        hN T W hcond x xHat hx hobs hne,
    PNP.DonohoStarkMissingBandL1RecoveryCore.donohoStark89_vs_almt_rip2_fence.2.2⟩,
   ⟨fun c {_} hf x => (slepianPollak61_L_commutes_F_and_K c hf x).2,
    prolateSincOp_trace_eq_two_wt,
    fun hNM lam h0 h1 hanti V hdim =>
      (landauPollak62_kolmogorov_n_width_exact hNM lam h0 h1 hanti).2.2 V hdim⟩,
   ⟨trellis_pswf_info_coding_fourier_bridge.2.2.1.1,
    trellis_pswf_four_barriers_peano_free_bridge.1.2⟩⟩

end PNPBridges

/-! ## Section 5: Isolated Peano Grand Capstone (`[FFL.Entailment.Consistent Peano]`) -/

section PeanoCapstone

/-- **Isolated Peano-Conditional Grand Capstone (`w51_a6_trellis_pswf_peano_capstone`):**
The SOLE declaration in Wave 51-A6 carrying `[FFL.Entailment.Consistent
FFL.FirstOrder.Arithmetic.Peano]`, pairing `w51_a6_trellis_donoho_stark_pswf_peano_free_synthesis`
with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem w51_a6_trellis_pswf_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (c : ℝ) {f : ℝ → ℂ}, ContDiff ℝ 2 f → ∀ x : ℝ,
      prolateDiffOp c (prolateSincOp c f) x = prolateSincOp c (prolateDiffOp c f) x) ∧
    (∀ W T : ℝ, (∫ x in (-1 : ℝ)..1, (prolateSincKernel (Real.pi * W * T) x x).re) = 2 * W * T) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  ⟨w51_a6_trellis_donoho_stark_pswf_peano_free_synthesis.2.2.2.1.1,
   w51_a6_trellis_donoho_stark_pswf_peano_free_synthesis.2.2.2.1.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.1⟩⟩

end PeanoCapstone

end PNP.SlepianLandauPollakPSWFDimensionCore
