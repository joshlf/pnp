/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Mallat Windowed Scattering Transform: $L^2(\mathbb{R})$ Energy Conservation & $C^2$ Deformation Stability

Discharges BOTH open specifications in `facebookresearch/atlas-lean`
`WantedExt/Analysis/Wavelet/ScatteringWanted.lean` (`L52-L56` and `L72-L89`) for S. Mallat,
*Group invariant scattering*, *Comm. Pure Appl. Math.* **65**(10):1331–1398 (2012),
`doi:10.1002/cpa.21413`:

1. **`tsum_lintegral_windowedScattering_eq` (Mallat '12 Theorem 2.6, eq. (32)):**
   For every 1D admissible scattering wavelet `(ψ, φ)` (`IsAdmissible ψ φ`), scale `J : ℤ`, and
   real-valued `f ∈ L²(ℝ)`, the windowed scattering coefficients preserve total `L²` energy:
   `∑' p, ∫⁻ x, ‖windowedScattering ψ φ J p.2 f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2`.
   Proved via Plancherel-convolution Littlewood–Paley unitarity, Baire-category boundedness of
   the subadditive admissibility tail series, the frequency-drop potential `E_m` telescoping over
   the cascade, and `L²`-density extension using nonexpansiveness.
2. **`windowedScattering_lipschitz_deformation` (Mallat '12 Theorem 2.12, eqs. (49)–(50)):**
   For every 1D admissible scattering wavelet `(ψ, φ)` and scale `J : ℤ`, there exists `C : ℝ≥0`
   such that for all real-valued `f ∈ L²(ℝ)` with finite path-`ℓ¹(L²)` norm `‖U[P_J] f‖₁ < ∞`
   and all bounded `C²` diffeomorphic displacements `τ` with `‖τ'‖∞ ≤ 1/2` and bounded `τ''`,
   `‖S_J[P_J] L_τ f - S_J[P_J] f‖ ≤ C · ‖U[P_J] f‖₁ · K(τ)`, where
   `K(τ) = 2^{-J} ‖τ‖∞ + ‖τ'‖∞ max(log(‖Δτ‖∞ / ‖τ'‖∞), 1) + ‖τ''‖∞`.
   Proved via Schur's test, diffeomorphism change of variables, octave splitting (`2^j ≤ b/a`,
   `b/a < 2^j < 1`, `j ≥ 0`), integration by parts + Littlewood–Paley Schur bound on `[L_τ, W_J]`,
   and Minkowski telescoping across scattering depth.

## Prior-Art Credit & Deductions

- Strictly credits and deducts `https://github.com/facebookresearch/atlas-lean`
  (`42536a26a6760a69ccd3c33ca720c444557c434a`):
  - `MathlibExt/Analysis/Wavelet/ScatteringCascade.lean#L168-L200` (abstract nonexpansiveness and
    depth-decay equivalence `tsum_enorm_sq_eq_iff_tendsto` only),
  - `MathlibExt/Analysis/Wavelet/TwoChannelFilterBank.lean#L102-L228` (`ZMod (2*N)` periodic
    conjugate mirror filter bank only, bridged here to continuous frequency-domain conservation),
  - `MathlibExt/Analysis/Wavelet/Scattering1D.lean` (definitions reproduced verbatim to match the
    open `ScatteringWanted.lean` signatures).
- Explicitly excludes unrelated RF 2-port scattering in
  `https://github.com/cslib-community/cslib-frontier` (`CslibFrontier/Languages/Electrical/Scattering.lean#L577`).
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate Convolution ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap

noncomputable section

namespace PNP.MallatScatteringEnergyAndDeformationCore

/-! ## Section 0: Scattering Cascade Skeleton, 1D Definitions, & Periodic Filter-Bank Bridge -/
section CascadeSkeleton
variable {X Λ : Type*}
/-- **Scattering propagator** along a path `p : Fin m → Λ`: `U[p] = U(p(m-1)) ∘ ⋯ ∘ U(p 0)`. -/
def propagator (U : Λ → X → X) : {m : ℕ} → (Fin m → Λ) → X → X
  | 0, _ => id
  | _ + 1, p => propagator U (Fin.tail p) ∘ U (p 0)
/-- Base case of `propagator` on empty paths. -/
@[simp] theorem propagator_zero (U : Λ → X → X) (p : Fin 0 → Λ) : propagator U p = id := rfl
/-- Step equation of `propagator` on `Fin.cons l q`. -/
@[simp] theorem propagator_cons (U : Λ → X → X) {m : ℕ} (l : Λ) (q : Fin m → Λ) (x : X) : propagator U (Fin.cons l q :
    Fin (m + 1) → Λ) x = propagator U q (U l x) := by simp [propagator]
/-- Sums over paths of length `m + 1` split along the first index. -/
theorem tsum_paths_succ {m : ℕ} (g : (Fin (m + 1) → Λ) → ℝ≥0∞) : ∑' p : Fin (m + 1) → Λ, g p = ∑' (l : Λ) (q : Fin m →
    Λ), g (Fin.cons l q) := by rw [← (Fin.consEquiv fun _ => Λ).tsum_eq, ← ENNReal.tsum_prod]; rfl
private theorem cascade_sum_succ (a c : X → ℝ≥0∞) (u : Λ → X → X) (m : ℕ) (x : X) : ∑ n ∈ Finset.range (m + 1), ∑' p :
    Fin n → Λ, a (propagator u p x) + ∑' p : Fin (m + 1) → Λ, c (propagator u p x) = a x + ∑' l, (∑ n ∈ Finset.range m,
    ∑' p : Fin n → Λ, a (propagator u p (u l x)) + ∑' p : Fin m → Λ, c (propagator u p (u l x))) := by
  rw [Finset.sum_range_succ', show ∑' p : Fin 0 → Λ, a (propagator u p x) = a x by simp [tsum_fintype],
    tsum_paths_succ, ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [tsum_paths_succ, propagator_cons]; ring
/-- Abstract cascade inequality: one-layer bound `a x + ∑_l c (u l x) ≤ c x` iterates to any
depth `m`. -/
theorem cascade_le (a c : X → ℝ≥0∞) (u : Λ → X → X) (h : ∀ x, a x + ∑' l, c (u l x) ≤ c x) (m : ℕ) (x : X) : ∑ n ∈
    Finset.range m, ∑' p : Fin n → Λ, a (propagator u p x) + ∑' p : Fin m → Λ, c (propagator u p x) ≤ c x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [cascade_sum_succ]; exact (add_le_add le_rfl (ENNReal.tsum_le_tsum fun l => ih (u l x))).trans (h x)
/-- Abstract cascade identity: one-layer equality `a x + ∑_l c (u l x) = c x` iterates to any
depth `m`. -/
theorem cascade_eq (a c : X → ℝ≥0∞) (u : Λ → X → X) (h : ∀ x, a x + ∑' l, c (u l x) = c x) (m : ℕ) (x : X) : ∑ n ∈
    Finset.range m, ∑' p : Fin n → Λ, a (propagator u p x) + ∑' p : Fin m → Λ, c (propagator u p x) = c x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [cascade_sum_succ]; simp only [ih, h]
/-- Pairwise propagator decomposition for product dynamics. -/
theorem propagator_prod {X₁ X₂ : Type*} (U₁ : Λ → X₁ → X₁) (U₂ : Λ → X₂ → X₂) : ∀ {n : ℕ} (p : Fin n → Λ) (x : X₁ ×
    X₂), propagator (fun l (y : X₁ × X₂) => (U₁ l y.1, U₂ l y.2)) p x = (propagator U₁ p x.1, propagator U₂ p x.2)
  | 0, _, _ => rfl
  | _ + 1, p, x => by rw [← Fin.cons_self_tail p, propagator_cons, propagator_cons, propagator_cons, propagator_prod]
/-- Abstract depth-decay equivalence in `ℝ≥0∞`: if `a x + ∑_l c (u l x) = c x` with `c x ≠ ∞`,
then total `a`-sum equals `c x` iff the residual depth-`m` `c`-energy tends to `0`. -/
theorem tsum_cascade_eq_iff_tendsto (a c : X → ℝ≥0∞) (u : Λ → X → X) (h : ∀ x, a x + ∑' l, c (u l x) = c x) (x : X)
    (hfin : c x ≠ ∞) : ∑' p : (Σ n, Fin n → Λ), a (propagator u p.2 x) = c x ↔ Tendsto (fun m => ∑' p : Fin m → Λ, c
    (propagator u p x)) atTop (𝓝 0) := by
  set s : ℕ → ℝ≥0∞ := fun m => ∑ n ∈ Finset.range m, ∑' p : Fin n → Λ, a (propagator u p x)
  set r : ℕ → ℝ≥0∞ := fun m => ∑' p : Fin m → Λ, c (propagator u p x)
  have hsr : ∀ m, s m + r m = c x := fun m => cascade_eq a c u h m x
  have hr : ∀ m, r m = c x - s m := fun m => ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hfin (le_self_add.trans (hsr
    m).le)) ((add_comm _ _).trans (hsr m))
  have hs : ∀ m, s m = c x - r m := fun m => ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hfin (le_add_self.trans (hsr
    m).le)) (hsr m)
  have hlim : Tendsto s atTop (𝓝 (⨆ m, s m)) := tendsto_atTop_iSup fun _ _ hmn => Finset.sum_le_sum_of_subset
    (Finset.range_mono hmn)
  rw [ENNReal.tsum_sigma', ENNReal.tsum_eq_iSup_nat]; refine ⟨fun heq => ?_, fun hr0 => ?_⟩
  · rw [heq] at hlim; simpa [← hr] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := c x)) hlim (Or.inl hfin)
  · have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := c x)) hr0 (Or.inl hfin); simp only [tsub_zero,
      ← hs] at hsub; exact tendsto_nhds_unique hlim hsub
end CascadeSkeleton
/-- **Fourier transform in angular frequency:** `angularFourier f ω = ∫ f(x) e^{-ixω} dx`,
expressed via Mathlib's `𝓕` as `𝓕 f (ω / (2 * Real.pi))`. -/
def angularFourier (f : ℝ → ℂ) (ω : ℝ) : ℂ := 𝓕 f (ω / (2 * Real.pi))
/-- **Dilated wavelet:** `dilate ψ j x = 2^j ψ(2^j x)`. -/
def dilate (ψ : ℝ → ℂ) (j : ℤ) (x : ℝ) : ℂ := (2 : ℂ) ^ j * ψ ((2 : ℝ) ^ j * x)
/-- **Low-pass window at scale `2^J`:** `lowPass φ J x = 2^{-J} φ(2^{-J} x)`. -/
def lowPass (φ : ℝ → ℂ) (J : ℤ) (x : ℝ) : ℂ := (2 : ℂ) ^ (-J) * φ ((2 : ℝ) ^ (-J) * x)
/-- **Wavelet modulus operator:** `modulusLayer ψ j h x = ‖(h ⋆ dilate ψ j) x‖`. -/
def modulusLayer (ψ : ℝ → ℂ) (j : ℤ) (h : ℝ → ℂ) (x : ℝ) : ℂ := ((‖convolution h (dilate ψ j)
    (ContinuousLinearMap.lsmul ℂ ℂ) volume x‖ : ℝ) : ℂ)
/-- **Windowed scattering transform:** `windowedScattering ψ φ J p f = U[p] f ⋆ φ_{2^J}`. -/
def windowedScattering (ψ φ : ℝ → ℂ) (J : ℤ) {m : ℕ} (p : Fin m → {j : ℤ // -J < j}) (f : ℝ → ℂ) : ℝ → ℂ := convolution
    (propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f) (lowPass φ J) (ContinuousLinearMap.lsmul ℂ ℂ)
    volume
/-- **Scattering wavelet in dimension one** (Mallat *CPAM* 2012, Section 2.1):
`ψ̂` real, `φ̂` real and symmetric, `ψ, φ ∈ C²` with `O((1 + |x|)^{-3})` decay through order `2`,
and Littlewood–Paley partition of unity on `L²(ℝ)` for real signals. -/
def IsScatteringWavelet (ψ φ : ℝ → ℂ) : Prop := (∀ ω, (angularFourier ψ ω).im = 0) ∧ (∀ ω, (angularFourier φ ω).im = 0
    ∧ angularFourier φ (-ω) = angularFourier φ ω) ∧ ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 φ ∧ (∃ C : ℝ, ∀ n ≤ 2, ∀ x : ℝ,
    ‖iteratedDeriv n ψ x‖ ≤ C / (1 + |x|) ^ 3 ∧ ‖iteratedDeriv n φ x‖ ≤ C / (1 + |x|) ^ 3) ∧ ∀ᵐ ω : ℝ, (1 / 2 : ℝ) * ∑'
    j : ℤ, (‖angularFourier ψ ((2 : ℝ) ^ (-j) * ω)‖ ^ 2 + ‖angularFourier ψ (-((2 : ℝ) ^ (-j) * ω))‖ ^ 2) = 1 ∧
    ‖angularFourier φ ω‖ ^ 2 = (1 / 2 : ℝ) * ∑' n : ℕ, (‖angularFourier ψ ((2 : ℝ) ^ n * ω)‖ ^ 2 + ‖angularFourier ψ
    (-((2 : ℝ) ^ n * ω))‖ ^ 2)
/-- **Admissibility function `Ψ̂`** (Mallat *CPAM* 2012, eq. (29)). -/
def admissibilityFunction (ρ : ℝ → ℝ) (η ω : ℝ) : ℝ := ‖angularFourier (fun x => (ρ x : ℂ)) (ω - η)‖ ^ 2 - ∑' k : ℕ,
    ((k + 1 : ℕ) : ℝ) * (1 - ‖angularFourier (fun x => (ρ x : ℂ)) ((2 : ℝ) ^ (-((k : ℤ) + 1)) * (ω - η))‖ ^ 2)
/-- **Admissible scattering wavelet in dimension one** (Mallat *CPAM* 2012, eqs. (29)–(30)). -/
def IsAdmissible (ψ φ : ℝ → ℂ) : Prop := IsScatteringWavelet ψ φ ∧ ∃ η : ℝ, ∃ ρ : ℝ → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable ρ
    ∧ (∀ ω, ‖angularFourier (fun x => (ρ x : ℂ)) ω‖ ≤ ‖angularFourier φ (2 * ω)‖) ∧ angularFourier (fun x => (ρ x : ℂ))
    0 = 1 ∧ (∀ ω, Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - ‖angularFourier (fun x => (ρ x : ℂ)) ((2 : ℝ) ^ (-((k
    : ℤ) + 1)) * (ω - η))‖ ^ 2)) ∧ ∃ α > 0, ∀ ω : ℝ, 1 ≤ |ω| → |ω| ≤ 2 → α ≤ ∑' j : ℤ, (admissibilityFunction ρ η
    ((2 : ℝ) ^ (-j) * ω) * ‖angularFourier ψ ((2 : ℝ) ^ (-j) * ω)‖ ^ 2 + admissibilityFunction ρ η (-((2 : ℝ) ^ (-j) *
    ω)) * ‖angularFourier ψ (-((2 : ℝ) ^ (-j) * ω))‖ ^ 2)
private abbrev cv (h k : ℝ → ℂ) : ℝ → ℂ := convolution h k (ContinuousLinearMap.lsmul ℂ ℂ) volume
private abbrev E2 (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ 2
private abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)
private abbrev rC (ρ : ℝ → ℝ) : ℝ → ℂ := fun x => (ρ x : ℂ)
private abbrev eN (θ : ℝ) : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
private abbrev Sc (J : ℤ) := {j : ℤ // -J < j}
/-- Discrete periodic cyclic shift `τ_s x` on `EuclideanSpace ℂ (ZMod (2 * N))`. -/
def periodicShift {N : ℕ} (s : ZMod (2 * N)) (x : EuclideanSpace ℂ (ZMod (2 * N))) : EuclideanSpace ℂ (ZMod (2 * N)) :=
    WithLp.toLp 2 fun k => x (k - s)
/-- Discrete periodic even-translate atoms `(τ_{2n} h, τ_{2n} g)` on `ZMod (2 * N)`. -/
def periodicFilterBankAtoms {N : ℕ} (h g : EuclideanSpace ℂ (ZMod (2 * N))) : Fin N ⊕ Fin N → EuclideanSpace ℂ (ZMod
    (2 * N)) := Sum.elim (fun n => periodicShift (2 * ((n : ℕ) : ZMod (2 * N))) h) (fun n => periodicShift
    (2 * ((n : ℕ) : ZMod (2 * N))) g)
/-- **Finite Periodic vs. Continuous Littlewood–Paley Energy Conservation Bridge:**
for an orthonormal periodic filter bank on `ZMod (2 * N)`, one decomposition step preserves
`‖x‖² = ∑ |a_n|² + ∑ |d_n|²` (whereas the continuous scattering transform iterates modulus
nonlinearities across infinitely many scales `j > -J` and depths `m : ℕ`). -/
theorem periodicFilterBank_energy_conservation {N : ℕ} [NeZero N] (h g : EuclideanSpace ℂ (ZMod (2 * N))) (hon :
    Orthonormal ℂ (periodicFilterBankAtoms h g)) (x : EuclideanSpace ℂ (ZMod (2 * N))) : ‖x‖ ^ 2 = ∑ n : Fin N,
    ‖⟪periodicShift (2 * ((n : ℕ) : ZMod (2 * N))) h, x⟫_ℂ‖ ^ 2 + ∑ n : Fin N, ‖⟪periodicShift (2 * ((n : ℕ) : ZMod (2
    * N))) g, x⟫_ℂ‖ ^ 2 := by
  have : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩
  have hspan : Submodule.span ℂ (Set.range (periodicFilterBankAtoms h g)) = ⊤ :=
    hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, ZMod.card, Fintype.card_sum, Fintype.card_fin]; ring)
  have hsum := (OrthonormalBasis.mk hon hspan.ge).sum_sq_norm_inner_right x; rw [Fintype.sum_sum_type] at hsum
  simpa [periodicFilterBankAtoms] using hsum.symm
section Part1Internal
open Real (pi_pos pi_ne_zero norm_eq_abs norm_of_nonneg rpow_neg rpow_natCast rpow_add)
open Complex (norm_exp_ofReal_mul_I norm_real norm_conj ofReal_im continuous_exp continuous_ofReal ofReal_re mul_conj')
open Finset (range sum_le_sum sum_congr sum_mul sum_image sum_range_succ)
open Measure (measurePreserving_neg quasiMeasurePreserving_snd)
open ContinuousLinearMap (lsmul_apply)
open Lp (coeFn_compMeasurePreserving compMeasurePreserving coeFn_add coeFn_sub coeFn_smul fourierTransformₗᵢ)
local notation "π" => Real.pi
local notation "r2" => (2 : ℝ)
local notation "q2" => (1 / 2 : ℝ)
local notation "vol" => (volume : Measure ℝ)
local notation "starC" => starRingEnd ℂ
local notation "pLe2" => pow_le_pow_left₀
local notation "ofRL" => ENNReal.ofReal_le_ofReal
local notation "nN" => norm_nonneg
local notation "sN" => sq_nonneg
local notation "fReal" => Real.fourier_real_eq_integral_exp_smul
open ENNReal (ofReal_add ofReal_mul ofReal_pow ofReal_le_ofReal ofReal_ne_top ofReal_lt_top ofReal_pos ofReal_one
  ofReal_natCast ofReal_tsum_of_nonneg ofReal_ofNat ofReal_rpow_of_nonneg ofReal_sum_of_nonneg ofReal_inv_of_pos
  ofReal_toReal mul_lt_top add_lt_top sum_le_tsum tsum_eq_iSup_sum tsum_eq_iSup_nat tsum_sigma' rpow_le_rpow rpow_mul
  rpow_one rpow_two)
local notation "twopi" => ENNReal.ofReal (2 * Real.pi)
local notation "ofR" => ENNReal.ofReal
local notation "aF" => angularFourier
local notation "mL" => modulusLayer
local notation "wS" => windowedScattering
local notation "cL" => ContinuousLinearMap.lsmul ℂ ℂ
local notation "mlL" => mul_le_mul_of_nonneg_left
local notation "mlR" => mul_le_mul_of_nonneg_right
local notation "eTAdd" => ENNReal.tsum_add
local notation "eTMulL" => ENNReal.tsum_mul_left
local notation "eTLe" => ENNReal.tsum_le_tsum
local notation "eTComm" => ENNReal.tsum_comm
local notation "P[" ψ "," J "]" => propagator (fun j : Sc J => modulusLayer ψ j)

/-! ## Section 1: Decay Integrability, Schur's Test, Young's Inequality, & L² Plancherel -/
private theorem enSq (z : ℂ) : ‖z‖ₑ ^ 2 = ofR (‖z‖ ^ 2) := by
  rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg _), ← ofReal_pow (norm_nonneg _)]
private theorem rHSq (x : ℝ≥0∞) : (x ^ q2) ^ r2 = x := by rw [← rpow_mul, show q2 * 2 = 1 by norm_num, rpow_one]
private theorem rSqH (x : ℝ≥0∞) : (x ^ r2) ^ q2 = x := by rw [← rpow_mul, show r2 * (1 / 2) = 1 by norm_num, rpow_one]
private theorem tp0 : twopi ≠ 0 := (ofReal_pos.mpr (by positivity)).ne'
private theorem lintegral_enorm_sq_lt_top {f : ℝ → ℂ} (hf : MemLp f 2 volume) : ∫⁻ x, ‖f x‖ₑ ^ 2 < ∞ := by
  have hlt := hf.eLpNorm_lt_top; rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable] at hlt; simp only [ENNReal.toReal_ofNat, rpow_two] at hlt; simpa only [rHSq] using
    ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlt.ne
private theorem memL2OfLt {f : ℝ → ℂ} (hm : AEStronglyMeasurable f vol) (hlt : E2 f < ∞) : MemLp f 2 vol := by
  rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]; simp only [ENNReal.toReal_ofNat,
    rpow_two, one_div]; exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
private theorem cAF {g : ℝ → ℂ} (hg : Integrable g vol) : Continuous (aF g) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg).comp
    (continuous_id.div_const _)
/-- Integrability of `(1 + |x|) ^ (-p)` on `ℝ` for every exponent `p > 1`. -/
theorem integrable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) : Integrable (fun x : ℝ => (1 + |x|) ^ (-p)) volume := by
  have hpos : IntegrableOn (fun x : ℝ => (1 + x) ^ (-p)) (Ioi 0) vol := by
    have hmp := (measurePreserving_add_right (vol : Measure ℝ) 1).integrableOn_comp_preimage
      (measurableEmbedding_addRight 1) (f := fun y : ℝ => y ^ (-p)) (s := Ioi 1); rw [show (fun x : ℝ => x + 1) ⁻¹' Ioi
      1 = Ioi 0 by ext x; simp] at hmp; exact (hmp.mpr (integrableOn_Ioi_rpow_of_lt (by
        linarith) zero_lt_one)).congr_fun (fun x _ => by simp [add_comm]) measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-p)) (Iic 0) vol := by
    have hmp := (measurePreserving_neg (vol : Measure ℝ)).integrableOn_comp_preimage measurableEmbedding_neg (f :=
      fun x : ℝ => (1 + x) ^ (-p)) (s := Ioi 0); rw [show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio
      0 by ext x; simp] at hmp; rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq],
      integrableOn_union]; exact ⟨(hmp.mpr hpos).congr_fun (fun x (hx : x < 0) => by simp [abs_of_neg hx])
      measurableSet_Iio, by
        rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton _)]; exact integrable_zero_measure⟩
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]; exact ⟨hIic, hpos.congr_fun
    (fun x hx => by simp [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi⟩
/-- Integrability of `(1 + |x|)⁻¹ ^ n` for any `n ≥ 2`. -/
theorem integrable_inv_one_add_abs_pow {n : ℕ} (hn : 2 ≤ n) : Integrable (fun x : ℝ => ((1 + |x|) ^ n)⁻¹) volume :=
    (integrable_one_add_abs_rpow_neg (p := n) (by exact_mod_cast (by omega : 1 < n))).congr (ae_of_all _
    fun x => by dsimp only; rw [rpow_neg (by positivity), rpow_natCast])
/-- Pointwise comparison `1 + |x| ≤ (1 + |x|)^3` and boundedness of `|x|^α / (1 + |x|)^3`. -/
theorem abs_rpow_div_one_add_abs_cube_le {α : ℝ} (hα0 : 0 ≤ α) (_hα : α ≤ 2) (x : ℝ) :
    |x| ^ α / (1 + |x|) ^ 3 ≤ (1 + |x|) ^ (-(3 - α)) := by
  have hpos : 0 < 1 + |x| := by { positivity }; rw [rpow_neg hpos.le, ← one_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  calc |x| ^ α * (1 + |x|) ^ (3 - α) ≤ (1 + |x|) ^ α * (1 + |x|) ^ (3 - α) := mlR (Real.rpow_le_rpow (abs_nonneg x)
        (by linarith) hα0) (by positivity)
    _ = (1 + |x|) ^ (α + (3 - α)) := (rpow_add hpos _ _).symm
    _ = (1 + |x|) ^ (3 : ℝ) := by ring_nf
    _ = (1 + |x|) ^ 3 := rpow_natCast _ 3
/-- From a polynomial decay bound `‖f x‖ ≤ C / (1 + |x|)^3`, `f` is integrable and in `L²(ℝ)`. -/
theorem integrable_of_bound_one_add_abs_cube {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume) {C : ℝ} (hf : ∀ x, ‖f x‖
    ≤ C / (1 + |x|) ^ 3) : Integrable f volume := ((integrable_inv_one_add_abs_pow (n := 3) (by norm_num)).const_mul
    (max C 0)).mono' hm (ae_of_all _ fun x => (hf x).trans <| by rw [div_eq_mul_inv]; exact mlR (le_max_left C 0) (by
      positivity))
/-- From `‖f x‖ ≤ C / (1 + |x|)^3`, `f` is in `L²(ℝ)`. -/
theorem memLp_two_of_bound_one_add_abs_cube {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤
    C / (1 + |x|) ^ 3) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hm).mpr (((integrable_inv_one_add_abs_pow (n := 6) (by norm_num)).const_mul
    ((max C 0) ^ 2)).mono' (hm.norm.pow 2) (ae_of_all _ fun x => ?_)); rw [norm_of_nonneg (sq_nonneg _)]; exact (pLe2
    (nN _) ((hf x).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))) 2).trans_eq
    (by rw [div_pow, ← pow_mul, div_eq_mul_inv])
/-- From `‖f x‖ ≤ C / (1 + |x|)^3`, `x ↦ |x| ^ α * ‖f x‖` is integrable for `0 ≤ α < 2`. -/
theorem integrable_abs_rpow_mul_of_bound_cube {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume) {C α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 2) (hf : ∀ x, ‖f x‖ ≤ C / (1 + |x|) ^ 3) : Integrable (fun x : ℝ => |x| ^ α * ‖f x‖) volume := by
  refine ((integrable_one_add_abs_rpow_neg (by linarith : 1 < 3 - α)).const_mul (max C 0)).mono'
    ((continuous_abs.rpow_const fun _ => Or.inr hα0).aestronglyMeasurable.mul hm.norm) (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  calc |x| ^ α * ‖f x‖ ≤ |x| ^ α * (max C 0 / (1 + |x|) ^ 3) := mlL ((hf x).trans (div_le_div_of_nonneg_right
        (le_max_left C 0) (by positivity))) (by positivity)
    _ = max C 0 * (|x| ^ α / (1 + |x|) ^ 3) := by ring
    _ ≤ max C 0 * (1 + |x|) ^ (-(3 - α)) := mlL (abs_rpow_div_one_add_abs_cube_le hα0 hα.le x) (le_max_right C 0)
/-- Helper to extract `Integrable` and `MemLp 2` for `iteratedDeriv n ψ` and `iteratedDeriv n φ`
from `IsScatteringWavelet ψ φ`. -/
theorem IsScatteringWavelet.integrable_iteratedDeriv_left {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) {n : ℕ} (hn : n
    ≤ 2) : Integrable (iteratedDeriv n ψ) volume := by
  rcases hψ with ⟨_, _, hCψ, _, ⟨C, hbd⟩, _⟩; exact integrable_of_bound_one_add_abs_cube (hCψ.continuous_iteratedDeriv
    n (by exact_mod_cast hn)).aestronglyMeasurable fun x => (hbd n hn x).1
/-- Right-hand (`φ`) derivative integrability from `IsScatteringWavelet`. -/
theorem IsScatteringWavelet.integrable_iteratedDeriv_right {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) {n : ℕ} (hn : n
    ≤ 2) : Integrable (iteratedDeriv n φ) volume := by
  rcases hψ with ⟨_, _, _, hCφ, ⟨C, hbd⟩, _⟩; exact integrable_of_bound_one_add_abs_cube (hCφ.continuous_iteratedDeriv
    n (by exact_mod_cast hn)).aestronglyMeasurable fun x => (hbd n hn x).2
private theorem IsScatteringWavelet.integrable_left {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : Integrable ψ
    vol := by simpa only [iteratedDeriv_zero] using hψ.integrable_iteratedDeriv_left (n := 0) (by omega)
private theorem IsScatteringWavelet.integrable_right {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : Integrable φ
    vol := by simpa only [iteratedDeriv_zero] using hψ.integrable_iteratedDeriv_right (n := 0) (by omega)
/-- `ψ` is in `L¹(ℝ)` and `L²(ℝ)` under `IsScatteringWavelet`. -/
theorem IsScatteringWavelet.memLp_two_left {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : MemLp ψ 2 volume := by
  rcases hψ with ⟨_, _, hCψ, _, ⟨C, hbd⟩, _⟩; exact memLp_two_of_bound_one_add_abs_cube
    hCψ.continuous.aestronglyMeasurable fun x => by simpa using (hbd 0 (by omega) x).1
/-- `φ` is in `L²(ℝ)` under `IsScatteringWavelet`. -/
theorem IsScatteringWavelet.memLp_two_right {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : MemLp φ 2 volume := by
  rcases hψ with ⟨_, _, _, hCφ, ⟨C, hbd⟩, _⟩; exact memLp_two_of_bound_one_add_abs_cube
    hCφ.continuous.aestronglyMeasurable fun x => by simpa using (hbd 0 (by omega) x).2
/-- **Schur's Test on `ℝ` (in `ℝ≥0∞`):**
If `K : ℝ → ℝ → ℂ` is jointly `AEStronglyMeasurable` with row `L¹` bound `≤ A` a.e. and
column `L¹` bound `≤ B` a.e., then `h ↦ ∫ v, K x v * h v` satisfies
`∫⁻ x, ‖∫ v, K x v * h v‖ₑ ^ 2 ≤ A * B * ∫⁻ v, ‖h v‖ₑ ^ 2` and preserves `MemLp · 2`
when `A, B < ∞`. -/
theorem schur_lintegral_sq_le {K : ℝ → ℝ → ℂ} (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)) {A
    B : ℝ≥0∞} (hrow : ∀ᵐ x ∂volume, ∫⁻ v, ‖K x v‖ₑ ≤ A) (hcol : ∀ᵐ v ∂volume, ∫⁻ x, ‖K x v‖ₑ ≤ B) {h : ℝ → ℂ} (hh :
    AEStronglyMeasurable h volume) : ∫⁻ x, (∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ) ^ 2 ≤ A * B * ∫⁻ v, ‖h v‖ₑ ^ 2 := by
  have hpt : ∀ᵐ x ∂vol, (∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ) ^ 2 ≤ A * ∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ ^ 2 := by
    filter_upwards [hrow, hK.prodMk_left] with x hx hKx; have hm1 : AEMeasurable (fun v => ‖K x v‖ₑ ^ q2) vol :=
      hKx.enorm.pow_const _; have hsq := rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq vol
      Real.HolderConjugate.two_two hm1 (hm1.mul hh.enorm)) (by norm_num : (0 : ℝ) ≤ 2); rw [ENNReal.mul_rpow_of_nonneg
      _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hsq; simp_rw [rHSq] at hsq
    have hlhs : ∀ v, ‖K x v‖ₑ * ‖h v‖ₑ = ‖K x v‖ₑ ^ q2 * (‖K x v‖ₑ ^ q2 * ‖h v‖ₑ) := fun v => by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), show q2 + 1 / 2 = 1 by norm_num,
        rpow_one]
    have hrhs : ∀ v, (‖K x v‖ₑ ^ q2 * ‖h v‖ₑ) ^ r2 = ‖K x v‖ₑ * ‖h v‖ₑ ^ 2 := fun v => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rHSq, rpow_two]
    calc (∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ) ^ 2 = (∫⁻ v, ‖K x v‖ₑ ^ q2 * (‖K x v‖ₑ ^ q2 * ‖h v‖ₑ)) ^ r2 := by
          simp_rw [← hlhs, rpow_two]
      _ ≤ (∫⁻ v, ‖K x v‖ₑ) * ∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ ^ 2 := by simpa only [Pi.mul_apply, hrhs] using hsq
      _ ≤ A * ∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ ^ 2 := by gcongr
  have hprod : AEMeasurable (fun p : ℝ × ℝ => ‖K p.1 p.2‖ₑ * ‖h p.2‖ₑ ^ 2) (volume.prod vol) := hK.enorm.mul
    ((hh.enorm.pow_const 2).comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
  calc ∫⁻ x, (∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ) ^ 2 ≤ ∫⁻ x, A * ∫⁻ v, ‖K x v‖ₑ * ‖h v‖ₑ ^ 2 := lintegral_mono_ae hpt
    _ = A * ∫⁻ v, ∫⁻ x, ‖K x v‖ₑ * ‖h v‖ₑ ^ 2 := by
        rw [lintegral_const_mul'' A hprod.lintegral_prod_right', lintegral_lintegral_swap hprod]
    _ ≤ A * ∫⁻ v, B * ‖h v‖ₑ ^ 2 := mlL (lintegral_mono_ae (by
        filter_upwards [hcol, hK.prodMk_right] with v hv hKv; have hKv' : AEMeasurable (fun x => ‖K x v‖ₑ) vol :=
          hKv.enorm
        rw [lintegral_mul_const'' _ hKv']; exact mlR hv bot_le)) bot_le
    _ = A * B * ∫⁻ v, ‖h v‖ₑ ^ 2 := by rw [lintegral_const_mul'' B (hh.enorm.pow_const 2), mul_assoc]
/-- Schur integral operator preserves `MemLp · 2 volume` and satisfies the `L²` energy bound
whenever `A, B < ∞`. -/
theorem schur_memLp_two_and_lintegral_le {K : ℝ → ℝ → ℂ} (hK : AEStronglyMeasurable (Function.uncurry K)
    (volume.prod volume)) {A B : ℝ≥0∞} (hA : A ≠ ∞) (hB : B ≠ ∞) (hrow : ∀ᵐ x ∂volume, ∫⁻ v, ‖K x v‖ₑ ≤ A) (hcol : ∀ᵐ v
    ∂volume, ∫⁻ x, ‖K x v‖ₑ ≤ B) {h : ℝ → ℂ} (hh : MemLp h 2 volume) : MemLp (fun x => ∫ v, K x v * h v) 2 volume ∧ ∫⁻
    x, ‖∫ v, K x v * h v‖ₑ ^ 2 ≤ A * B * ∫⁻ v, ‖h v‖ₑ ^ 2 := by
  have hle : ∫⁻ x, ‖∫ v, K x v * h v‖ₑ ^ 2 ≤ A * B * ∫⁻ v, ‖h v‖ₑ ^ 2 := (lintegral_mono fun x => pow_le_pow_left'
    ((enorm_integral_le_lintegral_enorm _).trans_eq (by congr 1; ext v; exact enorm_mul _ _)) 2).trans
    (schur_lintegral_sq_le hK hrow hcol hh.aestronglyMeasurable); exact ⟨memL2OfLt ((hK.mul
    (hh.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)).integral_prod_right')
    (hle.trans_lt (mul_lt_top (mul_lt_top hA.lt_top hB.lt_top) (lintegral_enorm_sq_lt_top hh))), hle⟩
private theorem convSchur {k : ℝ → ℂ} (hk : Integrable k vol) : AEStronglyMeasurable (Function.uncurry fun x v : ℝ => k
    (x - v)) (volume.prod vol) ∧ (∀ᵐ x ∂vol, ∫⁻ v, ‖k (x - v)‖ₑ ≤ ∫⁻ y, ‖k y‖ₑ) ∧ (∀ᵐ v ∂vol, ∫⁻ x, ‖k (x - v)‖ₑ ≤ ∫⁻
    y, ‖k y‖ₑ) :=
  ⟨hk.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant vol vol),
    ae_of_all _ fun x => ((Measure.measurePreserving_sub_left vol x).lintegral_comp_emb (MeasurableEquiv.subLeft
    x).measurableEmbedding (fun y => ‖k y‖ₑ)).le, ae_of_all _ fun v => by
     rw [show (fun x : ℝ => ‖k (x - v)‖ₑ) = fun x => ‖k (x + (-v))‖ₑ by ext x; simp [sub_eq_add_neg],
       (measurePreserving_add_right vol (-v)).lintegral_comp_emb (MeasurableEquiv.addRight (-v)).measurableEmbedding
       (fun y => ‖k y‖ₑ)]⟩
/-- **Young's convolution inequality (`L² ⋆ L¹ → L²`):** for `h ∈ L²(ℝ)` and `k ∈ L¹(ℝ)`, the
convolution `h ⋆ k` belongs to `L²(ℝ)` with `∫⁻ ‖h ⋆ k‖ₑ² ≤ (∫⁻ ‖k‖ₑ)² * ∫⁻ ‖h‖ₑ²`. -/
theorem young_memLp_two_and_lintegral_le {h k : ℝ → ℂ} (hh : MemLp h 2 volume) (hk : Integrable k volume) : MemLp
    (convolution h k (ContinuousLinearMap.lsmul ℂ ℂ) volume) 2 volume ∧ ∫⁻ x, ‖convolution h k
    (ContinuousLinearMap.lsmul ℂ ℂ) volume x‖ₑ ^ 2 ≤ (∫⁻ y, ‖k y‖ₑ) ^ 2 * ∫⁻ v, ‖h v‖ₑ ^ 2 := by
  obtain ⟨hK, hrow, hcol⟩ := convSchur hk; have hsch := schur_memLp_two_and_lintegral_le hK hk.hasFiniteIntegral.ne
    hk.hasFiniteIntegral.ne hrow hcol hh
  have hc : ∀ x, ∫ v, k (x - v) * h v = cv h k x := fun x => by
    simp only [cv, convolution_def, lsmul_apply, smul_eq_mul, mul_comm]
  exact ⟨by simpa only [← funext hc] using hsch.1, by simpa only [← hc, ← sq] using hsch.2⟩
local notation "yL2" => young_memLp_two_and_lintegral_le
/-- Scaling `∫⁻ x, g (a * x) = (ENNReal.ofReal |a|)⁻¹ * ∫⁻ y, g y` for `a ≠ 0`. -/
theorem lintegral_comp_mul_left_real (g : ℝ → ℝ≥0∞) {a : ℝ} (ha : a ≠ 0) : (∫⁻ x : ℝ, g (a * x)) = (ENNReal.ofReal
    |a|)⁻¹ * ∫⁻ y : ℝ, g y := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 a ha)).toMeasurableEquiv
  calc ∫⁻ x : ℝ, g (a * x) = ∫⁻ y : ℝ, g y ∂Measure.map e vol := (lintegral_map_equiv g e).symm
    _ = ofR |a⁻¹| * ∫⁻ y : ℝ, g y := by
        change ∫⁻ y, g y ∂Measure.map (fun x : ℝ => a • x) vol = _; rw [Measure.map_addHaar_smul volume ha,
          lintegral_smul_measure]; simp [Module.finrank_self]
    _ = (ofR |a|)⁻¹ * ∫⁻ y : ℝ, g y := by rw [abs_inv, ofReal_inv_of_pos (abs_pos.mpr ha)]
/-- Scaling `∫⁻ x, g (x / a) = ENNReal.ofReal |a| * ∫⁻ y, g y` for `a ≠ 0`. -/
theorem lintegral_comp_div_real (g : ℝ → ℝ≥0∞) {a : ℝ} (ha : a ≠ 0) : (∫⁻ x : ℝ, g (x / a)) = ENNReal.ofReal |a| * ∫⁻ y
    : ℝ, g y := by
  rw [show (fun x : ℝ => g (x / a)) = fun x => g (a⁻¹ * x) by ext x; rw [div_eq_mul_inv, mul_comm],
    lintegral_comp_mul_left_real g (inv_ne_zero ha), abs_inv, ofReal_inv_of_pos (abs_pos.mpr ha), inv_inv]
private theorem enorm_ofReal_coe {r : ℝ} (hr : 0 ≤ r) : ‖((r : ℝ) : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← enorm_norm, norm_real, norm_of_nonneg hr, Real.enorm_of_nonneg hr]
private theorem complex_two_zpow_eq_ofReal (j : ℤ) : ((2 : ℂ) ^ j) = (((2 : ℝ) ^ j : ℝ) : ℂ) := by
  rw [Complex.ofReal_zpow]; norm_num
/-- `L¹` norm invariance of `dilate f j`. -/
theorem lintegral_enorm_dilate (f : ℝ → ℂ) (j : ℤ) : ∫⁻ x, ‖dilate f j x‖ₑ = ∫⁻ x, ‖f x‖ₑ := by
  have h2p : (0 : ℝ) < r2 ^ j := by { positivity }; simp_rw [dilate, enorm_mul, complex_two_zpow_eq_ofReal,
    enorm_ofReal_coe h2p.le]; rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_comp_mul_left_real (fun x => ‖f
    x‖ₑ) h2p.ne', abs_of_pos h2p, ← mul_assoc, ENNReal.mul_inv_cancel (ofReal_pos.mpr h2p).ne' ofReal_ne_top, one_mul]
/-- `fun x : ℝ => a * x` is quasi-measure-preserving for `a ≠ 0`. -/
theorem quasiMeasurePreserving_mul_left {a : ℝ} (ha : a ≠ 0) : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x)
    volume volume :=
  ⟨measurable_const.mul measurable_id, Measure.AbsolutelyContinuous.mk fun s _ hvs => by
    have hmap : Measure.map (fun x : ℝ => a * x) vol = ofR |a⁻¹| • vol := by
      simpa [smul_eq_mul, Module.finrank_self] using Measure.map_addHaar_smul (vol : Measure ℝ) ha
    rw [hmap, Measure.smul_apply, hvs, smul_zero]⟩
/-- `fun x : ℝ => x / a` is quasi-measure-preserving for `a ≠ 0`. -/
theorem quasiMeasurePreserving_div_real {a : ℝ} (ha : a ≠ 0) : Measure.QuasiMeasurePreserving (fun x : ℝ => x / a)
    volume volume := by simpa only [div_eq_mul_inv, mul_comm] using quasiMeasurePreserving_mul_left (inv_ne_zero ha)
local notation "qmpD" => quasiMeasurePreserving_div_real
/-- Integrability of `dilate f j`. -/
theorem integrable_dilate {f : ℝ → ℂ} (hf : Integrable f volume) (j : ℤ) : Integrable (dilate f j) volume :=
    (hf.comp_mul_left' (by positivity : (2 : ℝ) ^ j ≠ 0)).const_mul ((2 : ℂ) ^ j)
/-- `L²` membership of `dilate f j`. -/
theorem memLp_two_dilate {f : ℝ → ℂ} (hf : MemLp f 2 volume) (j : ℤ) : MemLp (dilate f j) 2 volume := by
  have h2p : (0 : ℝ) < r2 ^ j := by { positivity }; refine memL2OfLt
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_left h2p.ne')).const_mul _) ?_
  have hn : ∀ x, ‖dilate f j x‖ₑ ^ 2 = ofR ((r2 ^ j) ^ 2) * ‖f (r2 ^ j * x)‖ₑ ^ 2 := fun x => by
    rw [dilate, enorm_mul, complex_two_zpow_eq_ofReal, enorm_ofReal_coe h2p.le, mul_pow, ← ofReal_pow h2p.le]
  simp_rw [E2, hn]; rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_comp_mul_left_real (fun x => ‖f x‖ₑ ^ 2)
    h2p.ne']; exact mul_lt_top ofReal_lt_top (mul_lt_top (ENNReal.inv_lt_top.mpr (ofReal_pos.mpr (abs_pos.mpr
    h2p.ne'))) (lintegral_enorm_sq_lt_top hf))
/-- Fourier transform identity `angularFourier (dilate f j) ω = angularFourier f (2^{-j} ω)`. -/
theorem angularFourier_dilate {f : ℝ → ℂ} (_hf : Integrable f volume) (j : ℤ) (ω : ℝ) : angularFourier (dilate f j) ω =
    angularFourier f ((2 : ℝ) ^ (-j) * ω) := by
  have h2 : r2 ^ j ≠ 0 := by { positivity }; simp only [angularFourier, fReal, dilate, smul_eq_mul]; let G : ℝ → ℂ :=
    fun y => Complex.exp (↑(-2 * π * y * ((r2 ^ (-j) * ω) / (2 * π))) * Complex.I) * f y
  calc _ = (2 : ℂ) ^ j * ∫ v : ℝ, G (r2 ^ j * v) := by
        rw [← integral_const_mul]; congr 1; ext v; dsimp only [G]
        rw [show -2 * π * v * (ω / (2 * π)) = -2 * π * (r2 ^ j * v) * ((r2 ^ (-j) * ω) / (2 * π)) by
            rw [zpow_neg]; field_simp [h2, pi_ne_zero]]; ring
    _ = (2 : ℂ) ^ j * ((r2 ^ j)⁻¹ • ∫ y : ℝ, G y) := by
        rw [Measure.integral_comp_mul_left G (r2 ^ j), abs_inv, abs_of_pos (by positivity)]
    _ = ∫ y : ℝ, G y := by
        rw [Complex.real_smul, ← mul_assoc, complex_two_zpow_eq_ofReal, ← Complex.ofReal_mul, mul_inv_cancel₀ h2,
          Complex.ofReal_one, one_mul]
/-- `lowPass φ J` is `dilate φ (-J)`. -/
theorem lowPass_eq_dilate (φ : ℝ → ℂ) (J : ℤ) : lowPass φ J = dilate φ (-J) := rfl
/-- Fourier transform of `lowPass φ J`: `angularFourier (lowPass φ J) ω = angularFourier φ (2^J ω)`. -/
theorem angularFourier_lowPass {φ : ℝ → ℂ} (hφ : Integrable φ volume) (J : ℤ) (ω : ℝ) : angularFourier (lowPass φ J) ω
    = angularFourier φ ((2 : ℝ) ^ J * ω) := by simpa [lowPass_eq_dilate] using angularFourier_dilate hφ (-J) ω
/-- `IsScatteringWavelet` implies `dilate ψ j ∈ L¹`. -/
theorem IsScatteringWavelet.integrable_dilate_left {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (j : ℤ) : Integrable
    (dilate ψ j) volume := integrable_dilate hψ.integrable_left j
/-- `IsScatteringWavelet` implies `dilate ψ j ∈ L²`. -/
theorem IsScatteringWavelet.memLp_two_dilate_left {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (j : ℤ) : MemLp (dilate
    ψ j) 2 volume := memLp_two_dilate hψ.memLp_two_left j
/-- `IsScatteringWavelet` implies `lowPass φ J ∈ L¹`. -/
theorem IsScatteringWavelet.integrable_lowPass_right {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) : Integrable
    (lowPass φ J) volume := integrable_dilate hψ.integrable_right (-J)
/-- `IsScatteringWavelet` implies `lowPass φ J ∈ L²`. -/
theorem IsScatteringWavelet.memLp_two_lowPass_right {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) : MemLp
    (lowPass φ J) 2 volume := memLp_two_dilate hψ.memLp_two_right (-J)
/-- For `f ∈ L¹(ℝ) ∩ L²(ℝ)`, the `L²` Fourier transform `𝓕 (hf2.toLp f)` agrees a.e. with
the classical integrable Fourier transform `𝓕 f`. -/
theorem coeFn_fourier_toLp_ae_eq {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) : ((𝓕 (hf2.toLp f) :
    Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    hf1).locallyIntegrable fun g hg_s hg_c => ?_
  let gc : 𝓢(ℝ, ℂ) := (hg_c.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_s); have hs : ∀ (ξ : ℝ) (z
    : ℂ), (gc ξ : ℂ) * z = g ξ • z := fun ξ z => by simp [gc, Complex.real_smul]
  calc ∫ ξ : ℝ, g ξ • ((𝓕 (hf2.toLp f) : L2) : ℝ → ℂ) ξ = (Lp.toTemperedDistribution (𝓕 (hf2.toLp f)))
        gc := by simp_rw [← hs]; simp [smul_eq_mul]
    _ = ∫ x : ℝ, (𝓕 gc x) • (hf2.toLp f : ℝ → ℂ) x := by
        rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    _ = ∫ x : ℝ, (𝓕 (gc : ℝ → ℂ) x) • f x := integral_congr_ae (hf2.coeFn_toLp.mono fun x
        hx => by dsimp only; rw [hx, SchwartzMap.fourier_coe])
    _ = ∫ ξ : ℝ, (gc ξ) • 𝓕 f ξ := by
        have hsw := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := vol) (ν := vol)
          Real.continuous_fourierChar continuous_inner hf1 (gc.integrable (μ := vol))).symm
        rw [show VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip (gc : ℝ → ℂ) = 𝓕 (gc : ℝ → ℂ) by
          ext x; simp only [Real.fourier_eq, VectorFourier.fourierIntegral]; congr 1; ext v
          change 𝐞 (-⟪x, v⟫_ℝ) • gc v = 𝐞 (-⟪v, x⟫_ℝ) • gc v; rw [real_inner_comm]] at hsw
        simp only [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul] at hsw ⊢
        calc _ = ∫ x, f x * ∫ v, 𝐞 (-⟪v, x⟫_ℝ) • gc v := by congr 1; ext _; exact mul_comm _ _
          _ = ∫ ξ, (∫ v, 𝐞 (-((innerₗ ℝ) v) ξ) • f v) * gc ξ := hsw
          _ = _ := by congr 1; ext _; exact mul_comm _ _
    _ = ∫ ξ : ℝ, g ξ • 𝓕 f ξ := by simp_rw [smul_eq_mul, hs]
private theorem lintegral_enorm_sq_eq_ofReal_norm_sq (F : Lp ℂ 2 volume) : ∫⁻ x, ‖(F : ℝ → ℂ) x‖ₑ ^ 2 = (ENNReal.ofReal
    ‖F‖) ^ 2 := by
  rw [Lp.norm_def, ofReal_toReal (Lp.memLp F).eLpNorm_ne_top, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
    (by norm_num) (Lp.memLp F).aestronglyMeasurable]; simp only [ENNReal.toReal_ofNat, ← rpow_two]; exact (rHSq _).symm
/-- Angular-frequency `L²` Fourier transform of `h ∈ L²(ℝ)`, normalized identically to
`angularFourier`: `(angularFourierL2 h hh) ω = (𝓕 (hh.toLp h)) (ω / (2π))`. -/
def angularFourierL2 (h : ℝ → ℂ) (hh : MemLp h 2 volume) : ℝ → ℂ := fun ω => ((𝓕 (hh.toLp h) : Lp ℂ 2 vol) : ℝ → ℂ) (ω
    / (2 * π))
local notation "aF2" => angularFourierL2
/-- Plancherel theorem in angular frequency:
`ENNReal.ofReal (2π) * ∫⁻ x, ‖h x‖ₑ ^ 2 = ∫⁻ ω, ‖angularFourierL2 h hh ω‖ₑ ^ 2`. -/
theorem two_pi_mul_lintegral_eq_angularFourierL2 {h : ℝ → ℂ} (hh : MemLp h 2 volume) : ENNReal.ofReal (2 * Real.pi) *
    ∫⁻ x, ‖h x‖ₑ ^ 2 = ∫⁻ ω, ‖angularFourierL2 h hh ω‖ₑ ^ 2 := by
  have hpl : ∫⁻ ξ, ‖((𝓕 (hh.toLp h) : L2) : ℝ → ℂ) ξ‖ₑ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 := by
    rw [lintegral_enorm_sq_eq_ofReal_norm_sq, Lp.norm_fourier_eq, ← lintegral_enorm_sq_eq_ofReal_norm_sq]
    exact lintegral_congr_ae (hh.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
  dsimp only [angularFourierL2]; rw [← hpl, lintegral_comp_div_real (fun ξ => ‖((𝓕 (hh.toLp h) : L2) : ℝ → ℂ) ξ‖ₑ ^ 2)
    (by positivity), abs_of_pos (by positivity)]
/-- For `h ∈ L¹ ∩ L²`, `angularFourierL2 h hh` agrees a.e. with `angularFourier h`. -/
theorem angularFourierL2_ae_eq_angularFourier {h : ℝ → ℂ} (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    angularFourierL2 h hh2 =ᵐ[volume] angularFourier h := (qmpD (by positivity : 2 * π ≠ 0)).ae_eq_comp
    (coeFn_fourier_toLp_ae_eq hh1 hh2)
/-- `AEStronglyMeasurable` for `angularFourierL2 h hh`. -/
theorem aestronglyMeasurable_angularFourierL2 {h : ℝ → ℂ} (hh : MemLp h 2 volume) : AEStronglyMeasurable
    (angularFourierL2 h hh) volume := (Lp.memLp (𝓕 (hh.toLp h))).aestronglyMeasurable.comp_quasiMeasurePreserving (qmpD
    (by positivity : 2 * π ≠ 0))
local notation "amAF2" => aestronglyMeasurable_angularFourierL2
private def conjSLM : ℂ →SL[starRingEnd ℂ] ℂ where
  toLinearMap := { toFun := starC, map_add' := map_add _, map_smul' := fun _ _ => by simp }
  cont := continuous_star
private def negLp : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := compMeasurePreserving (fun x : ℝ =>
    -x) (measurePreserving_neg (vol : Measure ℝ))
private def conjLp : L2 → L2 := conjSLM.compLp
private theorem fConjEq (F : L2) : 𝓕 (conjLp F) = conjLp (negLp (𝓕 F)) := by
  have hcC : Continuous conjLp := (conjSLM.lipschitzWith.lipschitzWith_compLp (map_zero _)).continuous
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) F
    (isClosed_eq ((fourierTransformₗᵢ ℝ ℂ).continuous.comp hcC) (hcC.comp ((Lp.isometry_compMeasurePreserving
    (measurePreserving_neg vol)).continuous.comp (fourierTransformₗᵢ ℝ ℂ).continuous))) fun s => ?_
  change 𝓕 (conjLp (s.toLp 2)) = conjLp (negLp (𝓕 (s.toLp 2))); have hs_lp : s.toLp 2 vol = (s.memLp 2).toLp (s : ℝ →
    ℂ) := Lp.ext (by filter_upwards [s.coeFn_toLp 2 volume, (s.memLp 2).coeFn_toLp] with _ h1 h2; rw [h1, h2])
  rw [hs_lp]; let sc : ℝ → ℂ := fun x => starC (s x)
  have hsc1 : Integrable sc vol := s.integrable.norm.mono' (continuous_star.comp s.continuous).aestronglyMeasurable
    (ae_of_all _ fun _ => by simp [sc]); have hsc2 : MemLp sc 2 vol := conjSLM.comp_memLp' (s.memLp 2)
  have hcl : conjLp ((s.memLp 2).toLp (s : ℝ → ℂ)) = hsc2.toLp sc := Lp.ext (by
    filter_upwards [conjSLM.coeFn_compLp' ((s.memLp 2).toLp (s : ℝ → ℂ)), hsc2.coeFn_toLp, (s.memLp
      2).coeFn_toLp] with _ h1 h2 h3; dsimp only [conjLp]; rw [h1, h2, h3]; rfl)
  have hrhs_pt : ∀ ξ : ℝ, 𝓕 sc ξ = starC (𝓕 (s : ℝ → ℂ) (-ξ)) := fun ξ => by
    simp only [fReal, sc, smul_eq_mul]; rw [← integral_conj]; congr 1; ext x; simp only [map_mul, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring
  have hrhs : ((conjLp (negLp (𝓕 ((s.memLp 2).toLp (s : ℝ → ℂ)))) : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => starC (𝓕
    (s : ℝ → ℂ) (-ξ)) := by
    filter_upwards [conjSLM.coeFn_compLp' (negLp (𝓕 ((s.memLp 2).toLp (s : ℝ → ℂ)))), coeFn_compMeasurePreserving
      (𝓕 ((s.memLp 2).toLp (s : ℝ → ℂ))) (measurePreserving_neg vol), (measurePreserving_neg
      vol).quasiMeasurePreserving.ae_eq_comp (coeFn_fourier_toLp_ae_eq s.integrable (s.memLp 2))] with _ h1 h2 h3
    dsimp only [conjLp, negLp] at h1 h2 ⊢; rw [h1, h2]; exact congr_arg (starC) h3
  apply Lp.ext; rw [hcl]; filter_upwards [coeFn_fourier_toLp_ae_eq hsc1 hsc2, hrhs] with _ h1 h2; rw [h1, h2, hrhs_pt]
private theorem fRealAe {h : ℝ → ℂ} (hh : MemLp h 2 vol) (hreal : ∀ x, (h x).im = 0) : ((𝓕 (hh.toLp h) : L2) : ℝ → ℂ)
    =ᵐ[volume] fun ξ => starC (((𝓕 (hh.toLp h) : L2) : ℝ → ℂ) (-ξ)) := by
  have hc : conjLp (hh.toLp h) = hh.toLp h := Lp.ext (by
    filter_upwards [conjSLM.coeFn_compLp' (hh.toLp h), hh.coeFn_toLp] with x h1 h2; dsimp only [conjLp]; rw [h1, h2]
    exact Complex.ext (by simp [conjSLM]) (by simp [conjSLM, hreal x]))
  filter_upwards [Lp.ext_iff.mp (by simpa [hc] using fConjEq (hh.toLp h)), conjSLM.coeFn_compLp' (negLp (𝓕 (hh.toLp
    h))), coeFn_compMeasurePreserving (𝓕 (hh.toLp h)) (measurePreserving_neg volume)] with _ h1 h2 h3
  dsimp only [conjLp, negLp] at h1 h2 h3; rw [h1, h2, h3]; rfl
/-- Real-valued `h ∈ L²(ℝ)` satisfies `angularFourierL2 h hh (-ω) = star (angularFourierL2 h hh ω)`
and `‖angularFourierL2 h hh (-ω)‖ = ‖angularFourierL2 h hh ω‖` almost everywhere. -/
theorem angularFourierL2_neg_ae_eq_conj {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hreal : ∀ x, (h x).im = 0) : (fun ω =>
    angularFourierL2 h hh (-ω)) =ᵐ[volume] fun ω => starRingEnd ℂ (angularFourierL2 h hh ω) := by
  filter_upwards [(measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp ((qmpD
    (by positivity : 2 * π ≠ 0)).ae_eq_comp (fRealAe hh hreal))] with ω hω; dsimp only [angularFourierL2,
    Function.comp_apply] at hω ⊢; simp only [neg_div, neg_neg] at hω ⊢; exact hω
/-- Real-valued `h ∈ L²(ℝ)` has even `L²` Fourier magnitude a.e. -/
theorem norm_angularFourierL2_neg_ae {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hreal : ∀ x, (h x).im = 0) : ∀ᵐ ω ∂volume,
    ‖angularFourierL2 h hh (-ω)‖ = ‖angularFourierL2 h hh ω‖ := (angularFourierL2_neg_ae_eq_conj hh hreal).mono fun _
    hω => by dsimp only at hω; rw [hω, norm_conj]
private theorem norm_fourier_le_integral_norm {k : ℝ → ℂ} (ξ : ℝ) : ‖𝓕 k ξ‖ ≤ ∫ y, ‖k y‖ := by
  rw [Real.fourier_eq]; exact (norm_integral_le_integral_norm _).trans_eq (by congr 1; ext y; simp [Circle.norm_smul])
private theorem convolution_ae_integrable {h k : ℝ → ℂ} (hh : MemLp h 2 volume) (hk : Integrable k volume) : ∀ᵐ x
    ∂volume, Integrable (fun v => h v * k (x - v)) volume := by
  obtain ⟨hK, hrow, hcol⟩ := convSchur hk; have hfin : ∫⁻ x, (∫⁻ v, ‖k (x - v)‖ₑ * ‖h v‖ₑ) ^ 2 ≠ ∞ :=
    ((schur_lintegral_sq_le hK hrow hcol hh.aestronglyMeasurable).trans_lt (mul_lt_top (mul_lt_top hk.hasFiniteIntegral
    hk.hasFiniteIntegral) (lintegral_enorm_sq_lt_top hh))).ne; filter_upwards [ae_lt_top' (((hK.enorm.mul
    (hh.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
    quasiMeasurePreserving_snd)).lintegral_prod_right').pow_const 2) hfin, hK.prodMk_left] with x hx hKx
  refine ⟨hh.aestronglyMeasurable.mul hKx, ?_⟩; have hIx : ∫⁻ v, ‖k (x - v)‖ₑ * ‖h v‖ₑ <
    ∞ := by by_contra hinf; simp [top_unique (le_of_not_gt hinf)] at hx
  simpa only [HasFiniteIntegral, enorm_mul, mul_comm] using hIx
private theorem normLeEnSq {F G : L2} {C : ℝ} (hC : 0 ≤ C) (hsq : E2 (F : ℝ → ℂ) ≤ ofR C ^ 2 * E2 (G : ℝ → ℂ)) : ‖F‖ ≤
    C * ‖G‖ := by
  rw [E2, E2, lintegral_enorm_sq_eq_ofReal_norm_sq, lintegral_enorm_sq_eq_ofReal_norm_sq, ← mul_pow, ← rpow_two,
    ← rpow_two] at hsq; have hle := (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq; rw [← ofReal_mul
    hC] at hle; exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (nN _))).mp hle
private theorem mMul {m : ℝ → ℂ} (hm : AEStronglyMeasurable m vol) {C : ℝ} (hbd : ∀ ξ, ‖m ξ‖ ≤ C) (G : L2) : MemLp (fun
    ξ => m ξ * (G : ℝ → ℂ) ξ) 2 vol := (Lp.memLp G).of_le_mul (hm.mul (Lp.memLp G).aestronglyMeasurable) (ae_of_all _
    fun ξ => by simpa only [norm_mul] using mlR (hbd ξ) (nN _))
private def mulCLM (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ ξ, ‖m ξ‖ ≤ C) : L2
    →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun G => (mMul hm hbd G).toLp _
      map_add' := fun G₁ G₂ => Lp.ext (by
        filter_upwards [(mMul hm hbd (G₁ + G₂)).coeFn_toLp, coeFn_add G₁ G₂, coeFn_add ((mMul hm hbd G₁).toLp _)
          ((mMul hm hbd G₂).toLp _), (mMul hm hbd G₁).coeFn_toLp, (mMul hm hbd G₂).coeFn_toLp] with _ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5])
      map_smul' := fun c G => Lp.ext (by
        filter_upwards [(mMul hm hbd (c • G)).coeFn_toLp, coeFn_smul c G, coeFn_smul c ((mMul hm hbd G).toLp _),
          (mMul hm hbd G).coeFn_toLp] with _ h1 h2 h3 h4
        simp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, smul_eq_mul, mul_left_comm, h3, Pi.smul_apply,
          smul_eq_mul, h4]) }
    C fun G => by
      rw [LinearMap.coe_mk, AddHom.coe_mk]; refine normLeEnSq hC ?_; have hcongr : E2 ((mMul hm hbd G).toLp _ : ℝ → ℂ)
        = ∫⁻ ξ, ‖m ξ * (G : ℝ → ℂ) ξ‖ₑ ^ 2 := lintegral_congr_ae ((mMul hm hbd G).coeFn_toLp.mono fun _
        h => by dsimp only; rw [h]); rw [hcongr]
      refine (lintegral_mono fun ξ => by
        rw [enorm_mul, mul_pow]; exact mlR (pow_le_pow_left'
          (by rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg _)]; exact ofRL (hbd ξ)) 2) bot_le).trans_eq
          (lintegral_const_mul' _ _ (ENNReal.pow_ne_top ofReal_ne_top))
private theorem mCFn {m : ℝ → ℂ} (hm : AEStronglyMeasurable m vol) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ ξ, ‖m ξ‖ ≤ C) (G : L2)
    : ((mulCLM m hm hC hbd G : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => m ξ * (G : ℝ → ℂ) ξ := (mMul hm hbd G).coeFn_toLp
private def convCLM (k : ℝ → ℂ) (hk : Integrable k volume) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun G => (yL2 (Lp.memLp G) hk).1.toLp _
      map_add' := fun G₁ G₂ => Lp.ext (by
        filter_upwards [(yL2 (Lp.memLp (G₁ + G₂)) hk).1.coeFn_toLp, (yL2 (Lp.memLp G₁) hk).1.coeFn_toLp,
          (yL2 (Lp.memLp G₂) hk).1.coeFn_toLp, convolution_ae_integrable (Lp.memLp G₁) hk, convolution_ae_integrable
          (Lp.memLp G₂) hk, coeFn_add ((yL2 (Lp.memLp G₁) hk).1.toLp _) ((yL2 (Lp.memLp G₂) hk).1.toLp _)] with x h1 h2
          h3 hia hib hadd; rw [h1, hadd, Pi.add_apply, h2, h3]; simp only [convolution_def, lsmul_apply, smul_eq_mul,
          ← integral_add hia hib]; exact integral_congr_ae ((coeFn_add G₁ G₂).mono fun _
          hv => by dsimp only; rw [hv, Pi.add_apply, add_mul]))
      map_smul' := fun c G => Lp.ext (by
        filter_upwards [(yL2 (Lp.memLp (c • G)) hk).1.coeFn_toLp, (yL2 (Lp.memLp G) hk).1.coeFn_toLp, coeFn_smul c
          ((yL2 (Lp.memLp G) hk).1.toLp _)] with x h1 h2 hsm; simp only [RingHom.id_apply]; rw [h1, hsm, Pi.smul_apply,
          smul_eq_mul, h2]; simp only [convolution_def, lsmul_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((coeFn_smul c G).mono fun _ hv => by
          dsimp only; rw [hv, Pi.smul_apply, smul_eq_mul, mul_assoc])) }
    (∫ y, ‖k y‖) fun G => by
      have hop := yL2 (Lp.memLp G) hk; rw [LinearMap.coe_mk, AddHom.coe_mk]; refine normLeEnSq (integral_nonneg
        fun _ => nN _) ?_; rw [ofReal_integral_norm_eq_lintegral_enorm hk]; exact (lintegral_congr_ae
        (hop.1.coeFn_toLp.mono fun _ hx => by rw [hx])).trans_le hop.2
private theorem cCFn {k : ℝ → ℂ} (hk : Integrable k vol) (G : L2) : ((convCLM k hk G : L2) : ℝ → ℂ) =ᵐ[volume] cv (G :
    ℝ → ℂ) k := (yL2 (Lp.memLp G) hk).1.coeFn_toLp
private def multFourierCLM (k : ℝ → ℂ) (hk : Integrable k volume) : L2 →L[ℂ] L2 := mulCLM (𝓕 k)
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    hk).aestronglyMeasurable (integral_nonneg fun _ => nN _) norm_fourier_le_integral_norm
private theorem mFFn {k : ℝ → ℂ} (hk : Integrable k vol) (G : L2) : ((multFourierCLM k hk G : L2) : ℝ → ℂ) =ᵐ[volume]
    fun ξ => 𝓕 k ξ * (G : ℝ → ℂ) ξ := mCFn _ _ _ G
private theorem fConvS (k : ℝ → ℂ) (hk : Integrable k vol) (s : 𝓢(ℝ, ℂ)) : 𝓕 (convCLM k hk (s.toLp 2)) = multFourierCLM
    k hk (𝓕 (s.toLp 2)) := by
  have hs2 := (yL2 (s.memLp 2) hk).1
  have hcs : convCLM k hk (s.toLp 2) = hs2.toLp _ := Lp.ext (by
    filter_upwards [cCFn hk (s.toLp 2), hs2.coeFn_toLp] with x h1 h2; rw [h1, h2]; simp only [cv, convolution_def,
      lsmul_apply, smul_eq_mul]; exact integral_congr_ae ((s.coeFn_toLp 2 vol).mono fun _ hv => by dsimp only; rw [hv]))
  have hr1 : ((multFourierCLM k hk (𝓕 (s.toLp 2)) : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => 𝓕 k ξ * 𝓕 (s : ℝ → ℂ) ξ := by
    rw [SchwartzMap.toLp_fourier_eq]; filter_upwards [mFFn hk ((𝓕 s).toLp 2 volume), (𝓕 s).coeFn_toLp 2 volume] with _
      h1 h2; rw [h1, h2, SchwartzMap.fourier_coe]
  apply Lp.ext; rw [hcs]; filter_upwards [coeFn_fourier_toLp_ae_eq (s.integrable.integrable_convolution _ hk) hs2,
    hr1] with ξ h1 h2; rw [h1, h2, Real.fourier_smul_convolution_eq s.integrable hk ξ, smul_eq_mul, mul_comm]
private theorem fConvEq (k : ℝ → ℂ) (hk : Integrable k vol) (G : L2) : 𝓕 (convCLM k hk G) = multFourierCLM k hk (𝓕
    G) := DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) G
    (isClosed_eq ((FourierTransform.fourierCLM ℂ L2).comp (convCLM k hk)).continuous ((multFourierCLM k hk).comp
    (FourierTransform.fourierCLM ℂ L2)).continuous) (fConvS k hk)
/-- Convolution of `h ∈ L²` with `k ∈ L¹` multiplies Fourier transforms in `L²(ℝ)`. -/
theorem angularFourierL2_convolution {h k : ℝ → ℂ} (hh : MemLp h 2 volume) (hk : Integrable k volume) (hconv : MemLp
    (convolution h k (ContinuousLinearMap.lsmul ℂ ℂ) volume) 2 volume) : angularFourierL2 (convolution h k
    (ContinuousLinearMap.lsmul ℂ ℂ) volume) hconv =ᵐ[volume] fun ω => angularFourierL2 h hh ω * angularFourier k ω := by
  have hh_conv : convCLM k hk (hh.toLp h) = hconv.toLp _ := Lp.ext (by
    filter_upwards [cCFn hk (hh.toLp h), hconv.coeFn_toLp] with x h1 h2; rw [h1, h2]; simp only [cv, convolution_def,
      lsmul_apply, smul_eq_mul]; exact integral_congr_ae (hh.coeFn_toLp.mono fun _ hv => by dsimp only; rw [hv]))
  have hae : ((𝓕 (hconv.toLp _) : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => ((𝓕 (hh.toLp h) : L2) : ℝ → ℂ) ξ * 𝓕 k ξ := (by
    have hpt := Lp.ext_iff.mp (fConvEq k hk (hh.toLp h)); rw [hh_conv] at hpt; filter_upwards [hpt, mFFn hk
      (𝓕 (hh.toLp h))] with _ h1 h2; rw [h1, h2, mul_comm]); exact (qmpD (by positivity : 2 * π ≠ 0)).ae_eq_comp hae
/-- Energy identity for convolution of `h ∈ L²` with `k ∈ L¹`:
`ENNReal.ofReal (2π) * ∫⁻ x, ‖(h ⋆ k) x‖ₑ ^ 2 = ∫⁻ ω, ‖angularFourierL2 h hh ω‖ₑ ^ 2 * ‖angularFourier k ω‖ₑ ^ 2`. -/
theorem lintegral_enorm_convolution_sq_eq {h k : ℝ → ℂ} (hh : MemLp h 2 volume) (hk : Integrable k volume) (hconv :
    MemLp (convolution h k (ContinuousLinearMap.lsmul ℂ ℂ) volume) 2 volume) : ENNReal.ofReal (2 * Real.pi) * ∫⁻ x,
    ‖convolution h k (ContinuousLinearMap.lsmul ℂ ℂ) volume x‖ₑ ^ 2 = ∫⁻ ω, ‖angularFourierL2 h hh ω‖ₑ ^ 2 *
    ‖angularFourier k ω‖ₑ ^ 2 := by
  rw [two_pi_mul_lintegral_eq_angularFourierL2 hconv]
  exact lintegral_congr_ae ((angularFourierL2_convolution hh hk hconv).mono fun _ hω => by
    dsimp only at hω ⊢; rw [hω, enorm_mul, mul_pow])
private theorem l2ModSq (ψ : ℝ → ℂ) (j : ℤ) (h : ℝ → ℂ) : E2 (mL ψ j h) = E2 (cv h (dilate ψ j)) :=
  lintegral_congr fun _ => congrArg (· ^ 2) <| by
    rw [modulusLayer, enorm_ofReal_coe (norm_nonneg _), ← Real.enorm_of_nonneg (norm_nonneg _), enorm_norm]
private theorem symmAvg {u : ℝ → ℂ} (hu : MemLp u 2 vol) (hreal : ∀ x, (u x).im = 0) {g : ℝ → ℝ≥0∞} (hg : AEMeasurable
    g vol) {A : ℝ≥0∞} (hA : A = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * g ω) : A = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * (ofR q2 *
    (g ω + g (-ω))) := by
  have hn : A = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * g (-ω) := by
    rw [hA]
    exact ((measurePreserving_neg vol).lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding _).symm.trans
      (lintegral_congr_ae ((norm_angularFourierL2_neg_ae hu hreal).mono fun _ hω => by
        dsimp only; rw [← enorm_norm, hω, enorm_norm]))
  have hm : AEMeasurable (fun ω => ‖aF2 u hu ω‖ₑ ^ 2 * g ω) vol := ((amAF2 hu).enorm.pow_const 2).mul hg; have hsum :=
    congr_arg₂ (· + ·) hA hn; rw [← two_mul, ← ofReal_ofNat, ← lintegral_add_left' hm] at hsum; have hmul := congr_arg
    (ofR q2 * ·) hsum; rw [← mul_assoc, ← ofReal_mul (by norm_num), show q2 * 2 = 1 by norm_num, ofReal_one, one_mul,
    ← lintegral_const_mul' _ _ ofReal_ne_top] at hmul; rw [hmul]; congr 1; ext _; rw [← mul_add]; ring
private theorem symmModEq {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) {u : ℝ → ℂ} (hu : MemLp u 2 vol) (hreal : ∀ x,
    (u x).im = 0) (j : ℤ) : twopi * E2 (mL ψ j u) = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * (ofR q2 * (‖aF ψ (r2 ^ (-j) * ω)‖ₑ ^ 2 +
    ‖aF ψ (-(r2 ^ (-j) * ω))‖ₑ ^ 2)) := by
  have hp : twopi * E2 (mL ψ j u) = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ‖aF ψ (r2 ^ (-j) * ω)‖ₑ ^ 2 := by
    rw [l2ModSq, lintegral_enorm_convolution_sq_eq hu (hψ.integrable_dilate_left j) (yL2 hu (hψ.integrable_dilate_left
      j)).1]; congr 1; ext ω; rw [angularFourier_dilate hψ.integrable_left j ω]
  have hg : AEMeasurable (fun ω => ‖aF ψ (r2 ^ (-j) * ω)‖ₑ ^ 2) vol := ((cAF hψ.integrable_left).comp
    (by fun_prop)).aestronglyMeasurable.enorm.pow_const 2; simpa only [mul_neg] using symmAvg hu hreal hg hp
/-- Partition of unity at scale `J` from `IsScatteringWavelet` together with `Summable`. -/
theorem IsScatteringWavelet.lowPass_add_tsum_dilate_ae_eq_one {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) : ∀ᵐ
    ω ∂volume, Summable (fun j : ℤ =>
        ‖angularFourier ψ ((2 : ℝ) ^ (-j) * ω)‖ ^ 2 + ‖angularFourier ψ (-((2 : ℝ) ^ (-j) * ω))‖ ^ 2) ∧ ‖angularFourier
          φ ((2 : ℝ) ^ J * ω)‖ ^ 2 + (1 / 2 : ℝ) * ∑' j : {j : ℤ // -J < j}, (‖angularFourier ψ ((2 : ℝ) ^ (-j.1) * ω)‖
          ^ 2 + ‖angularFourier ψ (-((2 : ℝ) ^ (-j.1) * ω))‖ ^ 2) = 1 := by
  rcases hψ with ⟨_, _, _, _, _, hlp⟩; filter_upwards [hlp.mono fun _ h => h.1, (quasiMeasurePreserving_mul_left
    (by positivity : r2 ^ J ≠ 0)).ae_eq_comp (hlp.mono fun _ h => h.2)] with ω htot hφ_eq; let g (j : ℤ) := ‖aF ψ (r2 ^
    (-j) * ω)‖ ^ 2 + ‖aF ψ (-(r2 ^ (-j) * ω))‖ ^ 2; have hsumm : Summable
    g := by by_contra hns; rw [tsum_eq_zero_of_not_summable hns, mul_zero] at htot; norm_num at htot
  refine ⟨hsumm, ?_⟩; let e : ℕ ≃ {j : ℤ // ¬ (-J < j)} := ⟨fun n => ⟨-J - n, by omega⟩, fun j => (-J - j.1).toNat,
    fun _ => by simp, fun j => Subtype.ext (by simp; omega)⟩
  have hlow : (∑' j : {j : ℤ // ¬ (-J < j)}, g j.1) = ∑' n : ℕ, (‖aF ψ (r2 ^ n * (r2 ^ J * ω))‖ ^ 2 + ‖aF ψ
    (-(r2 ^ n * (r2 ^ J * ω)))‖ ^ 2) := by
    rw [← e.tsum_eq]; congr 1; ext n; have hp : r2 ^ (-(-J - (n : ℤ))) * ω = r2 ^ n * (r2 ^ J * ω) := by
      rw [show -(-J - (n : ℤ)) = (n : ℤ) + J by ring, zpow_add₀ (by norm_num), zpow_natCast]; ring
    dsimp only [e, g, Equiv.coe_fn_mk]; rw [hp]
  have hsplit := hsumm.tsum_subtype_add_tsum_subtype_compl {j : ℤ | -J < j}; change (∑' j : Sc J, g j.1) + (∑' j :
    {j : ℤ // ¬ (-J < j)}, g j.1) = _ at hsplit; rw [← hsplit, mul_add, hlow] at htot
  dsimp only [Function.comp_apply] at hφ_eq; rw [← hφ_eq, add_comm] at htot; exact htot
/-- **One-layer Littlewood–Paley energy conservation** for any real-valued `f ∈ L²(ℝ)`:
`(∫⁻ ‖f ⋆ φ_{2^J}‖ₑ²) + ∑' j > -J, ∫⁻ ‖U[j] f‖ₑ² = ∫⁻ ‖f‖ₑ²`. -/
theorem IsScatteringWavelet.oneLayer_lintegral_eq {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {f : ℝ → ℂ} (hf
    : MemLp f 2 volume) (hreal : ∀ x, (f x).im = 0) : (∫⁻ x, ‖convolution f (lowPass φ J) (ContinuousLinearMap.lsmul ℂ
    ℂ) volume x‖ₑ ^ 2) + ∑' j : {j : ℤ // -J < j}, ∫⁻ x, ‖modulusLayer ψ j f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hφ_en : twopi * E2 (cv f (lowPass φ J)) = ∫⁻ ω, ‖aF2 f hf ω‖ₑ ^ 2 * ‖aF φ (r2 ^ J * ω)‖ₑ ^ 2 := by
    rw [lintegral_enorm_convolution_sq_eq hf (hψ.integrable_lowPass_right J) (yL2 hf (hψ.integrable_lowPass_right
      J)).1]; congr 1; ext ω; rw [angularFourier_lowPass hψ.integrable_right J ω]
  have hm_j : ∀ j : Sc J, AEMeasurable (fun ω => ‖aF2 f hf ω‖ₑ ^ 2 * (ofR q2 * (‖aF ψ (r2 ^ (-j.1) * ω)‖ₑ ^ 2 + ‖aF ψ
    (-(r2 ^ (-j.1) * ω))‖ₑ ^ 2))) vol := fun j => ((amAF2 hf).enorm.pow_const 2).mul (AEMeasurable.const_mul
    ((((cAF hψ.integrable_left).comp (by fun_prop)).aestronglyMeasurable.enorm.pow_const 2).add (((cAF
    hψ.integrable_left).comp (by fun_prop)).aestronglyMeasurable.enorm.pow_const 2)) _)
  have hm_φ : AEMeasurable (fun ω => ‖aF2 f hf ω‖ₑ ^ 2 * ‖aF φ (r2 ^ J * ω)‖ₑ ^ 2) vol := ((amAF2 hf).enorm.pow_const
    2).mul (((cAF hψ.integrable_right).comp (by fun_prop)).aestronglyMeasurable.enorm.pow_const 2)
  refine (ENNReal.mul_right_inj tp0 ofReal_ne_top).mp ?_; rw [mul_add, ← eTMulL]; simp_rw [symmModEq hψ hf hreal]
  rw [hφ_en, ← lintegral_tsum hm_j, ← lintegral_add_left' hm_φ, two_pi_mul_lintegral_eq_angularFourierL2 hf]
  refine lintegral_congr_ae ((hψ.lowPass_add_tsum_dilate_ae_eq_one J).mono fun ω ⟨hsumm, hω⟩ => ?_); dsimp only
  rw [eTMulL, ← mul_add]; refine (congrArg _ ?_).trans (mul_one _); have hs : Summable fun j : Sc J => q2 * (‖aF ψ
    (r2 ^ (-j.1) * ω)‖ ^ 2 + ‖aF ψ (-(r2 ^ (-j.1) * ω))‖ ^ 2) := (hsumm.subtype _).mul_left q2
  simp_rw [enSq, ← ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← ofReal_tsum_of_nonneg (fun _ => by positivity) hs, tsum_mul_left, ← ofReal_add (sq_nonneg _) (mul_nonneg
    (by norm_num) (tsum_nonneg fun _ => by positivity)), hω, ofReal_one]
/-- **One-layer nonexpansiveness** on real-valued `L²(ℝ)`. -/
theorem IsScatteringWavelet.oneLayer_sub_lintegral_le {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {f g : ℝ →
    ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hf_real : ∀ x, (f x).im = 0) (hg_real : ∀ x, (g x).im = 0) :
    (∫⁻ x, ‖convolution f (lowPass φ J) (ContinuousLinearMap.lsmul ℂ ℂ) volume x - convolution g (lowPass φ J)
    (ContinuousLinearMap.lsmul ℂ ℂ) volume x‖ₑ ^ 2) + ∑' j : {j : ℤ // -J < j}, ∫⁻ x, ‖modulusLayer ψ j.1 f x
    - modulusLayer ψ j.1 g x‖ₑ ^ 2 ≤ ∫⁻ x, ‖f x - g x‖ₑ ^ 2 := by
  have hcs : ∀ {k : ℝ → ℂ}, MemLp k 2 vol → ∀ x, cv f k x - cv g k x = cv (f - g) k x := fun hk2 x => by
    have hfex := ConvolutionExists.of_memLp_memLp (L := cL) hf hk2 x; have hgex := ConvolutionExists.of_memLp_memLp
      (L := cL) hg hk2 x; simp only [ConvolutionExistsAt, lsmul_apply, smul_eq_mul] at hfex hgex; simp only [cv,
      convolution_def, lsmul_apply, smul_eq_mul, ← integral_sub hfex hgex]; congr 1; ext t; simp [sub_mul]
  have hψ_le : ∀ j : Sc J, E2 (fun x => mL ψ j.1 f x - mL ψ j.1 g x) ≤ E2 (mL ψ j.1 (f - g)) := fun j =>
    lintegral_mono fun x => by
      rw [enSq, enSq]; refine ofRL (pLe2 (nN _) ?_ 2)
      calc _ = |‖cv f (dilate ψ j.1) x‖ - ‖cv g (dilate ψ j.1) x‖| := by
              simp only [modulusLayer, cv, ← Complex.ofReal_sub, norm_real, norm_eq_abs]
        _ ≤ ‖cv f (dilate ψ j.1) x - cv g (dilate ψ j.1) x‖ := abs_norm_sub_norm_le _ _
        _ = ‖mL ψ j.1 (f - g) x‖ := by rw [hcs (hψ.memLp_two_dilate_left j.1) x]; simp [modulusLayer, cv]
  calc _ ≤ E2 (cv (f - g) (lowPass φ J)) + ∑' j : Sc J, E2 (mL ψ j.1 (f - g)) := by
        rw [show (∫⁻ x, _) = E2 (cv (f - g) (lowPass φ J)) from lintegral_congr fun x => by
          rw [hcs (hψ.memLp_two_lowPass_right J) x]]; exact add_le_add le_rfl (eTLe hψ_le)
    _ = ∫⁻ x, ‖f x - g x‖ₑ ^ 2 := by
        simpa [Pi.sub_apply] using hψ.oneLayer_lintegral_eq J (hf.sub hg) (fun x => by simp [hf_real x, hg_real x])
/-! ## Section 2: `L²(ℝ)` Energy Conservation (`tsum_lintegral_windowedScattering_eq`) -/
local notation "l2Lt" => lintegral_enorm_sq_lt_top
local notation "l2Nm" => lintegral_enorm_sq_eq_ofReal_norm_sq
local notation "pL2" => two_pi_mul_lintegral_eq_angularFourierL2
local notation "pCv" => lintegral_enorm_convolution_sq_eq
/-- **Propagator `snoc` identity:** appending a layer `r` to path `p` composes `U r` on the outside. -/
theorem propagator_snoc {X Λ : Type*} (U : Λ → X → X) {m : ℕ} (p : Fin m → Λ) (r : Λ) (x : X) : propagator U (Fin.snoc
    p r) x = U r (propagator U p x) := by
  induction m generalizing x with
  | zero => simp [propagator, Fin.snoc_zero]
  | succ m ih =>
    conv_lhs => rw [← Fin.cons_self_tail p, ← Fin.cons_snoc_eq_snoc_cons]
    rw [propagator_cons, ih, ← propagator_cons, Fin.cons_self_tail]
/-- Time-domain shift `translateSig h f x = f (x - h)`. -/
def translateSig (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (x - h)
local notation "tS" => translateSig
/-- Translation preserves `MemLp · 2` and `L²` enorm integral. -/
theorem memLp_two_translateSig {h : ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp (translateSig h f) 2 volume := by
  rw [show tS h f = f ∘ (fun x : ℝ => x + (-h)) by ext x; simp [translateSig, sub_eq_add_neg]]
  exact hf.comp_measurePreserving (measurePreserving_add_right vol (-h))
/-- Translation preserves `∫⁻ ‖f x‖ₑ ^ 2`. -/
theorem lintegral_enorm_translateSig_sq (h : ℝ) (f : ℝ → ℂ) : ∫⁻ x, ‖translateSig h f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [show (fun x => ‖tS h f x‖ₑ ^ 2) = fun x => ‖f (x + (-h))‖ₑ ^ 2 by ext x; simp [translateSig, sub_eq_add_neg]]
  exact (measurePreserving_add_right vol (-h)).lintegral_comp_emb (MeasurableEquiv.addRight (-h)).measurableEmbedding
    (fun y => ‖f y‖ₑ ^ 2)
private theorem contEN (c : ℝ) : Continuous fun t : ℝ => eN (c * t) := continuous_exp.comp ((continuous_ofReal.comp
    ((continuous_const.mul continuous_id).neg)).mul continuous_const)
/-- Convolution commutes with `translateSig`. -/
theorem convolution_translateSig (h : ℝ) (f k : ℝ → ℂ) : convolution (translateSig h f) k (ContinuousLinearMap.lsmul ℂ
    ℂ) volume = translateSig h (convolution f k (ContinuousLinearMap.lsmul ℂ ℂ) volume) := by
  ext x; simp only [convolution_def, lsmul_apply, smul_eq_mul, translateSig]; have heq := integral_add_right_eq_self
    (μ := (vol : Measure ℝ)) (fun u : ℝ => f u * k (x - h - u)) (-h)
  rwa [show (fun u : ℝ => f (u + (-h)) * k (x - h - (u + (-h)))) = fun u => f (u - h) * k (x - u) by
    ext u; simp only [sub_eq_add_neg]; ring_nf] at heq
/-- Modulus layer and scattering propagator commute with `translateSig`. -/
theorem propagator_translateSig (ψ : ℝ → ℂ) (J : ℤ) {m : ℕ} (p : Fin m → {j : ℤ // -J < j}) (h : ℝ) (f : ℝ → ℂ) :
    propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p (translateSig h f) = translateSig h (propagator
    (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f) := by
  induction m generalizing f with
  | zero => simp [propagator]
  | succ m ih =>
    rw [← Fin.cons_self_tail p, propagator_cons, propagator_cons, show mL ψ (p 0).1 (tS h f) = tS h (mL ψ (p 0).1
      f) by ext x; simp [modulusLayer, convolution_translateSig, translateSig], ih]
/-- Fourier transform of `translateSig h s` for integrable `s`. -/
theorem angularFourier_translateSig {s : ℝ → ℂ} (_hs : Integrable s volume) (h ω : ℝ) : angularFourier (translateSig h
    s) ω = Complex.exp (((-(h * ω) : ℝ) : ℂ) * Complex.I) * angularFourier s ω := by
  simp only [angularFourier, fReal, translateSig, smul_eq_mul, ← integral_const_mul]
  refine (congrArg _ <| funext fun t => ?_).trans
    (integral_add_right_eq_self (μ := (vol : Measure ℝ)) (fun u : ℝ =>
      eN (h * ω) * (Complex.exp (↑(-2 * π * u * (ω / (2 * π))) * Complex.I) * s u)) (-h))
  rw [← sub_eq_add_neg t h, ← mul_assoc, ← Complex.exp_add]; congr 1; have hpi : 2 * π ≠ 0 := by { positivity }
  rw [show -2 * π * t * (ω / (2 * π)) = -(h * ω) + -2 * π * (t - h) * (ω / (2 * π)) by
    field_simp [hpi]; ring]; push_cast; ring
private def translateLpCLM (h : ℝ) : L2 →L[ℂ] L2 :=
  let mp := measurePreserving_add_right (vol : Measure ℝ) (-h)
  LinearMap.mkContinuous
    { toFun := compMeasurePreserving (fun x : ℝ => x + (-h)) mp
      map_add' := fun F₁ F₂ => Lp.ext (by
        filter_upwards [coeFn_compMeasurePreserving (F₁ + F₂) mp, coeFn_compMeasurePreserving F₁ mp,
          coeFn_compMeasurePreserving F₂ mp, coeFn_add (compMeasurePreserving _ mp F₁) (compMeasurePreserving _ mp F₂),
          mp.quasiMeasurePreserving.ae_eq_comp (coeFn_add F₁ F₂)] with _ h1 h2 h3 h4 h5; rw [h1, h4, Pi.add_apply, h2,
          h3]; exact h5)
      map_smul' := fun c F => Lp.ext (by
        filter_upwards [coeFn_compMeasurePreserving (c • F) mp, coeFn_compMeasurePreserving F mp, coeFn_smul c
          (compMeasurePreserving _ mp F), mp.quasiMeasurePreserving.ae_eq_comp (coeFn_smul c F)] with _ h1 h2 h3 h4
        simp only [RingHom.id_apply]; rw [h1, h3, Pi.smul_apply, h2]; exact h4) }
    1 fun F => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]; have h0 : compMeasurePreserving (fun x : ℝ => x + (-h)) mp (0 :
        L2) = 0 := map_zero _; simpa only [dist_zero_right, h0] using ((Lp.isometry_compMeasurePreserving (E := ℂ)
        (p := (2 : ℝ≥0∞)) mp).dist_eq F 0).le
private theorem trToLp {h : ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 vol) : translateLpCLM h (hf.toLp f) =
    (memLp_two_translateSig hf).toLp (tS h f) := Lp.ext (by
  let mp := measurePreserving_add_right (vol : Measure ℝ) (-h); filter_upwards [coeFn_compMeasurePreserving (hf.toLp f)
    mp, (memLp_two_translateSig hf).coeFn_toLp, mp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with x h1 h2 h3
  change ((compMeasurePreserving _ mp (hf.toLp f) : L2) : ℝ → ℂ) x = _; rw [h1, h2]
  dsimp only [Function.comp_apply] at h3 ⊢; rw [h3]; rfl)
private def multPhaseCLM (h : ℝ) : L2 →L[ℂ] L2 := mulCLM (fun ξ => eN (2 * π * h * ξ))
    (by simpa only [mul_assoc] using (contEN (2 * π * h)).aestronglyMeasurable) zero_le_one (fun _ =>
    (norm_exp_ofReal_mul_I _).le)
private theorem mPhFn (h : ℝ) (G : L2) : ((multPhaseCLM h G : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => eN (2 * π * h * ξ) * (G
    : ℝ → ℂ) ξ := mCFn _ _ _ G
private theorem fTrEq (h : ℝ) (G : L2) : 𝓕 (translateLpCLM h G) = multPhaseCLM h (𝓕 G) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) G
    (isClosed_eq ((FourierTransform.fourierCLM ℂ L2).comp (translateLpCLM h)).continuous ((multPhaseCLM h).comp
    (FourierTransform.fourierCLM ℂ L2)).continuous) fun s => ?_
  change 𝓕 (translateLpCLM h (s.toLp 2)) = multPhaseCLM h (𝓕 (s.toLp 2)); have hs_lp : s.toLp 2 vol = (s.memLp 2).toLp
    (s : ℝ → ℂ) := Lp.ext (by filter_upwards [s.coeFn_toLp 2 volume, (s.memLp 2).coeFn_toLp] with _ h1 h2; rw [h1, h2])
  have htr1 : Integrable (tS h (s : ℝ → ℂ)) vol := by
    rw [show tS h (s : ℝ → ℂ) = (s : ℝ → ℂ) ∘ (fun x : ℝ => x + (-h)) by ext x; simp [translateSig, sub_eq_add_neg]]
    exact ((measurePreserving_add_right vol (-h)).integrable_comp_emb (MeasurableEquiv.addRight
      (-h)).measurableEmbedding).mpr (s.integrable (μ := vol))
  have hr1 : ((multPhaseCLM h (𝓕 (s.toLp 2)) : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => eN (2 * π * h * ξ) * 𝓕 (s : ℝ → ℂ)
    ξ := by
    rw [SchwartzMap.toLp_fourier_eq]; filter_upwards [mPhFn h ((𝓕 s).toLp 2), (𝓕 s).coeFn_toLp 2 volume] with _ h1 h2
    rw [h1, h2, SchwartzMap.fourier_coe]
  apply Lp.ext; rw [hs_lp, trToLp (s.memLp 2), ← hs_lp]; filter_upwards [coeFn_fourier_toLp_ae_eq htr1
    (memLp_two_translateSig (s.memLp 2)), hr1] with ξ h1 h2; rw [h1, h2]; have hang := angularFourier_translateSig
    (s.integrable (μ := vol)) h (2 * π * ξ); simp only [angularFourier, mul_div_cancel_left₀ _
    (by positivity : 2 * π ≠ 0)] at hang; rw [hang]; congr 3; ring
/-- `angularFourierL2` of a translated signal `translateSig h f` multiplies by `e^{-i h ω}`. -/
theorem angularFourierL2_translateSig {h : ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 volume) : angularFourierL2 (translateSig h f)
    (memLp_two_translateSig hf) =ᵐ[volume] fun ω => Complex.exp (((-(h * ω) : ℝ) : ℂ) * Complex.I) * angularFourierL2 f
    hf ω := by
  have hae : ((𝓕 ((memLp_two_translateSig hf).toLp (tS h f)) : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => eN (2 * π * h * ξ) *
    ((𝓕 (hf.toLp f) : L2) : ℝ → ℂ) ξ := by
    have hpt := Lp.ext_iff.mp (fTrEq h (hf.toLp f)); rw [trToLp hf] at hpt; filter_upwards [hpt, mPhFn h
      (𝓕 (hf.toLp f))] with _ h1 h2; exact h1.trans h2
  filter_upwards [(quasiMeasurePreserving_div_real (by positivity : 2 * π ≠ 0)).ae_eq_comp hae] with ω hω
  dsimp only [angularFourierL2, Function.comp_apply] at hω ⊢; rw [hω, show 2 * π * h * (ω / (2 * π)) = h *
    ω by have hpi : 2 * π ≠ 0 := (by positivity); field_simp [hpi]]
/-- Difference of `angularFourierL2 (translateSig h f - f)` equals `(e^{-ihω} - 1) f̂(ω)` a.e. -/
theorem angularFourierL2_translateSig_sub {h : ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hsub : MemLp (translateSig h f
    - f) 2 volume) : angularFourierL2 (translateSig h f - f) hsub =ᵐ[volume] fun ω => (Complex.exp (((-(h * ω) : ℝ) :
    ℂ) * Complex.I) - 1) * angularFourierL2 f hf ω := by
  have hmp := memLp_two_translateSig (h := h) hf
  have hF : hsub.toLp (tS h f - f) = hmp.toLp (tS h f) - hf.toLp f := Lp.ext (by
    filter_upwards [hsub.coeFn_toLp, coeFn_sub (hmp.toLp _) (hf.toLp f), hmp.coeFn_toLp, hf.coeFn_toLp] with _ h1 h2 h3
      h4; rw [h1, h2]; change (tS h f - f) _ = _ - _; rw [h3, h4]; rfl)
  have hfourier : 𝓕 (hsub.toLp (tS h f - f)) = 𝓕 (hmp.toLp (tS h f)) - 𝓕 (hf.toLp f) := by
    rw [hF]; exact (FourierTransform.fourierCLM ℂ L2).map_sub _ _
  have hae : ((𝓕 (hsub.toLp _) : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => ((𝓕 (hmp.toLp _) : L2) : ℝ → ℂ) ξ - ((𝓕 (hf.toLp f) :
    L2) : ℝ → ℂ) ξ := by
    filter_upwards [Lp.ext_iff.mp hfourier, coeFn_sub (𝓕 (hmp.toLp _)) (𝓕 (hf.toLp f))] with _ h1 h2; exact h1.trans h2
  filter_upwards [(quasiMeasurePreserving_div_real (by positivity : 2 * π ≠ 0)).ae_eq_comp hae,
    angularFourierL2_translateSig hf] with ω hω ht; dsimp only [angularFourierL2, Function.comp_apply] at hω ht ⊢
  rw [hω, ht, sub_mul, one_mul]
/-- Fourier transform derivative and linear decay bound for `ψ` at `0`. -/
theorem IsScatteringWavelet.angularFourier_zero_eq_zero {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : angularFourier ψ
    0 = 0 := by
  have hcont := cAF hψ.integrable_left; rcases hψ with ⟨_, _, _, _, _, hlp⟩
  have hpt : ∀ N : ℕ, ∑ _j ∈ Finset.Icc (-N : ℤ) N, (‖aF ψ 0‖ ^ 2 + ‖aF ψ 0‖ ^ 2) ≤ 2 := fun N => by
    let F : ℝ → ℝ := fun ω => ∑ j ∈ Finset.Icc (-N : ℤ) N, (‖aF ψ (r2 ^ (-j) * ω)‖ ^ 2 + ‖aF ψ (-(r2 ^ (-j) * ω))‖ ^ 2)
    have hFc : Continuous F := continuous_finsetSum _ fun _ _ => ((hcont.comp (by fun_prop)).norm.pow 2).add
      ((hcont.comp (by fun_prop)).norm.pow 2)
    have hae : ∀ᵐ ω ∂vol, F ω ≤ 2 := hlp.mono fun ω ⟨htot, _⟩ => by
      have hsumm : Summable fun j : ℤ => ‖aF ψ (r2 ^ (-j) * ω)‖ ^ 2 + ‖aF ψ (-(r2 ^ (-j) * ω))‖ ^ 2 := by
        by_contra hns; rw [tsum_eq_zero_of_not_summable hns, mul_zero] at htot; norm_num at htot
      linarith [hsumm.sum_le_tsum (Finset.Icc (-N : ℤ) N) (fun _ _ => by positivity)]
    have hF0 : F 0 ≤ 2 := (by
      by_contra hgt; push Not at hgt; exact ((isOpen_lt continuous_const hFc).measure_pos vol ⟨0, hgt⟩).ne'
        (by simpa only [not_le] using ae_iff.mp hae)); simpa only [F, mul_zero, neg_zero] using hF0
  have h0 : ‖aF ψ 0‖ ^ 2 = 0 := (by
    by_contra hne; have hpos : 0 < ‖aF ψ 0‖ ^ 2 := lt_of_le_of_ne (sN _) (Ne.symm hne); obtain ⟨N, hN⟩ := exists_nat_gt
      (1 / ‖aF ψ 0‖ ^ 2); have hb := hpt N; rw [Finset.sum_const, show (Finset.Icc (-N : ℤ) N).card = 2 * N +
      1 by simp only [Int.card_Icc]; omega, nsmul_eq_mul, ← two_mul] at hb; have := (div_lt_iff₀ hpos).mp hN; push_cast
      at hb; nlinarith); exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
/-- Linear decay `‖angularFourier ψ ω‖ ≤ M_ψ * |ω|` near `0`, plus global `‖·‖ ≤ M₀` and
quadratic infinity decay `ω^2 * ‖angularFourier · ω‖ ≤ M₂` for `ψ` and `φ`. -/
theorem IsScatteringWavelet.fourier_decay_bounds {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : (∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀
    ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ (∀ ω, ‖angularFourier ψ ω‖ ≤ M₀) ∧ (∀ ω, ‖angularFourier ψ ω‖ ≤ M₁ * |ω|) ∧ (∀ ω, ω ^ 2 *
    ‖angularFourier ψ ω‖ ≤ M₂)) ∧ (∃ N₀ N₂ : ℝ, 0 ≤ N₀ ∧ 0 ≤ N₂ ∧ (∀ ω, ‖angularFourier φ ω‖ ≤ N₀) ∧ (∀ ω, ω ^ 2 *
    ‖angularFourier φ ω‖ ≤ N₂)) := by
  have hψ0 := hψ.integrable_left; have hψ0_eq := hψ.angularFourier_zero_eq_zero; have hl := fun n hn =>
    hψ.integrable_iteratedDeriv_left (n := n) hn
  have hr := fun n hn => hψ.integrable_iteratedDeriv_right (n := n) hn
  rcases hψ with ⟨_, _, hCψ, hCφ, ⟨C, hbd⟩, _⟩; have hψx : Integrable (fun x : ℝ => x • ψ x) vol :=
    (integrable_abs_rpow_mul_of_bound_cube hCψ.continuous.aestronglyMeasurable (α := 1) (by norm_num) (by norm_num)
    fun x => by simpa using (hbd 0 (by
      omega) x).1).mono' (continuous_id.smul hCψ.continuous).aestronglyMeasurable (ae_of_all _ fun _ => by
        simp [Real.rpow_one])
  let M₁ : ℝ := ∫ x : ℝ, |x| * ‖ψ x‖; have hderiv : ∀ ω : ℝ, ∃ f' : ℂ, HasDerivAt (aF ψ) f' ω ∧ ‖f'‖ ≤ M₁ := fun ω => by
    refine ⟨_, (Real.hasDerivAt_fourier hψ0 hψx (ω / (2 * π))).scomp ω ((hasDerivAt_id ω).div_const (2 * π)), ?_⟩
    rw [norm_smul, norm_of_nonneg (by positivity)]; have hpi : 0 < 2 * π := by positivity
    have hbi : ‖𝓕 (fun x : ℝ => (-2 * π * Complex.I * x) • ψ x) (ω / (2 * π))‖ ≤ (2 * π) * M₁ := by
      rw [Real.fourier_eq, ← integral_const_mul]; refine (norm_integral_le_integral_norm _).trans_eq (congrArg _ <|
        funext fun x => ?_); simp only [Circle.norm_smul, norm_smul, Complex.norm_mul, norm_neg, norm_real,
        Complex.norm_I, norm_eq_abs, abs_of_pos pi_pos, mul_one, Complex.norm_ofNat]; ring
    exact (mlL hbi (by positivity)).trans_eq (by field_simp [hpi.ne'])
  have hquad : ∀ {g : ℝ → ℂ}, ContDiff ℝ 2 g → (∀ n ≤ 2, Integrable (iteratedDeriv n g) vol) → ∀ ω : ℝ, ω ^ 2 * ‖aF g
    ω‖ ≤ ∫ x : ℝ, ‖iteratedDeriv 2 g x‖ := fun {g} hg hint ω => by
    have hfg := congrFun (Real.fourier_iteratedDeriv (f := g) hg (fun n hn => hint n (by exact_mod_cast hn)) (n := 2)
      le_rfl) (ω / (2 * π)); have hpi : 2 * π ≠ 0 := by { positivity }
    have hval : ‖(2 * ↑π * Complex.I * ↑(ω / (2 * π))) ^ 2 • 𝓕 g (ω / (2 * π))‖ = ω ^ 2 * ‖aF g ω‖ := by
      rw [smul_eq_mul, show (2 * ↑π * Complex.I * ↑(ω / (2 * π))) ^ 2 = ((-(ω ^ 2) : ℝ) : ℂ) by
        push_cast; field_simp [hpi]; rw [Complex.I_sq]; ring, Complex.norm_mul, norm_real, norm_eq_abs, abs_neg,
          abs_of_nonneg (sq_nonneg ω)]; rfl
    rw [← hval, ← congrArg norm hfg, Real.fourier_eq]; exact (norm_integral_le_integral_norm _).trans_eq
      (by congr 1; ext _; simp [Circle.norm_smul])
  refine ⟨⟨∫ x, ‖ψ x‖, M₁, ∫ x, ‖iteratedDeriv 2 ψ x‖, integral_nonneg fun _ => nN _, integral_nonneg fun _ =>
    mul_nonneg (abs_nonneg _) (nN _), integral_nonneg fun _ => nN _, fun _ => by
      simpa [angularFourier] using norm_fourier_le_integral_norm (k := ψ) _, fun ω => by
        simpa [hψ0_eq, sub_zero, norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (x := 0) (y := ω)
          (fun w _ => (hderiv w).choose_spec.1.differentiableAt) (fun w
          _ => by rw [(hderiv w).choose_spec.1.deriv]; exact (hderiv w).choose_spec.2) trivial trivial,
      hquad hCψ hl⟩,
    ⟨∫ x, ‖φ x‖, ∫ x, ‖iteratedDeriv 2 φ x‖, integral_nonneg fun _ => nN _, integral_nonneg fun _ => nN _,
      fun _ => by simpa [angularFourier] using norm_fourier_le_integral_norm (k := φ) _, hquad hCφ hr⟩⟩
/-- Every nonzero `ω : ℝ` can be rescaled by `2^k` into `1 ≤ |2^k * ω| ≤ 2`. -/
theorem exists_int_zpow_mul_mem_Icc {ω : ℝ} (hω : ω ≠ 0) : ∃ k : ℤ, 1 ≤ |(2 : ℝ) ^ k * ω| ∧ |(2 : ℝ) ^ k * ω| ≤ 2 := by
  let lr : ℝ := Real.log |ω| / Real.log 2; let k : ℤ := -⌊lr⌋; have h1 := Int.floor_le lr; have h2 :=
    Int.lt_floor_add_one lr
  have hr_eq : |ω| = r2 ^ lr := by
    rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * lr = Real.log |ω| by
      dsimp only [lr]; field_simp [(Real.log_pos one_lt_two).ne'], Real.exp_log (abs_pos.mpr hω)]
  have hprod : |r2 ^ k * ω| = r2 ^ ((k : ℝ) + lr) := (by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r2 ^ k), ← Real.rpow_intCast]
    conv_lhs => rhs; rw [hr_eq]
    rw [← rpow_add zero_lt_two]); refine ⟨k, ?_, ?_⟩ <;> rw [hprod]
  · exact Real.one_le_rpow one_le_two (by simp only [k, Int.cast_neg]; linarith)
  · exact ((Real.rpow_le_rpow_left_iff one_lt_two).mpr (by simp only [k, Int.cast_neg]; linarith)).trans_eq
      (Real.rpow_one 2)
section KernelBaire
variable {ρ : ℝ → ℝ}
private def kSq (u x y : ℝ) : ℝ := ‖eN (x * u) - eN (y * u)‖ ^ 2
private theorem kSqLe4 (u x y : ℝ) : kSq u x y ≤ 4 :=
  (pLe2 (nN _) ((norm_sub_le _ _).trans_eq (show ‖eN (x * u)‖ + ‖eN (y * u)‖ = 2 by
    rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num)) 2).trans_eq (by norm_num)
private theorem kSqSub (u₁ u₂ x y : ℝ) : kSq (u₁ + u₂) x y ≤ 2 * kSq u₁ x y + 2 * kSq u₂ x y := by
  let z1x := eN (x * u₁); let z1y := eN (y * u₁); let z2x := eN (x * u₂); let z2y := eN (y * u₂)
  have hfact : eN (x * (u₁ + u₂)) - eN (y * (u₁ + u₂)) = z1x * (z2x - z2y) + z2y * (z1x - z1y) := by
    simp only [z1x, z1y, z2x, z2y, eN, mul_sub, ← Complex.exp_add]; have h1 : ∀ a b c : ℝ, (((-(a * b) : ℝ) : ℂ) *
      Complex.I) + (((-(a * c) : ℝ) : ℂ) * Complex.I) = (((-(a * (b + c)) : ℝ) : ℂ) * Complex.I) := fun _ _
      _ => by push_cast; ring
    rw [h1, add_comm ((-(y * u₂) : ℝ) * Complex.I), h1, add_comm ((-(x * u₁) : ℝ) * Complex.I)]; ring
  have htri : ‖z1x * (z2x - z2y) + z2y * (z1x - z1y)‖ ≤ ‖z1x - z1y‖ + ‖z2x - z2y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul, one_mul, add_comm])
  dsimp only [kSq]; rw [hfact]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖z1x - z1y‖ - ‖z2x
    - z2y‖)]
private theorem aFI (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (u : ℝ) : aF (rC ρ) u = ∫ t : ℝ, eN (t * u) * rC ρ t
    ∧ Integrable (fun t : ℝ => eN (t * u) * rC ρ t) vol := by
  have hc : Continuous fun t : ℝ => eN (t * u) := by simpa only [mul_comm _ u] using contEN u
  refine ⟨?_, hρ1.mono' (hc.aestronglyMeasurable.mul (continuous_ofReal.comp_aestronglyMeasurable
    hρ1.aestronglyMeasurable)) (ae_of_all _ fun t => by
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, norm_of_nonneg (hρ0 t)])⟩; simp only [angularFourier,
    fReal, smul_eq_mul]; congr 1; ext t; congr 3; have hpi : 2 * π ≠ 0 := (by positivity); push_cast; field_simp [hpi]
private theorem iMK (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (u x : ℝ) : Integrable (fun y : ℝ => ρ y * kSq u x y)
    vol := by
  have hc : Continuous fun y : ℝ => kSq u x y := (continuous_const.sub
    (by simpa only [mul_comm _ u] using contEN u)).norm.pow 2
  refine (hρ1.const_mul 4).mono' (hρ1.aestronglyMeasurable.mul hc.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_of_nonneg (mul_nonneg (hρ0 y) (by dsimp only [kSq]; exact sq_nonneg _))]; nlinarith [kSqLe4 u x y, hρ0 y]
private theorem iKE (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρint : ∫ x, ρ x = 1) (u x : ℝ) : ∫ y : ℝ, ρ y * kSq
    u x y = 2 - 2 * (eN (x * u) * starC (aF (rC ρ) u)).re := by
  obtain ⟨hang, hint_p⟩ := aFI hρ0 hρ1 u; let e : ℝ → ℂ := fun t => eN (t * u)
  have hint2_c : Integrable (fun y : ℝ => e x * starC (e y * rC ρ y)) vol := ((Complex.conjCLE : ℂ →L[ℝ]
    ℂ).integrable_comp hint_p).const_mul (e x); have hint2 : Integrable (fun y : ℝ => 2 * (e x * starC (e y * rC ρ
    y)).re) vol := (Complex.reCLM.integrable_comp hint2_c).const_mul 2
  have hre_pt : ∀ y : ℝ, ρ y * kSq u x y = 2 * ρ y - 2 * (e x * starC (e y * rC ρ y)).re := fun y => by
    have hnsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * starC w).re := fun w => by { rw [mul_conj', ← Complex.ofReal_pow, ofReal_re] }
    have he1 : ∀ t, (e t * starC (e t)).re = 1 := fun t => by rw [← hnsq, norm_exp_ofReal_mul_I, one_pow]
    have hsym : (e y * starC (e x)).re = (e x * starC (e y)).re := by
      rw [← Complex.conj_re (e x * starRingEnd ℂ (e y)), map_mul, Complex.conj_conj, mul_comm]
    dsimp only [kSq]; rw [hnsq (e x - e y), map_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, he1 x, he1 y, hsym, show starC (e y * rC ρ y) = starC (e y) * (ρ y :
      ℂ) by
        simp [rC, map_mul, Complex.conj_ofReal], ← mul_assoc]; simp only [Complex.mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero]; ring
  simp_rw [hre_pt]; rw [integral_sub (hρ1.const_mul 2) hint2, integral_const_mul, hρint, mul_one, integral_const_mul]
  congr 2; rw [show (∫ y, (e x * starRingEnd ℂ (e y * rC ρ y)).re) = Complex.reCLM (∫ y, e x * starRingEnd ℂ (e y * rC
    ρ y)) from Complex.reCLM.integral_comp_comm hint2_c, Complex.reCLM_apply, integral_const_mul, integral_conj, hang]
private theorem oSD (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρint : ∫ x, ρ x = 1) (u : ℝ) : 1 - ‖aF (rC ρ) u‖ ^
    2 = q2 * ∫ x : ℝ, ρ x * ∫ y : ℝ, ρ y * kSq u x y := by
  obtain ⟨hang, hint_p⟩ := aFI hρ0 hρ1 u; let e : ℝ → ℂ := fun t => eN (t * u)
  simp_rw [iKE hρ0 hρ1 hρint u]; have hx2_c := hint_p.mul_const (starC (aF (rC ρ) u)); have hx2 : Integrable (fun x :
    ℝ => 2 * ((e x * rC ρ x) * starC (aF (rC ρ) u)).re) vol := (Complex.reCLM.integrable_comp hx2_c).const_mul 2
  have hlin : (fun x : ℝ => ρ x * (2 - 2 * (e x * starC (aF (rC ρ) u)).re)) = fun x => ρ x * 2 - 2 * ((e x * rC ρ x) *
    starC (aF (rC ρ) u)).re := by
    ext x; have hre : ρ x * (e x * starC (aF (rC ρ) u)).re = ((e x * rC ρ x) * starC (aF (rC ρ) u)).re := by
      simp only [rC, mul_assoc, mul_comm (e x) (ρ x : ℂ), Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [← hre]; ring
  rw [hlin, integral_sub (hρ1.mul_const 2) hx2, integral_mul_const, hρint, one_mul, integral_const_mul, show
    (∫ x, ((e x * rC ρ x) * starC (aF (rC ρ) u)).re) = (∫ x, (e x * rC ρ x) * starC (aF (rC ρ) u)).re from
    Complex.reCLM.integral_comp_comm hx2_c, integral_mul_const, hang, mul_conj', ← Complex.ofReal_pow, ofReal_re]; ring
private theorem iOK (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρint : ∫ x, ρ x = 1) (u : ℝ) : Integrable (fun x :
    ℝ => ρ x * ∫ y : ℝ, ρ y * kSq u x y) vol := by
  have hc : Continuous fun x : ℝ => eN (x * u) := by simpa only [mul_comm _ u] using contEN u
  have hm : AEStronglyMeasurable (fun x : ℝ => ∫ y : ℝ, ρ y * kSq u x y) vol := by
    rw [funext (iKE hρ0 hρ1 hρint u)]; exact (continuous_const.sub (continuous_const.mul (Complex.reCLM.continuous.comp
      (hc.mul continuous_const)))).aestronglyMeasurable
  refine (hρ1.const_mul 4).mono' (hρ1.aestronglyMeasurable.mul hm) (ae_of_all _ fun x => ?_); have h0 : 0 ≤ ∫ y, ρ y *
    kSq u x y := integral_nonneg fun y => mul_nonneg (hρ0 y) (sN _)
  have h4 : ∫ y, ρ y * kSq u x y ≤ 4 := (integral_mono (iMK hρ0 hρ1 u x) (hρ1.const_mul 4) fun y => by
    nlinarith [kSqLe4 u x y, hρ0 y]).trans_eq (by rw [integral_const_mul, hρint, mul_one])
  rw [norm_of_nonneg (mul_nonneg (hρ0 x) h0)]; nlinarith [hρ0 x]
private theorem oSS (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρint : ∫ x, ρ x = 1) (u₁ u₂ : ℝ) : (1 - ‖aF (rC ρ)
    (u₁ + u₂)‖ ^ 2 ≤ 2 * (1 - ‖aF (rC ρ) u₁‖ ^ 2) + 2 * (1 - ‖aF (rC ρ) u₂‖ ^ 2)) ∧ (1 - ‖aF (rC ρ) (-u₁)‖ ^ 2 = 1
    - ‖aF (rC ρ) u₁‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [oSD hρ0 hρ1 hρint (u₁ + u₂), oSD hρ0 hρ1 hρint u₁, oSD hρ0 hρ1 hρint u₂]; have hy := iMK hρ0 hρ1; have hx :=
      iOK hρ0 hρ1 hρint; let I (u x : ℝ) := ∫ y, ρ y * kSq u x y
    have hmid : ∀ x, ρ x * I (u₁ + u₂) x ≤ 2 * (ρ x * I u₁ x) + 2 * (ρ x * I u₂ x) := fun x => by
      have hly : I (u₁ + u₂) x ≤ 2 * I u₁ x + 2 * I u₂ x :=
        (integral_mono (hy (u₁ + u₂) x) (((hy u₁ x).const_mul 2).add ((hy u₂ x).const_mul 2)) fun y => by
          dsimp only [Pi.add_apply]; nlinarith [kSqSub u₁ u₂ x y, hρ0 y]).trans_eq (by
            change (∫ y, 2 * (ρ y * kSq u₁ x y) + 2 * (ρ y * kSq u₂ x y)) = _; rw [integral_add ((hy u₁ x).const_mul 2)
              ((hy u₂ x).const_mul 2), integral_const_mul, integral_const_mul])
      nlinarith [hρ0 x]
    have htot : ∫ x, ρ x * I (u₁ + u₂) x ≤ 2 * (∫ x, ρ x * I u₁ x) + 2 * (∫ x, ρ x * I u₂ x) :=
      (integral_mono (hx (u₁ + u₂)) (((hx u₁).const_mul 2).add ((hx u₂).const_mul 2)) hmid).trans_eq (by
        change (∫ x, 2 * (ρ x * I u₁ x) + 2 * (ρ x * I u₂ x)) = _; rw [integral_add ((hx u₁).const_mul 2)
          ((hx u₂).const_mul 2), integral_const_mul, integral_const_mul])
    linarith
  · have hconj : aF (rC ρ) (-u₁) = starC (aF (rC ρ) u₁) := by
      simp only [angularFourier, fReal, smul_eq_mul, ← integral_conj]; congr 1; ext t; simp only [map_mul,
        ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, rC]; congr 2; push_cast; ring
    rw [hconj, norm_conj]
private theorem iRB (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρ_zero : aF (rC ρ) 0 = 1) : (∫ x, ρ x = 1) ∧ ∀ u,
    ‖aF (rC ρ) u‖ ^ 2 ≤ 1 := by
  have hρint : ∫ x, ρ x = 1 := by
    have h0 : aF (rC ρ) 0 = Complex.ofRealCLM (∫ x, ρ x) := by
      rw [← Complex.ofRealCLM.integral_comp_comm hρ1]; simp [angularFourier, fReal, rC]
    rw [hρ_zero] at h0; exact Complex.ofReal_injective h0.symm
  refine ⟨hρint, fun u => ?_⟩; have h1 : ‖aF (rC ρ) u‖ ≤ 1 :=
    ((by simpa [angularFourier] using norm_fourier_le_integral_norm (k := rC ρ) _ : _ ≤ ∫ x, ‖rC ρ x‖).trans_eq
    (by congr 1; ext x; simp [rC, norm_of_nonneg (hρ0 x)])).trans_eq hρint; nlinarith [norm_nonneg (aF (rC ρ) u)]
private theorem aPy {η : ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρ_zero : aF (rC ρ) 0 = 1) (hsumm : ∀ ω,
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - ‖aF (rC ρ) (r2 ^ (-((k : ℤ) + 1)) * (ω - η))‖ ^ 2)) : ∃ C_S : ℝ, 0 <
    C_S ∧ ∀ u : ℝ, ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - ‖aF (rC ρ) (r2 ^ (-((k : ℤ) + 1)) * u)‖ ^ 2) ≤ C_S * (1 + |u|) ^
    2 := by
  obtain ⟨hρint, hbd⟩ := iRB hρ0 hρ1 hρ_zero; let d (u : ℝ) := 1 - ‖aF (rC ρ) u‖ ^ 2; let t (k : ℕ) (u : ℝ) :=
    ((k + 1 : ℕ) : ℝ) * d (r2 ^ (-((k : ℤ) + 1)) * u); have hd0 : ∀ u, 0 ≤ d u := fun u => by linarith [hbd u]
  have hsu : ∀ u, Summable fun k : ℕ => t k u := fun u => by simpa [t, d, add_sub_cancel] using hsumm (u + η)
  let S (u : ℝ) := ∑' k : ℕ, t k u; have hS_even : ∀ u, S (-u) = S u := fun u => tsum_congr fun k => by
    dsimp only [t]; rw [mul_neg]; exact congrArg _ (oSS hρ0 hρ1 hρint _ 0).2
  have hS_sub : ∀ u₁ u₂, S (u₁ + u₂) ≤ 2 * S u₁ + 2 * S u₂ := fun u₁ u₂ => by
    refine ((hsu (u₁ + u₂)).tsum_le_tsum (fun k => ?_) (((hsu u₁).mul_left 2).add ((hsu u₂).mul_left 2))).trans_eq
      (by rw [Summable.tsum_add ((hsu u₁).mul_left 2) ((hsu u₂).mul_left 2), tsum_mul_left, tsum_mul_left])
    have hsub := (oSS hρ0 hρ1 hρint (r2 ^ (-((k : ℤ) + 1)) * u₁) (r2 ^ (-((k : ℤ) + 1)) * u₂)).1
    rw [← mul_add] at hsub; nlinarith [mlL hsub (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
  let F : ℕ → Set ℝ := fun N => {u : ℝ | ∀ n : ℕ, ∑ k ∈ range n, t k u ≤ N}
  have hFc : ∀ N, IsClosed (F N) := fun N => by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (continuous_finsetSum _ fun _ _ =>
      continuous_const.mul ((continuous_const.sub ((cAF hρ1.ofReal).norm.pow 2)).comp (by fun_prop))) continuous_const
  have hFcov : ⋃ N : ℕ, F N = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; obtain ⟨N, hN⟩ := exists_nat_ge (S u); exact ⟨N,
      fun n => ((hsu u).sum_le_tsum (range n) fun _ _ => mul_nonneg (by positivity) (hd0 _)).trans hN⟩
  obtain ⟨N, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hFc hFcov; rcases Metric.isOpen_iff.mp isOpen_interior
    u₀ hu₀ with ⟨δ, hδ_pos, hball⟩; have hS_ball : ∀ u ∈ Metric.ball u₀ δ, S u ≤ N := fun u hu => le_of_tendsto (hsu
    u).hasSum.tendsto_sum_nat (Eventually.of_forall (interior_subset (hball hu)))
  have hS0 : ∀ v, |v| < δ → S v ≤ 4 * (N : ℝ) := fun v hv => by
    have h1 := hS_ball (u₀ + v) (by simpa [Metric.mem_ball, dist_eq_norm, norm_eq_abs] using hv); have h2 := hS_ball u₀
      (Metric.mem_ball_self hδ_pos); have hsub := hS_sub (u₀ + v) (-u₀); rw [show u₀ + v + -u₀ = v by ring,
      hS_even] at hsub; linarith
  have hSdbl : ∀ k : ℕ, ∀ w, S (r2 ^ k * w) ≤ (4 : ℝ) ^ k * S w := fun k w => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r2 ^ (k + 1) * w = r2 ^ k * w + r2 ^ k * w by rw [pow_succ']; ring, pow_succ']; nlinarith [hS_sub
        (r2 ^ k * w) (r2 ^ k * w)]
  let A : ℝ := 4 * (N : ℝ); let B : ℝ := 16 * (N : ℝ) / δ ^ 2; let C_S : ℝ := max (max A B) 1; refine ⟨C_S,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u => ?_⟩
  by_cases hu : |u| < δ
  · nlinarith [hS0 u hu, (show (1 : ℝ) ≤ (1 + |u|) ^ 2 by nlinarith [abs_nonneg u]), (le_max_left A B).trans
      (le_max_left _ 1), lt_of_lt_of_le zero_lt_one (le_max_right (max A B) 1)]
  · push Not at hu
    classical
    have hex : ∃ m : ℕ, |u| / δ < r2 ^ m := pow_unbounded_of_one_lt (|u| / δ) (by norm_num : (1 : ℝ) < 2); let m :=
      Nat.find hex; have hms : |u| / δ < r2 ^ m := Nat.find_spec hex; have hm_ne : m ≠ 0 := fun h0 => by
        rw [h0, pow_zero] at hms; linarith [(div_lt_one hδ_pos).mp hms]
    have hm_min : r2 ^ (m - 1) ≤ |u| / δ := by
      by_contra hlt; push Not at hlt; exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos) hlt
    let w := u / r2 ^ m; have hw_lt : |w| < δ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r2 ^ m), div_lt_iff₀ (by positivity : (0 : ℝ) < r2 ^ m)]
      linarith [(div_lt_iff₀ hδ_pos).mp hms]
    have h2m : r2 ^ m ≤ 2 * |u| / δ :=
      (by conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm_ne)), pow_succ'] : r2 ^ m = 2 *
      r2 ^ (m - 1)).trans_le ((by gcongr : 2 * r2 ^ (m - 1) ≤ 2 * (|u| / δ)).trans_eq (by ring)); have hp4 : (4 : ℝ) ^
      m = (r2 ^ m) ^ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hle1 : S u ≤ B * |u| ^ 2 := by
      have hu_eq : u = r2 ^ m * w := by { dsimp only [w]; field_simp [pow_ne_zero m two_ne_zero] }; rw [hu_eq]
      have h1 : S (r2 ^ m * w) ≤ (2 * |u| / δ) ^ 2 * A := (hSdbl m w).trans <| by
        rw [hp4]; exact mul_le_mul (pLe2 (by positivity) h2m 2) (hS0 w hw_lt)
          (tsum_nonneg fun _ => mul_nonneg (by positivity) (hd0 _)) (by positivity)
      exact h1.trans_eq (by rw [← hu_eq]; dsimp only [A, B]; ring)
    exact hle1.trans (mul_le_mul ((le_max_right A B).trans (le_max_left _ 1)) (pLe2 (abs_nonneg _)
      (le_add_of_nonneg_left zero_le_one) 2) (sN _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le)
end KernelBaire
/-! ### Section 2.4: Admissibility Layer Decay Inequality -/
private theorem eMC {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) (h : a * b ≤ a * c) : b ≤ c := by
  calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (a * c) := mlL h bot_le
    _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
private theorem tpC {b c : ℝ≥0∞} (h : twopi * b ≤ twopi * c) : b ≤ c := eMC tp0 ofReal_ne_top h
private theorem ennreal_tsum_subtype_add_compl {α : Type*} (s : Set α) (f : α → ℝ≥0∞) : (∑' x : s, f x) + (∑' x : ↥sᶜ,
    f x) = ∑' x, f x := by
  rw [tsum_subtype s f, tsum_subtype sᶜ f, ← eTAdd]; congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]
private theorem ennreal_tsum_ite_subtype_eq {α : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℝ≥0∞) : (∑' a : α, if
    P a then f a else 0) = ∑' a : {a : α // P a}, f a.1 := by
  change (∑' a : α, if P a then f a else 0) = ∑' a : ↥{a | P a}, f a.1; rw [tsum_subtype {a | P a} f]; exact tsum_congr
    fun a => by by_cases ha : P a <;> simp [ha]
private theorem tSn {α : Type*} (m : ℕ) (f : (Fin (m + 1) → α) → ℝ≥0∞) : ∑' p : Fin (m + 1) → α, f p = ∑' q : Fin m →
    α, ∑' r : α, f (Fin.snoc q r) := by
  let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) := ⟨fun qp => Fin.snoc qp.1 qp.2, fun p => (Fin.init p, p (Fin.last m)),
    fun _ => Prod.ext (by ext _; simp) (by simp), Fin.snoc_init_self⟩; rw [← e.tsum_eq]; exact ENNReal.tsum_prod (f :=
    fun q r => f (Fin.snoc q r))
private theorem memLp_two_modulusLayer {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (j : ℤ) : MemLp (modulusLayer ψ j u) 2 volume := by
  have hw := (yL2 hu (hψ.integrable_dilate_left j)).1; exact hw.mono (continuous_ofReal.comp_aestronglyMeasurable
    hw.aestronglyMeasurable.norm) (ae_of_all _ fun _ => by simp [modulusLayer])
local notation "mM2" => memLp_two_modulusLayer
section AdmDecay
variable {ψ φ : ℝ → ℂ} {ρ : ℝ → ℝ} {η α : ℝ}
private def modSig (c : ℝ) (k : ℝ → ℂ) (x : ℝ) : ℂ := Complex.exp (((c * x : ℝ) : ℂ) * Complex.I) * k x
private theorem intModSig {k : ℝ → ℂ} (hk : Integrable k vol) (c : ℝ) : Integrable (modSig c k) vol := hk.norm.mono'
    ((by simpa only [eN, neg_mul, neg_neg] using contEN (-c) : Continuous fun t : ℝ => Complex.exp (((c * t : ℝ) : ℂ) *
    Complex.I)).aestronglyMeasurable.mul hk.aestronglyMeasurable) (ae_of_all _ fun _ => by
      dsimp only [modSig]; rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
private theorem aFModSig (c : ℝ) (k : ℝ → ℂ) (ω : ℝ) : aF (modSig c k) ω = aF k (ω - c) := by
  simp only [angularFourier, fReal, modSig, smul_eq_mul]; congr 1; ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 1
  have hpi : 2 * π ≠ 0 := by { positivity }
  rw [show -2 * π * t * ((ω - c) / (2 * π)) = -2 * π * t * (ω / (2 * π)) + c * t by
    field_simp [hpi]; ring]; push_cast; ring
private theorem cMA {w : ℝ → ℂ} (hw : MemLp w 2 vol) {k : ℝ → ℝ} (hk0 : ∀ t, 0 ≤ k t) (hk1 : Integrable k vol) (c : ℝ)
    : ∀ᵐ x ∂vol, ‖cv w (modSig c (rC k)) x‖ₑ ^ 2 ≤ ‖cv (fun v => (‖w v‖ : ℂ)) (rC k) x‖ₑ ^ 2 := by
  have hm_abs : MemLp (fun v => (‖w v‖ : ℂ)) 2 vol := hw.mono (continuous_ofReal.comp_aestronglyMeasurable
    hw.aestronglyMeasurable.norm) (ae_of_all _ fun _ => by simp); filter_upwards [convolution_ae_integrable hm_abs
    hk1.ofReal] with x hx; rw [enSq, enSq]; refine ofRL (pLe2 (nN _) ?_ 2); have hx_r : Integrable (fun v => ‖w v‖ * k
    (x - v)) vol := hx.norm.congr (ae_of_all _ fun _ => by simp [norm_of_nonneg (hk0 _)])
  have hr_eq : cv (fun v => (‖w v‖ : ℂ)) (rC k) x = ((∫ v, ‖w v‖ * k (x - v) : ℝ) : ℂ) := by
    simp only [cv, convolution_def, lsmul_apply, smul_eq_mul]; rw [show (fun v => ((‖w v‖ : ℝ) : ℂ) * rC k (x - v)) =
      fun v => Complex.ofRealCLM (‖w v‖ * k (x
      - v)) by ext _; simp [rC], Complex.ofRealCLM.integral_comp_comm hx_r]; rfl
  rw [hr_eq, norm_real, norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (hk0 _))]; simp only [cv,
    convolution_def, lsmul_apply, smul_eq_mul]
  exact (norm_integral_le_integral_norm _).trans_eq (congrArg _ <| funext fun v => by
    dsimp only [modSig, rC]; rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, norm_of_nonneg (hk0 _)])
private theorem cMD {w : ℝ → ℂ} (hw : MemLp w 2 vol) (hρ0 : ∀ t, 0 ≤ ρ t) (hρ1 : Integrable ρ vol) (s : ℤ) (c : ℝ) : ∀ᵐ
    x ∂vol, ‖cv w (modSig c (dilate (rC ρ) s)) x‖ₑ ^ 2 ≤ ‖cv (fun v => (‖w v‖ : ℂ)) (dilate (rC ρ) s) x‖ₑ ^ 2 := by
  let ks : ℝ → ℝ := fun t => r2 ^ s * ρ (r2 ^ s * t)
  have hks0 : ∀ t, 0 ≤ ks t := fun _ => mul_nonneg (by positivity) (hρ0 _)
  have hks1 : Integrable ks vol := (hρ1.comp_mul_left' (by positivity : r2 ^ s ≠ 0)).const_mul (r2 ^ s); have heq : rC
    ks = dilate (rC ρ)
    s := by ext t; simp only [rC, ks, dilate, Complex.ofReal_mul]; rw [← complex_two_zpow_eq_ofReal s]
  simpa only [heq] using cMA hw hks0 hks1 c
private theorem lCR (hψ : IsScatteringWavelet ψ φ) (hρ1 : Integrable ρ vol) (hρ_le : ∀ ω, ‖aF (rC ρ) ω‖ ≤ ‖aF φ
    (2 * ω)‖) {h : ℝ → ℂ} (hh : MemLp h 2 vol) (s : ℤ) : E2 (cv h (dilate (rC ρ) s)) ≤ E2 (cv h (lowPass φ (1
    - s))) := by
  have hρc : Integrable (rC ρ) vol := hρ1.ofReal; have hρ_int := integrable_dilate hρc s; have hφ_int :=
    hψ.integrable_lowPass_right (1 - s); refine tpC ?_; dsimp only [E2, cv]; rw [pCv hh hρ_int (yL2 hh hρ_int).1, pCv
    hh hφ_int (yL2 hh hφ_int).1]; refine lintegral_mono fun ω => mlL ?_ bot_le
  rw [angularFourier_dilate hρc s ω, angularFourier_lowPass hψ.integrable_right (1 - s) ω, enSq, enSq]; have hle :=
    hρ_le (r2 ^ (-s) * ω); rw [show 2 * (r2 ^ (-s) * ω) = r2 ^ (1 - s) *
    ω by rw [show (1 - s : ℤ) = (-s) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]; ring] at hle; exact ofRL (pLe2 (nN
    _) hle 2)
private def admS (ρ : ℝ → ℝ) (u : ℝ) : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 - ‖aF (rC ρ) (r2 ^ (-((k : ℤ) + 1)) * u)‖
    ^ 2)
private def sPW (ψ : ℝ → ℂ) (W : ℝ → ℝ) (j : ℤ) (ω : ℝ) : ℝ := q2 * (W (r2 ^ (-j) * ω) * ‖aF ψ (r2 ^ (-j) * ω)‖ ^ 2 + W
    (-(r2 ^ (-j) * ω)) * ‖aF ψ (-(r2 ^ (-j) * ω))‖ ^ 2)
private structure AdmCtx (ψ φ : ℝ → ℂ) (ρ : ℝ → ℝ) (η α : ℝ) : Prop where
  hsw : IsScatteringWavelet ψ φ
  hρ0 : ∀ x, 0 ≤ ρ x
  hρ1 : Integrable ρ volume
  hρ_le : ∀ ω, ‖aF (rC ρ) ω‖ ≤ ‖aF φ (2 * ω)‖
  hρ_zero : aF (rC ρ) 0 = 1
  hρ_summ : ∀ ω, Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (1 - ‖aF (rC ρ) ((2 : ℝ) ^ (-((k : ℤ) + 1)) * (ω - η))‖ ^ 2)
  hα_pos : 0 < α
  hadm : ∀ ω : ℝ, 1 ≤ |ω| → |ω| ≤ 2 → α ≤ ∑' j : ℤ, 2 * sPW ψ (admissibilityFunction ρ η) j ω
private theorem aS0 (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : Integrable ρ vol) (hρ_zero : aF (rC ρ) 0 = 1) (u : ℝ) : 0 ≤ admS ρ u :=
    tsum_nonneg fun k => mul_nonneg (by positivity) (by linarith [(iRB hρ0 hρ1 hρ_zero).2 (r2 ^ (-((k : ℤ) + 1)) * u)])
private theorem sW0 {W : ℝ → ℝ} (hW : ∀ u, 0 ≤ W u) (j : ℤ) (ω : ℝ) : 0 ≤ sPW ψ W j ω := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (hW _) (sN _)) (mul_nonneg (hW _) (sN _)))
private theorem cSW (hψ : IsScatteringWavelet ψ φ) {W : ℝ → ℝ} (hW : Continuous W) (j : ℤ) : Continuous (sPW ψ W j) :=
    continuous_const.mul (((hW.comp (by fun_prop)).mul (((cAF hψ.integrable_left).comp (by fun_prop)).norm.pow 2)).add
    ((hW.comp (by fun_prop)).mul (((cAF hψ.integrable_left).comp (by fun_prop)).norm.pow 2)))
private theorem amO {u : ℝ → ℂ} (hu : MemLp u 2 vol) {f : ℝ → ℝ} (hf : Measurable f) : AEMeasurable (fun ω => ‖aF2 u hu
    ω‖ₑ ^ 2 * ofR (f ω)) vol := ((amAF2 hu).enorm.pow_const 2).mul (ENNReal.continuous_ofReal.measurable.comp
    hf).aemeasurable
private theorem sZW (hψ : IsScatteringWavelet ψ φ) {C_w : ℝ} (hCw : 0 ≤ C_w) {W : ℝ → ℝ} (hW : ∀ u, |W u| ≤ C_w *
    (1 + |u|) ^ 2) {ω : ℝ} (hω : ω ≠ 0) : Summable fun j : ℤ => 2 * sPW ψ W j ω := by
  obtain ⟨⟨_, M₁, M₂, _, _, _, _, hlin, hquad⟩, _⟩ := hψ.fourier_decay_bounds; let T (s : ℝ) := W s * ‖aF ψ s‖ ^ 2
  have hpos : ∀ c : ℝ, |c| = 1 → Summable fun n : ℕ => T (c * (r2 ^ (-(n : ℤ)) * ω)) := fun c hc => by
    refine ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (C_w * (1 + |ω|) ^ 2
      * M₁ ^ 2 * |ω| ^ 2)).of_norm_bounded fun n => ?_
    let u := c * (r2 ^ (-(n : ℤ)) * ω); have h2n : r2 ^ (-(n : ℤ)) = q2 ^
      n := by rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    have hua : |u| = q2 ^ n *
      |ω| := by simp only [u, abs_mul, hc, one_mul, h2n, abs_of_nonneg (by positivity : 0 ≤ q2 ^ n)]
    have hule : |u| ≤ |ω| := by rw [hua]; exact mul_le_of_le_one_left (abs_nonneg ω) (pow_le_one₀ (by norm_num) (by
      norm_num))
    have hsq : ‖aF ψ u‖ ^ 2 ≤ M₁ ^ 2 * |ω| ^ 2 * (1 / 4 : ℝ) ^ n := (pLe2 (nN _) (hlin u) 2).trans_eq <| by
      rw [hua, mul_pow, mul_pow, show (q2 ^ n) ^ 2 = (1 / 4 : ℝ) ^ n by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]
      ring
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖aF ψ u‖))]
    exact ((mul_le_mul (hW u) hsq (sN _) (by positivity)).trans
      (by gcongr : _ ≤ (C_w * (1 + |ω|) ^ 2) * (M₁ ^ 2 * |ω| ^ 2 * (1 / 4 : ℝ) ^ n))).trans_eq (by ring)
  have hneg : ∀ c : ℝ, |c| = 1 → Summable fun n : ℕ => T (c * (r2 ^ ((n + 1 : ℕ) : ℤ) * ω)) := fun c hc => by
    have hωp : 0 < |ω| := abs_pos.mpr hω; let B : ℝ := C_w * (|ω| + 1) ^ 2 * M₂ ^ 2 / |ω| ^ 4
    refine ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left B).of_norm_bounded
      fun n => ?_
    let u := c * (r2 ^ ((n + 1 : ℕ) : ℤ) * ω); have hua : |u| = r2 ^ (n + 1) *
      |ω| := by simp only [u, abs_mul, hc, one_mul, zpow_natCast, abs_of_pos (by positivity : (0 : ℝ) < r2 ^ (n + 1))]
    have h1u : 1 + |u| ≤ r2 ^ (n + 1) * (|ω| +
      1) := by have : (1 : ℝ) ≤ r2 ^ (n + 1) := one_le_pow₀ one_le_two; nlinarith
    have hsq : ‖aF ψ u‖ ^ 2 ≤ M₂ ^ 2 / |u| ^ 4 := by
      have h := pLe2 (mul_nonneg (sN _) (nN _)) (by simpa [sq_abs] using hquad u : |u| ^ 2 * ‖aF ψ u‖ ≤ M₂) 2
      rw [mul_pow, ← pow_mul] at h; exact (le_div_iff₀' (by rw [hua]; positivity : 0 < |u| ^ 4)).mpr h
    have h4n : (r2 ^ (n + 1)) ^ 2 / (r2 ^ (n + 1)) ^ 4 = (1 / 4 : ℝ) ^ (n + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, one_div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      field_simp [pow_ne_zero _ two_ne_zero]; rw [← pow_add]; congr 1; omega
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖aF ψ u‖))]
    calc |W u| * ‖aF ψ u‖ ^ 2 ≤ (C_w * (1 + |u|) ^ 2) * (M₂ ^ 2 / |u| ^ 4) := mul_le_mul (hW u) hsq (sN _)
          (by positivity)
      _ ≤ (C_w * (r2 ^ (n + 1) * (|ω| + 1)) ^ 2) * (M₂ ^ 2 / (r2 ^ (n + 1) * |ω|) ^ 4) := by rw [hua] at h1u ⊢; gcongr
      _ = B * (1 / 4 : ℝ) ^ (n + 1) := by dsimp only [B]; rw [← h4n]; ring
      _ ≤ B * (1 / 4 : ℝ) ^ n := by rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ B * (1 / 4 : ℝ) ^ n by positivity]
  have hc_int : ∀ c : ℝ, |c| = 1 → Summable fun j : ℤ => T (c * (r2 ^ (-j) * ω)) := fun c hc =>
    Summable.of_nat_of_neg_add_one (hpos c hc) ((hneg c hc).congr fun n => by
      simp only [show -(-((n : ℤ) + 1)) = ((n + 1 : ℕ) : ℤ) by omega])
  exact ((hc_int 1 (by simp)).add (hc_int (-1) (by simp))).congr fun _ => by
    simp only [T, one_mul, neg_one_mul, sPW]; ring
private theorem sCME (hψ : IsScatteringWavelet ψ φ) (hρ1 : Integrable ρ vol) (η : ℝ) {u : ℝ → ℂ} (hu : MemLp u 2 vol)
    (hreal : ∀ x, (u x).im = 0) {J : ℤ} (j : Sc J) (t : ℤ) : twopi * E2 (cv (cv u (dilate ψ j.1)) (modSig (r2 ^ j.1 *
    η) (dilate (rC ρ) (j.1 + t)))) = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ (fun v => ‖aF (rC ρ) (r2 ^ (-t) * (v - η))‖ ^
    2) j.1 ω) := by
  let w := cv u (dilate ψ j.1); let κ := modSig (r2 ^ j.1 * η) (dilate (rC ρ) (j.1 + t)); have hw := (yL2 hu
    (hψ.integrable_dilate_left j.1)).1; have hρc : Integrable (rC ρ) vol := hρ1.ofReal; have hκ : Integrable κ vol :=
    intModSig (integrable_dilate hρc _) _; let W : ℝ → ℝ := fun v => ‖aF (rC ρ) (r2 ^ (-t) * (v - η))‖ ^ 2
  have harg : ∀ v : ℝ, r2 ^ (-(j.1 + t)) * (v - r2 ^ j.1 * η) = r2 ^ (-t) * (r2 ^ (-j.1) * v - η) := fun v => by
    rw [neg_add_rev, zpow_add₀ two_ne_zero]; have hzj : r2 ^ (-j.1) * r2 ^ j.1 =
      1 := by rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
    calc _ = r2 ^ (-t) * (r2 ^ (-j.1) * v - (r2 ^ (-j.1) * r2 ^ j.1) * η) := by ring
      _ = _ := by rw [hzj, one_mul]
  have hp : twopi * E2 (cv w κ) = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (W (r2 ^ (-j.1) * ω) * ‖aF ψ (r2 ^ (-j.1) * ω)‖ ^
    2) := by
    rw [pCv hw hκ (yL2 hw hκ).1]; refine lintegral_congr_ae ((angularFourierL2_convolution hu
      (hψ.integrable_dilate_left j.1) hw).mono fun ω h2 => ?_); dsimp only at h2 ⊢; rw [h2, enorm_mul, mul_pow,
      mul_assoc, ← mul_pow, ← enorm_mul]; congr 1; rw [enSq, norm_mul, mul_pow, mul_comm (‖aF _ _‖ ^ 2)]; simp only [W,
      κ, aFModSig, angularFourier_dilate hρc, angularFourier_dilate hψ.integrable_left, harg]
  have hg : AEMeasurable (fun ω => ofR (W (r2 ^ (-j.1) * ω) * ‖aF ψ (r2 ^ (-j.1) * ω)‖ ^ 2)) vol :=
    (ENNReal.continuous_ofReal.comp ((((cAF hρc).comp (by fun_prop)).norm.pow 2).mul (((cAF hψ.integrable_left).comp
    (by fun_prop)).norm.pow 2))).measurable.aemeasurable; refine (symmAvg hu hreal hg hp).trans (lintegral_congr
    fun _ => ?_); rw [mul_neg, ← ofReal_add (by positivity) (by positivity), ← ofReal_mul (by norm_num)]; rfl
private theorem aOm (ctx : AdmCtx ψ φ ρ η α) (J : ℤ) : ∀ᵐ ω ∂vol, Summable (fun j : Sc J => sPW ψ (fun u => admS ρ (u
    - η)) j.1 ω) ∧ Summable (fun j : Sc J => sPW ψ (fun u => ‖aF (rC ρ) (u - η)‖ ^ 2) j.1 ω) ∧ α / 2 + ∑' j : Sc J, sPW
    ψ (fun u => admS ρ (u - η)) j.1 ω ≤ ‖aF φ (r2 ^ J * ω)‖ ^ 2 + ∑' j : Sc J, sPW ψ (fun u => ‖aF (rC ρ) (u - η)‖ ^ 2)
    j.1 ω := by
  have hρ_bd := (iRB ctx.hρ0 ctx.hρ1 ctx.hρ_zero).2; obtain ⟨C_S, _, hS_poly⟩ := aPy ctx.hρ0 ctx.hρ1 ctx.hρ_zero
    ctx.hρ_summ; filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ ω : ℝ ∂volume, ω ≠ 0),
    ctx.hsw.lowPass_add_tsum_dilate_ae_eq_one J, ctx.hsw.2.2.2.2.2] with ω hω ⟨hsumm_lp, hlp⟩ ⟨hlp_tot, _⟩; let Ψ :=
    admissibilityFunction ρ η; let WS := fun u => admS ρ (u - η); let WR := fun u => ‖aF (rC ρ) (u - η)‖ ^ 2
  let cSc := {j : ℤ // ¬ (-J < j)}; obtain ⟨k, hk1, hk2⟩ := exists_int_zpow_mul_mem_Icc hω
  have hadm_ω : α ≤ ∑' j : ℤ, 2 * sPW ψ Ψ j ω := by
    refine ((ctx.hadm _ hk1 hk2).trans_eq ((Equiv.addRight k).tsum_eq _).symm).trans_eq (tsum_congr fun j => ?_)
    have hp : r2 ^ (-(j + k)) * (r2 ^ k * ω) = r2 ^ (-j) * ω := (by
      rw [show -(j + k) = -j + (-k) by ring, zpow_add₀ two_ne_zero, mul_assoc, ← mul_assoc (r2 ^ (-k)), ← zpow_add₀
        two_ne_zero, neg_add_cancel, zpow_zero, one_mul]); simp only [Equiv.coe_addRight, sPW, Ψ, hp]
  have hW_S : ∀ u, |WS u| ≤ C_S * (1 + |η|) ^ 2 * (1 + |u|) ^ 2 := fun u => by
    rw [abs_of_nonneg (aS0 ctx.hρ0 ctx.hρ1 ctx.hρ_zero (u - η))]
    exact ((hS_poly (u - η)).trans (by gcongr; have := abs_sub u η; nlinarith [abs_nonneg u, abs_nonneg η] :
      _ ≤ C_S * ((1 + |η|) * (1 + |u|)) ^ 2)).trans_eq (by ring)
  have hS_z := ((sZW ctx.hsw (by positivity) hW_S hω).mul_left q2).congr fun _ => by ring
  have hR_z := ((sZW ctx.hsw (C_w := 1) (W := WR) (by norm_num) (fun
    u => by rw [abs_of_nonneg (sq_nonneg _)]; exact (hρ_bd _).trans (by
      nlinarith [abs_nonneg u])) hω).mul_left q2).congr fun _ => by ring
  have hΨ_z : Summable fun j : ℤ => sPW ψ Ψ j ω := (hR_z.sub hS_z).congr fun _ => by
    simp only [sPW, Ψ, WS, WR, admissibilityFunction, admS]; ring
  refine ⟨hS_z.subtype _, hR_z.subtype _, ?_⟩; have hspΨ : (∑' j : Sc J, sPW ψ Ψ j.1 ω) + (∑' j : cSc, sPW ψ Ψ j.1 ω) =
    ∑' j : ℤ, sPW ψ Ψ j ω := hΨ_z.tsum_subtype_add_tsum_subtype_compl {j : ℤ | -J < j}
  have hcompl_le : (∑' j : cSc, sPW ψ Ψ j.1 ω) ≤ ∑' j : cSc, sPW ψ (fun _ => 1) j.1 ω := by
    refine (hΨ_z.subtype _).tsum_le_tsum (fun j => ?_) (((hsumm_lp.subtype _).mul_left q2).congr fun _ => by simp [sPW])
    have h1 : ∀ u, Ψ u ≤ 1 := fun u => by
      have hs := aS0 ctx.hρ0 ctx.hρ1 ctx.hρ_zero (u - η); have hb := hρ_bd (u - η); simp only [Ψ,
        admissibilityFunction, admS] at hs hb ⊢; linarith
    simp only [sPW, one_mul]; exact mlL (add_le_add (mul_le_of_le_one_left (sN _) (h1 _)) (mul_le_of_le_one_left (sN _)
      (h1 _))) (by norm_num)
  have hcompl_lp : (∑' j : cSc, sPW ψ (fun _ => 1) j.1 ω) = ‖aF φ (r2 ^ J * ω)‖ ^ 2 := by
    have hsp := (hsumm_lp.mul_left q2).tsum_subtype_add_tsum_subtype_compl {j : ℤ | -J < j}
    simp only [tsum_mul_left] at hsp hlp_tot ⊢
    have h2 : ∑' j : cSc, sPW ψ (fun _ => 1) j.1 ω = q2 * ∑' j : cSc, (‖aF ψ (r2 ^ (-j.1) * ω)‖ ^ 2 + ‖aF ψ
      (-(r2 ^ (-j.1) * ω))‖ ^ 2) := by { rw [← tsum_mul_left]; congr 1; ext _; simp [sPW] }
    change q2 * (∑' j : Sc J, _) + q2 * (∑' j : cSc, _) = _ at hsp; linarith
  have hhi_eq : (∑' j : Sc J, sPW ψ Ψ j.1 ω) = (∑' j : Sc J, sPW ψ WR j.1 ω) - ∑' j : Sc J, sPW ψ WS j.1 ω := by
    have hRs : Summable fun j : Sc J => sPW ψ WR j.1 ω := hR_z.subtype _
    have hSs : Summable fun j : Sc J => sPW ψ WS j.1 ω := hS_z.subtype _
    rw [← hRs.tsum_sub hSs]; congr 1; ext _; simp only [sPW, Ψ, WS, WR, admissibilityFunction, admS]; ring
  rw [tsum_mul_left] at hadm_ω; linarith
private theorem aHd (ctx : AdmCtx ψ φ ρ η α) (J : ℤ) {u : ℝ → ℂ} (hu : MemLp u 2 vol) (hreal : ∀ x, (u x).im = 0) (j :
    Sc J) : ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ (fun v => ‖aF (rC ρ) (v - η)‖ ^ 2) j.1 ω) ≤ twopi * (E2
    (cv (mL ψ j.1 u) (lowPass φ J)) + ∑' r : {r : ℤ // -J < r ∧ r < j.1}, E2 (mL ψ r.1 (mL ψ j.1 u))) := by
  let w := cv u (dilate ψ j.1); let h := mL ψ j.1 u; have hw := (yL2 hu (ctx.hsw.integrable_dilate_left j.1)).1
  have hh := mM2 ctx.hsw hu j.1; have hh_r : ∀ x, (h x).im = 0 := fun _ => by simp [h, modulusLayer]
  have hsym := sCME ctx.hsw ctx.hρ1 η hu hreal j 0; simp only [add_zero, neg_zero, zpow_zero, one_mul] at hsym
  rw [← hsym]; have hlp1 := ctx.hsw.oneLayer_lintegral_eq (1 - j.1) hh hh_r; have hlpJ := ctx.hsw.oneLayer_lintegral_eq
    J hh hh_r
  have hfin_ge : E2 (cv h (lowPass φ (1 - j.1))) ≤ E2 (cv h (lowPass φ J)) + ∑' r : {r : ℤ // -J < r ∧ r < j.1}, E2 (mL
    ψ r.1 h) := by
    let tailSum := ∑' r : Sc (1 - j.1), E2 (mL ψ r.1 h)
    have hsplitJ : ∑' r : Sc J, E2 (mL ψ r.1 h) = (∑' r : {r : ℤ // -J < r ∧ r < j.1}, E2 (mL ψ r.1 h)) + tailSum := by
      let S_lt : Set (Sc J) := {r | r.1 < j.1}; let e1 : {r : ℤ // -J < r ∧ r < j.1} ≃ S_lt := ⟨fun r =>
        ⟨⟨r.1, r.2.1⟩, r.2.2⟩, fun r => ⟨r.1.1, r.1.2, r.2⟩, fun _ => rfl, fun _ => rfl⟩; let e2 : Sc (1 - j.1) ≃
        ↥S_ltᶜ := ⟨fun r => ⟨⟨r.1, by have := j.2; have := r.2; omega⟩, by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_lt, not_lt]; have := r.2; omega⟩, fun r =>
        ⟨r.1.1, by have := r.2; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_lt, not_lt] at this; omega⟩,
        fun _ => rfl, fun _ => rfl⟩; rw [← ennreal_tsum_subtype_add_compl S_lt (fun r => E2 (mL ψ r.1 h))]; exact
        congrArg₂ (· + ·) (e1.tsum_eq fun r => E2 (mL ψ r.1.1 h)).symm (e2.tsum_eq fun r => E2 (mL ψ r.1.1 h)).symm
    have htf : tailSum ≠ ∞ := ((le_add_self.trans hlp1.le).trans_lt (l2Lt hh)).ne
    exact (ENNReal.add_le_add_iff_right htf).mp (show E2 (cv h (lowPass φ (1 - j.1))) + tailSum = (E2 (cv h (lowPass φ
      J)) + ∑' r : {r : ℤ // -J < r ∧ r < j.1}, E2 (mL ψ r.1 h)) + tailSum by
        rw [hlp1, ← hlpJ, hsplitJ, add_assoc]).le
  exact mlL (((lintegral_mono_ae (cMD hw ctx.hρ0 ctx.hρ1 j.1 _)).trans (lCR ctx.hsw ctx.hρ1 ctx.hρ_le hh j.1)).trans
    hfin_ge) bot_le
private theorem aSl (ctx : AdmCtx ψ φ ρ η α) {J : ℤ} {u : ℝ → ℂ} (hu : MemLp u 2 vol) (hreal : ∀ x, (u x).im = 0) (j :
    Sc J) (k : ℕ) : twopi * ∑' r : {r : ℤ // j.1 + (k : ℤ) < r}, E2 (mL ψ r.1 (mL ψ j.1 u)) ≤ ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 *
    ofR (sPW ψ (fun v => 1 - ‖aF (rC ρ) (r2 ^ (-((k : ℤ) + 1)) * (v - η))‖ ^ 2) j.1 ω) := by
  let w := cv u (dilate ψ j.1); let h := mL ψ j.1 u; let s : ℤ := j.1 + ((k : ℤ) + 1); have hw := (yL2 hu
    (ctx.hsw.integrable_dilate_left j.1)).1; have hh := mM2 ctx.hsw hu j.1; have hh_r : ∀ x, (h x).im = 0 :=
    fun _ => by simp [h, modulusLayer]
  have hρ_bd := (iRB ctx.hρ0 ctx.hρ1 ctx.hρ_zero).2
  have hw_sym : twopi * E2 h = ∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ (fun _ => 1) j.1 ω) :=
    (symmModEq ctx.hsw hu hreal j.1).trans (lintegral_congr fun _ => by
      simp_rw [enSq, ← ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), sPW,
        one_mul])
  have hsum_step : twopi * (E2 (cv w (modSig (r2 ^ j.1 * η) (dilate (rC ρ) s))) + ∑' r : {r : ℤ // j.1 + (k : ℤ) < r},
    E2 (mL ψ r.1 h)) ≤ twopi * E2 h := by
    refine mlL ?_ bot_le; let e : {r : ℤ // j.1 + (k : ℤ) < r} ≃ Sc (1 - s) := ⟨fun r =>
      ⟨r.1, by have := r.2; simp only [s]; omega⟩, fun r => ⟨r.1, by have := r.2; simp only [s] at this; omega⟩,
      fun _ => rfl, fun _ => rfl⟩; rw [show (∑' r : {r : ℤ // j.1 + (k : ℤ) < r}, E2 (mL ψ r.1 h)) = ∑' r : Sc (1 - s),
      E2 (mL ψ r.1 h) from e.tsum_eq fun r => E2 (mL ψ r.1 h)]; exact (add_le_add ((lintegral_mono_ae (cMD hw ctx.hρ0
      ctx.hρ1 s _)).trans (lCR ctx.hsw ctx.hρ1 ctx.hρ_le hh s)) le_rfl).trans (ctx.hsw.oneLayer_lintegral_eq (1 - s) hh
      hh_r).le
  let Wk : ℝ → ℝ := fun v => ‖aF (rC ρ) (r2 ^ (-((k : ℤ) + 1)) * (v - η))‖ ^ 2
  have hker_ne : (∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ Wk j.1 ω)) ≠ ∞ := by
    have hle : (∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ Wk j.1 ω)) ≤ twopi * E2 h := (by
      rw [hw_sym]; refine lintegral_mono fun ω => mlL (ofRL ?_) bot_le
      simp only [sPW, one_mul]; exact mlL (add_le_add (mul_le_of_le_one_left (sN _) (hρ_bd _)) (mul_le_of_le_one_left
        (sN _) (hρ_bd _))) (by norm_num)); exact (hle.trans_lt (mul_lt_top ofReal_lt_top (l2Lt hh))).ne
  have hm1 := amO hu (cSW ctx.hsw (W := Wk) (((cAF ctx.hρ1.ofReal).comp (by fun_prop)).norm.pow 2) j.1).measurable
  have hsum_diff : (∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ Wk j.1 ω)) + (∫⁻ ω, ‖aF2 u hu ω‖ₑ ^ 2 * ofR (sPW ψ (fun v => 1
    - Wk v) j.1 ω)) = twopi * E2 h := by
    rw [← lintegral_add_left' hm1, hw_sym]; congr 1; ext ω; rw [← mul_add]; congr 1; rw [← ofReal_add (sW0 (fun _ =>
      sq_nonneg _) _ _) (sW0 (fun v => by linarith [hρ_bd (r2 ^ (-((k : ℤ) + 1)) * (v - η))]) _ _)]; congr 1
    simp only [sPW]; ring
  rw [mul_add, sCME ctx.hsw ctx.hρ1 η hu hreal j ((k : ℤ) + 1), ← hsum_diff] at hsum_step
  exact (ENNReal.add_le_add_iff_left hker_ne).mp hsum_step
private theorem aTl (ctx : AdmCtx ψ φ ρ η α) (J : ℤ) {u : ℝ → ℂ} (hu : MemLp u 2 vol) (hreal : ∀ x, (u x).im = 0) (j :
    Sc J) : twopi * ∑' r : {r : ℤ // j.1 < r}, ((r.1 - j.1).toNat : ℝ≥0∞) * E2 (mL ψ r.1 (mL ψ j.1 u)) ≤ ∫⁻ ω, ‖aF2 u
    hu ω‖ₑ ^ 2 * ofR (sPW ψ (fun v => admS ρ (v - η)) j.1 ω) := by
  let h := mL ψ j.1 u; let E (r : ℤ) := E2 (mL ψ r h); let F (ω : ℝ) := ‖aF2 u hu ω‖ₑ ^ 2; have hρ_bd := (iRB ctx.hρ0
    ctx.hρ1 ctx.hρ_zero).2; let Wk (k : ℕ) (v : ℝ) : ℝ := 1 - ‖aF (rC ρ) (r2 ^ (-((k : ℤ) + 1)) * (v - η))‖ ^ 2
  have hwt_le : ∀ r : {r : ℤ // j.1 < r}, ((r.1 - j.1).toNat : ℝ≥0∞) * E r.1 ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (if j.1
    + (k : ℤ) < r.1 then E r.1 else 0) := fun r => by
    have h1 : ((r.1 - j.1).toNat : ℝ≥0∞) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (if j.1 + (k : ℤ) < r.1 then (1 : ℝ≥0∞)
      else 0) := by
      let m := (r.1 - j.1).toNat; have hm : (m : ℝ≥0∞) ≤ ∑ k ∈ range m, ((k + 1 : ℕ) : ℝ≥0∞) := (show (m : ℝ≥0∞) = ∑ _k
        ∈ range m, (1 : ℝ≥0∞) by simp).trans_le (sum_le_sum fun k _ => by exact_mod_cast Nat.succ_pos k)
      exact hm.trans ((sum_le_sum fun k hk => by
        have := Finset.mem_range.mp hk; simp [show j.1 + (k : ℤ) < r.1 by dsimp only [m] at this; omega]).trans
          (sum_le_tsum _))
    exact (mlR h1 bot_le).trans_eq
      (by rw [← ENNReal.tsum_mul_right]; congr 1; ext k; by_cases hk : j.1 + (k : ℤ) < r.1 <;> simp [hk])
  have hm_k : ∀ k : ℕ, AEMeasurable (fun ω => F ω * ofR (sPW ψ (Wk k) j.1 ω)) vol := fun k => amO hu (cSW ctx.hsw
    (continuous_const.sub (((cAF ctx.hρ1.ofReal).comp (by fun_prop)).norm.pow 2)) j.1).measurable
  calc twopi * ∑' r : {r : ℤ // j.1 < r}, ((r.1 - j.1).toNat : ℝ≥0∞) * E r.1 ≤ twopi * ∑' r : {r : ℤ // j.1 < r}, ∑' k
        : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (if j.1 + (k : ℤ) < r.1 then E r.1 else 0) := mlL (eTLe hwt_le) bot_le
    _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (twopi * ∑' r : {r : ℤ // j.1 + (k : ℤ) < r}, E r.1) := by
        rw [eTComm, ← eTMulL]; refine tsum_congr fun k => ?_
        rw [show twopi * (∑' r : {r : ℤ // j.1 < r}, ((k + 1 : ℕ) : ℝ≥0∞) * (if j.1 + (k : ℤ) < r.1 then E r.1 else 0))
          = ((k + 1 : ℕ) : ℝ≥0∞) * (twopi * ∑' r : {r : ℤ // j.1 < r}, if j.1 + (k : ℤ) < r.1 then E r.1 else 0) by
            simp_rw [← eTMulL]; exact tsum_congr fun _ => by ring]
        congr 2; rw [ennreal_tsum_ite_subtype_eq]; exact (⟨fun r => ⟨r.1.1, r.2⟩, fun r =>
          ⟨⟨r.1, by have := r.2; omega⟩, r.2⟩, fun _ => rfl, fun _ => rfl⟩ : {r : {r : ℤ // j.1 < r} // j.1 + (k : ℤ) <
          r.1} ≃ {r : ℤ // j.1 + (k : ℤ) < r}).tsum_eq fun r => E r.1
    _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * _ := eTLe fun k => mlL (aSl ctx hu hreal j k) bot_le
    _ = ∫⁻ ω, F ω * ofR (sPW ψ (fun v => admS ρ (v - η)) j.1 ω) := by
        simp_rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]; rw [← lintegral_tsum fun k => (hm_k
          k).const_mul _]; refine lintegral_congr fun ω => ?_; let a := r2 ^ (-j.1) * ω
        have hs1 := ((ctx.hρ_summ a).mul_right (‖aF ψ a‖ ^ 2)).mul_left q2; have hs2 := ((ctx.hρ_summ (-a)).mul_right
          (‖aF ψ (-a)‖ ^ 2)).mul_left q2
        simp_rw [show ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (F ω * ofR (sPW ψ (Wk k) j.1 ω)) = F ω * ofR (((k + 1 : ℕ) : ℝ) *
          sPW ψ (Wk k) j.1 ω) from fun k => by
            rw [← ofReal_natCast (k + 1), mul_left_comm, ← ofReal_mul (by positivity)], eTMulL]; congr 1
        have hnn : ∀ k : ℕ, 0 ≤ ((k + 1 : ℕ) : ℝ) * sPW ψ (Wk k) j.1 ω := fun k => mul_nonneg (by positivity) (sW0
          (fun v => by linarith [hρ_bd (r2 ^ (-((k : ℤ) + 1)) * (v - η))]) _ _)
        rw [← ofReal_tsum_of_nonneg hnn ((hs1.add hs2).congr fun _ => by simp only [sPW, Wk, a]; ring)]; congr 1
        exact (tsum_congr fun _ => by
          simp only [sPW, Wk, a]; ring : _ = ∑' k : ℕ, ((q2 * (((k + 1 : ℕ) : ℝ) * Wk k a * ‖aF ψ a‖ ^ 2)) +
          (q2 * (((k + 1 : ℕ) : ℝ) * Wk k (-a) * ‖aF ψ (-a)‖ ^ 2)))).trans
          (by rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_mul_right, tsum_mul_right, ← mul_add]; rfl)
private theorem aLy (ctx : AdmCtx ψ φ ρ η α) (J : ℤ) {u : ℝ → ℂ} (hu : MemLp u 2 vol) (hreal : ∀ x, (u x).im = 0) : ofR
    (α / 2) * E2 u + ∑' j : Sc J, ∑' r : {r : ℤ // j.1 < r}, ((r.1 - j.1).toNat : ℝ≥0∞) * E2 (mL ψ r.1 (mL ψ j.1 u)) ≤
    E2 (cv u (lowPass φ J)) + ∑' j : Sc J, (E2 (cv (mL ψ j.1 u) (lowPass φ J)) + ∑' r : {r : ℤ // -J < r ∧ r < j.1}, E2
    (mL ψ r.1 (mL ψ j.1 u))) := by
  let F := fun ω => ‖aF2 u hu ω‖ₑ ^ 2; let WS := fun v => admS ρ (v - η); let WR := fun v => ‖aF (rC ρ) (v - η)‖ ^ 2
  let Φ := fun ω => ‖aF φ (r2 ^ J * ω)‖ ^ 2; have hS0 := aS0 ctx.hρ0 ctx.hρ1 ctx.hρ_zero
  have hm_S : Measurable fun z : ℝ => ofR (admS ρ z) := by
    have hρ_bd := (iRB ctx.hρ0 ctx.hρ1 ctx.hρ_zero).2
    rw [show (fun z => ofR (admS ρ z)) = fun z => ∑' k : ℕ, ofR (((k + 1 : ℕ) : ℝ) * (1 - ‖aF (rC ρ) (r2 ^ (-((k : ℤ) +
      1)) * z)‖ ^ 2)) from funext fun z =>
      ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (by linarith [hρ_bd (r2 ^ (-((k : ℤ) + 1)) * z)]))
        (by simpa [add_sub_cancel] using ctx.hρ_summ (z + η))]
    exact Measurable.tsum fun k => (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (((cAF
      ctx.hρ1.ofReal).comp (by fun_prop)).norm.pow 2)))).measurable
  have hm_tail : ∀ j : Sc J, AEMeasurable (fun ω => F ω * ofR (sPW ψ WS j.1 ω)) vol := fun j => by
    have hmp : ∀ c : ℝ, Measurable fun ω : ℝ => ofR (admS ρ (c * ω - η)) * ofR (‖aF ψ (c * ω)‖ ^ 2) := fun c =>
      (hm_S.comp (by fun_prop)).mul (ENNReal.continuous_ofReal.comp (((cAF ctx.hsw.integrable_left).comp
      (by fun_prop)).norm.pow 2)).measurable
    have hm : Measurable fun ω => ofR (sPW ψ WS j.1 ω) := (by
      rw [show (fun ω => ofR (sPW ψ WS j.1 ω)) = fun ω => ofR q2 * (ofR (admS ρ (r2 ^ (-j.1) * ω - η)) * ofR (‖aF ψ (r2
        ^ (-j.1) * ω)‖ ^ 2) + ofR (admS ρ ((-r2 ^ (-j.1)) * ω - η)) * ofR (‖aF ψ ((-r2 ^ (-j.1)) * ω)‖ ^ 2)) by
        ext ω; have h1 := hS0 (r2 ^ (-j.1) * ω - η); have h2 := hS0 (-(r2 ^ (-j.1) * ω) - η)
        simp only [sPW, WS, neg_mul, ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ofReal_add (mul_nonneg h1 (sq_nonneg
          _)) (mul_nonneg h2 (sq_nonneg _)), ofReal_mul h1, ofReal_mul h2]]
      exact ((hmp _).add (hmp _)).const_mul _); exact ((amAF2 hu).enorm.pow_const 2).mul hm.aemeasurable
  have hm_head : ∀ j : Sc J, AEMeasurable (fun ω => F ω * ofR (sPW ψ WR j.1 ω)) vol := fun j => amO hu (cSW ctx.hsw
    (((cAF ctx.hρ1.ofReal).comp (by fun_prop)).norm.pow 2) j.1).measurable
  have hm_φ : AEMeasurable (fun ω => F ω * ofR (Φ ω)) vol := amO hu (((cAF ctx.hsw.integrable_right).comp
    (by fun_prop)).norm.pow 2).measurable
  have hφ_en : twopi * E2 (cv u (lowPass φ J)) = ∫⁻ ω, F ω * ofR (Φ ω) := (by
    rw [pCv hu (ctx.hsw.integrable_lowPass_right J) (yL2 hu (ctx.hsw.integrable_lowPass_right J)).1]; congr 1; ext ω
    congr 1; rw [angularFourier_lowPass ctx.hsw.integrable_right J ω, enSq]); refine tpC ?_
  calc twopi * (ofR (α / 2) * E2 u + _) = ofR (α / 2) * (twopi * E2 u) + ∑' j : Sc J, twopi * ∑' r : {r : ℤ // j.1 <
        r}, ((r.1 - j.1).toNat : ℝ≥0∞) * E2 (mL ψ r.1 (mL ψ j.1 u)) := by rw [mul_add, ← eTMulL, mul_left_comm]
    _ ≤ (∫⁻ ω, ofR (α / 2) * F ω) + ∑' j : Sc J, ∫⁻ ω, F ω * ofR (sPW ψ WS j.1 ω) := by
        refine add_le_add ?_ (eTLe fun j => aTl ctx J hu hreal j); rw [pL2 hu, ← lintegral_const_mul' _ _ ofReal_ne_top]
    _ = ∫⁻ ω, F ω * (ofR (α / 2) + ∑' j : Sc J, ofR (sPW ψ WS j.1 ω)) := by
        rw [← lintegral_tsum hm_tail, ← lintegral_add_left' (((amAF2 hu).enorm.pow_const 2).const_mul _)]; congr 1
        ext _; rw [eTMulL]; ring
    _ ≤ ∫⁻ ω, F ω * (ofR (Φ ω) + ∑' j : Sc J, ofR (sPW ψ WR j.1 ω)) := by
        refine lintegral_mono_ae ((aOm ctx J).mono fun ω ⟨hsS, hsR, hineq⟩ => mlL ?_ bot_le); have hnnS : ∀ j : Sc J, 0
          ≤ sPW ψ WS j.1 ω := fun _ => sW0 (fun _ => hS0 _) _ _
        have hnnR : ∀ j : Sc J, 0 ≤ sPW ψ WR j.1 ω := fun _ => sW0 (fun _ => sN _) _ _
        rw [← ofReal_tsum_of_nonneg hnnS hsS, ← ofReal_tsum_of_nonneg hnnR hsR, ← ofReal_add (by linarith [ctx.hα_pos])
          (tsum_nonneg hnnS), ← ofReal_add (sq_nonneg _) (tsum_nonneg hnnR)]; exact ofRL hineq
    _ = (∫⁻ ω, F ω * ofR (Φ ω)) + ∑' j : Sc J, ∫⁻ ω, F ω * ofR (sPW ψ WR j.1 ω) := by
        rw [show (fun ω => F ω * (_ + _)) = fun ω => F ω * ofR (Φ ω) + ∑' j : Sc J, F ω * ofR (sPW ψ WR j.1 ω) by
          ext _; rw [mul_add, eTMulL], lintegral_add_left' hm_φ, lintegral_tsum hm_head]
    _ ≤ _ := by rw [mul_add, ← eTMulL, ← hφ_en]; exact add_le_add le_rfl (eTLe fun j => aHd ctx J hu hreal j)
end AdmDecay
/-! ### Section 2.5: Frequency-Drop Potential `weightedTailEnergy` & Cascade Telescoping -/
private def lW (J : ℤ) (j : Sc J) : ℝ≥0∞ := ((j.1 + J).toNat : ℝ≥0∞)
private def wTE (ψ : ℝ → ℂ) (J : ℤ) : ℕ → (ℝ → ℂ) → ℝ≥0∞
  | 0, _ => 0
  | m + 1, f => ∑' p : Fin (m + 1) → Sc J, lW J (p (Fin.last m)) * E2 (P[ψ, J] p f)
private theorem propagator_memLp_two_and_real {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {f : ℝ → ℂ} (hf :
    MemLp f 2 volume) (hreal : ∀ x, (f x).im = 0) {m : ℕ} (p : Fin m → {j : ℤ // -J < j}) : MemLp (propagator
    (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f) 2 volume ∧ ∀ x, (propagator (fun j : {j : ℤ // -J < j} =>
    modulusLayer ψ j) p f x).im = 0 := by
  induction m generalizing f with
  | zero => simp [propagator, hf, hreal]
  | succ m ih =>
    rw [← Fin.cons_self_tail p, propagator_cons]; exact ih (mM2 hψ hf (p 0).1) (fun _ => ofReal_im _) (Fin.tail p)
local notation "pM2" => propagator_memLp_two_and_real
section CascadePotential
variable {ψ φ : ℝ → ℂ} {ρ : ℝ → ℝ} {η α : ℝ}
private abbrev RL2 := {g : ℝ → ℂ // MemLp g 2 volume ∧ ∀ x, (g x).im = 0}
private def rStep (hψ : IsScatteringWavelet ψ φ) (J : ℤ) (j : Sc J) (g : RL2) : RL2 := ⟨mL ψ j.1 g.1, mM2 hψ g.2.1 j.1,
    fun _ => ofReal_im _⟩
private theorem rProp (hψ : IsScatteringWavelet ψ φ) (J : ℤ) : ∀ {n : ℕ} (p : Fin n → Sc J) (g : RL2), (propagator
    (rStep hψ J) p g).1 = P[ψ, J] p g.1
  | 0, _, _ => rfl
  | _ + 1, p, g => by rw [← Fin.cons_self_tail p, propagator_cons, propagator_cons]; exact rProp hψ J _ _
private theorem cWE (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {h : ℝ → ℂ} (hh : MemLp h 2 vol) (hreal : ∀ x, (h x).im = 0)
    (m : ℕ) : ∑ n ∈ range m, ∑' p : Fin n → Sc J, E2 (wS ψ φ J p h) + ∑' p : Fin m → Sc J, E2 (P[ψ, J] p h) = E2 h := by
  simpa only [windowedScattering, cv, rProp] using cascade_eq (fun g : RL2 => E2 (cv g.1 (lowPass φ J))) (fun g :
    RL2 => E2 g.1) (rStep hψ J) (fun g => hψ.oneLayer_lintegral_eq J g.2.1 g.2.2) m ⟨h, hh, hreal⟩
private theorem wTS (ctx : AdmCtx ψ φ ρ η α) (J : ℤ) {g : ℝ → ℂ} (hg : MemLp g 2 vol) (hreal : ∀ x, (g x).im = 0) (k :
    ℕ) : ofR (α / 2) * (∑' q : Fin k → Sc J, E2 (P[ψ, J] q g)) + wTE ψ J (k + 2) g ≤ (∑' q : Fin k → Sc J, E2
    (wS ψ φ J q g)) + (∑' p : Fin (k + 1) → Sc J, E2 (wS ψ φ J p g)) + wTE ψ J (k + 1) g := by
  let U : Sc J → (ℝ → ℂ) → (ℝ → ℂ) := fun j => mL ψ j.1
  let N (q : Fin k → Sc J) (j r : Sc J) : ℝ≥0∞ := E2 (U r (U j (propagator U q g))); let Wgt (j r : Sc J) : ℝ≥0∞ := if
    j.1 < r.1 then ((r.1 - j.1).toNat : ℝ≥0∞) else 0; let Wlt (j r : Sc J) : ℝ≥0∞ := if r.1 < j.1 then 1 else 0
  let S_gt : ℝ≥0∞ := ∑' q, ∑' j, ∑' r, Wgt j r * N q j r; let S_lt : ℝ≥0∞ := ∑' q, ∑' j, ∑' r, Wlt j r * N q j r
  let WS (s : ℕ) := ∑' q : Fin s → Sc J, E2 (wS ψ φ J q g)
  have hg_lt := l2Lt hg; have hS_lt_le : S_lt ≤ E2 g := by
    have h1 : S_lt ≤ ∑' q, ∑' j, ∑' r, N q j r := eTLe fun _ => eTLe fun _ => eTLe fun _ => by
      dsimp only [Wlt]; split_ifs <;> simp
    have h2 : (∑' q, ∑' j, ∑' r, N q j r) = ∑' p : Fin (k + 2) → Sc J, E2 (propagator U p g) := by
      symm; rw [tSn (k + 1), tSn k]; exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by
        simp only [N, propagator_snoc]
    exact (h1.trans_eq h2).trans (le_add_self.trans (cWE ctx.hsw J hg hreal (k + 2)).le)
  have hsum_adm : ofR (α / 2) * (∑' q : Fin k → Sc J, E2 (propagator U q g)) + S_gt ≤ WS k + WS (k + 1) + S_lt := by
    let e_gt (j : Sc J) : {r : ℤ // j.1 < r} ≃ {r : Sc J // j.1 < r.1} := ⟨fun r =>
      ⟨⟨r.1, by have := j.2; have := r.2; omega⟩, r.2⟩, fun r => ⟨r.1.1, r.2⟩, fun _ => rfl, fun _ => rfl⟩; let e_lt (j
      : Sc J) : {r : ℤ // -J < r ∧ r < j.1} ≃ {r : Sc J // r.1 < j.1} := ⟨fun r => ⟨⟨r.1, r.2.1⟩, r.2.2⟩, fun r =>
      ⟨r.1.1, r.1.2, r.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hq_adm : ∀ q : Fin k → Sc J, ofR (α / 2) * E2 (propagator U q g) + ∑' j, ∑' r, Wgt j r * N q j r ≤ E2 (wS ψ φ
      J q g) + ∑' j, (E2 (wS ψ φ J (Fin.snoc q j) g) + ∑' r, Wlt j r * N q j r) := fun q => by
      obtain ⟨hqm, hqr⟩ := pM2 ctx.hsw J hg hreal q; have h1 := aLy ctx J hqm hqr; have hL : (∑' j, ∑' r, Wgt j r * N q
        j r) = ∑' j : Sc J, ∑' r : {r : ℤ // j.1 < r}, ((r.1 - j.1).toNat : ℝ≥0∞) * E2 (mL ψ r.1 (mL ψ j.1 (propagator
        U q g))) := tsum_congr fun j => by
          simp_rw [Wgt, ite_mul, zero_mul, ennreal_tsum_ite_subtype_eq]; exact ((e_gt j).tsum_eq _).symm
      have hR : (∑' j : Sc J, (E2 (cv (mL ψ j.1 (propagator U q g)) (lowPass φ J)) + ∑' r : {r : ℤ // -J < r ∧ r <
        j.1}, E2 (mL ψ r.1 (mL ψ j.1 (propagator U q g))))) = ∑' j, (E2 (wS ψ φ J (Fin.snoc q j) g) + ∑' r, Wlt j r * N
        q j r) :=
        tsum_congr fun j => congrArg₂ (· + ·) (by simp [windowedScattering, cv, U, propagator_snoc]) (by
          simp_rw [Wlt, ite_mul, one_mul, zero_mul, ennreal_tsum_ite_subtype_eq]; exact (e_lt j).tsum_eq (fun r :
            {r : Sc J // r.1 < j.1} => N q j r.1))
      rw [hL]; exact h1.trans_eq (by rw [hR]; rfl)
    have htot := eTLe hq_adm; rw [eTAdd, eTMulL, eTAdd] at htot; refine htot.trans_eq ?_; simp_rw [eTAdd]
    rw [← add_assoc, (tSn k (fun p : Fin (k + 1) → Sc J => E2 (wS ψ φ J p g))).symm]
  have hS_gt_ne : S_gt ≠ ∞ := by
    have hA_bd : ∀ s : ℕ, WS s ≤ E2 g := fun s => (Finset.single_le_sum (f := WS) (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_self s))).trans (le_self_add.trans (cWE ctx.hsw J hg hreal (s + 1)).le)
    exact (((le_add_self.trans hsum_adm).trans (add_le_add (add_le_add (hA_bd k) (hA_bd (k + 1))) hS_lt_le)).trans_lt
      (add_lt_top.mpr ⟨add_lt_top.mpr ⟨hg_lt, hg_lt⟩, hg_lt⟩)).ne
  have hEk1_ge : (∑' q, ∑' j, ∑' r, lW J j * N q j r) ≤ wTE ψ J (k + 1) g := by
    rw [wTE, tSn k]; refine eTLe fun q => eTLe fun j => ?_
    rw [Fin.snoc_last, propagator_snoc, eTMulL]; obtain ⟨hm, hr⟩ := pM2 ctx.hsw J hg hreal (Fin.snoc q j)
    rw [propagator_snoc] at hm hr; exact mlL (le_add_self.trans (ctx.hsw.oneLayer_lintegral_eq J hm hr).le) bot_le
  have hEk2_eq : wTE ψ J (k + 2) g = ∑' q, ∑' j, ∑' r, lW J r * N q j r := by
    rw [wTE, tSn (k + 1), tSn k]; exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by
      simp only [N, U, Fin.snoc_last, propagator_snoc]
  have hwt_ineq : wTE ψ J (k + 2) g + S_lt ≤ S_gt + wTE ψ J (k + 1) g := by
    calc wTE ψ J (k + 2) g + S_lt = ∑' q, ∑' j, ∑' r, (lW J r + Wlt j r) * N q j r := by
          rw [hEk2_eq]; symm; simp_rw [add_mul, eTAdd]; rfl
      _ ≤ ∑' q, ∑' j, ∑' r, (Wgt j r + lW J j) * N q j r := by
          refine eTLe fun _ => eTLe fun j => eTLe fun r => mlR ?_ bot_le
          have hj := j.2; have hr := r.2; dsimp only [Wgt, Wlt]
          by_cases hlt : j.1 < r.1
          · have hnr : ¬ r.1 < j.1 := by omega
            simp only [hlt, hnr, ↓reduceIte, add_zero, lW]; exact_mod_cast
              (by omega : (r.1 + J).toNat ≤ (r.1 - j.1).toNat + (j.1 + J).toNat)
          · by_cases hgt : r.1 < j.1
            · simp only [hlt, hgt, ↓reduceIte, zero_add, lW]; exact_mod_cast
                (by omega : (r.1 + J).toNat + 1 ≤ (j.1 + J).toNat)
            · simp [show r = j from Subtype.ext (by omega)]
      _ = S_gt + ∑' q, ∑' j, ∑' r, lW J j * N q j r := by simp_rw [add_mul, eTAdd]; rfl
      _ ≤ S_gt + wTE ψ J (k + 1) g := add_le_add le_rfl hEk1_ge
  have hfc : S_lt + S_gt ≠ ∞ := (add_lt_top.mpr ⟨(hS_lt_le.trans_lt hg_lt), hS_gt_ne.lt_top⟩).ne
  exact (ENNReal.add_le_add_iff_right hfc).mp (by convert add_le_add hsum_adm hwt_ineq using 1 <;> ring)
end CascadePotential

/-! ### Section 2.6: Bandlimited Approximation, `L²` Minkowski, & Energy Conservation -/
private theorem minkowski_lp2_finset {ι : Type*} (s : Finset ι) (u v : ι → ℝ → ℂ) (hu : ∀ i ∈ s, MemLp (u i) 2 volume)
    (hv : ∀ i ∈ s, MemLp (v i) 2 volume) : (∑ i ∈ s, ∫⁻ x, ‖u i x + v i x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ i ∈ s, ∫⁻ x, ‖u i
    x‖ₑ ^ 2) ^ (1 / 2 : ℝ) + (∑ i ∈ s, ∫⁻ x, ‖v i x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  let U : ι → L2 := fun i => if hi : i ∈ s then (hu i hi).toLp (u i) else 0
  let V : ι → L2 := fun i => if hi : i ∈ s then (hv i hi).toLp (v i) else 0
  let vU : EuclideanSpace ℝ s := WithLp.toLp 2 fun i => ‖U i.1‖; let vV : EuclideanSpace ℝ s := WithLp.toLp 2 fun i =>
    ‖V i.1‖
  have hn_eq : ∀ W : ι → L2, ‖(WithLp.toLp 2 fun i : s => ‖W i.1‖ : EuclideanSpace ℝ s)‖ = (∑ i ∈ s, ‖W i‖ ^ 2) ^ q2 :=
    fun W => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, ← Finset.sum_coe_sort s]; congr 1; exact sum_congr rfl fun _
      _ => by simp
  have hv_le : (∑ i ∈ s, ‖U i + V i‖ ^ 2) ^ q2 ≤ (∑ i ∈ s, ‖U i‖ ^ 2) ^ q2 + (∑ i ∈ s, ‖V i‖ ^ 2) ^ q2 := by
    have h1 : ∑ i ∈ s, ‖U i + V i‖ ^ 2 ≤ ∑ i : s, ((vU + vV) i) ^ 2 := by
      rw [← Finset.sum_coe_sort s]; exact sum_le_sum fun i _ => pLe2 (nN _) (norm_add_le _ _) 2
    have h2 : (∑ i ∈ s, ‖U i + V i‖ ^ 2) ^ q2 ≤ ‖vU + vV‖ := by
      have hn := EuclideanSpace.norm_eq (vU + vV); simp only [norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] at hn; rw [hn]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sN _) h1 (by norm_num)
    exact h2.trans ((norm_add_le vU vV).trans_eq (by rw [hn_eq U, hn_eq V]))
  have hS_en : ∀ i ∈ s, E2 (fun x => u i x + v i x) = ofR (‖U i + V i‖ ^ 2) := fun i hi => by
    rw [ofReal_pow (norm_nonneg _), ← l2Nm (U i + V i)]; refine lintegral_congr_ae ?_; filter_upwards [(hu i
      hi).coeFn_toLp, (hv i hi).coeFn_toLp, coeFn_add (U i) (V i)] with _ h1 h2 h3; simp only [U, V, hi,
      ↓reduceDIte] at h3 ⊢; rw [h3, Pi.add_apply, h1, h2]
  have hW_en : ∀ (w : ι → ℝ → ℂ) (hw : ∀ i ∈ s, MemLp (w i) 2 vol), ∀ i ∈ s, E2 (w i) = ofR (‖(if hi : i ∈ s then (hw i
    hi).toLp (w i) else 0 : L2)‖ ^ 2) := fun w hw i hi => by
    rw [ofReal_pow (norm_nonneg _), ← l2Nm]; exact lintegral_congr_ae ((hw i hi).coeFn_toLp.mono fun _
      hx => by dsimp only; simp only [hi, ↓reduceDIte, hx])
  have hofR : ∀ W : ι → L2, (∑ i ∈ s, ofR (‖W i‖ ^ 2)) ^ q2 = ofR ((∑ i ∈ s, ‖W i‖ ^ 2) ^ q2) := fun _ => by
    rw [← ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg
      _) (by norm_num)]
  rw [sum_congr rfl hS_en, sum_congr rfl (hW_en u hu), sum_congr rfl (hW_en v hv), hofR (fun i => U i + V i), hofR U,
    hofR V, ← ofReal_add (by positivity) (by positivity)]; exact ofRL hv_le
section BandlimitedAndConservation
variable {ψ φ : ℝ → ℂ}
private theorem bAp {f : ℝ → ℂ} (hf : MemLp f 2 vol) (hreal : ∀ x, (f x).im = 0) : ∃ g : ℕ → ℝ → ℂ, (∀ n, MemLp (g n) 2
    vol ∧ ∀ x, (g n x).im = 0) ∧ (∀ n, ∀ hg : MemLp (g n) 2 vol, ∀ᵐ ω ∂vol, 2 * π * ((n + 1 : ℕ) : ℝ) < |ω| → aF2 (g n)
    hg ω = 0) ∧ Tendsto (fun n => E2 (fun x => f x - g n x)) atTop (𝓝 0) := by
  let FT := fourierTransformₗᵢ ℝ ℂ; let F := hf.toLp f; let Fhat := 𝓕 F; have hFhat_ae := fRealAe hf hreal; let I : ℕ →
    Set ℝ := fun n => Set.Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
  let G_fn : ℕ → ℝ → ℂ := fun n => (I n).indicator (Fhat : ℝ → ℂ)
  have hG : ∀ n, MemLp (G_fn n) 2 vol := fun _ => (Lp.memLp Fhat).indicator measurableSet_Icc
  let G : ℕ → L2 := fun n => (hG n).toLp (G_fn n); let H : ℕ → L2 := fun n => FT.symm (G n)
  have hH_conj : ∀ n, conjLp (H n) = H n := fun n => FT.injective <| by
    change 𝓕 (conjLp (H n)) = 𝓕 (H n); rw [fConjEq, show 𝓕 (H n) = G n from FT.apply_symm_apply (G n)]; apply Lp.ext
    filter_upwards [conjSLM.coeFn_compLp' (negLp (G n)), coeFn_compMeasurePreserving (G n) (measurePreserving_neg
      volume), (measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp (hG n).coeFn_toLp, (hG n).coeFn_toLp,
      hFhat_ae] with ξ h1 h2 h3 h4 h5; dsimp only [conjLp, negLp, Function.comp_apply] at h1 h2 h3 ⊢; rw [h1, h2, h3,
      h4]; have hm : -ξ ∈ I n ↔ ξ ∈ I n := by simp only [I, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by
        linarith, by linarith⟩
    by_cases hx : ξ ∈ I n
    · simp [G_fn, Fhat, F, hx, hm.mpr hx, conjSLM, h5]
    · simp [G_fn, hx, show -ξ ∉ I n from fun h => hx (hm.mp h), conjSLM]
  let g : ℕ → ℝ → ℂ := fun n x => (((H n : ℝ → ℂ) x).re : ℂ)
  have hg_ae : ∀ n, g n =ᵐ[volume] (H n : ℝ → ℂ) := fun n => by
    filter_upwards [Lp.ext_iff.mp (hH_conj n), conjSLM.coeFn_compLp' (H n)] with x h1 h2; have hre : starC
      ((H n : ℝ → ℂ) x) = (H n : ℝ → ℂ) x := h2.symm.trans h1; have him' := congrArg Complex.im hre
    simp only [Complex.conj_im] at him'; exact Complex.ext rfl (by linarith : ((H n : ℝ → ℂ) x).im = 0).symm
  have hg_mem : ∀ n, MemLp (g n) 2 vol := fun n => (Lp.memLp (H n)).ae_eq (hg_ae n).symm
  have hg_toLp : ∀ n, (hg_mem n).toLp (g n) = H n := fun n => Lp.ext (by
    filter_upwards [(hg_mem n).coeFn_toLp, hg_ae n] with _ h1 h2; exact h1.trans h2)
  refine ⟨g, fun n => ⟨hg_mem n, fun _ => ofReal_im _⟩, fun n hg' => ?_, ?_⟩
  · have hae : ((𝓕 ((hg_mem n).toLp (g n)) : L2) : ℝ → ℂ) =ᵐ[volume] G_fn n := (Lp.ext_iff.mp
      (by rw [hg_toLp n]; exact FT.apply_symm_apply (G n))).trans (hG n).coeFn_toLp
    filter_upwards [(quasiMeasurePreserving_div_real (by positivity : 2 * π ≠ 0)).ae_eq_comp hae] with ω hω hlt
    have huniq : hg'.toLp (g n) = (hg_mem n).toLp (g n) := Lp.ext
      (by filter_upwards [hg'.coeFn_toLp, (hg_mem n).coeFn_toLp] with _ h1 h2; exact h1.trans h2.symm)
    simp only [angularFourierL2, huniq]; dsimp only [Function.comp_apply] at hω; rw [hω]
    have h2pi : (0 : ℝ) < 2 * π := by { positivity }; have hnout : ω / (2 * π) ∉ I n := (by
      simp only [I, Set.mem_Icc, not_and, not_le]; rcases lt_or_ge ω 0 with hn | hp
      · rw [abs_of_neg hn] at hlt; intro _; linarith [(div_lt_iff₀ h2pi).mpr
          (by linarith : ω < -((n + 1 : ℕ) : ℝ) * (2 * π))]
      · rw [abs_of_nonneg hp] at hlt; intro _; exact (lt_div_iff₀ h2pi).mpr (by linarith)); simp [G_fn, hnout]
  · have hlim : Tendsto (fun n => ∫⁻ ξ, ‖(Fhat : ℝ → ℂ) ξ - G_fn n ξ‖ₑ ^ 2) atTop (𝓝 0) := by
      rw [← lintegral_zero]
      refine tendsto_lintegral_of_dominated_convergence' (fun ξ => ‖(Fhat : ℝ → ℂ) ξ‖ₑ ^ 2) (fun n => ((Lp.memLp
        Fhat).aestronglyMeasurable.sub (hG n).aestronglyMeasurable).enorm.pow_const 2) (fun n => ae_of_all _
        fun ξ => by by_cases hx : ξ ∈ I n <;> simp [G_fn, hx]) (l2Lt (Lp.memLp Fhat)).ne
        (ae_of_all _ fun ξ => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |ξ|) fun n hn => by
          have h1 : |ξ| ≤ ((n + 1 : ℕ) : ℝ) := (Nat.le_ceil |ξ|).trans (by exact_mod_cast Nat.le_succ_of_le hn)
          simp only [G_fn, I, Set.mem_Icc, abs_le.mp h1, and_self, Set.indicator_of_mem, sub_self, enorm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
    refine hlim.congr fun n => Eq.symm <| by
      have hl1 : E2 (fun x => f x - g n x) = E2 ((F - H n : L2) : ℝ → ℂ) := lintegral_congr_ae
        (by filter_upwards [hf.coeFn_toLp, hg_ae n, coeFn_sub F (H n)] with _ h1 h2 h3; rw [h3, Pi.sub_apply, h1, h2])
      have hfsub : 𝓕 (F - H n) = Fhat - G n := (FT.map_sub F (H n)).trans
        (by change 𝓕 F - 𝓕 (H n) = Fhat - G n; rw [show 𝓕 (H n) = G n from FT.apply_symm_apply (G n)]); rw [hl1, E2,
        l2Nm, ← Lp.norm_fourier_eq, hfsub, ← l2Nm]; exact lintegral_congr_ae
        (by filter_upwards [coeFn_sub Fhat (G n), (hG n).coeFn_toLp] with _ h1 h2; rw [h1, Pi.sub_apply, h2])
private theorem nE1 (h ω : ℝ) : ‖eN (h * ω) - 1‖ ≤ |h * ω| := by
  let γ : ℝ → ℂ := fun t => eN (t * ω)
  have hd : ∀ t : ℝ, HasDerivAt γ ((((-ω : ℝ) : ℂ) * Complex.I) * γ t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => -(s * ω)) (-(1 * ω)) t := ((hasDerivAt_id t).mul_const ω).neg
    have h2 : HasDerivAt (fun s : ℝ => ((-(s * ω) : ℝ) : ℂ) * Complex.I) (((-ω : ℝ) : ℂ) * Complex.I) t := (by
      simpa only [one_mul] using (h1.ofReal_comp).mul_const Complex.I); simpa [γ, eN, mul_comm] using h2.cexp
  simpa [γ, eN, norm_eq_abs, abs_mul, mul_comm |h| |ω|] using convex_univ.norm_image_sub_le_of_norm_deriv_le (x :=
    (0 : ℝ)) (y := h)
    (fun t _ => (hd t).differentiableAt) (fun t _ => by
      rw [(hd t).deriv, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_I, mul_one, norm_real,
        norm_eq_abs, abs_neg]) trivial trivial
private theorem fSD (h : ℝ) {w : ℝ → ℂ} (hw : MemLp w 2 vol) : twopi * E2 (fun x => tS h w x - w x) = ∫⁻ ω, ‖eN (h * ω)
    - 1‖ₑ ^ 2 * ‖aF2 w hw ω‖ₑ ^ 2 := by
  have hsub : MemLp (tS h w - w) 2 vol := (memLp_two_translateSig hw).sub hw; rw [show E2 (fun x => tS h w x - w x) =
    E2 (tS h w - w) from rfl, pL2 hsub]; exact lintegral_congr_ae ((angularFourierL2_translateSig_sub hw hsub).mono
    fun _ hω => by dsimp only at hω ⊢; rw [hω, enorm_mul, mul_pow])
private theorem bSD (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {g : ℝ → ℂ} (hg : MemLp g 2 vol) (hreal : ∀ x, (g x).im = 0)
    {R : ℝ} (_hR : 0 ≤ R) (hbl : ∀ᵐ ω ∂vol, R < |ω| → aF2 g hg ω = 0) (m : ℕ) (h : ℝ) : ∑' p : Fin m → Sc J, E2 (fun
    x => tS h (P[ψ, J] p g) x - P[ψ, J] p g x) ≤ ofR (R ^ 2 * h ^ 2) * E2 g := by
  have hg_shift : E2 (fun x => tS h g x - g x) ≤ ofR (R ^ 2 * h ^ 2) * E2 g := by
    refine tpC ?_; rw [fSD h hg]
    calc _ ≤ ∫⁻ ω, ofR (R ^ 2 * h ^ 2) * ‖aF2 g hg ω‖ₑ ^ 2 := lintegral_mono_ae (hbl.mono fun ω hω => by
          by_cases hlt : R < |ω|
          · simp [hω hlt]
          · push Not at hlt; refine mlR ?_ bot_le; rw [enSq]; exact ofRL <| (pLe2 (nN _) (nE1 h ω) 2).trans <| by
              rw [sq_abs]; nlinarith [show ω ^ 2 ≤ R ^ 2 by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ω) hlt 2,
                sq_nonneg h])
      _ = twopi * (ofR (R ^ 2 * h ^ 2) * E2 g) := by
          rw [lintegral_const_mul' _ _ ofReal_ne_top, ← pL2 hg, mul_left_comm]
  have hind : ∀ k : ℕ, ∀ u v : ℝ → ℂ, MemLp u 2 vol → MemLp v 2 vol → (∀ x, (u x).im = 0) → (∀ x, (v x).im = 0) → ∑' p
    : Fin k → Sc J, E2 (fun x => P[ψ, J] p u x - P[ψ, J] p v x) ≤ E2 (fun x => u x - v x) := fun k => by
    induction k with
    | zero => intro _ _ _ _ _ _; simp [propagator, tsum_fintype]
    | succ k ih =>
      intro u v hu hv hur hvr; rw [tsum_paths_succ]
      exact (eTLe fun l => by
        simp only [propagator_cons]
        exact ih _ _ (mM2 hψ hu l.1) (mM2 hψ hv l.1) (fun _ => ofReal_im _) (fun _ => ofReal_im _)).trans
        (le_add_self.trans (hψ.oneLayer_sub_lintegral_le J hu hv hur hvr))
  exact (tsum_congr fun _ => by simp only [propagator_translateSig]).trans_le ((hind m _ g (memLp_two_translateSig hg)
    hg (fun x => hreal (x - h)) hreal).trans hg_shift)
private theorem iE1 {H ω : ℝ} (hH : 0 < H) (hω : 2 / H ≤ |ω|) : ofR H ≤ ∫⁻ h in Set.Ioc 0 H, ‖eN (h * ω) - 1‖ₑ ^ 2 := by
  have hω_ne : ω ≠ 0 := fun hz => by rw [hz, abs_zero] at hω; exact (by positivity : (0 : ℝ) < 2 / H).not_ge hω
  let f : ℝ → ℝ := fun h => ‖eN (h * ω) - 1‖ ^ 2
  have hf_eq : ∀ h, f h = 2 - 2 * Real.cos (ω * h) := fun h => by
    dsimp only [f, eN]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, map_one, mul_one, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, mul_comm h ω]; ring
  have hf_c : Continuous f := ((by simpa only [mul_comm _ ω] using contEN ω : Continuous fun h : ℝ => eN (h * ω)).sub
    continuous_const).norm.pow 2
  have hge : H ≤ ∫ h in (0 : ℝ)..H, f h := by
    simp_rw [hf_eq]; have hci : IntervalIntegrable (fun h : ℝ => 2 * Real.cos (ω * h)) vol 0 H := (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 H
    rw [intervalIntegral.integral_sub intervalIntegrable_const hci, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_comm H 2, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.cos
      hω_ne, mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, mul_comm ω⁻¹, ← div_eq_mul_inv]
    have hbd : |2 * (Real.sin (ω * H) / ω)| ≤ H := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div]
      calc _ ≤ 2 * (1 / |ω|) := by gcongr; exact Real.abs_sin_le_one _
        _ = 2 / |ω| := by ring
        _ ≤ H := (div_le_iff₀ (abs_pos.mpr hω_ne)).mpr (((div_le_iff₀ hH).mp hω).trans_eq (mul_comm _ _))
    linarith [(abs_le.mp hbd).2]
  have hf_en : (fun h => ‖f h‖ₑ) = fun h => ‖eN (h * ω) - 1‖ₑ ^ 2 := funext fun _ => by
    rw [← enorm_norm, norm_of_nonneg (sq_nonneg _), Real.enorm_of_nonneg (sq_nonneg _), enSq]
  rw [← hf_en, ← ofReal_integral_norm_eq_lintegral_enorm (hf_c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  exact ofRL (hge.trans_eq
    <| by rw [intervalIntegral.integral_of_le hH.le]; congr 1; ext _; exact (norm_of_nonneg (sN _)).symm)
private theorem sDc (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {g : ℝ → ℂ} (hg : MemLp g 2 vol) (hreal : ∀ x, (g x).im = 0)
    {R : ℝ} (hR : 0 ≤ R) (hbl : ∀ᵐ ω ∂vol, R < |ω| → aF2 g hg ω = 0) : ∃ C_dec : ℝ, 0 ≤ C_dec ∧ ∀ (m r : ℕ), ∑' p : Fin
    m → Sc J, E2 (mL ψ ((r + 1 : ℕ) : ℤ) (P[ψ, J] p g)) ≤ ofR (C_dec * q2 ^ (r + 1)) * E2 g := by
  obtain ⟨⟨M₀, M₁, _, _, _, _, hψ_bd, hlin, _⟩, _⟩ := hψ.fourier_decay_bounds; let C_dec : ℝ := 4 * M₁ ^ 2 + M₀ ^ 2 * R
    ^ 2; refine ⟨C_dec, by positivity, fun m r => ?_⟩; let rz : ℤ := ((r + 1 : ℕ) : ℤ); let H : ℝ := r2 ^ (-(rz : ℝ) /
    2); have hHp : 0 < H := by positivity
  let q : ℝ := q2 ^ (r + 1); let c₁ : ℝ := 4 * M₁ ^ 2 * q; let c₂ : ℝ := M₀ ^ 2 / H; let I := Set.Ioc 0 H
  have hHsq : H ^ 2 = q := by
    dsimp only [q]; have h2 : H ^ 2 = H ^ r2 := (rpow_natCast H 2).symm; rw [h2, ← Real.rpow_mul two_pos.le, show
      (-(rz : ℝ) / 2) * 2 = -((r + 1 : ℕ) :
      ℝ) by simp [rz], rpow_neg two_pos.le, rpow_natCast, inv_eq_one_div, one_div_pow]
  have h2r : r2 ^ (-rz) = q := by simp only [rz, q, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  have hk_c : Continuous fun p : ℝ × ℝ => eN (p.1 * p.2) - 1 := (continuous_exp.comp ((continuous_ofReal.comp
    ((continuous_fst.mul continuous_snd).neg)).mul continuous_const)).sub continuous_const
  let D (h : ℝ) (w : ℝ → ℂ) (x : ℝ) := tS h w x - w x
  have hsingle : ∀ w : ℝ → ℂ, MemLp w 2 vol → twopi * E2 (mL ψ rz w) ≤ ofR c₁ * (twopi * E2 w) + ofR c₂ * ∫⁻ h in I,
    twopi * E2 (D h w) := fun w hw => by
    let Fw (ω : ℝ) := ‖aF2 w hw ω‖ₑ ^ 2
    have hlhs : twopi * E2 (mL ψ rz w) = ∫⁻ ω, Fw ω * ‖aF ψ (r2 ^ (-rz) * ω)‖ₑ ^ 2 := by
      rw [l2ModSq, pCv hw (hψ.integrable_dilate_left rz) (yL2 hw (hψ.integrable_dilate_left rz)).1]; congr 1; ext ω
      rw [angularFourier_dilate hψ.integrable_left rz ω]
    have hrhs_s : ∫⁻ h in I, twopi * E2 (D h w) = ∫⁻ ω, Fw ω * ∫⁻ h in I, ‖eN (h * ω) - 1‖ₑ ^ 2 := by
      simp_rw [D, fSD _ hw]; rw [lintegral_lintegral_swap ((hk_c.aestronglyMeasurable.enorm.pow_const 2).mul (((amAF2
        hw).enorm.pow_const 2).comp_quasiMeasurePreserving quasiMeasurePreserving_snd))]; congr 1; ext ω; have hωk :
        Continuous fun h : ℝ => eN (h * ω) - 1 := hk_c.comp (continuous_id.prodMk continuous_const)
      rw [lintegral_mul_const'' _ (hωk.aestronglyMeasurable.enorm.pow_const 2), mul_comm]
    have hpt : ∀ ω, Fw ω * ‖aF ψ (r2 ^ (-rz) * ω)‖ₑ ^ 2 ≤ Fw ω * (ofR c₁ + ofR c₂ * ∫⁻ h in I, ‖eN (h * ω) - 1‖ₑ ^
      2) := fun ω => by
      refine mlL ?_ bot_le
      by_cases hlt : |ω| < 2 / H
      · refine le_trans ?_ le_self_add; rw [enSq]; refine ofRL ?_
        have hsqω : ω ^ 2 ≤ 4 / H ^
          2 := by have := pLe2 (abs_nonneg ω) hlt.le 2; rw [sq_abs, div_pow] at this; norm_num at this; exact this
        calc ‖aF ψ (r2 ^ (-rz) * ω)‖ ^ 2 ≤ (M₁ * |r2 ^ (-rz) * ω|) ^ 2 := pLe2 (nN _) (hlin _) 2
          _ = M₁ ^ 2 * (r2 ^ (-rz)) ^ 2 * ω ^
              2 := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r2 ^ (-rz)), mul_pow, mul_pow, sq_abs]; ring
          _ ≤ M₁ ^ 2 * (r2 ^ (-rz)) ^ 2 * (4 / H ^ 2) := by gcongr
          _ = c₁ := by dsimp only [c₁]; rw [h2r, hHsq]; field_simp [show q ≠ 0 by positivity]
      · push Not at hlt; refine le_trans ?_ le_add_self
        calc ‖aF ψ (r2 ^ (-rz) * ω)‖ₑ ^ 2 ≤ ofR (M₀ ^ 2) := by rw [enSq]; exact ofRL (pLe2 (nN _) (hψ_bd _) 2)
          _ = ofR c₂ * ofR H := by dsimp only [c₂]; rw [← ofReal_mul (by positivity), div_mul_cancel₀ _ hHp.ne']
          _ ≤ _ := mlL (iE1 hHp hlt) bot_le
    rw [hlhs, hrhs_s]; refine (lintegral_mono hpt).trans_eq ?_; simp_rw [mul_add, mul_left_comm (Fw _)]
    rw [lintegral_add_left' (((amAF2 hw).enorm.pow_const 2).mul_const _), lintegral_mul_const'' _ ((amAF2
      hw).enorm.pow_const 2), mul_comm _ (ofR c₁), ← pL2 hw, lintegral_const_mul' _ _ ofReal_ne_top]
  refine tpC ?_; rw [← eTMulL]
  have hm_h : ∀ p : Fin m → Sc J, AEMeasurable (fun h : ℝ => twopi * E2 (D h (P[ψ, J] p g))) (volume.restrict I) :=
    fun p => by
    have hu := (pM2 hψ J hg hreal p).1; simp_rw [D, fSD _ hu]; exact ((hk_c.aestronglyMeasurable.enorm.pow_const 2).mul
      (((amAF2 hu).enorm.pow_const 2).comp_quasiMeasurePreserving quasiMeasurePreserving_snd)).lintegral_prod_right'
  have hsum_s : ∑' p : Fin m → Sc J, twopi * E2 (mL ψ rz (P[ψ, J] p g)) ≤ ofR c₁ * (twopi * ∑' p : Fin m → Sc J, E2
    (P[ψ, J] p g)) + ofR c₂ * ∫⁻ h in I, twopi * ∑' p : Fin m → Sc J, E2 (D h (P[ψ, J] p g)) := by
    have hpt := eTLe fun p : Fin m → Sc J => hsingle _ (pM2 hψ J hg hreal p).1
    rw [eTAdd] at hpt
    conv_rhs at hpt => rw [eTMulL, eTMulL, eTMulL]
    refine hpt.trans_eq ?_; congr 2; rw [← lintegral_tsum hm_h]; congr 1; ext _; rw [← eTMulL]
  have hint_s : ∫⁻ h in I, twopi * ∑' p : Fin m → Sc J, E2 (D h (P[ψ, J] p g)) ≤ ofR H * (twopi * (ofR (R ^ 2 * H ^ 2)
    * E2 g)) := (setLIntegral_mono' (g := fun _ => twopi * (ofR (R ^ 2 * H ^ 2) * E2 g)) measurableSet_Ioc fun h hh =>
    mlL ((bSD hψ J hg hreal hR hbl m h).trans (mlR (ofRL (by have := pLe2 hh.1.le hh.2 2; gcongr)) bot_le))
    bot_le).trans_eq (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm])
  refine (hsum_s.trans (add_le_add (mlL (mlL (le_add_self.trans (cWE hψ J hg hreal m).le) bot_le) bot_le)
    (mlL hint_s bot_le))).trans_eq ?_
  have hmH : ofR c₂ * (ofR H * ofR (R ^ 2 * H ^ 2)) = ofR (M₀ ^ 2 * R ^ 2 * q) := by
    dsimp only [c₂]; rw [← ofReal_mul (by positivity), ← ofReal_mul (by positivity)]; congr 1; rw [← hHsq]
    field_simp [hHp.ne']
  exact (show _ = twopi * ((ofR c₁ + ofR c₂ * (ofR H * ofR (R ^ 2 * H ^ 2))) * E2 g) by ring).trans
    (by rw [hmH, ← ofReal_add (by positivity) (by positivity)]; congr 2; dsimp only [c₁, C_dec, q]; ring)
private theorem bWB (hψ : IsScatteringWavelet ψ φ) (J : ℤ) {g : ℝ → ℂ} (hg : MemLp g 2 vol) (hreal : ∀ x, (g x).im = 0)
    {R : ℝ} (hR : 0 ≤ R) (hbl : ∀ᵐ ω ∂vol, R < |ω| → aF2 g hg ω = 0) : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ m : ℕ, wTE ψ J (m + 1) g ≤
    K := by
  obtain ⟨C_dec, hC_dec, hdec⟩ := sDc hψ J hg hreal hR hbl; let I_lo : Finset ℤ := Finset.Icc (-J + 1) 0; let K_lo :
    ℝ≥0∞ := (∑ r ∈ I_lo, ((r + J).toNat : ℝ≥0∞)) * E2 g; let term (k : ℕ) : ℝ := ((k + 1 + J.natAbs : ℕ) : ℝ) * (C_dec
    * q2 ^ (k + 1)); have hsumm_hi : Summable term := (((summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖q2‖ < 1)).mul_left (C_dec * q2)).add ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : q2 < 1)).mul_left (((1 + J.natAbs : ℕ) : ℝ) * C_dec * q2))).congr fun _ => by
      simp only [term, pow_succ]; push_cast; ring
  have hg_lt := l2Lt hg; refine ⟨K_lo + ofR (∑' k, term k) * E2 g, (add_lt_top.mpr ⟨mul_lt_top (by simp) hg_lt,
    mul_lt_top ofReal_lt_top hg_lt⟩).ne, fun m => ?_⟩; let G (r : ℤ) := ∑' q : Fin m → Sc J, E2 (mL ψ r (P[ψ, J] q
    g)); rw [wTE, tSn m, eTComm]
  rw [show (∑' r : Sc J, ∑' q : Fin m → Sc J, lW J ((Fin.snoc q r : Fin (m + 1) → Sc J) (Fin.last m)) *
    E2 (P[ψ, J] (Fin.snoc q r) g)) = ∑' r : Sc J, lW J r * G r.1 from tsum_congr fun _ => by
      rw [← eTMulL]; exact tsum_congr fun _ => by simp only [Fin.snoc_last, propagator_snoc]]
  rw [← ennreal_tsum_subtype_add_compl {r : Sc J | r.1 ≤ 0}]; refine add_le_add ?_ ?_
  · rw [tsum_eq_iSup_sum]; refine iSup_le fun s => ?_
    have hG_le : ∀ r : Sc J, G r.1 ≤ E2 g := fun r => by
      have hm1 := le_add_self.trans (cWE hψ J hg hreal (m + 1)).le; rw [tSn m, eTComm] at hm1
      exact ((ENNReal.le_tsum (f := fun r' : Sc J => G r'.1) r).trans_eq
        (tsum_congr fun _ => tsum_congr fun _ => by simp only [propagator_snoc])).trans hm1
    calc _ ≤ (∑ r ∈ s, lW J r.1) * E2 g := (sum_le_sum fun r _ => mlL (hG_le r.1) bot_le).trans_eq (sum_mul _ _ _).symm
      _ ≤ K_lo := mlR ((show (∑ r ∈ s, lW J r.1) = ∑ r ∈ s.image (fun r : {r : Sc J | r.1 ≤ 0} => r.1.1), ((r +
          J).toNat : ℝ≥0∞) by
            simp only [lW]; exact (sum_image (f := fun r : ℤ => ((r + J).toNat : ℝ≥0∞)) (g := fun r : {r : Sc J | r.1 ≤
              0} => r.1.1) fun _ _ _ _ h => Subtype.ext (Subtype.ext h)).symm).trans_le
          (Finset.sum_le_sum_of_subset fun r hr => by
            rcases Finset.mem_image.mp hr with ⟨r', _, rfl⟩; exact Finset.mem_Icc.mpr
              ⟨by have := r'.1.2; omega, r'.2⟩)) bot_le
  · rw [tsum_eq_iSup_sum]; refine iSup_le fun s => ?_
    let f_emb : ↥({r : Sc J | r.1 ≤ 0}ᶜ) → ℕ := fun r => (r.1.1 - 1).toNat
    have hr1 : ∀ r : ↥({r : Sc J | r.1 ≤ 0}ᶜ), 1 ≤ r.1.1 := fun r => by
      have := r.2; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at this; omega
    have hinj : Function.Injective f_emb := fun a b hab => Subtype.ext (Subtype.ext
      (by have := hr1 a; have := hr1 b; dsimp only [f_emb] at hab; omega))
    have hsum_le : ∑ r ∈ s, lW J r.1 * G r.1.1 ≤ ∑ r ∈ s, ofR (term (f_emb r)) * E2 g := sum_le_sum fun r _ => by
      have := hr1 r; have hdm := hdec m (f_emb r); rw [show ((f_emb r + 1 : ℕ) : ℤ) =
        r.1.1 by dsimp only [f_emb]; omega] at hdm
      have hw : lW J r.1 ≤ ofR ((f_emb r + 1 + J.natAbs : ℕ) : ℝ) := by
        rw [lW, ofReal_natCast]; exact_mod_cast
          (by dsimp only [f_emb]; omega : (r.1.1 + J).toNat ≤ f_emb r + 1 + J.natAbs)
      exact (mul_le_mul hw hdm bot_le bot_le).trans_eq (by rw [← mul_assoc, ← ofReal_mul (by positivity)])
    refine hsum_le.trans ?_; rw [← sum_mul, ← sum_image (f := fun k => ofR (term k)) fun _ _ _ _ h => hinj h]
    exact mlR ((sum_le_tsum _).trans_eq (ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm_hi).symm) bot_le
private theorem tWB (hψ : IsAdmissible ψ φ) (J : ℤ) {g : ℝ → ℂ} (hg : MemLp g 2 vol) (hreal : ∀ x, (g x).im = 0) {R :
    ℝ} (hR : 0 ≤ R) (hbl : ∀ᵐ ω ∂vol, R < |ω| → aF2 g hg ω = 0) : ∑' p : (Σ m, Fin m → Sc J), E2 (wS ψ φ J p.2 g) = E2
    g := by
  rcases hψ with ⟨hsw, η, ρ, hρ0, hρ1, hρ_le, hρ_zero, hρ_summ, α, hα_pos, hadm⟩
  let ctx : AdmCtx ψ φ ρ η α := ⟨hsw, hρ0, hρ1, hρ_le, hρ_zero, hρ_summ, hα_pos, fun ω h1 h2 =>
    (hadm ω h1 h2).trans_eq (tsum_congr fun _ => by simp only [sPW]; ring)⟩
  obtain ⟨K, hK_ne, hK_bd⟩ := bWB hsw J hg hreal hR hbl; have hg_lt := l2Lt hg; let W (k : ℕ) := wTE ψ J k g
  let E (k : ℕ) := ∑' p : Fin k → Sc J, E2 (P[ψ, J] p g); let A (k : ℕ) := ∑' p : Fin k → Sc J, E2 (wS ψ φ J p g)
  have hshift : ∀ M : ℕ, ∑ k ∈ range M, W (k + 2) + W 1 = W (M + 1) + ∑ k ∈ range M, W (k + 1) := fun M => by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, sum_range_succ, add_right_comm, ih]; ac_rfl
  have htel : ∀ M : ℕ, ofR (α / 2) * ∑ k ∈ range M, E k ≤ 2 * E2 g + K := fun M => by
    have hsum := sum_le_sum fun k (_ : k ∈ range M) => wTS ctx J hg hreal k
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; have hE_fin : ∑ k ∈ range M, W (k + 1) ≠ ∞ :=
      ((sum_le_sum fun k _ => hK_bd k).trans_lt
      (by simpa using mul_lt_top (ENNReal.natCast_ne_top M).lt_top hK_ne.lt_top)).ne; have hA_bd : ∀ s : ℕ, ∑ k ∈ range
      s, A k ≤ E2 g := fun s => le_self_add.trans (cWE hsw J hg hreal s).le
    have hA2 : ∑ k ∈ range M, A (k + 1) ≤ E2 g :=
      (by rw [Finset.sum_range_succ']; exact le_self_add : _ ≤ ∑ k ∈ range (M + 1), A k).trans (hA_bd (M + 1))
    have hadd1 := add_le_add (hsum.trans (add_le_add (add_le_add (hA_bd M) hA2) le_rfl)) (le_rfl : W 1 ≤ _); rw [show _
      + _ + W 1 = (_ + W (M + 1)) + ∑ k ∈ range M, W (k +
      1) by
        rw [add_assoc, hshift M, ← add_assoc], show E2 g + E2 g + ∑ k ∈ range M, W (k + 1) + W 1 = (2 * E2 g + W 1) + ∑
      k ∈ range M, W (k +
      1) by
        ring] at hadd1; exact le_self_add.trans (((ENNReal.add_le_add_iff_right hE_fin).mp hadd1).trans (add_le_add
      le_rfl (hK_bd 0)))
  have htsum_ne : ∑' m : ℕ, E m ≠ ∞ := by
    have hmul : ofR (α / 2) * ∑' m : ℕ, E m ≤ 2 * E2 g +
      K := by rw [tsum_eq_iSup_nat, ENNReal.mul_iSup]; exact iSup_le htel
    intro htop; rw [htop, ENNReal.mul_top (ofReal_pos.mpr (by linarith)).ne'] at hmul; exact (hmul.trans_lt
      (add_lt_top.mpr ⟨mul_lt_top (by norm_num) hg_lt, hK_ne.lt_top⟩)).ne rfl
  have hiff := tsum_cascade_eq_iff_tendsto (fun h : RL2 => E2 (cv h.1 (lowPass φ J))) (fun h : RL2 => E2 h.1) (rStep
    hsw J) (fun h => hsw.oneLayer_lintegral_eq J h.2.1 h.2.2) ⟨g, hg, hreal⟩ hg_lt.ne; simpa only [windowedScattering,
    cv, rProp] using hiff.mpr (by simpa only [rProp] using ENNReal.tendsto_atTop_zero_of_tsum_ne_top htsum_ne)
end BandlimitedAndConservation
private theorem windowedScattering_sub_tsum_le {ψ φ : ℝ → ℂ} (hsw : IsScatteringWavelet ψ φ) (J : ℤ) {u v : ℝ → ℂ} (hu
    : MemLp u 2 volume) (hv : MemLp v 2 volume) (hur : ∀ x, (u x).im = 0) (hvr : ∀ x, (v x).im = 0) : ∑' p : (Σ m, Fin
    m → {j : ℤ // -J < j}), ∫⁻ x, ‖windowedScattering ψ φ J p.2 u x - windowedScattering ψ φ J p.2 v x‖ₑ ^ 2 ≤ ∫⁻ x, ‖u
    x - v x‖ₑ ^ 2 := by
  let a : RL2 × RL2 → ℝ≥0∞ := fun uv => E2 (fun x => cv uv.1.1 (lowPass φ J) x - cv uv.2.1 (lowPass φ J) x)
  rw [tsum_sigma', tsum_eq_iSup_nat]; refine iSup_le fun M => ?_
  have hcas := cascade_le a (fun uv => E2 (fun x => uv.1.1 x - uv.2.1 x)) (fun l uv => (rStep hsw J l uv.1, rStep hsw J
    l uv.2)) (fun uv => hsw.oneLayer_sub_lintegral_le J uv.1.2.1 uv.2.2.1 uv.1.2.2 uv.2.2.2) M (⟨u, hu, hur⟩,
    ⟨v, hv, hvr⟩); refine (le_self_add.trans hcas).trans_eq' (sum_congr rfl fun _ _ => tsum_congr fun p => ?_)
  simp only [a, windowedScattering, cv, propagator_prod, rProp]
/-- **Mallat (*CPAM* 2012, Theorem 2.6) `L²(ℝ)` Scattering Energy Conservation**
(`WantedExt/Analysis/Wavelet/ScatteringWanted.lean#L52-L56`). -/
theorem tsum_lintegral_windowedScattering_eq {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) {f : ℝ → ℂ} (hf : MemLp f 2
    volume) (hreal : ∀ x, (f x).im = 0) : ∑' p : (Σ m, Fin m → {j : ℤ // -J < j}), ∫⁻ x, ‖windowedScattering ψ φ J p.2
    f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hsw := hψ.1; let S := ∑' p : (Σ m, Fin m → Sc J), E2 (wS ψ φ J p.2 f); have hupper : S ≤ E2
    f := by
      dsimp only [S]; rw [tsum_sigma', tsum_eq_iSup_nat]; exact iSup_le fun M => le_self_add.trans (cWE hsw J hf hreal
    M).le
  obtain ⟨g, hg, hbl, htend⟩ := bAp hf hreal; let D (n : ℕ) := E2 (fun x => f x - g n x)
  have hrhs_le : (E2 f) ^ q2 ≤ S ^ q2 := by
    have hstep_n : ∀ n : ℕ, (E2 (g n)) ^ q2 ≤ S ^ q2 + (D n) ^ q2 := fun n => by
      have hsq : E2 (g n) ≤ (S ^ q2 + (D n) ^ q2) ^ r2 := by
        rw [← tWB hψ J (hg n).1 (hg n).2 (by positivity) (hbl n (hg n).1), tsum_eq_iSup_sum]; refine iSup_le fun s => ?_
        have hmf : ∀ p ∈ s, MemLp (wS ψ φ J p.2 f) 2 vol := fun p _ => (yL2 (pM2 hsw J hf hreal p.2).1
          (hsw.integrable_lowPass_right J)).1
        have hmg : ∀ p ∈ s, MemLp (wS ψ φ J p.2 (g n)) 2 vol := fun p _ => (yL2 (pM2 hsw J (hg n).1 (hg n).2 p.2).1
          (hsw.integrable_lowPass_right J)).1
        have hmink := minkowski_lp2_finset s (fun p => wS ψ φ J p.2 f) (fun p x => wS ψ φ J p.2 (g n) x - wS ψ φ J p.2
          f x) hmf (fun p hp => (hmg p hp).sub (hmf p hp)); simp only [add_sub_cancel] at hmink; have hhalf :=
          hmink.trans (add_le_add (rpow_le_rpow (sum_le_tsum s) (by norm_num)) (rpow_le_rpow ((sum_le_tsum s).trans
          (by simpa only [enorm_sub_rev] using windowedScattering_sub_tsum_le hsw J (hg n).1 hf (hg n).2 hreal))
          (by norm_num))); simpa only [rHSq] using rpow_le_rpow hhalf (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [rSqH] using rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hf_le_g : ∀ n : ℕ, (E2 f) ^ q2 ≤ (E2 (g n)) ^ q2 + (D n) ^ q2 := fun n => by
      simpa only [Finset.sum_singleton, Pi.sub_apply, add_sub_cancel] using minkowski_lp2_finset {()} (fun _ => g n)
        (fun _ => f - g n) (fun _ _ => (hg n).1) (fun _ _ => hf.sub (hg n).1)
    have hrp : Tendsto (fun n => (D n) ^ q2) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := q2)).tendsto 0).comp htend
    have hlim_rhs : Tendsto (fun n : ℕ => S ^ q2 + 2 * (D n) ^ q2) atTop (𝓝 (S ^ q2)) := by
      simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hrp (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)))
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun n =>
      ((hf_le_g n).trans (add_le_add (hstep_n n) le_rfl)).trans_eq (by rw [add_assoc, ← two_mul]))
  exact le_antisymm hupper (by simpa only [rHSq] using rpow_le_rpow hrhs_le (by norm_num : (0 : ℝ) ≤ 2))
end Part1Internal

/-! ## Section 3: Lipschitz Stability under Small `C²` Deformations (Mallat 2012 Theorem 2.12) -/

section DeformationStability
open Real (pi_gt_three norm_eq_abs norm_of_nonneg enorm_of_nonneg enorm_eq_ofReal_abs sqrt sq_sqrt log log_pos log_inv)
open Real (log_lt_log exp exp_pos exp_neg exp_log exp_le_exp rpow_intCast rpow_natCast rpow_def_of_pos volume_Ioc)
open Real (volume_Icc add_one_lt_exp mul_self_sqrt)
open Complex (norm_exp_ofReal_mul_I norm_real ofReal_im continuous_exp ofReal_sub ofReal_ne_zero real_smul I_ne_zero)
open Complex (norm_I)
open Finset (sum_le_sum sum_congr sum_mul mul_sum sum_image sum_range_succ sum_range_succ' sum_const card_range)
open Finset (mem_range sum_insert sum_singleton sum_comm sum_nonneg sum_sub_distrib mem_filter sum_attach sum_bij)
open ENNReal (ofReal_add ofReal_pow ofReal_lt_top ofReal_ofNat ofReal_natCast ofReal_toReal ofReal_pos)
open ENNReal (ofReal_inv_of_pos ofReal_tsum_of_nonneg ofReal_sum_of_nonneg ofReal_rpow_of_nonneg ofReal_eq_coe_nnreal)
open ENNReal (rpow_le_rpow rpow_two mul_rpow_of_nonneg rpow_add_of_nonneg rpow_lt_top_of_nonneg zero_rpow_of_pos)
open ENNReal (tsum_eq_iSup_sum tsum_eq_iSup_nat tsum_le_tsum tsum_mul_left tsum_mul_right tsum_add tsum_sigma')
open ENNReal (tsum_comm tsum_prod sum_le_tsum mul_ne_top mul_lt_top toReal_nonneg toReal_ofNat add_iSup)
open ENNReal (continuous_rpow_const mul_inv_cancel ofNat_ne_top)
open Measure (measurePreserving_neg quasiMeasurePreserving_snd restrict_apply_univ restrict_univ)
local notation "r2" => (2 : ℝ)
local notation "q2" => (1 / 2 : ℝ)
local notation "vol" => (volume : Measure ℝ)
local notation "wSc" => windowedScattering
local notation "d2i" => iteratedDeriv
local notation "fRng" => Finset.range
local notation "ofRT" => ENNReal.ofReal_ne_top
local notation "mR" => mul_le_mul_of_nonneg_right
local notation "mL" => mul_le_mul_of_nonneg_left
local notation "lCM" => lintegral_const_mul'
local notation "ofRM" => ENNReal.ofReal_mul
local notation "ofRL" => ENNReal.ofReal_le_ofReal
local notation "cAE" => convolution_ae_integrable
local notation "yLp" => young_memLp_two_and_lintegral_le
local notation "pLp" => propagator_memLp_two_and_real
local notation "mL2" => memLp_two_modulusLayer
local notation "wSub" => windowedScattering_sub_tsum_le
local notation "mLpF" => minkowski_lp2_finset
local notation "lSqT" => lintegral_enorm_sq_lt_top
local notation "lSqN" => lintegral_enorm_sq_eq_ofReal_norm_sq
local notation "c2Z" => complex_two_zpow_eq_ofReal
local notation "eOC" => enorm_ofReal_coe
private theorem cC {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {b : β} : Continuous fun _ : α => b :=
  continuous_const
private theorem cId {α : Type*} [TopologicalSpace α] : Continuous (id : α → α) := continuous_id
private theorem cOfR : Continuous (Complex.ofReal : ℝ → ℂ) := Complex.continuous_ofReal
private abbrev conv1 (f k : ℝ → ℂ) : ℝ → ℂ := convolution f k (ContinuousLinearMap.lsmul ℂ ℂ) volume
private abbrev l2En (f : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ 2
local notation "ofR" => ENNReal.ofReal
private def wS (τ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (x - τ x)
private abbrev cOp (τ : ℝ → ℝ) (k : ℝ → ℂ) (j : ℤ) (g : ℝ → ℂ) (x : ℝ) : ℂ := wS τ (conv1 g (dilate k j)) x - conv1
  (wS τ g) (dilate k j) x
private abbrev Idx (J : ℤ) := {j : ℤ // -J < j}
private abbrev Path (J : ℤ) := Σ m, Fin m → Idx J
private abbrev propU (ψ : ℝ → ℂ) (J : ℤ) {m : ℕ} (p : Fin m → Idx J) (f : ℝ → ℂ) : ℝ → ℂ := propagator
  (fun j : Idx J => modulusLayer ψ j) p f
private theorem oRH {r : ℝ} (hr : 0 ≤ r) : (ofR (r ^ 2)) ^ q2 = ofR r := by
 rw [ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num), ← rpow_natCast r 2, ← Real.rpow_mul hr, show ((2 : ℕ) : ℝ) *
  (1 / 2) = 1 by norm_num, Real.rpow_one]
private theorem rHS (a : ℝ≥0∞) : (a ^ q2) ^ r2 = a := by
 rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
private theorem rTH (a : ℝ≥0∞) : (a ^ r2) ^ q2 = a := by
 rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
private theorem rHM {r : ℝ} (hr : 0 ≤ r) (x : ℝ≥0∞) : (ofR (r ^ 2) * x) ^ q2 = ofR r * x ^ q2 := by
 rw [mul_rpow_of_nonneg _ _ (by norm_num), oRH hr]
private theorem eOA (r : ℝ) : ‖(r : ℂ)‖ₑ = ofR |r| := by
 rw [← enorm_norm, norm_real, norm_eq_abs, enorm_of_nonneg (abs_nonneg _)]
private theorem eSO (z : ℂ) : ‖z‖ₑ ^ 2 = ofR (‖z‖ ^ 2) := by
 rw [← enorm_norm, enorm_of_nonneg (norm_nonneg _), ← ofReal_pow (norm_nonneg _)]
private theorem tZA (f : ℕ → ℝ≥0∞) : ∑' n, f n = f 0 + ∑' n, f (n + 1) := by
 refine le_antisymm ?_ ?_
 · rw [tsum_eq_iSup_nat]
   exact iSup_le fun n => match n with
    | 0 => by simp
    | n + 1 => by rw [sum_range_succ', add_comm]; exact add_le_add le_rfl (sum_le_tsum _)
 · rw [tsum_eq_iSup_nat (f := fun n => f (n + 1)), add_iSup]; exact iSup_le fun n =>
    by rw [add_comm, ← sum_range_succ']; exact sum_le_tsum _
private theorem tLI {α β : Type*} (f : α → β) (hf : Function.Injective f) (g : β → ℝ≥0∞) : ∑' a, g (f a) ≤ ∑' b, g b :=
  by
 classical
 rw [tsum_eq_iSup_sum]; exact iSup_le fun s => by rw [← sum_image (fun _ _ _ _ h => hf h)]; exact sum_le_tsum _
private theorem cd2P {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) : Differentiable ℝ τ ∧ Differentiable ℝ (deriv τ) ∧ Continuous
  (deriv τ) ∧ Continuous (d2i 2 τ) := by
 have hd : ContDiff ℝ 1 (deriv τ) :=
  (contDiff_succ_iff_deriv.mp (by simpa using hτ : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) τ)).2.2; exact
  ⟨hτ.differentiable (by simp), hd.differentiable (by simp), hd.continuous, by simpa [iteratedDeriv_succ,
  iteratedDeriv_one] using (contDiff_one_iff_deriv.mp hd).2⟩
private theorem cd2C {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) : Differentiable ℝ k ∧ Differentiable ℝ (deriv k) ∧ Continuous
  (deriv k) := by
 have hd : ContDiff ℝ 1 (deriv k) :=
  (contDiff_succ_iff_deriv.mp (by simpa using hk : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) k)).2.2; exact
  ⟨hk.differentiable (by simp), hd.differentiable (by simp), hd.continuous⟩
private theorem eAS (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
 have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
  (by have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2; nlinarith [sq_nonneg (‖a‖ - ‖b‖)])
 rw [eSO, eSO, eSO, ← ofReal_ofNat, ← ofRM (by norm_num), ← ofRM (by norm_num), ← ofReal_add (by positivity) (by
  positivity)]; exact ofRL h
private theorem lAS {f g : ℝ → ℂ} (hf : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) vol) : l2En (fun x => f x + g x) ≤ 2 * l2En f
  + 2 * l2En g := by
 refine (lintegral_mono fun x => eAS (f x) (g x)).trans ?_
 rw [lintegral_add_left' (hf.const_mul 2), lCM 2 _ (by norm_num), lCM 2 _ (by norm_num)]
private theorem l2NL {f g : ℝ → ℂ} {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) : l2En f ≤ ofR (c ^ 2) * l2En g := by
 rw [← lCM _ _ ofRT]; refine lintegral_mono fun x => ?_; rw [eSO, eSO, ← ofRM (sq_nonneg c)]; exact ofRL
  (by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
private theorem difBij {γ γ' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt γ (γ' x) x) (hlo : ∀ x, q2 ≤ γ' x) : Function.Bijective
  γ ∧ (∀ g : ℝ → ℝ≥0∞, ∫⁻ x, ofR (γ' x) * g (γ x) = ∫⁻ y, g y) ∧ (∀ g : ℝ → ℝ≥0∞, ∫⁻ x, g (γ x) ≤ 2 * ∫⁻ y, g y) ∧ (∀ G
  : ℝ → ℂ, ∫ x, γ' x • G (γ x) = ∫ y, G y) := by
 have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
 have hmono : StrictMono γ := strictMono_of_deriv_pos fun x => by rw [(hderiv x).deriv]; linarith [hlo x]
 have hgap : ∀ x y : ℝ, x ≤ y → q2 * (y - x) ≤ γ y - γ x := fun x y hxy => by
  have hs : ∀ t, HasDerivAt (fun s => γ s - q2 * s) (γ' t - 1 / 2) t := fun t => (hderiv t).sub
   (by simpa using (hasDerivAt_id t).const_mul q2)
  linarith [monotone_of_deriv_nonneg (fun t => (hs t).differentiableAt)
   (fun t => by rw [(hs t).deriv]; linarith [hlo t]) hxy]
 have hsurj : Function.Surjective γ := fun y => by
  let R : ℝ := 2 * |y - γ 0|; have hR0 : 0 ≤ R := (by positivity); have hlo_y : γ (-R) ≤ y :=
   (by linarith [hgap (-R) 0 (by linarith), neg_le_abs (y - γ 0)]); have hhi_y : y ≤ γ R :=
   (by linarith [hgap 0 R hR0, le_abs_self (y - γ 0)]); rcases intermediate_value_Icc (by linarith : -R ≤ R)
   hcont.continuousOn ⟨hlo_y, hhi_y⟩ with ⟨x, _, hx⟩; exact ⟨x, hx⟩
 have hbij : Function.Bijective γ := ⟨hmono.injective, hsurj⟩; have himg : γ '' Set.univ = Set.univ :=
  Set.image_univ.trans hsurj.range_eq
 have hlin : ∀ g : ℝ → ℝ≥0∞, ∫⁻ x, ofR (γ' x) * g (γ x) = ∫⁻ y, g y := fun g => by
  have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun x _ => (hderiv
   x).hasDerivWithinAt) hbij.1.injOn g; rw [himg, restrict_univ] at h1; rw [h1]; congr 1; ext x
  rw [abs_of_pos (by linarith [hlo x])]
 have hle : ∀ g : ℝ → ℝ≥0∞, ∫⁻ x, g (γ x) ≤ 2 * ∫⁻ y, g y := fun g => by
  rw [← hlin g, ← lCM 2 _ (by norm_num)]; refine lintegral_mono fun x => ?_; rw [← mul_assoc]; have h1 : (1 : ℝ≥0∞) ≤ 2
   * ofR (γ' x) :=
   (by rw [← ofReal_ofNat, ← ofRM (by norm_num), ← ENNReal.ofReal_one]; exact ofRL (by linarith [hlo x]))
  simpa only [one_mul] using mR h1 bot_le
 have hint : ∀ G : ℝ → ℂ, ∫ x, γ' x • G (γ x) = ∫ y, G y := fun G => by
  have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun x _ => (hderiv
   x).hasDerivWithinAt) hbij.1.injOn G; rw [himg, restrict_univ] at h1; rw [h1]; congr 1; ext x
  rw [abs_of_pos (by linarith [hlo x])]
 exact ⟨hbij, hlin, hle, hint⟩
private theorem qmpDif {γ γ' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt γ (γ' x) x) (hlo : ∀ x, q2 ≤ γ' x) :
  Measure.QuasiMeasurePreserving γ vol vol := by
 have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
 refine ⟨hcont.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩; rw [Measure.map_apply hcont.measurable
  hs]; have h1 := (difBij hderiv hlo).2.2.1 (s.indicator 1); have hpre : ∫⁻ x, s.indicator (1 : ℝ → ℝ≥0∞) (γ x) = vol
  (γ ⁻¹' s) :=
  (by
    rw [← lintegral_indicator_one (hcont.measurable hs)]
    exact lintegral_congr fun x => by by_cases hx : γ x ∈ s <;> simp [Set.indicator, hx])
 rw [hpre, lintegral_indicator_one hs, h0, mul_zero] at h1; exact nonpos_iff_eq_zero.mp h1
private theorem τDP {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ' : ∀ x, |deriv τ x| ≤ 1 / 2) : (∀ x, HasDerivAt (fun y => y
  - τ y) (1 - deriv τ x) x) ∧ (∀ x, q2 ≤ 1 - deriv τ x) ∧ (∀ x, |1 - deriv τ x| ≤ 3 / 2) ∧ (∀ x, 1 - deriv τ x ≠ 0) ∧
  Measure.QuasiMeasurePreserving (fun y => y - τ y) vol vol := by
 have hd : ∀ x, HasDerivAt (fun y => y - τ y) (1 - deriv τ x) x := fun x => (hasDerivAt_id x).sub
  ((cd2P hτ).1 x).hasDerivAt; have hlo : ∀ x, q2 ≤ 1 - deriv τ x := fun x => by linarith [(abs_le.mp (hτ' x)).2]
 exact
  ⟨hd, hlo, fun x => by rw [abs_of_pos (by linarith [hlo x])]; linarith [(abs_le.mp (hτ' x)).1],
  fun x => (by linarith [hlo x] : (0 : ℝ) < 1 - deriv τ x).ne', qmpDif hd hlo⟩
private theorem lpWS {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ' : ∀ x, |deriv τ x| ≤ 1 / 2) {f : ℝ → ℂ} (hf : MemLp f 2 vol)
  : MemLp (wS τ f) 2 vol ∧ l2En (wS τ f) ≤ 2 * l2En f := by
 have ⟨hd, hlo, _, _, hqmp⟩ := τDP hτ hτ'; have hle := (difBij hd hlo).2.2.1 (fun y => ‖f y‖ₑ ^ 2); have hmeas :
  AEStronglyMeasurable (wS τ f) vol := hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp; refine ⟨?_, hle⟩
 change eLpNorm (wS τ f) 2 vol < ∞; rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
 simp only [toReal_ofNat, one_div]; have hfin : l2En (wS τ f) < ∞ := hle.trans_lt (mul_lt_top (by norm_num) (lSqT hf))
 exact rpow_lt_top_of_nonneg (by norm_num) (by simpa [rpow_two] using hfin.ne)
private theorem lpCO {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ' : ∀ x, |deriv τ x| ≤ 1 / 2) {k g : ℝ → ℂ} (hk : Integrable k
  vol) (hg : MemLp g 2 vol) (j : ℤ) : MemLp (cOp τ k j g) 2 vol :=
  (lpWS hτ hτ' (yLp hg (integrable_dilate hk j)).1).1.sub (yLp (lpWS hτ hτ' hg).1 (integrable_dilate hk j)).1
private theorem dτB {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ' : ∀ x, |deriv τ x| ≤ 1 / 2) (hτ_bdd : ∃ M, ∀ x, |τ x| ≤ M)
  (hτ''_bdd : ∃ M, ∀ x, |d2i 2 τ x| ≤ M) : let a := ⨆ x, |τ x|; let b := ⨆ x, |deriv τ x|; let c := ⨆ x, |d2i 2 τ x|;
  let Δ := ⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|; (0 ≤ a ∧ ∀ x, |τ x| ≤ a) ∧ (0 ≤ b ∧ b ≤ 1 / 2 ∧ ∀ x, |deriv τ x| ≤ b) ∧
  (0 ≤ c ∧ ∀ x, |d2i 2 τ x| ≤ c) ∧ (0 ≤ Δ ∧ ∀ x u, |τ x - τ u| ≤ Δ ∧ |τ x - τ u| ≤ b * |x - u|) := by
 rcases hτ_bdd with ⟨Ma, hMa⟩; rcases hτ''_bdd with ⟨Mc, hMc⟩; have hle_a : ∀ x, |τ x| ≤ ⨆ y, |τ y| := fun x =>
  le_ciSup ⟨Ma, by rintro _ ⟨y, rfl⟩; exact hMa y⟩ x; have hbb : BddAbove (Set.range fun y => |deriv τ y|) :=
  ⟨1 / 2, by rintro _ ⟨y, rfl⟩; exact hτ' y⟩; have hle_b : ∀ x, |deriv τ x| ≤ ⨆ y, |deriv τ y| := fun x => le_ciSup hbb
  x; have hle_c : ∀ x, |d2i 2 τ x| ≤ ⨆ y, |d2i 2 τ y| := fun x => le_ciSup ⟨Mc, by rintro _ ⟨y, rfl⟩; exact hMc y⟩ x
 have hbΔ : BddAbove (Set.range fun xu : ℝ × ℝ => |τ xu.1 - τ xu.2|) :=
  ⟨2 * Ma, by rintro _ ⟨⟨y, z⟩, rfl⟩; linarith [abs_sub (τ y) (τ z), hMa y, hMa z]⟩; have hle_Δ : ∀ x u, |τ x - τ u| ≤ ⨆
  xu : ℝ × ℝ, |τ xu.1 - τ xu.2| := fun x u => le_ciSup hbΔ (x, u)
 have hmvt : ∀ x u, |τ x - τ u| ≤ (⨆ y, |deriv τ y|) * |x - u| := fun x u => by
  simpa [norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun y _ => (cd2P hτ).1 y)
   (fun y _ => by simpa [norm_eq_abs] using hle_b y) (x := u) (y := x) trivial trivial
 exact ⟨⟨(abs_nonneg _).trans (hle_a 0), hle_a⟩, ⟨(abs_nonneg _).trans (hle_b 0), ciSup_le hτ', hle_b⟩, ⟨(abs_nonneg
  _).trans (hle_c 0), hle_c⟩, ⟨(abs_nonneg _).trans (hle_Δ 0 0), fun x u => ⟨hle_Δ x u, hmvt x u⟩⟩⟩
private theorem lpDW {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ' : ∀ x, |deriv τ x| ≤ 1 / 2) {g : ℝ → ℂ} (hg : MemLp g 2 vol)
  : MemLp (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u) 2 vol ∧ l2En (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u) ≤ ofR (2
  * (⨆ x, |deriv τ x|) ^ 2) * l2En g := by
 obtain ⟨hgw_mem, hgw_le⟩ := lpWS hτ hτ' hg; have hmeas : AEStronglyMeasurable (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g
  u) vol := (cOfR.comp (cd2P hτ).2.2.1).aestronglyMeasurable.mul hgw_mem.aestronglyMeasurable
 refine ⟨(hgw_mem.const_mul (1 / 2 : ℂ)).mono hmeas (ae_of_all _ fun u => by
  rw [norm_mul, norm_mul, norm_real, norm_eq_abs, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  exact mR (hτ' u) (norm_nonneg _)), ?_⟩
 let b := ⨆ x, |deriv τ x|; have hbb : BddAbove (Set.range fun y => |deriv τ y|) :=
  ⟨1 / 2, by rintro _ ⟨y, rfl⟩; exact hτ' y⟩; have hle_b : ∀ x, |deriv τ x| ≤ b := fun x => le_ciSup hbb x
 have h1 : l2En (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u) ≤ ofR (b ^ 2) * l2En (wS τ g) := l2NL fun u =>
  by rw [norm_mul, norm_real, norm_eq_abs]; exact mR (hle_b u) (norm_nonneg _)
 refine (h1.trans (mL hgw_le bot_le)).trans_eq ?_
 rw [← mul_assoc, ← ofReal_ofNat, ← ofRM (by positivity), mul_comm (b ^ 2)]
private theorem dDB {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) {Ck : ℝ} (hCk : 0 ≤ Ck) (hbd : ∀ n ≤ 2, ∀ x : ℝ, ‖d2i n k x‖ ≤ Ck
  / (1 + |x|) ^ 3) (j : ℤ) : (∀ x, HasDerivAt (dilate k j) ((2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j * x)) x) ∧ (∀ x,
  HasDerivAt (fun y => (2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j * y)) ((2 : ℂ) ^ (3 * j) * d2i 2 k (r2 ^ j * x)) x) ∧ (∀ y δ
  : ℝ, |δ| ≤ q2 * |y| → ‖dilate k j (y - δ) - dilate k j y‖ ≤ |δ| * r2 ^ (2 * j) * Ck / (1 + q2 * r2 ^ j * |y|) ^ 3) ∧
  (∀ y δ : ℝ, |δ| ≤ q2 * |y| → ‖(2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j * (y - δ)) - (2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j *
  y)‖ ≤ |δ| * r2 ^ (3 * j) * Ck / (1 + q2 * r2 ^ j * |y|) ^ 3) := by
 have ⟨hk1, hk2, _⟩ := cd2C hk; have hsc : ∀ x : ℝ, HasDerivAt (fun y : ℝ => r2 ^ j * y) (r2 ^ j) x := fun x =>
  by simpa using (hasDerivAt_id x).const_mul (r2 ^ j)
 have hd1 : ∀ x, HasDerivAt (dilate k j) ((2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j * x)) x := fun x =>
  ((hk1 _).hasDerivAt.scomp x (hsc x)).const_mul ((2 : ℂ) ^ j) |>.congr_deriv (by
   rw [real_smul, show (2 * j : ℤ) = j + j by ring, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
    ← c2Z j]; ring)
 have hd2 : ∀ x, HasDerivAt (fun y => (2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j * y))
  ((2 : ℂ) ^ (3 * j) * d2i 2 k (r2 ^ j * x)) x := fun x =>
  ((hk2 _).hasDerivAt.scomp x (hsc x)).const_mul ((2 : ℂ) ^ (2 * j)) |>.congr_deriv (by
   rw [show deriv (deriv k) = iteratedDeriv 2 k by rw [iteratedDeriv_succ, iteratedDeriv_one],
    real_smul, show (3 * j : ℤ) = 2 * j + j by ring, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
    ← c2Z j]; ring)
 have hseg : ∀ (y δ s : ℝ), |δ| ≤ q2 * |y| → s ∈ Icc (0 : ℝ) 1 → q2 * r2 ^ j * |y| ≤ |r2 ^ j * (y - s * δ)| := fun y δ s
  hδ hs => by
  have h1 := abs_sub_abs_le_abs_sub y (s * δ); have h2 : |s * δ| ≤ |δ| :=
   (by rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (abs_nonneg _) hs.2)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]; nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) j]
 have hmvt : ∀ (F F' : ℝ → ℂ) (y δ M : ℝ), (∀ z, HasDerivAt F (F' z) z) → (∀ s ∈ Icc (0 : ℝ) 1, ‖F' (y - s * δ)‖ ≤ M) →
  ‖F (y - δ) - F y‖ ≤ |δ| * M := fun F F' y δ M hF hM => by
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => F (y - t * δ)) ((-δ : ℝ) • F' (y - s * δ)) (Icc (0 : ℝ) 1)
   s := fun s _ => ((hF _).scomp s (by simpa using ((hasDerivAt_id s).mul_const δ).const_sub y)).hasDerivWithinAt
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' hgd fun s hs => by
   rw [norm_smul, norm_eq_abs, abs_neg]; exact mL (hM s (Set.Ico_subset_Icc_self hs)) (abs_nonneg δ)
 have hbd_step : ∀ (n : ℕ) (hn : n ≤ 2) (c : ℤ) (y δ s : ℝ), |δ| ≤ q2 * |y| → s ∈ Icc (0 : ℝ) 1 → ‖(2 : ℂ) ^ c * d2i n k
  (r2 ^ j * (y - s * δ))‖ ≤ r2 ^ c * Ck / (1 + q2 * r2 ^ j * |y|) ^ 3 := fun n hn c y δ s hδ hs => by
  rw [norm_mul, c2Z, norm_real, norm_of_nonneg (by positivity)]
  calc _ ≤ r2 ^ c * (Ck / (1 + q2 * r2 ^ j * |y|) ^ 3) := by
        gcongr; exact (hbd n hn _).trans
         (div_le_div_of_nonneg_left hCk (by positivity) (by gcongr; exact hseg y δ s hδ hs))
    _ = _ := by ring
 exact ⟨hd1, hd2, fun y δ hδ => (hmvt _ _ y δ _ hd1 fun s hs => by
   simpa only [iteratedDeriv_one] using hbd_step 1 (by omega) (2 * j) y δ s hδ hs).trans_eq (by ring),
  fun y δ hδ => (hmvt _ _ y δ _ hd2 fun s hs => hbd_step 2 le_rfl (3 * j) y δ s hδ hs).trans_eq (by ring)⟩
private theorem lEdS {k : ℝ → ℂ} (hk' : Integrable (deriv k) vol) (j : ℤ) : ∫⁻ t : ℝ, ‖(2 : ℂ) ^ (2 * j) * deriv k (r2 ^
  j * t)‖ₑ = ofR (r2 ^ j * ∫ y, ‖deriv k y‖) := by
 have h2 : (fun t => ‖(2 : ℂ) ^ (2 * j) * deriv k (r2 ^ j * t)‖ₑ) = fun t => ofR (r2 ^ (2 * j)) * ‖deriv k (r2 ^ j *
  t)‖ₑ := (by ext t; rw [enorm_mul, c2Z, eOC (by positivity)])
 rw [h2, lCM _ _ ofRT, lintegral_comp_mul_left_real (fun y => ‖deriv k y‖ₑ) (by positivity : r2 ^ j ≠ 0), abs_of_pos (by
  positivity : (0 : ℝ) < r2 ^ j), ← ofReal_inv_of_pos (by positivity : (0 : ℝ) < r2 ^ j), ← zpow_neg, ← mul_assoc,
  ← ofRM (by positivity), ← zpow_add₀ two_ne_zero, show 2 * j + -j = j by ring,
  ← ofReal_integral_norm_eq_lintegral_enorm hk', ← ofRM (by positivity)]
private theorem lEiC (m : ℕ) (hm : m ≤ 1) : ∃ I : ℝ, 0 < I ∧ ∀ j : ℤ, ∫⁻ y : ℝ, ofR (r2 ^ ((m + 1 : ℕ) * j) * |y| ^ m /
  (1 + q2 * r2 ^ j * |y|) ^ 3) ≤ ofR I := by
 have hint : Integrable (fun z : ℝ => |z| ^ m / (1 + q2 * |z|) ^ 3) vol := by
  have hcomp := (integrable_inv_one_add_abs_pow (n := 2) le_rfl).comp_mul_left' (by norm_num : q2 ≠ 0); have hm' :
   AEStronglyMeasurable (fun z : ℝ => |z| ^ m / (1 + q2 * |z|) ^ 3) vol :=
   ((continuous_abs.pow m).div ((cC.add (cC.mul continuous_abs)).pow 3) fun z => ne_of_gt (pow_pos
   (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num) (abs_nonneg z))) 3)).aestronglyMeasurable; refine
   (hcomp.const_mul 4).mono' hm' (ae_of_all _ fun z => ?_)
  rw [norm_of_nonneg (by positivity)]; have h1 : |z| ^ m ≤ 4 * (1 + q2 * |z|) := by
   rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;>
    simp only [pow_zero, pow_one] <;> linarith [abs_nonneg z]
  have hpos : 0 < 1 + q2 * |z| := (by positivity)
  rw [show (1 + (1 / 2 : ℝ) * |z|) ^ 3 = (1 + (1 / 2 : ℝ) * |z|) * (1 + (1 / 2 : ℝ) * |z|) ^ 2 by ring, ← div_div,
   div_le_iff₀ (by positivity : 0 < (1 + (1 / 2 : ℝ) * |z|) ^ 2)]; have hmul : 4 * ((1 + |q2 * z|) ^ 2)⁻¹ * (1 + q2 *
   |z|) ^ 2 = 4 := (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; field_simp [hpos.ne']); rw [hmul,
   div_le_iff₀ hpos]; exact h1
 let I : ℝ := max (∫ z : ℝ, |z| ^ m / (1 + q2 * |z|) ^ 3) 1; refine ⟨I, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
  fun j => ?_⟩
 have heq : (fun y : ℝ => ofR (r2 ^ ((m + 1 : ℕ) * j) * |y| ^ m / (1 + q2 * r2 ^ j * |y|) ^ 3)) = fun y => ofR (r2 ^ j)
  * ofR (|r2 ^ j * y| ^ m / (1 + q2 * |r2 ^ j * y|) ^ 3) :=
  (by
    ext y
    rw [← ofRM (by positivity : (0 : ℝ) ≤ r2 ^ j), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r2 ^ j), mul_pow]
    congr 1
    have hp : r2 ^ ((m + 1 : ℕ) * j) = r2 ^ j * (r2 ^ j) ^ m := by
      rw [← zpow_natCast (r2 ^ j) m, ← zpow_mul, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
    rw [hp]; ring); rw [heq, lCM _ _ ofRT, lintegral_comp_mul_left_real (fun z => ofR (|z| ^ m / (1 + q2 * |z|) ^ 3))
  (by positivity : r2 ^ j ≠ 0), abs_of_pos (by positivity : (0 : ℝ) < r2 ^ j), ← mul_assoc, mul_inv_cancel
  (ofReal_pos.mpr (by positivity)).ne' ofRT, one_mul, ← ofReal_integral_eq_lintegral_ofReal hint
  (ae_of_all _ fun _ => by positivity)]; exact ofRL (le_max_left _ _)
private theorem sDM {K : ℝ → ℝ → ℂ} {φM : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hK : AEStronglyMeasurable (Function.uncurry K)
  (volume.prod vol)) (hM : M ≠ ∞) (hpt : ∀ x u, ‖K x u‖ₑ ≤ φM (x - u)) (hint : ∫⁻ y, φM y ≤ M) {g : ℝ → ℂ} (hg : MemLp g
  2 vol) : l2En (fun x => ∫ u, K x u * g u) ≤ M * M * l2En g :=
  (schur_memLp_two_and_lintegral_le hK hM hM
  (ae_of_all _ fun x => (lintegral_mono (hpt x)).trans (by rw [lintegral_sub_left_eq_self]; exact hint))
  (ae_of_all _ fun u => (lintegral_mono fun x => hpt x u).trans (by rw [lintegral_sub_right_eq_self]; exact hint)) hg).2
private theorem lWSL {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) : ∃ C_A0 : ℝ, 0 < C_A0 ∧ ∀ {τ : ℝ → ℝ},
  ContDiff ℝ 2 τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃ M, ∀ x, |τ x| ≤ M) → ∀ {g : ℝ → ℂ}, MemLp g 2 vol → l2En (fun x => wS
  τ (conv1 g (lowPass φ J)) x - conv1 g (lowPass φ J) x) ≤ ofR ((C_A0 * r2 ^ (-J) * (⨆ x, |τ x|)) ^ 2) * l2En g := by
 have ⟨_, _, _, hφ_cd, ⟨Ck, hCk_bd⟩, _⟩ := hψ; have hCk : 0 ≤ Ck := (norm_nonneg _).trans
  (by simpa using (hCk_bd 0 (by omega) 0).2); have hφ'_int : Integrable (deriv φ) vol :=
  (by simpa only [iteratedDeriv_one] using hψ.integrable_iteratedDeriv_right (n := 1) (by omega)); let Iφ : ℝ := max (∫
  y, ‖deriv φ y‖) 1; refine ⟨sqrt 2 * Iφ, by positivity, fun {τ} hτ hτ' ⟨Ma, hMa⟩ {g} hg => ?_⟩; let a : ℝ := ⨆ x, |τ x|
 have hle_a : ∀ x, |τ x| ≤ a := fun x => le_ciSup ⟨Ma, by rintro _ ⟨y, rfl⟩; exact hMa y⟩ x; have ha0 : 0 ≤ a :=
  (abs_nonneg _).trans (hle_a 0); have hdiff_τ := (cd2P hτ).1
 have hφ'c : Continuous (deriv φ) := (cd2C hφ_cd).2.2; let K : ℝ → ℝ → ℂ := fun x u => lowPass φ J (x - τ x - u)
  - lowPass φ J (x - u); have hK_cont : Continuous (Function.uncurry K) :=
  (by
    have hcφ : Continuous (lowPass φ J) := cC.mul (hφ_cd.continuous.comp (cC.mul cId))
    exact (hcφ.comp ((continuous_fst.sub (hdiff_τ.continuous.comp continuous_fst)).sub continuous_snd)).sub
      (hcφ.comp (continuous_fst.sub continuous_snd)))
 have hK_pt : ∀ x u : ℝ, ‖K x u‖ₑ ≤ ofR a * ∫⁻ s in Ioc (0 : ℝ) 1, ‖(2 : ℂ) ^ (2 * (-J)) * deriv φ (r2 ^ (-J) * (x - s *
  τ x - u))‖ₑ := fun x u => by
  have hφd := (dDB hφ_cd hCk (fun n hn y => (hCk_bd n hn y).2) (-J)).1; have hγd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun
   t => lowPass φ J (x - t * τ x - u)) ((-τ x : ℝ) • ((2 : ℂ) ^ (2 * (-J)) * deriv φ (r2 ^ (-J) * (x - s * τ x - u))))
   s := fun s _ => (hφd _).scomp s (by simpa using (((hasDerivAt_id s).mul_const (τ x)).const_sub x).sub_const u)
  have hsub : K x u = ∫ s in (0 : ℝ)..1, (-τ x : ℝ) •
   ((2 : ℂ) ^ (2 * (-J)) * deriv φ (r2 ^ (-J) * (x - s * τ x - u))) :=
   (by simpa [K] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hγd ((by
   fun_prop : Continuous _).intervalIntegrable 0 1)).symm); rw [hsub, intervalIntegral.integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_; rw [← lCM _ _ ofRT]; refine lintegral_mono fun s => ?_
  rw [enorm_smul, enorm_eq_ofReal_abs, abs_neg]; exact mR (ofRL (hle_a x)) bot_le
 have hsc := lEdS hφ'_int (-J); have hrow : ∀ x, ∫⁻ u, ‖K x u‖ₑ ≤ ofR (a * r2 ^ (-J) * Iφ) := fun x => by
  refine (lintegral_mono (hK_pt x)).trans ?_
  rw [lCM _ _ ofRT, lintegral_lintegral_swap ((cC.mul (hφ'c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 : ℝ) ^
   (-J) * (x - p.2 * τ x - p.1)))).aestronglyMeasurable.enorm)]; simp_rw [lintegral_sub_left_eq_self (fun t => ‖(2 : ℂ)
   ^ (2 * (-J)) * deriv φ ((2 : ℝ) ^ (-J) * t)‖ₑ), hsc]; rw [setLIntegral_const, volume_Ioc, sub_zero,
   ENNReal.ofReal_one, mul_one, ← ofRM ha0]
  exact ofRL (by
   calc a * (r2 ^ (-J) * ∫ y, ‖deriv φ y‖) ≤ a * (r2 ^ (-J) * Iφ) := by gcongr; exact le_max_left _ _
    _ = _ := by ring)
 have hcol : ∀ u, ∫⁻ x, ‖K x u‖ₑ ≤ ofR (2 * a * r2 ^ (-J) * Iφ) := fun u => by
  refine (lintegral_mono fun x => hK_pt x u).trans ?_
  rw [lCM _ _ ofRT, lintegral_lintegral_swap ((cC.mul (hφ'c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 : ℝ) ^
   (-J) * (p.1 - p.2 * τ p.1 - u)))).aestronglyMeasurable.enorm)]
  have hinner : ∀ s ∈ Ioc (0 : ℝ) 1, ∫⁻ x, ‖(2 : ℂ) ^ (2 * (-J)) * deriv φ (r2 ^ (-J) * (x - s * τ x - u))‖ₑ ≤ 2 * ofR
   (r2 ^ (-J) * ∫ y, ‖deriv φ y‖) := fun s hs => by
   have hd_s : ∀ x, HasDerivAt (fun t => t - s * τ t) (1 - s * deriv τ x) x := fun x => (hasDerivAt_id x).sub ((hdiff_τ
    x).hasDerivAt.const_mul s)
   have hlo_s : ∀ x, q2 ≤ 1 - s * deriv τ x := fun x => by
    have h1 : |s * deriv τ x| ≤ 1 / 2 :=
     (by rw [abs_mul, abs_of_nonneg hs.1.le]; exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hτ' x))
    linarith [(abs_le.mp h1).2]
   refine ((difBij hd_s hlo_s).2.2.1 (fun y => ‖(2 : ℂ) ^ (2 * (-J)) * deriv φ (r2 ^ (-J) * (y - u))‖ₑ)).trans_eq ?_
   rw [lintegral_sub_right_eq_self (fun y => ‖(2 : ℂ) ^ (2 * (-J)) * deriv φ ((2 : ℝ) ^ (-J) * y)‖ₑ) u, hsc]
  refine (mL (setLIntegral_mono' measurableSet_Ioc hinner) bot_le).trans ?_
  rw [setLIntegral_const, volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_ofNat, ← ofRM (by norm_num), ←
   ofRM ha0]
  exact ofRL (by
   calc a * (2 * (r2 ^ (-J) * ∫ y, ‖deriv φ y‖)) ≤ a * (2 * (r2 ^ (-J) * Iφ)) := by gcongr; exact le_max_left _ _
    _ = _ := by ring)
 have hsch := (schur_memLp_two_and_lintegral_le hK_cont.aestronglyMeasurable ofRT ofRT (ae_of_all _ hrow) (ae_of_all _
  hcol) hg).2
 have hconv_eq : ∀ᵐ x ∂vol, wS τ (conv1 g (lowPass φ J)) x - conv1 g (lowPass φ J) x = ∫ u, K x u * g u := by
  filter_upwards [cAE hg (hψ.integrable_lowPass_right J), (τDP hτ hτ').2.2.2.2.ae (cAE hg (hψ.integrable_lowPass_right
   J))] with x hx1 hx2; change Integrable (fun t => g t * lowPass φ J (x - τ x - t)) vol at hx2; simp only [wS, conv1,
   convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [← integral_sub hx2 hx1]; congr 1; ext u
  simp only [K]; ring
 have heq : l2En (fun x => wS τ (conv1 g (lowPass φ J)) x - conv1 g (lowPass φ J) x) = l2En (fun x => ∫ u, K x u * g
  u) := lintegral_congr_ae (hconv_eq.mono fun x hx => by dsimp only; rw [hx]); rw [heq]
 refine hsch.trans (mR ?_ bot_le); rw [← ofRM (by positivity)]; refine ofRL (le_of_eq ?_)
 simp only [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
private theorem cDDB {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) {Ck : ℝ} (hCk : 0 ≤ Ck) (hbd : ∀ n ≤ 2, ∀ x : ℝ, ‖d2i n k x‖ ≤ Ck
  / (1 + |x|) ^ 3) : ∃ C_B C_Z : ℝ, 0 < C_B ∧ 0 < C_Z ∧ ∀ {τ : ℝ → ℝ}, ContDiff ℝ 2 τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃
  M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |d2i 2 τ x| ≤ M) → ∀ (j : ℤ) {g : ℝ → ℂ}, MemLp g 2 vol → let b := ⨆ x, |deriv τ x|;
  let Δ := ⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|;
  let A : ℝ → ℂ := fun x => -conv1 (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u) (dilate k j) x;
  (l2En (fun x => cOp τ k j g x - A x) ≤ ofR ((C_B * b) ^ 2) * l2En g) ∧ (l2En (fun x => cOp τ k j g x - A x) ≤
    ofR ((C_B * r2 ^ j * Δ) ^ 2) * l2En g) ∧ (l2En (cOp τ k j g) ≤ ofR ((C_Z * b) ^ 2) * l2En g) := by
 obtain ⟨I₀, hI₀_pos, hI₀⟩ := lEiC 0 (by omega); obtain ⟨I₁, hI₁_pos, hI₁⟩ := lEiC 1 (by omega); have hk0_int :
  Integrable k vol := integrable_of_bound_one_add_abs_cube hk.continuous.aestronglyMeasurable
  (by simpa [iteratedDeriv_zero] using hbd 0 (by omega)); let Ik0 : ℝ := max (∫ y, ‖k y‖) 1; let Imax : ℝ := max I₀ I₁
 let C_B : ℝ := max (3 * Ck * Imax) 1; let C_Z : ℝ := max (2 * (Ik0 + C_B)) 1; refine
  ⟨C_B, C_Z, by positivity, by positivity, fun {τ} hτ hτ' hτ_bdd hτ''_bdd j {g} hg => ?_⟩; obtain ⟨_, ⟨hb0, hb_half, _⟩,
  _, ⟨_, hΔ_mvt⟩⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let b := ⨆ x, |deriv τ x|; let Δ := ⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|
 have hdiff_τ := (cd2P hτ).1; have ⟨hγ_d, hγ_lo, hγ_hi, _, hqmp⟩ := τDP hτ hτ'; have hkj_int : Integrable (dilate k j)
  vol := integrable_dilate hk0_int j; obtain ⟨hgw_mem, hgw_le⟩ := lpWS hτ hτ' hg; obtain ⟨hτ'g_mem, hτ'g_sq⟩ := lpDW hτ
  hτ' hg; let K_B : ℝ → ℝ → ℂ := fun x u => ((1 - deriv τ u : ℝ) : ℂ) * (dilate k j (x - τ x - (u - τ u)) - dilate k j
  (x - u))
 have hKB_cont : Continuous (Function.uncurry K_B) :=
  (by
    have hckj : Continuous (dilate k j) := cC.mul (hk.continuous.comp (cC.mul cId))
    exact (cOfR.comp (cC.sub ((cd2P hτ).2.2.1.comp continuous_snd))).mul ((hckj.comp ((continuous_fst.sub
      (hdiff_τ.continuous.comp continuous_fst)).sub (continuous_snd.sub (hdiff_τ.continuous.comp
      continuous_snd)))).sub (hckj.comp (continuous_fst.sub continuous_snd))))
 have hKB_pt : ∀ x u : ℝ, ‖K_B x u‖ ≤ (3 / 2 : ℝ) * |τ x - τ u| * r2 ^ (2 * j) * Ck / (1 + q2 * r2 ^ j * |x - u|) ^ 3 :=
  fun x u => by
  have hdk := (dDB hk hCk hbd j).2.2.1 (x - u) (τ x - τ u) ((hΔ_mvt x u).2.trans (mR hb_half (abs_nonneg _)))
  dsimp only [K_B]; rw [norm_mul, norm_real, norm_eq_abs, show x - τ x - (u - τ u) = (x - u) - (τ x - τ u) by ring]
  calc _ ≤ (3 / 2 : ℝ) * (|τ x - τ u| * r2 ^ (2 * j) * Ck / (1 + q2 * r2 ^ j * |x - u|) ^ 3) :=
     mul_le_mul (hγ_hi u) hdk (norm_nonneg _) (by norm_num)
   _ = _ := by ring
 let A : ℝ → ℂ := fun x => -conv1 (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u) (dilate k j) x
 have hB_eq : ∀ᵐ x ∂vol, cOp τ k j g x - A x = ∫ u, K_B x u * wS τ g u := by
  filter_upwards [hqmp.ae (cAE hg hkj_int), cAE hgw_mem hkj_int, cAE hτ'g_mem hkj_int] with x hx1 hx2 hx3; change
   Integrable (fun v => g v * dilate k j (x - τ x - v)) vol at hx1; have hcov : conv1 g (dilate k j) (x - τ x) = ∫ u, wS
   τ g u * (((1 - deriv τ u : ℝ) : ℂ) * dilate k j (x - τ x - (u - τ u))) :=
   (by simp only [conv1, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [← (difBij hγ_d hγ_lo).2.2.2
   (fun v => g v * dilate k j (x - τ x - v))]; congr 1; ext u; simp only [wS, real_smul]; ring)
  have hint_cov : Integrable (fun u => wS τ g u * (((1 - deriv τ u : ℝ) : ℂ) * dilate k j (x - τ x - (u - τ u)))) vol :=
   by
   have hm : AEStronglyMeasurable (fun u => (1 - deriv τ u) • (g (u - τ u) * dilate k j (x - τ x - (u - τ u)))) vol :=
    (cC.sub (cd2P hτ).2.2.1).aestronglyMeasurable.smul (hgw_mem.aestronglyMeasurable.mul ((cC.mul (hk.continuous.comp
    (cC.mul cId))).comp (cC.sub (cId.sub hdiff_τ.continuous))).aestronglyMeasurable)
   have hcov_int : Integrable (fun u => (1 - deriv τ u) • (g (u - τ u) * dilate k j (x - τ x - (u - τ u)))) vol := by
    refine ⟨hm, ?_⟩; rw [HasFiniteIntegral]; have heq_n : (fun u => ‖(1 - deriv τ u) • (g (u - τ u) * dilate k j (x - τ
     x - (u - τ u)))‖ₑ) = fun u => ofR (1 - deriv τ u) * ‖g (u - τ u) * dilate k j (x - τ x - (u - τ u))‖ₑ :=
     (by ext u; rw [enorm_smul, enorm_of_nonneg (by linarith [hγ_lo u])]); rw [heq_n, (difBij hγ_d hγ_lo).2.1 (fun v =>
     ‖g v * dilate k j (x - τ x - v)‖ₑ)]; exact hx1.2
   exact hcov_int.congr (ae_of_all _ fun u => by simp only [wS, real_smul]; ring)
  change Integrable (fun u => wS τ g u * dilate k j (x - u)) vol at hx2; change Integrable (fun u => ((deriv τ u : ℝ) :
   ℂ) * wS τ g u * dilate k j (x - u)) vol at hx3; have hx3' : Integrable (fun u => ((deriv τ u : ℝ) : ℂ) * g (u - τ u)
   * dilate k j (x - u)) vol := hx3; dsimp only [cOp, A, wS]; rw [sub_neg_eq_add, hcov]; simp only [conv1,
   convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; have hsub12 : Integrable (fun u => wS τ g u * (((1
   - deriv τ u : ℝ) : ℂ) * dilate k j (x - τ x - (u - τ u))) - wS τ g u * dilate k j (x - u)) vol := hint_cov.sub hx2
  rw [← integral_sub hint_cov hx2, ← integral_add hsub12 hx3']; congr 1; ext u; simp only [K_B, wS]; push_cast; ring
 have hB_of_major : ∀ {α I : ℝ} {m : ℕ} (_ : 0 ≤ α) (_ : 0 ≤ I) (_ : I ≤ Imax), (∫⁻ y, ofR (r2 ^ ((m + 1 : ℕ) * j) * |y|
  ^ m / (1 + q2 * r2 ^ j * |y|) ^ 3) ≤ ofR I) → (∀ x u, ‖K_B x u‖ₑ ≤ ofR ((3 / 2 : ℝ) * α * Ck) * ofR (r2 ^ ((m + 1 : ℕ)
  * j) * |x - u| ^ m / (1 + q2 * r2 ^ j * |x - u|) ^ 3)) → l2En (fun x => cOp τ k j g x - A x) ≤ ofR ((C_B * α) ^ 2) *
  l2En g := fun {α I m} hα _hI0 hI hm_int hpt => by
   have hsch := sDM
    (φM := fun y => ofR ((3 / 2 : ℝ) * α * Ck) * ofR (r2 ^ ((m + 1 : ℕ) * j) * |y| ^ m / (1 + q2 * r2 ^ j * |y|) ^ 3))
    hKB_cont.aestronglyMeasurable ofRT hpt (by
      rw [lCM _ _ ofRT]; exact (mL hm_int bot_le).trans_eq (ofRM (by positivity)).symm) hgw_mem
   have heqB : l2En (fun x => cOp τ k j g x - A x) = l2En (fun x => ∫ u, K_B x u * wS τ g u) := lintegral_congr_ae
    (hB_eq.mono fun x hx => by dsimp only; rw [hx]); rw [heqB]; refine (hsch.trans (mL hgw_le bot_le)).trans ?_
   rw [← mul_assoc, ← ofReal_ofNat, ← ofRM (by positivity), ← ofRM (by positivity)]; refine mR (ofRL ?_) bot_le; have h1
    : (3 / 2 : ℝ) * Ck * I ≤ q2 * C_B :=
    (by have hCB : 3 * Ck * Imax ≤ C_B := le_max_left _ _; nlinarith [mL hI (by positivity : (0 : ℝ) ≤ 3 * Ck)]); have
    h2 : (3 / 2 : ℝ) * α * Ck * I ≤ q2 * (C_B * α) := (by have := mL h1 hα; linarith)
   nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 2 : ℝ) * α * Ck * I) h2 2, sq_nonneg (C_B * α)]
 have hB_b : l2En (fun x => cOp τ k j g x - A x) ≤ ofR ((C_B * b) ^ 2) * l2En g :=
  hB_of_major hb0 hI₁_pos.le (le_max_right _ _) (hI₁ j) fun x u => by
   rw [← ofRM (by positivity), ← enorm_norm, enorm_of_nonneg (norm_nonneg _)]; refine ofRL ((hKB_pt x u).trans ?_); have
    hm := (hΔ_mvt x u).2
   calc _ ≤ (3 / 2 : ℝ) * (b * |x - u|) * r2 ^ (2 * j) * Ck / (1 + q2 * r2 ^ j * |x - u|) ^ 3 := by gcongr
    _ = _ := by norm_num; ring
 have hB_Δ : l2En (fun x => cOp τ k j g x - A x) ≤ ofR ((C_B * r2 ^ j * Δ) ^ 2) * l2En g := by
  have h := hB_of_major (by positivity : 0 ≤ r2 ^ j * Δ) hI₀_pos.le (le_max_left _ _) (hI₀ j) fun x u => by
   rw [← ofRM (by positivity), ← enorm_norm, enorm_of_nonneg (norm_nonneg _)]; refine ofRL ((hKB_pt x u).trans ?_); have
    h2j : r2 ^ (2 * j) = r2 ^ j * r2 ^ j := (by rw [show (2 * j : ℤ) = j + j by ring, zpow_add₀ two_ne_zero]); have
    hm := (hΔ_mvt x u).1
   calc _ ≤ (3 / 2 : ℝ) * Δ * r2 ^ (2 * j) * Ck / (1 + q2 * r2 ^ j * |x - u|) ^ 3 := by gcongr
    _ = _ := by rw [h2j]; norm_num; ring
  simpa [mul_assoc] using h
 have hA_b : l2En A ≤ ofR (2 * (Ik0 * b) ^ 2) * l2En g := by
  have hkj_n : ∫⁻ t, ‖dilate k j t‖ₑ ≤ ofR Ik0 :=
   (by rw [lintegral_enorm_dilate, ← ofReal_integral_norm_eq_lintegral_enorm hk0_int]; exact ofRL (le_max_left _ _))
  rw [show l2En A = l2En (conv1 (fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u) (dilate k j)) from lintegral_congr fun x =>
   by simp [A]]
  calc _ ≤ ofR Ik0 ^ 2 * (ofR (2 * b ^ 2) * l2En g) :=
     (yLp hτ'g_mem hkj_int).2.trans (mul_le_mul (pow_le_pow_left' hkj_n 2) hτ'g_sq bot_le bot_le)
   _ = ofR (2 * (Ik0 * b) ^ 2) * l2En g := by
     rw [← mul_assoc, ← ofReal_pow (by positivity), ← ofRM (by positivity)]; congr 2; ring
 refine ⟨hB_b, hB_Δ, ?_⟩
 have hmA : AEMeasurable (fun x => ‖A x‖ₑ ^ 2) vol :=
  ((yLp hτ'g_mem hkj_int).1.aestronglyMeasurable.neg).enorm.pow_const 2; have hZs : l2En (cOp τ k j g) ≤ 2 * l2En A + 2
  * l2En (fun x => cOp τ k j g x - A x) :=
  (by rw [show l2En (cOp τ k j g) = l2En (fun x => A x + (cOp τ k j g x - A x)) from lintegral_congr fun x => by
   dsimp only; rw [add_sub_cancel]]; exact lAS hmA); refine hZs.trans
  ((add_le_add (mL hA_b bot_le) (mL hB_b bot_le)).trans ?_); rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ofReal_ofNat,
  ← ofRM (by norm_num), ← ofRM (by norm_num), ← ofReal_add (by positivity) (by positivity)]; refine mR (ofRL ?_) bot_le
 have hCZ : 2 * (Ik0 + C_B) ≤ C_Z := le_max_left _ _
 calc 2 * (2 * (Ik0 * b) ^ 2) + 2 * (C_B * b) ^ 2 ≤ (2 * (Ik0 + C_B) * b) ^ 2 := by
       nlinarith [sq_nonneg (C_B * b), mul_nonneg (by positivity : (0 : ℝ) ≤ Ik0 * C_B) (sq_nonneg b)]
   _ ≤ (C_Z * b) ^ 2 := by gcongr
private theorem tNeg {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : ∃ C_neg : ℝ, 0 < C_neg ∧ ∀ (J : ℤ) {τ : ℝ → ℝ},
  ContDiff ℝ 2 τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |d2i 2 τ x| ≤ M) → 0 < (⨆ x, |deriv τ
  x|) → ∀ {g : ℝ → ℂ}, MemLp g 2 vol → (∀ x, (g x).im = 0) → ∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (cOp τ ψ j.1 g) ≤
  ofR ((C_neg * ((⨆ x, |deriv τ x|) * max (log ((⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|) / (⨆ x, |deriv τ x|))) 1)) ^ 2) * l2En
  g := by
 have ⟨_, _, hψ_cd, _, ⟨Ck, hCk_bd⟩, _⟩ := hψ; have hCk : 0 ≤ Ck := (norm_nonneg _).trans
  (by simpa using (hCk_bd 0 (by omega) 0).1); obtain ⟨C_B, _, hCB_pos, _, hcomm⟩ := cDDB hψ_cd hCk (fun n hn x =>
  (hCk_bd n hn x).1); let C_neg : ℝ := max (4 * (1 + C_B)) 1; refine
  ⟨C_neg, by positivity, fun J {τ} hτ hτ' hτ_bdd hτ''_bdd hb_pos {g} hg hreal => ?_⟩; obtain ⟨_, ⟨hb0, _, _⟩, _, ⟨hΔ0,
  hΔ_mvt⟩⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let b := ⨆ x, |deriv τ x|; let Δ := ⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|
 have hΔ_pos : 0 < Δ := by
  by_contra hle; push Not at hle; have hconst : ∀ x, τ x = τ 0 := fun x => by
   have h0 : |τ x - τ 0| ≤ 0 := (le_antisymm hle hΔ0) ▸ (hΔ_mvt x 0).1; linarith [abs_eq_zero.mp (le_antisymm h0
    (abs_nonneg _))]
  have hd0 : ∀ x, deriv τ x = 0 := fun x => by rw [show τ = fun _ => τ 0 from funext hconst]; exact deriv_const x _
  exact hb_pos.ne' (le_antisymm (ciSup_le fun x => by rw [hd0 x, abs_zero]) hb0)
 let uA : ℝ → ℂ := fun u => ((deriv τ u : ℝ) : ℂ) * wS τ g u; obtain ⟨huA_mem, huA_sq⟩ := lpDW hτ hτ' hg
 have huA_real : ∀ x, (uA x).im = 0 := fun x => by simp [uA, wS, hreal]
 let A_j (j : ℤ) (x : ℝ) : ℂ := -conv1 uA (dilate ψ j) x
 have hsumA : ∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (A_j j.1) ≤ ofR (2 * b ^ 2) * l2En g := by
  have hle_all : ∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (A_j j.1) ≤ ∑' j : Idx J, l2En (modulusLayer ψ j.1 uA) := by
   have heq_m : ∀ j : {j : ℤ // -J < j ∧ j < 0}, l2En (A_j j.1) = l2En (modulusLayer ψ j.1 uA) := fun j =>
    lintegral_congr fun x => by
      simp only [A_j, modulusLayer, enorm_neg, eOC (norm_nonneg _), ← enorm_of_nonneg (norm_nonneg _), enorm_norm]
   simp_rw [heq_m]; exact tLI (fun j : {j : ℤ // -J < j ∧ j < 0} => (⟨j.1, j.2.1⟩ : Idx J)) (fun _ _ h => Subtype.ext
    (congrArg (fun x : Idx J => x.1) h)) (fun j => l2En (modulusLayer ψ j.1 uA))
  exact (hle_all.trans (le_add_self.trans (hψ.oneLayer_lintegral_eq J huA_mem huA_real).le)).trans huA_sq
 let j₀ : ℤ := ⌊log (b / Δ) / log 2⌋; have hlog2_pos : 0 < log 2 := log_pos one_lt_two
 have hj₀_le : r2 ^ j₀ * Δ ≤ b := (le_div_iff₀ hΔ_pos).mp (by
  rw [← rpow_intCast, rpow_def_of_pos two_pos]
  calc exp (log 2 * (j₀ : ℝ)) ≤ exp (log 2 * (log (b / Δ) / log 2)) :=
      exp_le_exp.mpr (mL (Int.floor_le _) hlog2_pos.le)
   _ = b / Δ := by rw [mul_div_cancel₀ _ hlog2_pos.ne', exp_log (div_pos hb_pos hΔ_pos)])
 have hsumB : ∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (fun x => cOp τ ψ j.1 g x - A_j j.1 x) ≤ ofR (4 * C_B ^ 2 * (b *
  max (log (Δ / b)) 1) ^ 2) * l2En g := by
  rw [← ennreal_tsum_subtype_add_compl {j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀}]
  have hlo : (∑' j : {j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀}, l2En (fun x => cOp τ ψ j.1.1 g x - A_j j.1.1 x)) ≤ ofR
   ((4 / 3 : ℝ) * C_B ^ 2 * b ^ 2) * l2En g := by
   let f_emb : {j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀} → ℕ := fun j => (j₀ - j.1.1).toNat
   have hinj : Function.Injective f_emb := fun a b hab => by
    have ha : a.1.1 ≤ j₀ := a.2; have hb : b.1.1 ≤ j₀ := b.2; exact Subtype.ext
     (Subtype.ext (by dsimp only [f_emb] at hab; omega))
   have hterm : ∀ j : {j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀}, l2En (fun x => cOp τ ψ j.1.1 g x - A_j j.1.1 x) ≤ ofR
    (C_B ^ 2 * b ^ 2 * (1 / 4 : ℝ) ^ (f_emb j)) * l2En g := fun j => by
    refine (hcomm hτ hτ' hτ_bdd hτ''_bdd j.1.1 hg).2.1.trans (mR (ofRL ?_) bot_le); have hjeq : j.1.1 = j₀ - ((f_emb j :
     ℕ) : ℤ) := (by have hj : j.1.1 ≤ j₀ := j.2; dsimp only [f_emb]; omega); have h2j : r2 ^ j.1.1 = r2 ^ j₀ * q2 ^
     (f_emb j) :=
     (by rw [hjeq, sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]); have h4
     : (q2 ^ (f_emb j)) ^ 2 = (1 / 4 : ℝ) ^ (f_emb j) := (by rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num)
    calc (C_B * r2 ^ j.1.1 * Δ) ^ 2 = C_B ^ 2 * (r2 ^ j₀ * Δ) ^ 2 * (1 / 4 : ℝ) ^ (f_emb j) := by
          rw [h2j, mul_pow, mul_pow, mul_pow, h4]; ring
      _ ≤ C_B ^ 2 * b ^ 2 * (1 / 4 : ℝ) ^ (f_emb j) := by gcongr
   refine (tsum_le_tsum hterm).trans ?_; rw [ENNReal.tsum_mul_right]; refine mR ((tLI f_emb hinj (fun n => ofR (C_B ^ 2
    * b ^ 2 * (1 / 4 : ℝ) ^ n))).trans_eq ?_) bot_le; have hs :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (C_B ^ 2 * b ^ 2)
   rw [← ofReal_tsum_of_nonneg (fun _ => by positivity) hs, _root_.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
    (by norm_num)]; congr 1; ring
  have hhi : (∑' j : ↥({j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀}ᶜ), l2En (fun x => cOp τ ψ j.1.1 g x - A_j j.1.1 x)) ≤
   ofR (2 * C_B ^ 2 * b ^ 2 * max (log (Δ / b)) 1) * l2En g := by
   rw [tsum_eq_iSup_sum]; refine iSup_le fun s => ?_; classical
   refine (sum_le_sum fun j _ => (hcomm hτ hτ' hτ_bdd hτ''_bdd j.1.1 hg).1).trans ?_
   rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← ofReal_natCast, ← ofRM (by positivity)]; refine mR (ofRL ?_) bot_le
   have hcard : (s.card : ℝ) ≤ 2 * max (log (Δ / b)) 1 := by
    by_cases hne : s.Nonempty
    · rcases hne with ⟨j1, _⟩; have hj1_gt : j₀ < j1.1.1 :=
       (by have := j1.2; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at this; exact this)
      have hj0_lt : j₀ + 1 ≤ -1 := (by have := j1.1.2.2; omega)
      have hsub_fin : s.image (fun j : ↥({j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀}ᶜ) => j.1.1) ⊆ Finset.Icc (j₀ + 1)
       (-1) := fun z hz => by
       rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; have h1 : j₀ < j.1.1 :=
        (by have := j.2; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at this; exact this); exact Finset.mem_Icc.mpr
        ⟨by omega, by have := j.1.2.2; omega⟩
      have hcard_le : s.card ≤ (-1 - j₀).toNat := by
       rw [← Finset.card_image_of_injOn (f := fun j : ↥({j : {j : ℤ // -J < j ∧ j < 0} | j.1 ≤ j₀}ᶜ) => j.1.1)
         (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))]
       exact (Finset.card_le_card hsub_fin).trans_eq (by rw [Int.card_Icc]; congr 1; omega)
      have hlog2 : q2 < log 2 := by
       have h1 : q2 < exp (-q2) := by linarith [add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
       rw [exp_neg] at h1; have hp : 0 < exp q2 := exp_pos _; have h2 := mul_lt_mul_of_pos_right h1 hp
       rw [inv_mul_cancel₀ hp.ne'] at h2; rw [← Real.log_exp (1 / 2 : ℝ)]; exact log_lt_log hp (by linarith)
      have hfl : log (b / Δ) / log 2 - 1 < (j₀ : ℝ) := Int.sub_one_lt_floor _
      have hlb : log (b / Δ) / log 2 = -(log (Δ / b) / log 2) := by
       rw [show log (b / Δ) = -log (Δ / b) by rw [← log_inv, inv_div]]; ring
      have hpos_log : 0 < log (Δ / b) / log 2 := by
       have : (j₀ : ℝ) ≤ -2 := by exact_mod_cast (by omega : j₀ ≤ -2)
       linarith
      have hreal_c : (s.card : ℝ) ≤ (-1 - j₀ : ℤ) := by
       exact_mod_cast (Int.ofNat_le.mpr hcard_le).trans_eq (Int.toNat_of_nonneg (by omega))
      have hdiv : log (Δ / b) / log 2 ≤ 2 * log (Δ / b) := by
       rw [div_le_iff₀ (by linarith)]; nlinarith [(div_pos_iff_of_pos_right (by linarith : 0 < log 2)).mp hpos_log]
      exact hreal_c.trans (by push_cast; linarith [le_max_left (log (Δ / b)) 1])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      linarith [le_max_right (log (Δ / b)) 1]
   calc (s.card : ℝ) * (C_B * b) ^ 2 ≤ (2 * max (log (Δ / b)) 1) * (C_B * b) ^ 2 := by gcongr
    _ = 2 * C_B ^ 2 * b ^ 2 * max (log (Δ / b)) 1 := by ring
  refine (add_le_add hlo hhi).trans ?_; rw [← add_mul, ← ofReal_add (by positivity) (by positivity)]; refine mR (ofRL
   ?_) bot_le; have hM1 : (1 : ℝ) ≤ max (log (Δ / b)) 1 := le_max_right _ _
  nlinarith [sq_nonneg (C_B * b), mul_nonneg (by linarith : 0 ≤ max (log (Δ / b)) 1 - 1) (by linarith : 0 ≤ max (log (Δ
   / b)) 1)]
 have hcomb : ∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (cOp τ ψ j.1 g) ≤ 2 * (∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (A_j
  j.1)) + 2 * (∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (fun x => cOp τ ψ j.1 g x - A_j j.1 x)) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]; refine tsum_le_tsum fun j => ?_; have hmA :
   AEMeasurable (fun x => ‖A_j j.1 x‖ₑ ^ 2) vol := ((yLp huA_mem (hψ.integrable_dilate_left
   j.1)).1.aestronglyMeasurable.neg).enorm.pow_const 2
  rw [show l2En (cOp τ ψ j.1 g) = l2En (fun x => A_j j.1 x + (cOp τ ψ j.1 g x - A_j j.1 x)) from lintegral_congr fun x
   => by dsimp only; rw [add_sub_cancel]]; exact lAS hmA
 refine hcomb.trans ((add_le_add (mL hsumA bot_le) (mL hsumB bot_le)).trans ?_)
 rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ofReal_ofNat, ← ofRM (by norm_num), ← ofRM (by norm_num), ← ofReal_add (by
  positivity) (by positivity)]; refine mR (ofRL ?_) bot_le; have hM1 : (1 : ℝ) ≤ max (log (Δ / b)) 1 := le_max_right _ _
 have hCn : 4 * (1 + C_B) ≤ C_neg := le_max_left _ _; have h12 : (1 : ℝ) ≤ max (log (Δ / b)) 1 ^ 2 := (by nlinarith)
 have hb2 : b ^ 2 ≤ (b * max (log (Δ / b)) 1) ^ 2 := (by nlinarith [sq_nonneg b])
 calc 2 * (2 * b ^ 2) + 2 * (4 * C_B ^ 2 * (b * max (log (Δ / b)) 1) ^ 2)
     ≤ (4 * (1 + C_B) * (b * max (log (Δ / b)) 1)) ^ 2 := by
       nlinarith [sq_nonneg (C_B * (b * max (log (Δ / b)) 1)), mul_nonneg (by positivity : 0 ≤ C_B) (sq_nonneg (b * max
        (log (Δ / b)) 1))]
   _ ≤ (C_neg * (b * max (log (Δ / b)) 1)) ^ 2 := by gcongr
private theorem fIN (F : Lp ℂ 2 (vol : Measure ℝ)) : 𝓕⁻ F = 𝓕 (negLp F) := by
 have hc1 : Continuous (fun G : Lp ℂ 2 (vol : Measure ℝ) => (𝓕⁻ G : Lp ℂ 2 vol)) := (Lp.fourierTransformₗᵢ ℝ
  ℂ).symm.continuous; have hc2 : Continuous (fun G : Lp ℂ 2 (vol : Measure ℝ) => (𝓕 (negLp G) : Lp ℂ 2 vol)) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (Lp.isometry_compMeasurePreserving (measurePreserving_neg (vol : Measure
  ℝ))).continuous; refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
  ofNat_ne_top) F (isClosed_eq hc1 hc2) fun s => ?_; change 𝓕⁻ (s.toLp 2) = 𝓕 (negLp (s.toLp 2))
 rw [SchwartzMap.toLp_fourierInv_eq]; let sneg := s.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
 have hns : negLp (s.toLp 2) = sneg.toLp 2 vol := by
  apply Lp.ext; filter_upwards [Lp.coeFn_compMeasurePreserving (s.toLp 2) (measurePreserving_neg (volume : Measure ℝ)),
   (measurePreserving_neg (vol : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp (s.coeFn_toLp 2 vol), sneg.coeFn_toLp 2
   volume] with x h1 h2 h3; dsimp only [negLp, Function.comp_apply] at h1 h2 ⊢; rw [h1, h2, h3]; rfl
 rw [hns, SchwartzMap.toLp_fourier_eq]; apply Lp.ext; filter_upwards [(𝓕⁻ s).coeFn_toLp 2 volume, (𝓕 sneg).coeFn_toLp 2
  volume] with x h1 h2; rw [h1, h2, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]; exact congrFun
  (Real.fourierInv_eq_fourier_comp_neg (s : ℝ → ℂ)) x
private def iFI (K : ℝ → ℂ) (x : ℝ) : ℂ := ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * K ξ
private theorem iFIP {K : ℝ → ℂ} (hK1 : Integrable K vol) (hK2 : MemLp K 2 vol) : (∀ x, iFI K x = 𝓕 (fun ξ => K (-ξ)) x)
  ∧ (∀ x, ‖iFI K x‖ ≤ ∫ ξ, ‖K ξ‖) ∧ Continuous (iFI K) ∧ MemLp (iFI K) 2 vol ∧ (∀ hmem : MemLp (iFI K) 2 vol, 𝓕
  (hmem.toLp (iFI K)) = hK2.toLp K) ∧ l2En (iFI K) = l2En K := by
 have hfeq : ∀ x, iFI K x = 𝓕 (fun ξ => K (-ξ)) x := fun x => by
   simp only [iFI, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]; rw [← integral_neg_eq_self]; congr 1; ext ξ
   congr 2; push_cast; ring
 have hKneg1 : Integrable (fun ξ => K (-ξ)) vol := hK1.comp_neg; have hKneg2 : MemLp (fun ξ => K (-ξ)) 2 vol :=
  hK2.comp_measurePreserving (measurePreserving_neg vol)
 have hKneg_toLp : hKneg2.toLp (fun ξ => K (-ξ)) = negLp (hK2.toLp K) := by
   apply Lp.ext; filter_upwards [hKneg2.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hK2.toLp K) (measurePreserving_neg
    vol), (measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hK2.coeFn_toLp] with ξ h1 h2 h3
   dsimp only [negLp, Function.comp_apply] at h2 h3 ⊢; rw [h1, h2, h3]
 let Finv : Lp ℂ 2 (vol : Measure ℝ) := 𝓕⁻ (hK2.toLp K); have hae : iFI K =ᵐ[volume] (Finv : ℝ → ℂ) := by
   filter_upwards [coeFn_fourier_toLp_ae_eq hKneg1 hKneg2, Lp.ext_iff.mp (fIN (hK2.toLp K))] with x h1 h2; rw [hfeq x,
    ← h1, hKneg_toLp]; exact h2.symm
 refine ⟨hfeq, fun x => (hfeq x ▸ norm_fourier_le_integral_norm x).trans_eq
  (integral_neg_eq_self (fun ξ => ‖K ξ‖) vol), by
    rw [show iFI K = 𝓕 (fun ξ => K (-ξ)) from funext hfeq]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hKneg1,
   (Lp.memLp Finv).ae_eq hae.symm, fun hmem' => ?_, ?_⟩
 · have hlp : hmem'.toLp (iFI K) = Finv := by
    apply Lp.ext; filter_upwards [hmem'.coeFn_toLp, hae] with x h1 h2; exact h1.trans h2
   rw [hlp]; exact (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply (hK2.toLp K)
 · calc l2En (iFI K) = l2En (Finv : ℝ → ℂ) := lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])
    _ = l2En (hK2.toLp K : ℝ → ℂ) := by
      dsimp only [l2En]; rw [lSqN Finv, lSqN (hK2.toLp K)]; congr 2; exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map
       (hK2.toLp K)
    _ = l2En K := lintegral_congr_ae (hK2.coeFn_toLp.mono fun ξ hξ => by dsimp only; rw [hξ])
private theorem hdIFI {K : ℝ → ℂ} (hK1 : Integrable K vol) (hK1' : Integrable (fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) *
  Complex.I * K ξ) vol) (x₀ : ℝ) : HasDerivAt (iFI K) (iFI (fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * K ξ) x₀)
  x₀ := by
 let F : ℝ → ℝ → ℂ := fun x ξ => Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * K ξ; let F' : ℝ → ℝ → ℂ :=
  fun x ξ => Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * K ξ)
 have hme : ∀ x : ℝ, Continuous fun ξ : ℝ => Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := fun x =>
  continuous_exp.comp ((cOfR.comp (by fun_prop)).mul cC)
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
  (Eventually.of_forall fun x => (hme x).aestronglyMeasurable.mul hK1.aestronglyMeasurable)
  (hK1.norm.mono' (f := F x₀) ((hme x₀).aestronglyMeasurable.mul hK1.aestronglyMeasurable)
  (ae_of_all _ fun ξ => by dsimp only [F]; rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]))
  ((hme x₀).aestronglyMeasurable.mul hK1'.aestronglyMeasurable) (ae_of_all _ fun ξ x _ => by
   show ‖F' x ξ‖ ≤ ‖((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * K ξ‖
   dsimp only [F']; rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
  hK1'.norm (ae_of_all _ fun ξ x _ => ?_)).2
 have hl : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) (((2 * Real.pi * ξ : ℝ) : ℂ) *
  Complex.I) x :=
  (by have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t * ξ) (2 * Real.pi * 1 * ξ) x := ((hasDerivAt_id x).const_mul (2
  * Real.pi)).mul_const ξ; simpa only [mul_one] using (h1.ofReal_comp).mul_const Complex.I); exact ((hl.cexp).mul_const
  (K ξ)).congr_deriv (by dsimp only [F']; ring)
private def bSet : ℕ → Set ℝ
 | 0 => {ξ : ℝ | |ξ| ≤ 1}
 | r + 1 => {ξ : ℝ | r2 ^ r < |ξ| ∧ |ξ| ≤ r2 ^ (r + 1)}
private theorem msB (r : ℕ) : MeasurableSet (bSet r) := by
 cases r with
 | zero => exact (isClosed_le continuous_abs cC).measurableSet
 | succ r => exact (isOpen_lt cC continuous_abs).measurableSet.inter (isClosed_le continuous_abs cC).measurableSet
private theorem bPD : Pairwise (Function.onFun Disjoint bSet) := by
 intro m n hmn; rw [Function.onFun, disjoint_left]; intro ξ hm hn
 wlog hlt : m < n generalizing m n
 · exact this hmn.symm hn hm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
 cases n with
 | zero => omega
 | succ n => cases m with
   | zero =>
     have hlo : r2 ^ n < |ξ| := hn.1; have hhi : |ξ| ≤ 1 := hm; linarith [(one_le_pow₀ one_le_two : (1 : ℝ) ≤ (2 : ℝ) ^
      n)]
   | succ m =>
     have hlo : r2 ^ n < |ξ| := hn.1; have hhi : |ξ| ≤ r2 ^ (m + 1) := hm.2
     linarith [(pow_le_pow_right₀ one_le_two (by omega) : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n)]
private theorem uBU : ⋃ r : ℕ, bSet r = Set.univ := by
 ext ξ; simp only [mem_iUnion, mem_univ, iff_true]
 by_cases h1 : |ξ| ≤ 1
 · exact ⟨0, h1⟩
 · push Not at h1; classical
   obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |ξ| (by norm_num : (1 : ℝ) < 2); have hex : ∃ m : ℕ, |ξ| ≤ r2 ^ m := ⟨k,
    hk.le⟩; let m := Nat.find hex; have hms : |ξ| ≤ r2 ^ m := Nat.find_spec hex; have hm0 : 0 < m :=
    (by by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, pow_zero] at hms; linarith); obtain ⟨r, hr⟩ :=
    Nat.exists_eq_succ_of_ne_zero hm0.ne'; have hlt : r2 ^ r < |ξ| :=
    (by by_contra hle; push Not at hle; exact Nat.find_min hex (show r < m by omega) hle); rw [hr] at hms; exact ⟨r + 1,
    hlt, hms⟩
private theorem ibpR {u u' v v' : ℝ → ℂ} (huv' : Integrable (fun t => u t * v' t) vol) (hu'v : Integrable (fun t => u' t
  * v t) vol) (hu : ∀ t, HasDerivAt u (u' t) t) (hv : ∀ t, HasDerivAt v (v' t) t) (hu'c : Continuous u') (hv'c :
  Continuous v') (hbd : Tendsto (fun R : ℝ => u R * v R - u (-R) * v (-R)) atTop (𝓝 0)) : ∫ t, u t * v' t = ∫ t, -(u' t
  * v t) := by
 have ht1 := intervalIntegral_tendsto_integral huv' tendsto_neg_atTop_atBot tendsto_id; have ht2 :=
  intervalIntegral_tendsto_integral hu'v.neg tendsto_neg_atTop_atBot tendsto_id
 have hpart : ∀ R : ℝ, ∫ t in (-R)..R, u t * v' t = (u R * v R - u (-R) * v (-R)) + ∫ t in (-R)..R, -(u' t * v t) :=
  fun R => by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R) (fun t _ => hu t) (fun t _ => hv t)
   (hu'c.intervalIntegrable _ _) (hv'c.intervalIntegrable _ _); rw [hibp, sub_eq_add_neg,
   ← intervalIntegral.integral_neg]
 have hsum := hbd.add ht2; simp only [zero_add] at hsum; exact tendsto_nhds_unique ht1 (hsum.congr fun R => (hpart
  R).symm)
private theorem cHiLo {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ {τ : ℝ → ℝ}, ContDiff ℝ 2
  τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |d2i 2 τ x| ≤ M) → ∀ (j : ℤ) {g g' : ℝ → ℂ}, MemLp
  g 2 vol → Continuous g → Continuous g' → MemLp g' 2 vol → (∀ x, HasDerivAt g (g' x) x) → l2En (cOp τ ψ j g) ≤ ofR
  ((C_hi * (⨆ x, |deriv τ x|) * r2 ^ (-j)) ^ 2) * l2En g' := by
 have ⟨_, _, hψ_cd, _, ⟨Ck, hCk_bd⟩, _⟩ := hψ; have hψ1_int : Integrable (fun y : ℝ => |y| * ‖ψ y‖) vol :=
  (integrable_abs_rpow_mul_of_bound_cube hψ_cd.continuous.aestronglyMeasurable (α := 1) (by norm_num) (by norm_num) (by
  simpa [iteratedDeriv_zero] using fun y => (hCk_bd 0 (by omega) y).1)).congr
  (ae_of_all _ fun y => by simp [Real.rpow_one]); let I1 : ℝ := max (∫ y : ℝ, |y| * ‖ψ y‖) 1; refine
  ⟨sqrt 2 * I1, by positivity, fun {τ} hτ hτ' hτ_bdd hτ''_bdd j {g g'} hg _ hg'_c _ hgd => ?_⟩; obtain ⟨_, ⟨hb0, _, _⟩,
  _, ⟨_, hΔ_mvt⟩⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let b := ⨆ x, |deriv τ x|; have hdiff_τ := (cd2P hτ).1; have ⟨_, _, _,
  _, hqmp⟩ := τDP hτ hτ'; have hψj_int := hψ.integrable_dilate_left j; obtain ⟨hgw_mem, _⟩ := lpWS hτ hτ' hg; let Φ : ℝ
  → ℝ → ℝ → ℝ := fun v s x => x - v - (1 - s) * τ x - s * τ (x - v)
 have hZ_eq : ∀ᵐ x ∂vol, cOp τ ψ j g x = ∫ v, (g (x - τ x - v) - g (x - v - τ (x - v))) * dilate ψ j v := by
  filter_upwards [hqmp.ae (cAE hg hψj_int), cAE hgw_mem hψj_int] with x hx1 hx2; change Integrable (fun u => g u *
   dilate ψ j (x - τ x - u)) vol at hx1; have h1 : conv1 g (dilate ψ j) (x - τ x) = ∫ v, g (x - τ x - v) * dilate ψ j
   v := (by simp only [conv1, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [←
   integral_sub_left_eq_self (fun u => g u * dilate ψ j (x - τ x - u)) volume (x - τ x)]; simp only [sub_sub_cancel])
  have h2 : conv1 (wS τ g) (dilate ψ j) x = ∫ v, g (x - v - τ (x - v)) * dilate ψ j v :=
   (by simp only [conv1, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, wS]; rw [←
   integral_sub_left_eq_self (fun u => g (u - τ u) * dilate ψ j (x - u)) volume x]; simp only [sub_sub_cancel]); have
   hi1 : Integrable (fun v => g (x - τ x - v) * dilate ψ j v) vol :=
   (by simpa only [sub_sub_cancel] using hx1.comp_sub_left (x - τ x)); have hi2 : Integrable (fun v => g (x - v - τ (x
   - v)) * dilate ψ j v) vol := (by simpa only [wS, sub_sub_cancel] using hx2.comp_sub_left x); dsimp only [cOp]
  rw [wS, h1, h2, ← integral_sub hi1 hi2]; congr 1; ext v; ring
 have hdiff_pt : ∀ x v : ℝ, ‖g (x - τ x - v) - g (x - v - τ (x - v))‖ₑ ≤ ofR (b * |v|) * ∫⁻ s in Ioc (0 : ℝ) 1, ‖g' (Φ v
  s x)‖ₑ := fun x v => by
  let δ : ℝ := τ x - τ (x - v)
  have hγd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => g (Φ v s x)) (δ • g' (Φ v s x)) s := fun s _ =>
   (hgd _).scomp s (by
    rw [show (fun t : ℝ => Φ v t x) = fun t => x - v - τ x + t * δ by ext t; simp only [Φ, δ]; ring]
    simpa using ((hasDerivAt_id s).mul_const δ).const_add (x - v - τ x))
  have hsub : g (x - τ x - v) - g (x - v - τ (x - v)) = -∫ s in (0 : ℝ)..1, δ • g' (Φ v s x) := by
   have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγd
    (((hg'_c.comp (by dsimp only [Φ]; fun_prop)).const_smul δ).intervalIntegrable 0 1)
   rw [show Φ v 0 x = x - τ x - v by simp only [Φ]; ring,
    show Φ v 1 x = x - v - τ (x - v) by simp only [Φ]; ring] at hftc; rw [hftc, neg_sub]
  rw [hsub, enorm_neg, intervalIntegral.integral_of_le zero_le_one]; refine (enorm_integral_le_lintegral_enorm _).trans
   ?_; rw [← lCM _ _ ofRT]; refine lintegral_mono fun s => ?_; rw [enorm_smul, enorm_eq_ofReal_abs]; exact mR
   (ofRL (by simpa [δ] using (hΔ_mvt x (x - v)).2)) bot_le
 let wj : ℝ → ℝ≥0∞ := fun v => ofR |v| * ‖dilate ψ j v‖ₑ
 have hwj_int : ∫⁻ v, wj v = ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) := by
  have hsim2 : wj = fun v => ofR (|r2 ^ j * v| * ‖ψ (r2 ^ j * v)‖) :=
   (by ext v; dsimp only [wj, dilate]; rw [enorm_mul, c2Z, eOC (by
   positivity), ← enorm_norm (ψ _), enorm_of_nonneg (norm_nonneg _), ← ofRM (by positivity), ← ofRM (abs_nonneg _),
   abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]; congr 1; ring)
  rw [hsim2, lintegral_comp_mul_left_real (fun y => ofR (|y| * ‖ψ y‖)) (by positivity : (2 : ℝ) ^ j ≠ 0), abs_of_pos (by
   positivity : (0 : ℝ) < r2 ^ j), ← ofReal_inv_of_pos (by positivity : (0 : ℝ) < r2 ^ j), ← zpow_neg,
   ← ofReal_integral_eq_lintegral_ofReal hψ1_int (ae_of_all _ fun _ => by positivity), ← ofRM (by positivity)]
 let μ_vs : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioc (0 : ℝ) 1)); have hmw : AEMeasurable (fun p : ℝ × ℝ =>
  wj p.1) μ_vs := ((ENNReal.continuous_ofReal.comp continuous_abs).measurable.aemeasurable.mul ((cC.mul
  (hψ_cd.continuous.comp (cC.mul cId))).aestronglyMeasurable.enorm)).comp_quasiMeasurePreserving
  Measure.quasiMeasurePreserving_fst; have hM_eq : ∫⁻ p : ℝ × ℝ, wj p.1 ∂μ_vs = ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ
  y‖) :=
  (by rw [lintegral_prod _ hmw]; simp_rw [lintegral_const, restrict_apply_univ, volume_Ioc, sub_zero,
  ENNReal.ofReal_one, mul_one, hwj_int])
 have hpt_sq : ∀ᵐ x ∂vol, ‖cOp τ ψ j g x‖ₑ ^ 2 ≤ ofR (b ^ 2) * (ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) * ∫⁻ p : ℝ × ℝ,
  wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ^ 2 ∂μ_vs) := by
  filter_upwards [hZ_eq] with x hx; have hmg' : AEMeasurable (fun p : ℝ × ℝ => ‖g' (Φ p.1 p.2 x)‖ₑ) μ_vs :=
   (hg'_c.comp (by fun_prop : Continuous fun p : ℝ × ℝ => x - p.1 - (1 - p.2) * τ x - p.2 * τ (x -
   p.1))).aestronglyMeasurable.enorm
  have hstep1 : ‖∫ v, (g (x - τ x - v) - g (x - v - τ (x - v))) * dilate ψ j v‖ₑ ≤ ofR b * ∫⁻ p : ℝ × ℝ, wj p.1 * ‖g' (Φ
   p.1 p.2 x)‖ₑ ∂μ_vs := by
   refine (enorm_integral_le_lintegral_enorm _).trans ?_
   have h1 : ∀ v, ‖(g (x - τ x - v) - g (x - v - τ (x - v))) * dilate ψ j v‖ₑ ≤ ofR b * (wj v * ∫⁻ s in Ioc (0 : ℝ) 1,
    ‖g' (Φ v s x)‖ₑ) := fun v => by
    rw [enorm_mul]
    calc _ ≤ (ofR (b * |v|) * ∫⁻ s in Ioc (0 : ℝ) 1, ‖g' (Φ v s x)‖ₑ) * ‖dilate ψ j v‖ₑ :=
       mR (hdiff_pt x v) bot_le
     _ = ofR b * (wj v * ∫⁻ s in Ioc (0 : ℝ) 1, ‖g' (Φ v s x)‖ₑ) := by rw [ofRM hb0]; dsimp only [wj]; ring
   refine (lintegral_mono h1).trans ?_
   rw [lCM _ _ ofRT]; refine mL ?_ bot_le; have hmp : AEMeasurable (fun p : ℝ × ℝ => wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ)
    μ_vs := hmw.mul hmg'; rw [lintegral_prod _ hmp]; exact lintegral_mono fun v =>
    by dsimp only [wj]; rw [lCM _ _ (mul_ne_top ofRT enorm_ne_top)]
  have hcs : (∫⁻ p : ℝ × ℝ, wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ∂μ_vs) ^ 2 ≤ (∫⁻ p : ℝ × ℝ, wj p.1 ∂μ_vs) * ∫⁻ p : ℝ × ℝ, wj
   p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ^ 2 ∂μ_vs := by
   have hf1 : AEMeasurable (fun p : ℝ × ℝ => (wj p.1) ^ q2) μ_vs := hmw.pow_const _
   have heq_f : (fun p : ℝ × ℝ => wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ) = fun p => (wj p.1) ^ q2 *
    ((wj p.1) ^ q2 * ‖g' (Φ p.1 p.2 x)‖ₑ) :=
    (by ext p; rw [← mul_assoc, ← rpow_add_of_nonneg _ _ (by norm_num) (by
    norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1
    by norm_num, ENNReal.rpow_one]); have hsq := rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq μ_vs
    Real.HolderConjugate.two_two hf1 (hf1.mul hmg')) (by norm_num : (0 : ℝ) ≤ 2); simp only [Pi.mul_apply] at hsq
   rw [show (fun a : ℝ × ℝ => wj a.1 ^ (1 / 2 : ℝ) * (wj a.1 ^ (1 / 2 : ℝ) * ‖g' (Φ a.1 a.2 x)‖ₑ)) = fun p => wj p.1 *
    ‖g' (Φ p.1 p.2 x)‖ₑ from heq_f.symm, mul_rpow_of_nonneg _ _ (by norm_num), rHS, rHS, rpow_two] at hsq; exact
    hsq.trans_eq
    (congrArg₂ (· * ·) (lintegral_congr fun p => rHS _) (lintegral_congr fun p => by rw [mul_rpow_of_nonneg _ _ (by
    norm_num), rHS, rpow_two]))
  rw [hx]
  calc _ ≤ (ofR b * ∫⁻ p : ℝ × ℝ, wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ∂μ_vs) ^ 2 := pow_le_pow_left' hstep1 2
   _ = ofR (b ^ 2) * (∫⁻ p : ℝ × ℝ, wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ∂μ_vs) ^ 2 := by rw [mul_pow, ofReal_pow hb0]
   _ ≤ _ := mL (hcs.trans_eq (by rw [hM_eq])) bot_le
 refine (lintegral_mono_ae hpt_sq).trans ?_
 rw [lCM _ _ ofRT, lCM _ _ ofRT, lintegral_lintegral_swap
  ((hmw.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul
  ((hg'_c.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) =>
    q.1 - q.2.1 - (1 - q.2.2) * τ q.1 - q.2.2 * τ (q.1 - q.2.1))).aestronglyMeasurable.enorm.pow_const 2))]
 have hinner_le : ∀ p : ℝ × ℝ, p.2 ∈ Ioc (0 : ℝ) 1 → ∫⁻ x, wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ^ 2 ≤ wj p.1 * (2 * l2En g') :=
  fun p hp => by
  rw [lCM _ _ (mul_ne_top ofRT enorm_ne_top)]; refine mL ?_ bot_le; have hd_Φ : ∀ x, HasDerivAt (Φ p.1 p.2)
   (1 - (1 - p.2) * deriv τ x - p.2 * deriv τ (x - p.1)) x := fun x =>
   (((hasDerivAt_id x).sub_const p.1).sub ((hdiff_τ x).hasDerivAt.const_mul (1 - p.2))).sub
   (((hdiff_τ (x - p.1)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const p.1)).const_mul p.2) |>.congr_deriv (by ring)
  have hlo_Φ : ∀ x, q2 ≤ 1 - (1 - p.2) * deriv τ x - p.2 * deriv τ (x - p.1) := fun x => by
   nlinarith [(abs_le.mp (hτ' x)).2, (abs_le.mp (hτ' (x - p.1))).2, hp.1.le, hp.2]
  exact (difBij hd_Φ hlo_Φ).2.2.1 (fun y => ‖g' y‖ₑ ^ 2)
 have houter : (∫⁻ p : ℝ × ℝ, (∫⁻ x, wj p.1 * ‖g' (Φ p.1 p.2 x)‖ₑ ^ 2) ∂μ_vs) ≤ ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) *
  (2 * l2En g') := (lintegral_mono_ae ((quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
  hinner_le)).trans (by rw [lintegral_mul_const'' _ hmw, hM_eq]); refine (mL (mL houter bot_le) bot_le).trans ?_; have
  hnn1 : 0 ≤ r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖ := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
 have hrearr : ofR (b ^ 2) * (ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) * (ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) * (2 *
  l2En g'))) = ofR (2 * (b * r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) ^ 2) * l2En g' := by
  rw [← ofReal_ofNat]
  calc _ = (ofR (b ^ 2) * ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) *
      ofR (r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) * ofR 2) * l2En g' := by ring
   _ = _ := by rw [← ofRM (sq_nonneg b), ← ofRM (by positivity), ← ofRM (by positivity)]; congr 2; ring
 rw [hrearr]; refine mR (ofRL ?_) bot_le; have hI1 : ∫ y : ℝ, |y| * ‖ψ y‖ ≤ I1 := le_max_left _ _
 calc 2 * (b * r2 ^ (-j) * ∫ y : ℝ, |y| * ‖ψ y‖) ^ 2 ≤ 2 * (b * r2 ^ (-j) * I1) ^ 2 := by gcongr
  _ = (sqrt 2 * I1 * b * r2 ^ (-j)) ^ 2 := by simp only [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
private theorem cLoHi {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ {τ : ℝ → ℝ}, ContDiff ℝ 2
  τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |d2i 2 τ x| ≤ M) → ∀ (j : ℕ) {g h : ℝ → ℂ}, MemLp
  g 2 vol → Continuous g → MemLp h 2 vol → (∃ Mh, ∀ x, ‖h x‖ ≤ Mh) → (∀ x, HasDerivAt h (g x) x) → l2En (cOp τ ψ (j : ℤ)
  g) ≤ ofR ((C_lo * (((⨆ x, |deriv τ x|) + ⨆ x, |d2i 2 τ x|) * r2 ^ (j : ℤ))) ^ 2) * l2En h := by
 have ⟨_, _, hψ_cd, _, ⟨Ck, hCk_bd⟩, _⟩ := hψ; have hCk : 0 ≤ Ck := (norm_nonneg _).trans
  (by simpa using (hCk_bd 0 (by omega) 0).1); obtain ⟨I₁, hI₁_pos, hI₁⟩ := lEiC 1 (by omega); have hψ0_int : Integrable
  ψ vol := (by simpa only [iteratedDeriv_zero] using hψ.integrable_iteratedDeriv_left (n := 0) (by omega)); have hψ1_int
  : Integrable (deriv ψ) vol :=
  (by simpa only [iteratedDeriv_one] using hψ.integrable_iteratedDeriv_left (n := 1) (by omega)); let I0 : ℝ := max (∫
  y, ‖ψ y‖) 1; let Id1 : ℝ := max (∫ y, ‖deriv ψ y‖) 1; let C_lo : ℝ := max (sqrt 2 * (5 * Id1 + (3 / 2 : ℝ) * Ck * I₁ +
  4 * I0)) 1; refine ⟨C_lo, by positivity, fun {τ} hτ hτ' hτ_bdd hτ''_bdd j {g h} hg hg_c hh ⟨Mh, hMh⟩ hhd => ?_⟩
 obtain ⟨_, ⟨hb0, hb_half, hle_b⟩, ⟨hc0, hle_c⟩, ⟨_, hΔ_mvt⟩⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let b := ⨆ x, |deriv τ x|
 let c := ⨆ x, |d2i 2 τ x|; have ⟨hdiff_τ, hdiff_τ', hcτ', hc_τ''⟩ := cd2P hτ; have ⟨hγ_d, hγ_lo, hγ_hi, hne, hqmp⟩ :=
  τDP hτ hτ'; have hψj_int := hψ.integrable_dilate_left (j : ℤ); have hψjd := dDB hψ_cd hCk (fun n hn y => (hCk_bd n hn
  y).1) (j : ℤ); let dψj : ℝ → ℂ := fun y => (2 : ℂ) ^ (2 * (j : ℤ)) * deriv ψ (r2 ^ (j : ℤ) * y); have hc_dψj :
  Continuous dψj := cC.mul ((cd2C hψ_cd).2.2.comp (cC.mul cId)); have hc_ψj : Continuous (dilate ψ (j : ℤ)) := cC.mul
  (hψ_cd.continuous.comp (cC.mul cId)); have hdψj_int : Integrable dψj vol :=
  (hψ1_int.comp_mul_left' (by positivity : r2 ^ (j : ℤ) ≠ 0)).const_mul _; have hdψj_L1 : ∫⁻ y, ‖dψj y‖ₑ ≤ ofR (r2 ^ (j
  : ℤ) * Id1) := (by rw [lEdS hψ1_int (j : ℤ)]; exact ofRL (mL (le_max_left _ _) (by positivity)))
 have hψj_vanish : ∀ a : ℝ, Tendsto (fun R : ℝ => ‖dilate ψ (j : ℤ) (a - R)‖) atTop (𝓝 0) ∧ Tendsto (fun R : ℝ =>
  ‖dilate ψ (j : ℤ) (a + R)‖) atTop (𝓝 0) := fun a => by
  have hbd_y : ∀ y : ℝ, ‖dilate ψ (j : ℤ) y‖ ≤ r2 ^ (j : ℤ) * Ck / (1 + r2 ^ (j : ℤ) * |y|) ^ 3 := fun y => by
    dsimp only [dilate]; rw [norm_mul, c2Z, norm_real, norm_of_nonneg (by positivity)]; have h0 :=
     (hCk_bd 0 (by omega) (r2 ^ (j : ℤ) * y)).1
    rw [iteratedDeriv_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j : ℤ))] at h0
    calc _ ≤ r2 ^ (j : ℤ) * (Ck / (1 + r2 ^ (j : ℤ) * |y|) ^ 3) := by gcongr
     _ = _ := by ring
  have ht : ∀ s : ℝ, |s| = 1 → Tendsto (fun R : ℝ => ‖dilate ψ (j : ℤ) (a + s * R)‖) atTop (𝓝 0) := fun s hs =>
    squeeze_zero (fun _ => norm_nonneg _) (fun R => hbd_y (a + s * R))
     (tendsto_const_nhds.div_atTop
     ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp (tendsto_const_nhds.add_atTop ((tendsto_atTop_mono (fun R => by
        have h1 := abs_sub_abs_le_abs_sub (s * R) (-a); rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, hs,
         one_mul] at h1
        show R + -|a| ≤ |a + s * R|; linarith [le_abs_self R])
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -|a|)))).const_mul_atTop (by positivity)))))
  exact ⟨by simpa [sub_eq_add_neg, neg_one_mul] using ht (-1) (by simp), by simpa using ht 1 (by simp)⟩
 let K : ℝ → ℝ → ℂ := fun x t => ((1 - deriv τ t : ℝ) : ℂ) * dψj (x - τ x - (t - τ t)) - ((1 / (1 - deriv τ t) : ℝ) : ℂ)
  * dψj (x - t) + ((d2i 2 τ t / (1 - deriv τ t) ^ 2 : ℝ) : ℂ) * dilate ψ (j : ℤ) (x - t); have hK_meas :
  AEStronglyMeasurable (Function.uncurry K) (volume.prod vol) := ((((cOfR.comp (cC.sub (hcτ'.comp continuous_snd))).mul
  (hc_dψj.comp ((continuous_fst.sub (hdiff_τ.continuous.comp continuous_fst)).sub (continuous_snd.sub
  (hdiff_τ.continuous.comp continuous_snd))))).sub ((cOfR.comp (cC.div (cC.sub (hcτ'.comp continuous_snd)) fun p => hne
  p.2)).mul (hc_dψj.comp (continuous_fst.sub continuous_snd)))).add ((cOfR.comp ((hc_τ''.comp continuous_snd).div
  ((cC.sub (hcτ'.comp continuous_snd)).pow 2) fun p => pow_ne_zero 2 (hne p.2))).mul (hc_ψj.comp (continuous_fst.sub
  continuous_snd)))).aestronglyMeasurable; let φM : ℝ → ℝ≥0∞ := fun y => ofR (5 * b) * ‖dψj y‖ₑ + ofR ((3 / 2 : ℝ) * b *
  Ck * r2 ^ (j : ℤ)) * ofR (r2 ^ ((1 + 1 : ℕ) * (j : ℤ)) * |y| ^ 1 / (1 + q2 * r2 ^ (j : ℤ) * |y|) ^ 3) + ofR (4 * c) *
  ‖dilate ψ (j : ℤ) y‖ₑ
 have hbd_c2 : ∀ t, |d2i 2 τ t| / (1 - deriv τ t) ^ 2 ≤ 4 * c := fun t => by
  have := hγ_lo t
  calc |d2i 2 τ t| / (1 - deriv τ t) ^ 2 ≤ c / q2 ^ 2 := by gcongr; exact hle_c t
    _ = 4 * c := by ring
 have hbd_inv : ∀ t, 1 / (1 - deriv τ t) ≤ 2 := fun t => by have := hγ_lo t; rw [div_le_iff₀ (by linarith)]; linarith
 have hK_pt : ∀ x t : ℝ, ‖K x t‖ₑ ≤ φM (x - t) := fun x t => by
  have hsplit : K x t = (((1 - deriv τ t) - 1 / (1 - deriv τ t) : ℝ) : ℂ) * dψj (x - t) + ((1 - deriv τ t : ℝ) : ℂ) *
   (dψj (x - τ x - (t - τ t)) - dψj (x - t)) + ((d2i 2 τ t / (1 - deriv τ t) ^ 2 : ℝ) : ℂ) * dilate ψ (j : ℤ) (x - t) :=
   (by dsimp only [K]; push_cast; ring); rw [hsplit]; refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _
   _).trans (add_le_add ?_ ?_)) ?_)
  · rw [enorm_mul, eOA]; refine mR (ofRL ?_) bot_le; have hlo := hγ_lo t
    rw [show (1 - deriv τ t) - 1 / (1 - deriv τ t) = deriv τ t * (deriv τ t - 2) / (1 - deriv τ t) by
     field_simp [(by linarith : 0 < 1 - deriv τ t).ne']; ring, abs_div, abs_mul, abs_of_pos
      (by linarith : (0 : ℝ) < 1 - deriv τ t)]
    have hdt2 : |deriv τ t - 2| ≤ 5 / 2 := abs_le.mpr
     ⟨by linarith [(abs_le.mp (hτ' t)).1], by linarith [(abs_le.mp (hτ' t)).2]⟩
    calc |deriv τ t| * |deriv τ t - 2| / (1 - deriv τ t) ≤ b * (5 / 2) / (1 / 2) := by gcongr; exact hle_b t
     _ = 5 * b := by ring
  · rw [enorm_mul, eOA, ← enorm_norm, enorm_of_nonneg (norm_nonneg _), ← ofRM (abs_nonneg _), ← ofRM (by positivity)]
    refine ofRL ?_; have hd2 := hψjd.2.2.2 (x - t) (τ x - τ t) ((hΔ_mvt x t).2.trans (mR hb_half (abs_nonneg _)))
    rw [show x - τ x - (t - τ t) = (x - t) - (τ x - τ t) by ring]; have h2j3 : r2 ^ (3 * (j : ℤ)) = r2 ^ (j : ℤ) * r2 ^
     ((1 + 1 : ℕ) * (j : ℤ)) := (by rw [← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring)
    calc |1 - deriv τ t| * ‖dψj (x - t - (τ x - τ t)) - dψj (x - t)‖
        ≤ (3 / 2 : ℝ) * (|τ x - τ t| * r2 ^ (3 * (j : ℤ)) * Ck / (1 + q2 * r2 ^ (j : ℤ) * |x - t|) ^ 3) :=
          mul_le_mul (hγ_hi t) hd2 (norm_nonneg _) (by norm_num)
      _ ≤ (3 / 2 : ℝ) * ((b * |x - t|) * r2 ^ (3 * (j : ℤ)) * Ck / (1 + q2 * r2 ^ (j : ℤ) * |x - t|) ^ 3) := by
          gcongr; exact (hΔ_mvt x t).2
      _ = _ := by rw [h2j3, pow_one]; ring
  · rw [enorm_mul, eOA, abs_div, abs_of_pos (sq_pos_of_pos (by linarith [hγ_lo t] : (0 : ℝ) < 1 - deriv τ t))]
    exact mR (ofRL (hbd_c2 t)) bot_le
 let M_K : ℝ := (5 * Id1 + (3 / 2 : ℝ) * Ck * I₁ + 4 * I0) * ((b + c) * r2 ^ (j : ℤ)); have h2j_ge1 : (1 : ℝ) ≤ r2 ^ (j
  : ℤ) := (by rw [zpow_natCast]; exact one_le_pow₀ one_le_two)
 have hφM_int : ∫⁻ y, φM y ≤ ofR M_K := by
  have hm1 : AEMeasurable (fun y => ofR (5 * b) * ‖dψj y‖ₑ) vol := (hc_dψj.aestronglyMeasurable.enorm).const_mul _; have
   hm2 : AEMeasurable (fun y => ofR ((3 / 2 : ℝ) * b * Ck * r2 ^ (j : ℤ)) * ofR (r2 ^ ((1 + 1 : ℕ) * (j : ℤ)) * |y| ^ 1
   / (1 + q2 * r2 ^ (j : ℤ) * |y|) ^ 3)) vol :=
   (ENNReal.continuous_ofReal.comp ((cC.mul (continuous_abs.pow 1)).div ((cC.add (cC.mul continuous_abs)).pow 3) fun y
   => ne_of_gt
   (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (abs_nonneg
   y))) 3))).measurable.aemeasurable.const_mul _; have hm12 : AEMeasurable (fun y => ofR (5 * b) * ‖dψj y‖ₑ + ofR ((3 /
   2 : ℝ) * b * Ck * r2 ^ (j : ℤ)) * ofR (r2 ^ ((1 + 1 : ℕ) * (j : ℤ)) * |y| ^ 1 / (1 + q2 * r2 ^ (j : ℤ) * |y|) ^ 3))
   vol := hm1.add hm2; dsimp only [φM]; rw [lintegral_add_left' hm12, lintegral_add_left' hm1, lCM _ _ ofRT, lCM _ _
   ofRT, lCM _ _ ofRT, lintegral_enorm_dilate, ← ofReal_integral_norm_eq_lintegral_enorm hψ0_int]; refine (add_le_add
   (add_le_add (mL hdψj_L1 bot_le) (mL (hI₁ (j : ℤ)) bot_le)) (mL (ofRL (le_max_left (∫ y, ‖ψ y‖) 1)) bot_le)).trans ?_
  rw [← ofRM (by positivity), ← ofRM (by positivity), ← ofRM (by positivity), ← ofReal_add (by positivity) (by
   positivity), ← ofReal_add (by positivity) (by positivity)]
  exact ofRL (by
    dsimp only [M_K]; have hc2 : 4 * c * I0 ≤ 4 * I0 * (c * r2 ^ (j : ℤ)) := by
     have := mL h2j_ge1 (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * I0) hc0); linarith
    nlinarith [mul_nonneg hb0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j : ℤ) * I0), mul_nonneg hc0
     (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j : ℤ) * (5 * Id1 + (3 / 2 : ℝ) * Ck * I₁))])
 obtain ⟨hhw_mem, hhw_le⟩ := lpWS hτ hτ' hh; obtain ⟨hgw_mem, _⟩ := lpWS hτ hτ' hg
 have hZ_ibp : ∀ᵐ x ∂vol, cOp τ ψ (j : ℤ) g x = ∫ t, K x t * wS τ h t := by
  filter_upwards [hqmp.ae (cAE hg hψj_int), cAE hgw_mem hψj_int] with x hx1 hx2; change Integrable (fun y => g y *
   dilate ψ (j : ℤ) (x - τ x - y)) vol at hx1
  have hbd_van : ∀ (a C : ℝ) (u : ℝ → ℂ), 0 ≤ C → (∀ t, ‖u t‖ ≤ C * ‖dilate ψ (j : ℤ) (a - t)‖) → Tendsto (fun R : ℝ =>
   u R - u (-R)) atTop (𝓝 0) := fun a C u hC hu => by
    have ht1 : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
     (squeeze_zero (fun _ => norm_nonneg _) hu (by simpa using (hψj_vanish a).1.const_mul C)); have ht2 : Tendsto (fun
     R => u (-R)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
     (squeeze_zero (fun _ => norm_nonneg _) (fun R => by simpa [sub_neg_eq_add] using hu (-R))
     (by simpa using (hψj_vanish a).2.const_mul C)); simpa using ht1.sub ht2
  have h1_ibp : conv1 g (dilate ψ (j : ℤ)) (x - τ x) = ∫ t, wS τ h t * (((1 - deriv τ t : ℝ) : ℂ) * dψj (x - τ x - (t
   - τ t))) := by
    have hrhs_int : Integrable (fun y => -dψj (x - τ x - y) * h y) vol :=
     ((hdψj_int.comp_sub_left (x - τ x)).norm.const_mul (max Mh 0)).mono'
     ((hc_dψj.comp (cC.sub cId)).neg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
     (ae_of_all _ fun y =>
     by rw [norm_mul, norm_neg, mul_comm]; exact mR ((hMh y).trans (le_max_left _ _)) (norm_nonneg _)); have hstep :=
     ibpR (hx1.congr (ae_of_all _ fun y => mul_comm _ _)) hrhs_int
     (fun y => ((hψjd.1 _).scomp y (by simpa using (hasDerivAt_id y).const_sub (x - τ x))).congr_deriv
     (by dsimp only [dψj]; rw [real_smul]; norm_num)) hhd (hc_dψj.comp (cC.sub cId)).neg hg_c
     (hbd_van (x - τ x) (max Mh 0) (fun y => dilate ψ (j : ℤ) (x - τ x - y) * h y) (le_max_right _ _) fun y =>
     by rw [norm_mul, mul_comm]; exact mR ((hMh y).trans (le_max_left _ _)) (norm_nonneg _)); change ∫ y, g y * dilate ψ
     (j : ℤ) (x - τ x - y) = _
    rw [show (∫ y, g y * dilate ψ (j : ℤ) (x - τ x - y)) = ∫ y, dilate ψ (j : ℤ) (x - τ x - y) * g y from
      integral_congr_ae (ae_of_all _ fun y => mul_comm _ _), hstep,
      show (∫ y, -(-dψj (x - τ x - y) * h y)) = ∫ y, h y * dψj (x - τ x - y) by congr 1; ext y; ring,
      ← (difBij hγ_d hγ_lo).2.2.2 (fun y => h y * dψj (x - τ x - y))]; congr 1; ext t; simp only [wS, real_smul]; ring
  let q : ℝ → ℂ := fun t => ((1 / (1 - deriv τ t) : ℝ) : ℂ) * dilate ψ (j : ℤ) (x - t); let q' : ℝ → ℂ := fun t => ((d2i
   2 τ t / (1 - deriv τ t) ^ 2 : ℝ) : ℂ) * dilate ψ (j : ℤ) (x - t) - ((1 / (1 - deriv τ t) : ℝ) : ℂ) * dψj (x - t)
  have hq'c : Continuous q' := ((cOfR.comp (hc_τ''.div ((cC.sub hcτ').pow 2) fun t => pow_ne_zero 2 (hne t))).mul
   (hc_ψj.comp (cC.sub cId))).sub ((cOfR.comp (cC.div (cC.sub hcτ') hne)).mul (hc_dψj.comp (cC.sub cId)))
  have hq_int : Integrable (fun t => q' t * wS τ h t) vol :=
    ((((hψj_int.comp_sub_left x).norm.const_mul (4 * c)).add ((hdψj_int.comp_sub_left x).norm.const_mul 2)).const_mul
     (max Mh 0)).mono'
     (hq'c.aestronglyMeasurable.mul hhw_mem.aestronglyMeasurable) (ae_of_all _ fun t => by
      rw [norm_mul, mul_comm]; refine mul_le_mul ((hMh _).trans (le_max_left _ _)) ((norm_sub_le _ _).trans (add_le_add
       ?_ ?_)) (norm_nonneg _) (le_max_right _ _)
      · rw [norm_mul, norm_real, norm_eq_abs, abs_div, abs_of_pos
         (sq_pos_of_pos (by linarith [hγ_lo t] : (0 : ℝ) < 1 - deriv τ t))]; exact mR (hbd_c2 t) (norm_nonneg _)
      · rw [norm_mul, norm_real, norm_eq_abs, abs_div, abs_one, abs_of_pos (by linarith [hγ_lo t])]
        exact mR (hbd_inv t) (norm_nonneg _))
  have h2_ibp : conv1 (wS τ g) (dilate ψ (j : ℤ)) x = ∫ t, wS τ h t * (-q' t) := by
    have hqd : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t => by
     have hd_den : HasDerivAt (fun s => 1 - deriv τ s) (-d2i 2 τ t) t :=
      (by have h2 : HasDerivAt (deriv τ) (d2i 2 τ t) t := (by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hdiff_τ' t).hasDerivAt); simpa using h2.const_sub (1 : ℝ))
     have hd_inv : HasDerivAt (fun s => 1 / (1 - deriv τ s)) (d2i 2 τ t / (1 - deriv τ t) ^ 2) t :=
      ((hd_den.inv (hne t)).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => one_div _); have
      hd_ψ : HasDerivAt (fun s => dilate ψ (j : ℤ) (x - s)) (-dψj (x - t)) t :=
      ((hψjd.1 _).scomp t (by simpa using (hasDerivAt_id t).const_sub x)).congr_deriv
      (by dsimp only [dψj]; rw [real_smul]; norm_num); exact ((hd_inv.ofReal_comp).mul hd_ψ).congr_deriv
      (by dsimp only [q']; ring)
    have hhw_d : ∀ t : ℝ, HasDerivAt (wS τ h) (((1 - deriv τ t : ℝ) : ℂ) * wS τ g t) t := fun t =>
     ((hhd (t - τ t)).scomp t (hγ_d t)).congr_deriv (by simp [wS, real_smul])
    have hL_eq : ∀ t, q t * (((1 - deriv τ t : ℝ) : ℂ) * wS τ g t) = wS τ g t * dilate ψ (j : ℤ) (x - t) := fun t => by
     dsimp only [q]
     calc _ = (((1 / (1 - deriv τ t) * (1 - deriv τ t) : ℝ) : ℂ)) * (wS τ g t * dilate ψ (j : ℤ) (x - t)) := by
           push_cast; ring
       _ = _ := by rw [one_div_mul_cancel (hne t), Complex.ofReal_one, one_mul]
    have hstep := ibpR (hx2.congr (ae_of_all _ fun t => (hL_eq t).symm)) hq_int hqd hhw_d hq'c
     ((cOfR.comp (cC.sub hcτ')).mul (hg_c.comp (cId.sub hdiff_τ.continuous)))
     (hbd_van x (2 * max Mh 0) (fun t => q t * wS τ h t) (by positivity) fun t => by
      dsimp only [q, wS]
      rw [norm_mul, norm_mul, norm_real, norm_eq_abs, abs_div, abs_one, abs_of_pos (by linarith [hγ_lo t])]
      calc _ ≤ (2 * ‖dilate ψ (j : ℤ) (x - t)‖) * max Mh 0 :=
         mul_le_mul (mR (hbd_inv t) (norm_nonneg _)) ((hMh _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        _ = _ := by ring)
    change ∫ t, wS τ g t * dilate ψ (j : ℤ) (x - t) = _; rw [show (∫ t, wS τ g t * dilate ψ (j : ℤ) (x - t)) = ∫ t, q t
     * (((1 - deriv τ t : ℝ) : ℂ) * wS τ g t) from integral_congr_ae (ae_of_all _ fun t => (hL_eq t).symm), hstep]
    congr 1; ext t; ring
  have hi1 : Integrable (fun t => wS τ h t * (((1 - deriv τ t : ℝ) : ℂ) * dψj (x - τ x - (t - τ t)))) vol := by
    refine ⟨hhw_mem.aestronglyMeasurable.mul ((cOfR.comp (cC.sub hcτ')).mul (hc_dψj.comp (cC.sub (cId.sub
     hdiff_τ.continuous)))).aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    have hbd1 : ∀ t, ‖wS τ h t * (((1 - deriv τ t : ℝ) : ℂ) * dψj (x - τ x - (t - τ t)))‖ₑ ≤ ofR (max Mh 0) * (ofR (1
     - deriv τ t) * ‖dψj (x - τ x - (t - τ t))‖ₑ) := fun t => by
     rw [enorm_mul, enorm_mul, ← enorm_norm, enorm_of_nonneg (norm_nonneg _), eOC (by linarith [hγ_lo t])]; exact mR
      (ofRL ((hMh _).trans (le_max_left _ _))) bot_le
    refine (lintegral_mono hbd1).trans_lt ?_; rw [lCM _ _ ofRT, (difBij hγ_d hγ_lo).2.1 (fun y => ‖dψj (x - τ x - y)‖ₑ),
     lintegral_sub_left_eq_self (fun y => ‖dψj y‖ₑ) (x - τ x)]; exact mul_lt_top ofReal_lt_top (hdψj_L1.trans_lt
     ofReal_lt_top)
  have hi2 : Integrable (fun t => wS τ h t * (-q' t)) vol := hq_int.neg.congr
   (ae_of_all _ fun t => by dsimp only [Pi.neg_apply]; ring); dsimp only [cOp]; rw [wS, h1_ibp, h2_ibp, ← integral_sub
   hi1 hi2]; congr 1; ext t; dsimp only [K, q']; ring
 have hsch := sDM hK_meas ofRT hK_pt hφM_int hhw_mem; have heqZ : l2En (cOp τ ψ (j : ℤ) g) = l2En (fun x => ∫ t, K x t *
  wS τ h t) := lintegral_congr_ae (hZ_ibp.mono fun x hx => by dsimp only; rw [hx]); rw [heqZ]; refine (hsch.trans (mL
  hhw_le bot_le)).trans ?_; rw [← mul_assoc, ← ofReal_ofNat, ← ofRM (by positivity), ← ofRM (by positivity)]; refine mR
  (ofRL ?_) bot_le; have hClo : sqrt 2 * (5 * Id1 + (3 / 2 : ℝ) * Ck * I₁ + 4 * I0) ≤ C_lo := le_max_left _ _
 calc M_K * M_K * 2 = (sqrt 2 * (5 * Id1 + (3 / 2 : ℝ) * Ck * I₁ + 4 * I0) * ((b + c) * r2 ^ (j : ℤ))) ^ 2 := by
       dsimp only [M_K]; simp only [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
   _ ≤ (C_lo * ((b + c) * r2 ^ (j : ℤ))) ^ 2 := by gcongr
private theorem sND (k : ℕ) : ∑' n : ℕ, ofR (r2 ^ (-|((k : ℤ) - (n : ℤ))|)) ≤ 3 := by
 have hshift : ∀ (N : ℕ) (f : ℕ → ℝ≥0∞), ∑' n : ℕ, f n = (∑ n ∈ fRng N, f n) + ∑' m : ℕ, f (m + N) := fun N => by
  induction N with
  | zero => intro f; simp
  | succ N ih =>
   intro f; rw [ih f, sum_range_succ, add_assoc]; congr 1; rw [tZA (fun m => f (m + N)), zero_add]; congr 1
   exact tsum_congr fun m => by rw [show m + 1 + N = m + (N + 1) by omega]
 have hsplit : (∑' n : ℕ, ofR (r2 ^ (-|((k : ℤ) - (n : ℤ))|))) =
  (∑ n ∈ fRng (k + 1), ofR (r2 ^ (-|((k : ℤ) - (n : ℤ))|))) + ∑' m : ℕ, ofR (r2 ^ (-((m + 1 : ℕ) : ℤ))) :=
  (by
    rw [hshift (k + 1)]; congr 1; exact tsum_congr fun m => by
      congr 2; rw [show -|((k : ℤ) - ((m + (k + 1) : ℕ) : ℤ))| = -((m + 1 : ℕ) : ℤ) by
        rw [abs_of_neg (by omega)]; omega])
 have h1_le : ∑ n ∈ fRng (k + 1), ofR (r2 ^ (-|((k : ℤ) - (n : ℤ))|)) ≤ 2 := by
  rw [← ofReal_sum_of_nonneg (fun _ _ => by positivity), ← ofReal_ofNat]; refine ofRL ?_
  have hrev : ∑ n ∈ fRng (k + 1), (r2 ^ (-|((k : ℤ) - (n : ℤ))|)) = ∑ m ∈ fRng (k + 1), q2 ^ m :=
   sum_bij (fun n _ => k - n) (fun n hn => mem_range.mpr (by have := mem_range.mp hn; omega))
    (fun _ ha _ hb hab => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
    (fun m hm => ⟨k - m, mem_range.mpr (by have := mem_range.mp hm; omega), by have := mem_range.mp hm; omega⟩)
    (fun n hn => by
     have hnk : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
     rw [show -|((k : ℤ) - (n : ℤ))| = -(((k - n : ℕ) : ℤ))
      by rw [abs_of_nonneg (by omega)]; omega, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow])
  rw [hrev]; have hs := (summable_geometric_of_lt_one (r := q2) (by norm_num) (by norm_num)).sum_le_tsum (fRng (k + 1))
   (fun _ _ => by positivity); rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs; linarith
 have h2_le : ∑' m : ℕ, ofR (r2 ^ (-((m + 1 : ℕ) : ℤ))) ≤ 1 := by
  have hterm : ∀ m : ℕ, r2 ^ (-((m + 1 : ℕ) : ℤ)) = q2 * q2 ^ m := fun m => by
   rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow, pow_succ']; ring
  have hsumm : Summable fun m : ℕ => r2 ^ (-((m + 1 : ℕ) : ℤ)) :=
   ((summable_geometric_of_lt_one (r := q2) (by norm_num) (by norm_num)).mul_left q2).congr fun m => (hterm m).symm
  rw [← ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm, ← ENNReal.ofReal_one]; refine ofRL ?_
  rw [tsum_congr hterm, _root_.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
 rw [hsplit]; exact (add_le_add h1_le h2_le).trans_eq (by norm_num)
private theorem tlFS {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℂ) (hu : ∀ r ∈ s, MemLp (u r) 2 vol) : ((∑ r ∈ s.attach,
  (hu r.1 r.2).toLp (u r.1) : Lp ℂ 2 vol) : ℝ → ℂ) =ᵐ[volume] fun x => ∑ r ∈ s, u r x := by
 classical
 have hgen : ∀ (t : Finset ι) (ht : ∀ r ∈ t, MemLp (u r) 2 vol), ((∑ r ∈ t.attach, (ht r.1 r.2).toLp (u r.1) : Lp ℂ 2
  vol) : ℝ → ℂ) =ᵐ[volume] fun x => ∑ r ∈ t, u r x := fun t => by
  induction t using Finset.induction with
  | empty => intro _; simpa [Pi.zero_def] using Lp.coeFn_zero ℂ 2 (vol : Measure ℝ)
  | @insert a t ha ih =>
   intro ht; have heq : ∑ r ∈ (insert a t).attach, (ht r.1 r.2).toLp (u r.1) = (ht a (Finset.mem_insert_self a t)).toLp
    (u a) + ∑ r ∈ t.attach, (ht r.1 (Finset.mem_insert_of_mem r.2)).toLp (u r.1) :=
    (by rw [Finset.attach_insert, sum_insert (by
    simp [ha]), sum_image (fun x _ y _ h => Subtype.ext (Subtype.mk.inj h))]); rw [heq]
   filter_upwards [Lp.coeFn_add ((ht a (Finset.mem_insert_self a t)).toLp (u a)) (∑ r ∈ t.attach, (ht r.1
    (Finset.mem_insert_of_mem r.2)).toLp (u r.1)), (ht a (Finset.mem_insert_self a t)).coeFn_toLp, ih (fun r hr => ht r
    (Finset.mem_insert_of_mem hr))] with x h1 h2 h3; rw [h1, Pi.add_apply, h2, h3, sum_insert ha]
 exact hgen s hu
private theorem eCS {N : ℕ} (w y : ℕ → ℝ≥0∞) (hw : ∀ r, w r ≠ ∞) (hy : ∀ r, y r ≠ ∞) : (∑ r ∈ fRng N, w r * y r) ^ 2 ≤
  (∑ r ∈ fRng N, w r) * ∑ r ∈ fRng N, w r * y r ^ 2 := by
 have h1 : ∑ r ∈ fRng N, w r * y r = ofR (∑ r ∈ fRng N, (w r).toReal * (y r).toReal) :=
  (by
    rw [ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact sum_congr rfl fun r _ => by rw [ofRM toReal_nonneg, ofReal_toReal (hw r), ofReal_toReal (hy r)])
 have h2 : ∑ r ∈ fRng N, w r = ofR (∑ r ∈ fRng N, (w r).toReal) :=
  (by rw [ofReal_sum_of_nonneg (fun _ _ => toReal_nonneg)]; exact sum_congr rfl fun r _ => (ofReal_toReal (hw r)).symm)
 have h3 : ∑ r ∈ fRng N, w r * y r ^ 2 = ofR (∑ r ∈ fRng N, (w r).toReal * (y r).toReal ^ 2) := by
  rw [ofReal_sum_of_nonneg (fun _ _ => by positivity)]; exact sum_congr rfl fun r _ => by
   rw [ofRM toReal_nonneg, ofReal_pow toReal_nonneg, ofReal_toReal (hw r), ofReal_toReal (hy r)]
 rw [h1, h2, h3, ← ofReal_pow (sum_nonneg fun _ _ => by positivity), ← ofRM (sum_nonneg fun _ _ => toReal_nonneg)]
 refine ofRL ?_
 have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fRng N) (fun r => sqrt (w r).toReal)
  (fun r => sqrt (w r).toReal * (y r).toReal); have hL : ∑ r ∈ fRng N, sqrt (w r).toReal *
  (sqrt (w r).toReal * (y r).toReal) = ∑ r ∈ fRng N, (w r).toReal * (y r).toReal := sum_congr rfl fun r _ =>
  by rw [← mul_assoc, mul_self_sqrt toReal_nonneg]
 have hR1 : ∑ r ∈ fRng N, sqrt (w r).toReal ^ 2 = ∑ r ∈ fRng N, (w r).toReal := sum_congr rfl fun r _ => sq_sqrt
  toReal_nonneg; have hR2 : ∑ r ∈ fRng N, (sqrt (w r).toReal * (y r).toReal) ^ 2 = ∑ r ∈ fRng N, (w r).toReal *
  (y r).toReal ^ 2 := sum_congr rfl fun r _ => by rw [mul_pow, sq_sqrt toReal_nonneg]
 rwa [hL, hR1, hR2] at hcs
private theorem tPos {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) : ∃ C_pos : ℝ, 0 < C_pos ∧ ∀ {τ : ℝ → ℝ}, ContDiff ℝ 2
  τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |d2i 2 τ x| ≤ M) → ∀ {g : ℝ → ℂ}, MemLp g 2 vol →
  ∑' j : ℕ, l2En (cOp τ ψ (j : ℤ) g) ≤ ofR ((C_pos * ((⨆ x, |deriv τ x|) + ⨆ x, |d2i 2 τ x|)) ^ 2) * l2En g := by
 have ⟨_, _, hψ_cd, _, ⟨Ck, hCk_bd⟩, _⟩ := hψ; have hCk : 0 ≤ Ck := (norm_nonneg _).trans
  (by simpa using (hCk_bd 0 (by omega) 0).1); have hψ0_int : Integrable ψ vol :=
  (by simpa only [iteratedDeriv_zero] using hψ.integrable_iteratedDeriv_left (n := 0) (by omega)); obtain ⟨_, C_Z, _,
  hCZ_pos, hcomm⟩ := cDDB hψ_cd hCk (fun n hn x => (hCk_bd n hn x).1); obtain ⟨C_hi, hChi_pos, hhi⟩ := cHiLo hψ; obtain
  ⟨C_lo, hClo_pos, hlo⟩ := cLoHi hψ; let C_0 : ℝ := max (2 * Real.pi * C_hi) C_lo; let C_pos : ℝ := 3 * C_0; refine
  ⟨C_pos, by positivity, fun {τ} hτ hτ' hτ_bdd hτ''_bdd {g} hg => ?_⟩
 classical
 obtain ⟨_, ⟨hb0, _, _⟩, ⟨hc0, _⟩, _⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let b := ⨆ x, |deriv τ x|; let c := ⨆ x, |d2i 2 τ
  x|; let Fhat_lp : Lp ℂ 2 (vol : Measure ℝ) := 𝓕 (hg.toLp g); let Fhat : ℝ → ℂ := (Fhat_lp : ℝ → ℂ); have hFhat : MemLp
  Fhat 2 vol := Lp.memLp Fhat_lp
 let Gr_hat (r : ℕ) : ℝ → ℂ := (bSet r).indicator Fhat; have hGr2 : ∀ r, MemLp (Gr_hat r) 2 vol := fun r =>
  hFhat.indicator (msB r)
 have hGr1 : ∀ r, Integrable (Gr_hat r) vol := fun r => by
  have hsub : bSet r ⊆ Icc (-r2 ^ r) (r2 ^ r) := fun ξ hξ => abs_le.mp
   (by cases r with | zero => simpa [bSet] using hξ | succ r => exact hξ.2); have : IsFiniteMeasure
   (volume.restrict (bSet r)) :=
   ⟨by simpa using (measure_mono hsub).trans_lt (by rw [volume_Icc]; exact ofReal_lt_top)⟩
  have h1 : IntegrableOn (Gr_hat r) (bSet r) vol := ((hGr2 r).restrict (bSet r)).integrable one_le_two; exact
   (integrable_indicator_iff (msB r)).mpr (h1.congr_fun (fun ξ hξ => indicator_of_mem hξ _) (msB r))
 let gr (r : ℕ) : ℝ → ℂ := iFI (Gr_hat r); have hgr_props := fun r => iFIP (hGr1 r) (hGr2 r)
 have hZ_pair : ∀ (j r : ℕ), l2En (cOp τ ψ (j : ℤ) (gr r)) ≤ ofR ((C_0 * (b + c) * r2 ^ (-|((j : ℤ) - (r : ℤ))|)) ^ 2) *
  l2En (gr r) := fun j r => by
  by_cases hle : r ≤ j
  · let K' : ℝ → ℂ := fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * Gr_hat r ξ
    have hK'_bd : ∀ ξ, ‖K' ξ‖ ≤ (2 * Real.pi * r2 ^ r) * ‖Gr_hat r ξ‖ := fun ξ => by
      by_cases hξ : ξ ∈ bSet r
      · have habs : |ξ| ≤ r2 ^ r := by cases r with | zero => simpa [bSet] using hξ | succ r => exact hξ.2
        dsimp only [K']
        rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
         2 * Real.pi)]; gcongr
      · simp [K', Gr_hat, hξ]
    have hK'_m : AEStronglyMeasurable K' vol := (((cOfR.comp (cC.mul cId)).mul cC).aestronglyMeasurable).mul (hGr2
     r).aestronglyMeasurable; have hK'2 : MemLp K' 2 vol := ((hGr2 r).const_mul ((2 * Real.pi * r2 ^ r : ℝ) : ℂ)).mono
     hK'_m (ae_of_all _ fun ξ => (hK'_bd ξ).trans_eq (by rw [norm_mul, norm_real, norm_of_nonneg (by positivity)]))
    have hK'1 : Integrable K' vol := ((hGr1 r).norm.const_mul (2 * Real.pi * r2 ^ r)).mono' hK'_m (ae_of_all _ hK'_bd)
    have hgp' := iFIP hK'1 hK'2; have hstep := hhi hτ hτ' hτ_bdd hτ''_bdd (j : ℤ) (hgr_props r).2.2.2.1 (hgr_props
     r).2.2.1 hgp'.2.2.1 hgp'.2.2.2.1 (hdIFI (hGr1 r) hK'1); have hnorm' : l2En (iFI K') ≤ ofR ((2 * Real.pi * r2 ^ r) ^
     2) * l2En (gr r) := (by rw [hgp'.2.2.2.2.2, (hgr_props r).2.2.2.2.2]; exact l2NL hK'_bd); refine (hstep.trans (mL
     hnorm' bot_le)).trans ?_; rw [← mul_assoc, ← ofRM (by positivity)]; refine mR (ofRL ?_) bot_le
    have h2jr : r2 ^ (-(j : ℤ)) * r2 ^ r = r2 ^ (-|((j : ℤ) - (r : ℤ))|) := by
      rw [show -|((j : ℤ) - (r : ℤ))| = (r : ℤ) - (j : ℤ) by rw [abs_of_nonneg (by omega)]; omega, ← zpow_natCast (2 :
       ℝ) r, ← zpow_add₀ two_ne_zero]; congr 1; ring
    have hC0 : 2 * Real.pi * C_hi ≤ C_0 := le_max_left _ _
    calc (C_hi * b * r2 ^ (-(j : ℤ))) ^ 2 * (2 * Real.pi * r2 ^ r) ^ 2
        = ((2 * Real.pi * C_hi) * b * r2 ^ (-|((j : ℤ) - (r : ℤ))|)) ^ 2 := by rw [← h2jr]; ring
      _ ≤ (C_0 * (b + c) * r2 ^ (-|((j : ℤ) - (r : ℤ))|)) ^ 2 := by gcongr; linarith
  · push Not at hle; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let H_hat : ℝ → ℂ := (bSet (r' + 1)).indicator fun ξ => Gr_hat (r' + 1) ξ * (((2 * Real.pi * ξ : ℝ) : ℂ) *
     Complex.I)⁻¹
    have hH_bd : ∀ ξ, ‖H_hat ξ‖ ≤ r2 ^ (-((r' + 1 : ℕ) : ℤ)) * ‖Gr_hat (r' + 1) ξ‖ := fun ξ => by
      by_cases hξ : ξ ∈ bSet (r' + 1)
      · have h2pi_ge : r2 ^ (r' + 1) ≤ 2 * Real.pi * |ξ| := by
         have hpi : (1 : ℝ) ≤ Real.pi := (by linarith [pi_gt_three]); rw [pow_succ']
         calc 2 * r2 ^ r' ≤ 2 * Real.pi * r2 ^ r' := by nlinarith [pow_nonneg (two_pos : (0 : ℝ) < 2).le r']
          _ ≤ 2 * Real.pi * |ξ| := by gcongr; exact hξ.1.le
        dsimp only [H_hat]
        rw [indicator_of_mem hξ, norm_mul, norm_inv, norm_mul, norm_I, mul_one, norm_real, norm_eq_abs, abs_mul,
         abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← div_eq_mul_inv, zpow_neg, zpow_natCast, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h2pi_ge
      · simp [H_hat, Gr_hat, hξ]
    have hH_m : AEStronglyMeasurable H_hat vol := ((hGr2 (r' + 1)).aestronglyMeasurable.mul (((cOfR.comp (cC.mul
     cId)).mul cC).measurable.inv).aestronglyMeasurable).indicator (msB (r' + 1)); have hH2 : MemLp H_hat 2 vol :=
     ((hGr2 (r' + 1)).const_mul ((r2 ^ (-((r' + 1 : ℕ) : ℤ)) : ℝ) : ℂ)).mono hH_m
     (ae_of_all _ fun ξ => (hH_bd ξ).trans_eq (by rw [norm_mul, norm_real, norm_of_nonneg (by positivity)])); have hH1 :
     Integrable H_hat vol := ((hGr1 (r' + 1)).norm.const_mul (r2 ^ (-((r' + 1 : ℕ) : ℤ)))).mono' hH_m (ae_of_all _
     hH_bd)
    have hH_deq : (fun ξ => ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * H_hat ξ) = Gr_hat (r' + 1) := by
      ext ξ; by_cases hξ : ξ ∈ bSet (r' + 1)
      · have hξ0 : ξ ≠ 0 := fun hz =>
         by have := hξ.1; rw [hz, abs_zero] at this; linarith [pow_pos (two_pos : (0 : ℝ) < 2) r']
        have hne : ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero
         (ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hξ0)) I_ne_zero; dsimp only [H_hat]; rw [indicator_of_mem hξ,
         mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      · simp [H_hat, Gr_hat, hξ]
    have hhp := iFIP hH1 hH2; have hhd : ∀ x, HasDerivAt (iFI H_hat) (gr (r' + 1) x) x := fun x => by
      have h1 := hdIFI hH1 (by rw [hH_deq]; exact hGr1 (r' + 1)) x; rwa [hH_deq] at h1
    have hstep := hlo hτ hτ' hτ_bdd hτ''_bdd j (hgr_props (r' + 1)).2.2.2.1 (hgr_props (r' + 1)).2.2.1 hhp.2.2.2.1 ⟨∫ ξ,
     ‖H_hat ξ‖, hhp.2.1⟩ hhd; have hnorm_h : l2En (iFI H_hat) ≤ ofR ((r2 ^ (-((r' + 1 : ℕ) : ℤ))) ^ 2) * l2En (gr (r' +
     1)) := (by rw [hhp.2.2.2.2.2, (hgr_props (r' + 1)).2.2.2.2.2]; exact l2NL hH_bd); refine (hstep.trans (mL hnorm_h
     bot_le)).trans ?_
    rw [← mul_assoc, ← ofRM (by positivity)]; refine mR (ofRL ?_) bot_le; have h2jr : r2 ^ (j : ℤ) * r2 ^
     (-((r' + 1 : ℕ) : ℤ)) = r2 ^ (-|((j : ℤ) - ((r' + 1 : ℕ) : ℤ))|) :=
     (by
       rw [show -|((j : ℤ) - ((r' + 1 : ℕ) : ℤ))| = (j : ℤ) - ((r' + 1 : ℕ) : ℤ) by
         rw [abs_of_neg (by omega)]; omega, ← zpow_add₀ two_ne_zero]; rfl); have hC0 : C_lo ≤ C_0 := le_max_right _ _
    calc (C_lo * ((b + c) * r2 ^ (j : ℤ))) ^ 2 * (r2 ^ (-((r' + 1 : ℕ) : ℤ))) ^ 2
        = (C_lo * (b + c) * r2 ^ (-|((j : ℤ) - ((r' + 1 : ℕ) : ℤ))|)) ^ 2 := by rw [← h2jr]; ring
      _ ≤ (C_0 * (b + c) * r2 ^ (-|((j : ℤ) - ((r' + 1 : ℕ) : ℤ))|)) ^ 2 := by gcongr
 have hsum_gr : ∑' r : ℕ, l2En (gr r) = l2En g := by
  have heq_r : ∀ r : ℕ, l2En (gr r) = ∫⁻ ξ in bSet r, ‖Fhat ξ‖ₑ ^ 2 := fun r => by
    rw [(hgr_props r).2.2.2.2.2, ← lintegral_indicator (msB r)]; exact lintegral_congr fun ξ =>
     by by_cases hξ : ξ ∈ bSet r <;> simp [Gr_hat, hξ]
  simp_rw [heq_r]; rw [← lintegral_iUnion msB bPD, uBU, restrict_univ, lSqN, Lp.norm_fourier_eq, ← lSqN]; exact
   lintegral_congr_ae (hg.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
 let SN (N : ℕ) (x : ℝ) : ℂ := ∑ r ∈ fRng N, gr r x; have hSN_mem : ∀ N, MemLp (SN N) 2 vol := fun N => memLp_finsetSum
  _ fun r _ => (hgr_props r).2.2.2.1
 have hSN_tend : Tendsto (fun N => l2En (fun x => g x - SN N x)) atTop (𝓝 0) := by
  let F_N (N : ℕ) (ξ : ℝ) : ℂ := ∑ r ∈ fRng N, Gr_hat r ξ; have hFN_mem : ∀ N, MemLp (F_N N) 2 vol := fun N =>
   memLp_finsetSum _ fun r _ => hGr2 r
  have hFT_SN : ∀ N, 𝓕 ((hSN_mem N).toLp (SN N)) = (hFN_mem N).toLp (F_N N) := fun N => by
    have h1 : (hSN_mem N).toLp (SN N) = ∑ r ∈ (fRng N).attach, (hgr_props r.1).2.2.2.1.toLp (gr r.1) := by
      apply Lp.ext; filter_upwards [(hSN_mem N).coeFn_toLp, tlFS (Finset.range N) gr (fun r _ => (hgr_props
       r).2.2.2.1)] with x h1 h2; exact h1.trans h2.symm
    change (Lp.fourierTransformₗᵢ ℝ ℂ) ((hSN_mem N).toLp (SN N)) = _; rw [h1, map_sum, sum_congr rfl fun r _ =>
     (hgr_props r.1).2.2.2.2.1 _]; apply Lp.ext; filter_upwards [tlFS (Finset.range N) Gr_hat (fun r _ => hGr2 r),
     (hFN_mem N).coeFn_toLp] with ξ h1 h2; exact h1.trans h2.symm
  have hnorm_eq : ∀ N, l2En (fun x => g x - SN N x) = l2En (fun ξ => Fhat ξ - F_N N ξ) := fun N => by
    have hl1 : l2En (fun x => g x - SN N x) = l2En ((hg.toLp g - (hSN_mem N).toLp (SN N) : Lp ℂ 2 vol) : ℝ → ℂ) :=
      lintegral_congr_ae (by
        filter_upwards [hg.coeFn_toLp, (hSN_mem N).coeFn_toLp, Lp.coeFn_sub (hg.toLp g) ((hSN_mem N).toLp (SN
         N))] with x h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2])
    dsimp only [l2En] at hl1 ⊢; rw [hl1, lSqN, ← Lp.norm_fourier_eq, show 𝓕 (hg.toLp g - (hSN_mem N).toLp (SN N)) = 𝓕
     (hg.toLp g) - 𝓕 ((hSN_mem N).toLp (SN N)) from (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _, hFT_SN N, ← lSqN]; apply
     lintegral_congr_ae; filter_upwards [Lp.coeFn_sub (𝓕 (hg.toLp g)) ((hFN_mem N).toLp (F_N N)), (hFN_mem
     N).coeFn_toLp] with ξ h1 h2; rw [h1, Pi.sub_apply, h2]
  have hFN_eq : ∀ N ξ r0, r0 ∈ fRng N → ξ ∈ bSet r0 → F_N N ξ = Fhat ξ := fun N ξ r0 hr0 hξ0 => by
    dsimp only [F_N]; rw [Finset.sum_eq_single r0]
    · exact indicator_of_mem hξ0 _
    · intro r _ hne; exact indicator_of_notMem (disjoint_left.mp (bPD hne.symm) hξ0) _
    · exact fun hnot => absurd hr0 hnot
  simp_rw [hnorm_eq]; rw [← lintegral_zero]; refine tendsto_lintegral_of_dominated_convergence' (fun ξ => ‖Fhat ξ‖ₑ ^ 2)
   (fun N => (hFhat.aestronglyMeasurable.sub (hFN_mem N).aestronglyMeasurable).enorm.pow_const 2) (fun N => ae_of_all _
   fun ξ => ?_) (lSqT hFhat).ne (ae_of_all _ fun ξ => ?_)
  · by_cases hex : ∃ r ∈ fRng N, ξ ∈ bSet r
    · rcases hex with ⟨r0, hr0, hξ0⟩; simp [hFN_eq N ξ r0 hr0 hξ0]
    · push Not at hex; simp [Finset.sum_eq_zero (f := fun r => Gr_hat r ξ) fun r hr => indicator_of_notMem (hex r hr)
       _, F_N]
  · obtain ⟨r0, hξ0⟩ := mem_iUnion.mp (uBU.symm ▸ mem_univ ξ)
    exact tendsto_atTop_of_eventually_const (i₀ := r0 + 1) fun N hN => by
      simp [hFN_eq N ξ r0 (mem_range.mpr (by omega)) hξ0]
 have hqmp := (τDP hτ hτ').2.2.2.2
 have hZ_SN : ∀ (M N : ℕ), ∑ j ∈ fRng M, l2En (cOp τ ψ (j : ℤ) (SN N)) ≤ ofR ((C_pos * (b + c)) ^ 2) * l2En g := fun M
  N => by
  have hZ_lin : ∀ j : ℕ, ∀ᵐ x ∂vol, cOp τ ψ (j : ℤ) (SN N) x = ∑ r ∈ fRng N, cOp τ ψ (j : ℤ) (gr r) x := fun j => by
    have h1 : ∀ᵐ x ∂vol, ∀ r ∈ (fRng N : Set ℕ), Integrable (fun u => gr r u * dilate ψ (j : ℤ) (x - τ x - u)) vol ∧
     Integrable (fun u => wS τ (gr r) u * dilate ψ (j : ℤ) (x - u)) vol := (ae_ball_iff (Finset.countable_toSet _)).mpr
     fun r _ => by
        filter_upwards [hqmp.ae (cAE (hgr_props r).2.2.2.1 (hψ.integrable_dilate_left j)), cAE (lpWS hτ hτ' (hgr_props
         r).2.2.2.1).1 (hψ.integrable_dilate_left j)] with x ha hb; exact ⟨ha, hb⟩
    filter_upwards [h1] with x hx; simp only [wS] at hx; simp only [cOp, wS, conv1, convolution_def,
     ContinuousLinearMap.lsmul_apply, smul_eq_mul, SN, sum_mul]; rw [integral_finsetSum _ (fun r hr => (hx r hr).1),
     integral_finsetSum _ (fun r hr => (hx r hr).2), ← sum_sub_distrib]
  have hZ_sq_j : ∀ j : ℕ, l2En (cOp τ ψ (j : ℤ) (SN N)) ≤ 3 * ∑ r ∈ fRng N, ofR (r2 ^ (-|((j : ℤ) - (r : ℤ))|)) * (ofR
   ((C_0 * (b + c)) ^ 2) * l2En (gr r)) := fun j => by
    have hmink_sum : ∀ s : Finset ℕ, (l2En (fun x => ∑ r ∈ s, cOp τ ψ (j : ℤ) (gr r) x)) ^ q2 ≤ ∑ r ∈ s, (l2En (cOp τ ψ
     (j : ℤ) (gr r))) ^ q2 := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have hstep := mLpF {()} (fun _ => cOp τ ψ (j : ℤ) (gr a)) (fun _ x => ∑ r ∈ s, cOp τ ψ (j : ℤ) (gr r) x) (fun _
         _ => lpCO hτ hτ' hψ0_int (hgr_props a).2.2.2.1 j) (fun _ _ => memLp_finsetSum s fun r _ => lpCO hτ hτ' hψ0_int
         (hgr_props r).2.2.2.1 j)
        simp only [sum_singleton] at hstep; have hl : l2En (fun x => ∑ r ∈ insert a s, cOp τ ψ (j : ℤ) (gr r) x) = l2En
         (fun x => cOp τ ψ (j : ℤ) (gr a) x + ∑ r ∈ s, cOp τ ψ (j : ℤ) (gr r) x) := lintegral_congr fun x =>
         by dsimp only; rw [sum_insert ha]
        rw [sum_insert ha, hl]; exact hstep.trans (add_le_add le_rfl ih)
    have hhalf : (l2En (cOp τ ψ (j : ℤ) (SN N))) ^ q2 ≤ ∑ r ∈ fRng N, ofR (r2 ^ (-|((j : ℤ) - (r : ℤ))|)) * (ofR (C_0 *
     (b + c)) * (l2En (gr r)) ^ q2) := by
      have heq_l2 : l2En (cOp τ ψ (j : ℤ) (SN N)) = l2En (fun x => ∑ r ∈ fRng N, cOp τ ψ (j : ℤ) (gr r) x) :=
       lintegral_congr_ae ((hZ_lin j).mono fun x hx => by dsimp only; rw [hx]); rw [heq_l2]; refine (hmink_sum (fRng
       N)).trans (sum_le_sum fun r _ => ?_); refine
       (rpow_le_rpow (hZ_pair j r) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
      rw [rHM (by positivity), ofRM (by positivity)]; ring
    have hcs := eCS (N := N) (fun r => ofR (r2 ^ (-|((j : ℤ) - (r : ℤ))|))) (fun r => ofR (C_0 * (b + c)) * (l2En (gr
     r)) ^ q2) (fun _ => ofRT)
     (fun r => mul_ne_top ofRT (rpow_lt_top_of_nonneg (by norm_num) (lSqT (hgr_props r).2.2.2.1).ne).ne); have
     hsq_half := rpow_le_rpow hhalf (by norm_num : (0 : ℝ) ≤ 2); rw [rHS, rpow_two] at hsq_half
    refine hsq_half.trans (hcs.trans ?_); have hrhs : ∑ r ∈ fRng N, ofR (r2 ^ (-|((j : ℤ) - (r : ℤ))|)) *
     (ofR (C_0 * (b + c)) * (l2En (gr r)) ^ q2) ^ 2 = ∑ r ∈ fRng N, ofR (r2 ^ (-|((j : ℤ) - (r : ℤ))|)) *
     (ofR ((C_0 * (b + c)) ^ 2) * l2En (gr r)) := sum_congr rfl fun r _ =>
     by rw [mul_pow, ← ofReal_pow (by positivity), ← rpow_two, rHS]
    rw [hrhs]; exact mR ((sum_le_tsum (fRng N)).trans (sND j)) bot_le
  calc ∑ j ∈ fRng M, l2En (cOp τ ψ (j : ℤ) (SN N))
      ≤ ∑ j ∈ fRng M, 3 * ∑ r ∈ fRng N, ofR (r2 ^ (-|((j : ℤ) - (r : ℤ))|)) *
       (ofR ((C_0 * (b + c)) ^ 2) * l2En (gr r)) := sum_le_sum fun j _ => hZ_sq_j j
    _ = 3 * ∑ r ∈ fRng N, (∑ j ∈ fRng M, ofR (r2 ^ (-|((r : ℤ) - (j : ℤ))|))) *
         (ofR ((C_0 * (b + c)) ^ 2) * l2En (gr r)) := by
        rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun r _ =>
         by rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [abs_sub_comm]
    _ ≤ 3 * ∑ r ∈ fRng N, 3 * (ofR ((C_0 * (b + c)) ^ 2) * l2En (gr r)) :=
        mL (sum_le_sum fun r _ =>
         mR ((sum_le_tsum (fRng M)).trans (sND r)) bot_le) bot_le
    _ = ofR ((C_pos * (b + c)) ^ 2) * ∑ r ∈ fRng N, l2En (gr r) := by
        rw [← mul_sum, ← mul_sum, ← mul_assoc, ← mul_assoc]; congr 1
        rw [show (3 : ℝ≥0∞) * 3 = ofR 9 by norm_num, ← ofRM (by norm_num)]; congr 1; dsimp only [C_pos]; ring
    _ ≤ ofR ((C_pos * (b + c)) ^ 2) * l2En g := mL ((sum_le_tsum (fRng N)).trans_eq hsum_gr) bot_le
 rw [tsum_eq_iSup_nat]; refine iSup_le fun M => ?_
 have hM_half : (∑ j ∈ fRng M, l2En (cOp τ ψ (j : ℤ) g)) ^ q2 ≤ ofR (C_pos * (b + c)) * (l2En g) ^ q2 := by
  have hstepN : ∀ N : ℕ, (∑ j ∈ fRng M, l2En (cOp τ ψ (j : ℤ) g)) ^ q2 ≤ ofR (C_pos * (b + c)) * (l2En g) ^ q2 + ofR
   (sqrt M * C_Z * b) * (l2En (fun x => g x - SN N x)) ^ q2 := fun N => by
    have hZ_diff : ∀ j : ℕ, ∀ᵐ x ∂vol, cOp τ ψ (j : ℤ) g x = cOp τ ψ (j : ℤ) (SN N) x + cOp τ ψ (j : ℤ) (g - SN N) x :=
     fun j => by
      filter_upwards [hqmp.ae (cAE (hSN_mem N) (hψ.integrable_dilate_left j)), hqmp.ae (cAE (hg.sub (hSN_mem N))
       (hψ.integrable_dilate_left j)), cAE (lpWS hτ hτ' (hSN_mem N)).1 (hψ.integrable_dilate_left j), cAE (lpWS hτ hτ'
       (hg.sub (hSN_mem N))).1 (hψ.integrable_dilate_left j)] with x h1 h2 h3 h4; change Integrable (fun u => SN N u *
       dilate ψ (j : ℤ) (x - τ x - u)) vol at h1; change Integrable (fun u => (g u - SN N u) * dilate ψ (j : ℤ) (x - τ x
       - u)) vol at h2; change Integrable (fun u => SN N (u - τ u) * dilate ψ (j : ℤ) (x - u)) vol at h3; change
       Integrable (fun u => (g (u - τ u) - SN N (u - τ u)) * dilate ψ (j : ℤ) (x - u)) vol at h4; simp only [cOp, wS,
       conv1, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.sub_apply]; have he1 : (∫ u, g u *
       dilate ψ (j : ℤ) (x - τ x - u)) = (∫ u, SN N u * dilate ψ (j : ℤ) (x - τ x - u)) + ∫ u, (g u - SN N u) * dilate ψ
       (j : ℤ) (x - τ x - u) := (by rw [← integral_add h1 h2]; congr 1; ext u; ring); have he2 : (∫ u, g (u - τ u) *
       dilate ψ (j : ℤ) (x - u)) = (∫ u, SN N (u - τ u) * dilate ψ (j : ℤ) (x - u)) + ∫ u, (g (u - τ u) - SN N (u - τ
       u)) * dilate ψ (j : ℤ) (x - u) := (by rw [← integral_add h3 h4]; congr 1; ext u; ring); rw [he1, he2]; ring
    have hmink := mLpF (fRng M) (fun j => cOp τ ψ (j : ℤ) (SN N)) (fun j => cOp τ ψ (j : ℤ) (g - SN N)) (fun j _ => lpCO
     hτ hτ' hψ0_int (hSN_mem N) j) (fun j _ => lpCO hτ hτ' hψ0_int (hg.sub (hSN_mem N)) j); have heq_l : ∑ j ∈ fRng M,
     ∫⁻ x, ‖cOp τ ψ (j : ℤ) (SN N) x + cOp τ ψ (j : ℤ) (g - SN N) x‖ₑ ^ 2 = ∑ j ∈ fRng M, l2En (cOp τ ψ (j : ℤ) g) :=
     sum_congr rfl fun j _ => lintegral_congr_ae ((hZ_diff j).mono fun x hx => by dsimp only; rw [hx])
    rw [heq_l] at hmink; refine hmink.trans
     (add_le_add ((rpow_le_rpow (hZ_SN M N) (by norm_num)).trans_eq (rHM (by positivity) _)) ?_)
    have h2 : ∑ j ∈ fRng M, l2En (cOp τ ψ (j : ℤ) (g - SN N)) ≤ ofR ((sqrt M * C_Z * b) ^ 2) * l2En (fun x => g x - SN N
     x) := by
      refine (sum_le_sum (s := fRng M) fun j _ =>
       (hcomm hτ hτ' hτ_bdd hτ''_bdd (j : ℤ) (hg.sub (hSN_mem N))).2.2).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← ofReal_natCast, ← ofRM (by positivity)]; refine mR (ofRL
       ?_) bot_le; simp only [mul_pow, sq_sqrt (Nat.cast_nonneg M)]; ring_nf; rfl
    exact (rpow_le_rpow h2 (by norm_num)).trans_eq (rHM (by positivity) _)
  have hrp : Tendsto (fun N => (l2En (fun x => g x - SN N x)) ^ q2) atTop (𝓝 0) :=
   (by simpa [Function.comp_def, zero_rpow_of_pos (by
   norm_num : (0 : ℝ) < 1 / 2)] using ((continuous_rpow_const (y := q2)).tendsto 0).comp hSN_tend)
  have hlim : Tendsto (fun N => ofR (C_pos * (b + c)) * (l2En g) ^ q2 + ofR (sqrt M * C_Z * b) * (l2En (fun x => g x
   - SN N x)) ^ q2) atTop (𝓝 (ofR (C_pos * (b + c)) * (l2En g) ^ q2)) :=
   (by simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (a := ofR (sqrt M * C_Z * b)) hrp (Or.inr ofRT)))
  exact ge_of_tendsto hlim (Eventually.of_forall hstepN)
 have hsq := rpow_le_rpow hM_half (by norm_num : (0 : ℝ) ≤ 2)
 rwa [rHS, mul_rpow_of_nonneg _ _ (by norm_num), rHS, rpow_two, ← ofReal_pow (by positivity)] at hsq
private theorem oneLC {ψ φ : ℝ → ℂ} (hψ : IsScatteringWavelet ψ φ) (J : ℤ) : ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ {τ : ℝ → ℝ},
  ContDiff ℝ 2 τ → (∀ x, |deriv τ x| ≤ 1 / 2) → (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |d2i 2 τ x| ≤ M) → ∀ {g : ℝ → ℂ},
  MemLp g 2 vol → (∀ x, (g x).im = 0) → l2En (fun x => wS τ (conv1 g (lowPass φ J)) x - conv1 (wS τ g) (lowPass φ J) x)
  + ∑' j : Idx J, l2En (fun x => modulusLayer ψ j.1 (wS τ g) x - wS τ (modulusLayer ψ j.1 g) x) ≤ ofR ((C_1 * (r2 ^ (-J)
  * (⨆ x, |τ x|) + (⨆ x, |deriv τ x|) * max (log ((⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|) / ⨆ x, |deriv τ x|)) 1 + ⨆ x, |d2i 2
  τ x|)) ^ 2) * l2En g := by
 have ⟨_, _, _, hφ_cd, ⟨Ck, hCk_bd⟩, _⟩ := hψ; have hCk : 0 ≤ Ck := (norm_nonneg _).trans
  (by simpa using (hCk_bd 0 (by omega) 0).2); obtain ⟨_, C_φ, _, hCφ_pos, hφ_comm⟩ := cDDB hφ_cd hCk (fun n hn x =>
  (hCk_bd n hn x).2); obtain ⟨C_neg, hCneg_pos, hneg⟩ := tNeg hψ; obtain ⟨C_pos, hCpos_pos, hpos⟩ := tPos hψ; let C_1 :
  ℝ := C_φ + C_neg + C_pos; refine ⟨C_1, by positivity, fun {τ} hτ hτ' hτ_bdd hτ''_bdd {g} hg hreal => ?_⟩; obtain
  ⟨⟨ha0, _⟩, ⟨hb0, _, _⟩, ⟨hc0, _⟩, ⟨_, hΔ_mvt⟩⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let a := ⨆ x, |τ x|; let b := ⨆ x,
  |deriv τ x|; let c := ⨆ x, |d2i 2 τ x|; let Δ := ⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|; let Kτ := r2 ^ (-J) * a + b * max
  (log (Δ / b)) 1 + c
 by_cases hb : b = 0
 · have hτ_c : ∀ x, τ x = τ 0 := fun x => by
    have h0 : |τ x - τ 0| ≤ 0 := (by simpa [b, hb] using (hΔ_mvt x 0).2); linarith [abs_eq_zero.mp (le_antisymm h0
     (abs_nonneg _))]
   have hw_eq : ∀ u : ℝ → ℂ, wS τ u = translateSig (τ 0) u := fun u => funext fun x =>
    by simp [wS, translateSig, hτ_c x]
   have h1 : l2En (fun x => wS τ (conv1 g (lowPass φ J)) x - conv1 (wS τ g) (lowPass φ J) x) = 0 :=
    (by simp [hw_eq, conv1, convolution_translateSig])
   have h2 : ∑' j : Idx J, l2En (fun x => modulusLayer ψ j.1 (wS τ g) x - wS τ (modulusLayer ψ j.1 g) x) = 0 := by
    have h0 : ∀ j : Idx J, l2En (fun x => modulusLayer ψ j.1 (wS τ g) x - wS τ (modulusLayer ψ j.1 g) x) = 0 :=
     fun j => by simp [hw_eq, modulusLayer, convolution_translateSig, translateSig]
    simp [h0]
   rw [h1, h2, add_zero]; exact bot_le
 · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb); have hlow := (hφ_comm hτ hτ' hτ_bdd hτ''_bdd (-J) hg).2.2
   have hmod_le : ∀ j : Idx J, l2En (fun x => modulusLayer ψ j.1 (wS τ g) x - wS τ (modulusLayer ψ j.1 g) x) ≤ l2En (cOp
    τ ψ j.1 g) := fun j => lintegral_mono fun x => by
    refine pow_le_pow_left' ?_ 2; rw [← enorm_norm, enorm_of_nonneg (norm_nonneg _), ← enorm_norm, enorm_of_nonneg
     (norm_nonneg _)]; refine ofRL ?_; dsimp only [modulusLayer, wS, conv1, cOp]; rw [← ofReal_sub, norm_real,
     norm_eq_abs, abs_sub_comm]; exact abs_norm_sub_norm_le _ _
   have hsplit_j : ∑' j : Idx J, l2En (cOp τ ψ j.1 g) ≤ (∑' j : {j : ℤ // -J < j ∧ j < 0}, l2En (cOp τ ψ j.1 g)) + ∑' j
    : ℕ, l2En (cOp τ ψ (j : ℤ) g) := by
    let S_neg : Set (Idx J) := {j | j.1 < 0}; rw [← ennreal_tsum_subtype_add_compl S_neg]; refine add_le_add ?_ ?_
    · let e1 : S_neg ≃ {j : ℤ // -J < j ∧ j < 0} :=
       ⟨fun j => ⟨j.1.1, j.1.2, j.2⟩, fun j => ⟨⟨j.1, j.2.1⟩, j.2.2⟩, fun _ => Subtype.ext (Subtype.ext rfl), fun _ =>
       Subtype.ext rfl⟩; exact (e1.tsum_eq (fun j : {j : ℤ // -J < j ∧ j < 0} => l2En (cOp τ ψ j.1 g))).le
    · let f_emb : ↥S_negᶜ → ℕ := fun j => j.1.1.toNat; have hnn : ∀ j : ↥S_negᶜ, 0 ≤ j.1.1 := fun j => by
       have := j.2; simp only [mem_compl_iff, mem_ofPred_eq, S_neg, not_lt] at this; exact this
      have hinj : Function.Injective f_emb := fun x y hxy => Subtype.ext
       (Subtype.ext (by have := hnn x; have := hnn y; dsimp only [f_emb] at hxy; omega))
      have heq_f : ∀ j : ↥S_negᶜ, l2En (cOp τ ψ j.1.1 g) = l2En (cOp τ ψ ((f_emb j : ℕ) : ℤ) g) := fun j =>
       by rw [Int.toNat_of_nonneg (hnn j)]
      simp_rw [heq_f]; exact tLI f_emb hinj (fun n => l2En (cOp τ ψ (n : ℤ) g))
   refine (add_le_add hlow ((tsum_le_tsum hmod_le).trans (hsplit_j.trans (add_le_add (hneg J hτ hτ' hτ_bdd hτ''_bdd
    hb_pos hg hreal) (hpos hτ hτ' hτ_bdd hτ''_bdd hg))))).trans ?_
   rw [← add_mul, ← add_mul, ← ofReal_add (by positivity) (by positivity), ← ofReal_add (by positivity) (by positivity)]
   refine mR (ofRL ?_) bot_le; have hM1 : (1 : ℝ) ≤ max (log (Δ / b)) 1 := le_max_right _ _; have hnnJ : 0 ≤ r2 ^ (-J) *
    a := mul_nonneg (by positivity) ha0; have hb_le : b ≤ Kτ := (by dsimp only [Kτ]; nlinarith); have hbm_le : b * max
    (log (Δ / b)) 1 ≤ Kτ := (by dsimp only [Kτ]; linarith); have hbc_le : b + c ≤ Kτ := (by dsimp only [Kτ]; nlinarith)
   calc (C_φ * b) ^ 2 + ((C_neg * (b * max (log (Δ / b)) 1)) ^ 2 + (C_pos * (b + c)) ^ 2)
      ≤ (C_φ * Kτ) ^ 2 + ((C_neg * Kτ) ^ 2 + (C_pos * Kτ) ^ 2) := by gcongr
    _ ≤ (C_1 * Kτ) ^ 2 := by
       dsimp only [C_1]; nlinarith [mul_nonneg hCφ_pos.le hCneg_pos.le, mul_nonneg hCφ_pos.le hCpos_pos.le, mul_nonneg
        hCneg_pos.le hCpos_pos.le, sq_nonneg Kτ]
private theorem pCL {X Λ : Type*} (U : Λ → X → X) {m k : ℕ} (h : m = k) (p : Fin m → Λ) (q : Fin k → Λ)
  (hpq : ∀ i : Fin m, p i = q ⟨i.1, by omega⟩) (u : X) : propagator U p u = propagator U q u :=
  by subst h; congr 1; exact funext hpq
private theorem l2L1 (n : ℕ) (x : ℕ → ℝ≥0∞) : (∑ m ∈ fRng n, x m) ^ q2 ≤ ∑ m ∈ fRng n, (x m) ^ q2 := by
 have hsq : ∑ m ∈ fRng n, x m ≤ (∑ m ∈ fRng n, (x m) ^ q2) ^ r2 := by
  induction n with
  | zero => simp
  | succ n ih =>
   rw [sum_range_succ, sum_range_succ, rpow_two, add_sq']; have hx2 : (x n ^ q2) ^ 2 = x n := (by rw [← rpow_two, rHS])
   rw [rpow_two] at ih
   calc (∑ m ∈ fRng n, x m) + x n ≤ (∑ m ∈ fRng n, x m ^ q2) ^ 2 + (x n ^ q2) ^ 2 :=
     add_le_add ih hx2.ge
    _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl le_self_add
 simpa only [rTH] using rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
private def hSc (ψ φ : ℝ → ℂ) (J : ℤ) (τ : ℝ → ℝ) (f : ℝ → ℂ) (N : ℕ) (p : Path J) : ℝ → ℂ :=
 if h : p.1 < N then wS τ (wSc ψ φ J p.2 f)
 else wSc ψ φ J (fun i : Fin (p.1 - N) => p.2 ⟨N + i.1, by omega⟩)
  (wS τ (propU ψ J (fun i : Fin N => p.2 ⟨i.1, by omega⟩) f))
private def pTE (Λ : Type*) (N : ℕ) : (Fin N → Λ) × (Σ k, Fin k → Λ) ≃ {p : (Σ m, Fin m → Λ) // N ≤ p.1} where
 toFun qr :=
  ⟨⟨N + qr.2.1, fun i => if hi : i.1 < N then qr.1 ⟨i.1, hi⟩ else qr.2.2 ⟨i.1 - N, by have := i.2; omega⟩⟩,
  Nat.le_add_right N qr.2.1⟩
 invFun p := (fun i => p.1.2 ⟨i.1, by have := p.2; omega⟩, ⟨p.1.1 - N, fun i => p.1.2 ⟨N + i.1, by have := p.2; omega⟩⟩)
 left_inv := fun ⟨q, ⟨k, r⟩⟩ => by
  have hlen : N + k - N = k := Nat.add_sub_cancel_left N k; refine Prod.ext (funext fun i => by simp [i.2]) (Sigma.ext
   hlen ?_); dsimp only; refine Function.hfunext (by rw [hlen]) fun i j hij => ?_
  have hval : i.1 = j.1 :=
   (by rintro a _ rfl x y h; cases eq_of_heq h; rfl : ∀ a b (_ : a = b) (x : Fin a) (y : Fin b), HEq x y → x.1 = y.1) _
   _ hlen i j hij; have hi2 := i.2; have hj2 := j.2; simp only [show ¬ N + i.1 < N by omega, ↓reduceDIte]; exact
   heq_of_eq (congrArg r (Fin.ext (by dsimp only; omega)))
 right_inv := fun ⟨⟨m, p⟩, hm⟩ => by
  have hm' : N + (m - N) = m := Nat.add_sub_of_le hm; refine Subtype.ext (Sigma.ext hm' ?_); dsimp only; refine
   Function.hfunext (by rw [hm']) fun i j hij => ?_
  have hval : i.1 = j.1 :=
   (by rintro a _ rfl x y h; cases eq_of_heq h; rfl : ∀ a b (_ : a = b) (x : Fin a) (y : Fin b), HEq x y → x.1 = y.1) _
   _ hm' i j hij
  by_cases hi : i.1 < N
  · simp only [hi, ↓reduceDIte]; exact heq_of_eq (congrArg p (Fin.ext hval))
  · have hi2 := i.2; have hj2 := j.2; simp only [hi, ↓reduceDIte]
    exact heq_of_eq (congrArg p (Fin.ext (by dsimp only; omega)))
private theorem hSc0 (ψ φ : ℝ → ℂ) (J : ℤ) (τ : ℝ → ℝ) (f : ℝ → ℂ) (N : ℕ) (q : Fin N → Idx J) : (∑' r : Fin 0 → Idx J,
  l2En (fun x => hSc ψ φ J τ f N (pTE _ N (q, ⟨0, r⟩)).1 x - hSc ψ φ J τ f (N + 1) (pTE _ N (q, ⟨0, r⟩)).1 x)) = l2En
  (fun x => wS τ (conv1 (propU ψ J q f) (lowPass φ J)) x - conv1 (wS τ (propU ψ J q f)) (lowPass φ J) x) := by
 let U : Idx J → (ℝ → ℂ) → (ℝ → ℂ) := fun j => modulusLayer ψ j.1; let u := propU ψ J q f; rw [tsum_fintype,
  Finset.univ_unique, sum_singleton, Subsingleton.elim (default : Fin 0 → Idx J) Fin.elim0]; apply lintegral_congr
 intro x; dsimp only
 have hN : hSc ψ φ J τ f N (pTE _ N (q, ⟨0, Fin.elim0⟩)).1 x = conv1 (wS τ u) (lowPass φ J) x := by
  dsimp only [hSc, pTE, Equiv.coe_fn_mk, windowedScattering, conv1, u]; simp only [show ¬ N + 0 < N
   by omega, ↓reduceDIte]; have hp0 : (fun i : Fin N => if hi : i.1 < N then q ⟨i.1, hi⟩ else Fin.elim0 ⟨i.1 - N, by
    omega⟩) = q := funext fun i => by simp [i.2]
  rw [hp0, pCL U (by omega : N + 0 - N = 0) _ Fin.elim0 (fun i => by have := i.2; omega)]; rfl
 have hN1 : hSc ψ φ J τ f (N + 1) (pTE _ N (q, ⟨0, Fin.elim0⟩)).1 x = wS τ (conv1 u (lowPass φ J)) x :=
  (by dsimp only [hSc, pTE, Equiv.coe_fn_mk, windowedScattering, conv1, u]; simp only [show N + 0 < N + 1 by
   omega, ↓reduceDIte]; rw [pCL U (Nat.add_zero N) _ q (fun i => by have := i.2; simp [show i.1 < N by omega])])
 rw [hN, hN1, enorm_sub_rev]
private theorem hScS {ψ φ : ℝ → ℂ} (hsw : IsScatteringWavelet ψ φ) (J : ℤ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ) (hτ' : ∀ x,
  |deriv τ x| ≤ 1 / 2) {f : ℝ → ℂ} (hf : MemLp f 2 vol) (hreal : ∀ x, (f x).im = 0) (N : ℕ) (q : Fin N → Idx J) : (∑' k
  : ℕ, ∑' r : Fin (k + 1) → Idx J, l2En (fun x => hSc ψ φ J τ f N (pTE _ N (q, ⟨k + 1, r⟩)).1 x - hSc ψ φ J τ f (N + 1)
  (pTE _ N (q, ⟨k + 1, r⟩)).1 x)) ≤ ∑' j : Idx J, l2En (fun x => modulusLayer ψ j.1 (wS τ (propU ψ J q f)) x - wS τ
  (modulusLayer ψ j.1 (propU ψ J q f)) x) := by
 let U : Idx J → (ℝ → ℂ) → (ℝ → ℂ) := fun j => modulusLayer ψ j.1; let u := propU ψ J q f; obtain ⟨hqm, _⟩ := pLp hsw J
  hf hreal q; simp_rw [tsum_paths_succ]; rw [tsum_comm]; refine tsum_le_tsum fun j => ?_
 have heq_j : (∑' k : ℕ, ∑' r : Fin k → Idx J, l2En (fun x => hSc ψ φ J τ f N (pTE _ N (q, ⟨k + 1, Fin.cons j r⟩)).1 x
  - hSc ψ φ J τ f (N + 1) (pTE _ N (q, ⟨k + 1, Fin.cons j r⟩)).1 x)) = ∑' p : Path J, l2En (fun x => wSc ψ φ J p.2
  (modulusLayer ψ j.1 (wS τ u)) x - wSc ψ φ J p.2 (wS τ (modulusLayer ψ j.1 u)) x) := by
  rw [tsum_sigma']; refine tsum_congr fun k => tsum_congr fun r => lintegral_congr fun x => ?_; let jr : Fin (k + 1) →
   Idx J := Fin.cons j r
  have hA : hSc ψ φ J τ f N (pTE _ N (q, ⟨k + 1, jr⟩)).1 x = wSc ψ φ J r (modulusLayer ψ j.1 (wS τ u)) x := by
   dsimp only [hSc, pTE, Equiv.coe_fn_mk, windowedScattering, u]; simp only [show ¬ N + (k + 1) < N
    by omega, ↓reduceDIte]; have hp1 : (fun i : Fin N => if hi : i.1 < N then q ⟨i.1, hi⟩ else jr ⟨i.1 - N, by
     omega⟩) = q := funext fun i => by simp [i.2]
   rw [hp1, pCL U (by omega : N + (k + 1) - N = k + 1) _ jr (fun i => by simp [show ¬ N + i.1 < N by omega])]; exact
    congrArg (fun g => conv1 g (lowPass φ J) x) (propagator_cons U j r _)
  have hB : hSc ψ φ J τ f (N + 1) (pTE _ N (q, ⟨k + 1, jr⟩)).1 x = wSc ψ φ J r (wS τ (modulusLayer ψ j.1 u)) x := by
   dsimp only [hSc, pTE, Equiv.coe_fn_mk, windowedScattering, u, propU]
   simp only [show ¬ N + (k + 1) < N + 1 by omega, ↓reduceDIte]
   have heq_snoc : (fun i : Fin (N + 1) => if hi : i.1 < N then q ⟨i.1, hi⟩ else jr ⟨i.1 - N, by omega⟩) = Fin.snoc q
    j := by
    ext i; by_cases hi : i.1 < N
    · simp [hi, Fin.snoc]; rfl
    · have hi2 := i.2; have hiN : i = Fin.last N := Fin.ext (by dsimp only [Fin.last]; omega); subst hiN; simp [jr]
   rw [heq_snoc, propagator_snoc, pCL U (by omega : N + (k + 1) - (N + 1) = k) _ r (fun i => by
    have hi2 := i.2; have hidx : (⟨N + 1 + i.1 - N, by omega⟩ : Fin (k + 1)) = (⟨i.1, by omega⟩ : Fin k).succ := Fin.ext
     (by simp; omega)
    simp only [show ¬ N + 1 + i.1 < N by omega, ↓reduceDIte, hidx, jr, Fin.cons_succ])]
  dsimp only; rw [hA, hB]
 rw [heq_j]; exact wSub hsw J (mL2 hsw (lpWS hτ hτ' hqm).1 j.1) (lpWS hτ hτ' (mL2 hsw hqm j.1)).1 (fun _ => ofReal_im _)
  (fun _ => ofReal_im _)
private theorem hScSt {ψ φ : ℝ → ℂ} (hsw : IsScatteringWavelet ψ φ) (J : ℤ) {C_1 : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
  (hτ' : ∀ x, |deriv τ x| ≤ 1 / 2) {Kτ : ℝ} (hC1 : ∀ {g : ℝ → ℂ}, MemLp g 2 vol → (∀ x, (g x).im = 0) → l2En (fun x =>
  wS τ (conv1 g (lowPass φ J)) x - conv1 (wS τ g) (lowPass φ J) x) + ∑' j : Idx J, l2En (fun x => modulusLayer ψ j.1 (wS
  τ g) x - wS τ (modulusLayer ψ j.1 g) x) ≤ ofR ((C_1 * Kτ) ^ 2) * l2En g) {f : ℝ → ℂ} (hf : MemLp f 2 vol) (hreal : ∀
  x, (f x).im = 0) (N : ℕ) : ∑' p : Path J, l2En (fun x => hSc ψ φ J τ f N p x - hSc ψ φ J τ f (N + 1) p x) ≤ ofR ((C_1
  * Kτ) ^ 2) * ∑' q : Fin N → Idx J, l2En (propU ψ J q f) := by
 let H := hSc ψ φ J τ f; let e_tail := pTE (Idx J) N
 have htsum_sub : (∑' p : Path J, l2En (fun x => H N p x - H (N + 1) p x)) = ∑' q : Fin N → Idx J, ∑' r : Path J, l2En
  (fun x => H N (e_tail (q, r)).1 x - H (N + 1) (e_tail (q, r)).1 x) := by
  have h1 : (∑' p : Path J, l2En (fun x => H N p x - H (N + 1) p x)) = ∑' p : {p : Path J // N ≤ p.1}, l2En (fun x => H
   N p.1 x - H (N + 1) p.1 x) := by
   rw [← ennreal_tsum_ite_subtype_eq (fun p : Path J => N ≤ p.1) (fun p => l2En (fun x => H N p x - H (N + 1) p x))]
   refine tsum_congr fun p => ?_
   by_cases hp : N ≤ p.1
   · simp [hp]
   · simp only [hp, ↓reduceIte]; have hvan : H N p = H (N + 1) p := by
      dsimp only [H, hSc]; simp only [show p.1 < N by omega, show p.1 < N + 1 by omega, ↓reduceDIte]
     simp [hvan]
  rw [h1, ← e_tail.tsum_eq]; exact tsum_prod (f := fun q r => l2En (fun x => H N (e_tail (q, r)).1 x - H (N + 1) (e_tail
   (q, r)).1 x))
 rw [htsum_sub, ← tsum_mul_left]; refine tsum_le_tsum fun q => ?_; obtain ⟨hqm, hqr⟩ := pLp hsw J hf hreal q
 rw [tsum_sigma', tZA, hSc0 ψ φ J τ f N q]; exact (add_le_add le_rfl (hScS hsw J hτ hτ' hf hreal N q)).trans (hC1 hqm
  hqr)

/-- **Mallat (*CPAM* 2012, Theorem 2.12) Lipschitz Stability of the Windowed Scattering Transform
under Small `C²` Deformations** (`WantedExt/Analysis/Wavelet/ScatteringWanted.lean#L72-L89`). -/
theorem windowedScattering_lipschitz_deformation
    {ψ φ : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, MemLp f 2 volume → (∀ x, (f x).im = 0) →
      (∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
          ∫⁻ x, ‖propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f x‖ₑ ^ 2) ^
            (1 / 2 : ℝ)) < ∞ →
      ∀ τ : ℝ → ℝ, ContDiff ℝ 2 τ → (∀ x, |deriv τ x| ≤ 1 / 2) →
        (∃ M, ∀ x, |τ x| ≤ M) → (∃ M, ∀ x, |iteratedDeriv 2 τ x| ≤ M) →
        (∑' p : (Σ m, Fin m → {j : ℤ // -J < j}),
            ∫⁻ x, ‖windowedScattering ψ φ J p.2 (fun y => f (y - τ y)) x -
              windowedScattering ψ φ J p.2 f x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          C * (∑' m : ℕ, (∑' p : Fin m → {j : ℤ // -J < j},
              ∫⁻ x, ‖propagator (fun j : {j : ℤ // -J < j} => modulusLayer ψ j) p f x‖ₑ ^ 2) ^
                (1 / 2 : ℝ)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-J) * (⨆ x, |τ x|) +
              (⨆ x, |deriv τ x|) *
                max (Real.log ((⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|) / ⨆ x, |deriv τ x|)) 1 +
              ⨆ x, |iteratedDeriv 2 τ x|) := by
 have hsw := hψ.1; obtain ⟨C_A0, hCA0_pos, hA0⟩ := lWSL hsw J; obtain ⟨C_1, hC1_pos, hC1⟩ := oneLC hsw J; let C_tot :
  ℝ≥0 := ⟨C_1 + C_A0, by positivity⟩; refine ⟨C_tot, fun f hf hreal _hU1 τ hτ hτ' hτ_bdd hτ''_bdd => ?_⟩; obtain ⟨⟨ha0,
  _⟩, ⟨hb0, _, _⟩, ⟨hc0, _⟩, _⟩ := dτB hτ hτ' hτ_bdd hτ''_bdd; let a := ⨆ x, |τ x|; let b := ⨆ x, |deriv τ x|; let c :=
  ⨆ x, |d2i 2 τ x|; let Δ := ⨆ xu : ℝ × ℝ, |τ xu.1 - τ xu.2|; let Kτ := r2 ^ (-J) * a + b * max (log (Δ / b)) 1 + c
 have hKτ0 : 0 ≤ Kτ := add_nonneg
  (add_nonneg (mul_nonneg (by positivity) ha0) (mul_nonneg hb0 (le_trans zero_le_one (le_max_right _ _)))) hc0; let U1 :
  ℝ≥0∞ := ∑' m : ℕ, (∑' p : Fin m → Idx J, l2En (propU ψ J p f)) ^ q2; let H := hSc ψ φ J τ f
 have hH_mem : ∀ N p, MemLp (H N p) 2 vol := fun N p => by
  dsimp only [H, hSc]; split_ifs with hlt
  · exact (lpWS hτ hτ' (yLp (pLp hsw J hf hreal p.2).1 (hsw.integrable_lowPass_right J)).1).1
  · have hu := pLp hsw J hf hreal (fun i : Fin N => p.2 ⟨i.1, by omega⟩)
    exact (yLp (pLp hsw J (lpWS hτ hτ' hu.1).1 (fun x => hu.2 (x - τ x)) _).1 (hsw.integrable_lowPass_right J)).1
 have hH_step : ∀ N : ℕ, ∑' p : Path J, l2En (fun x => H N p x - H (N + 1) p x) ≤ ofR ((C_1 * Kτ) ^ 2) * ∑' q : Fin N →
  Idx J, l2En (propU ψ J q f) := fun N => hScSt hsw J hτ hτ' (fun hg hr => hC1 hτ hτ' hτ_bdd hτ''_bdd hg hr) hf hreal N
 have hsq_tot : ∑' p : Path J, l2En (fun x => wSc ψ φ J p.2 (wS τ f) x - wSc ψ φ J p.2 f x) ≤ ((C_tot : ℝ≥0∞) * U1 * ofR
  Kτ) ^ r2 := by
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s => ?_; classical
  let M : ℕ := s.sup (fun p => p.1) + 1; have hlt_M : ∀ p ∈ s, p.1 < M := fun p hp => Nat.lt_succ_of_le (Finset.le_sup
   (f := fun p => p.1) hp)
  have hH0 : ∀ p ∈ s, H 0 p = wSc ψ φ J p.2 (wS τ f) := fun p _ => by
    dsimp only [H, hSc, windowedScattering]; simp only [show ¬ p.1 < 0 by omega, ↓reduceDIte]; exact congrArg (fun g =>
     conv1 g (lowPass φ J)) (pCL _ (Nat.sub_zero _) _ p.2 (fun i => by simp) _)
  have hHM : ∀ p ∈ s, H M p = wS τ (wSc ψ φ J p.2 f) := fun p hp => by
    dsimp only [H, hSc]; simp only [hlt_M p hp, ↓reduceDIte]
  have hmink_tel : ∀ n : ℕ, (∑ p ∈ s, l2En (fun x => H 0 p x - H n p x)) ^ q2 ≤ ∑ N ∈ fRng n, (∑ p ∈ s, l2En (fun x => H
   N p x - H (N + 1) p x)) ^ q2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
     rw [sum_range_succ]; have hstep := mLpF s (fun p x => H 0 p x - H n p x) (fun p x => H n p x - H (n + 1) p x) (fun
      p _ => (hH_mem 0 p).sub (hH_mem n p)) (fun p _ => (hH_mem n p).sub (hH_mem (n + 1) p))
     rw [sum_congr rfl fun p _ => lintegral_congr fun x => by rw [sub_add_sub_cancel]] at hstep; exact hstep.trans
      (add_le_add ih le_rfl)
  have hpart1 : (∑ p ∈ s, l2En (fun x => H 0 p x - H M p x)) ^ q2 ≤ ofR C_1 * U1 * ofR Kτ :=
   (by
     have hN_le : ∀ N ∈ fRng M, (∑ p ∈ s, l2En (fun x => H N p x - H (N + 1) p x)) ^ q2 ≤ ofR C_1 * ofR Kτ * (∑' q : Fin
      N → Idx J, l2En (propU ψ J q f)) ^ q2 := fun N _ =>
      (rpow_le_rpow ((sum_le_tsum s).trans (hH_step N)) (by norm_num)).trans_eq
      (by rw [rHM (by positivity), ofRM hC1_pos.le]); refine (hmink_tel M).trans ((sum_le_sum hN_le).trans ?_)
     rw [← mul_sum, mul_right_comm]; exact mR (mL (sum_le_tsum _) bot_le) bot_le)
  have hpart2 : (∑ p ∈ s, l2En (fun x => H M p x - wSc ψ φ J p.2 f x)) ^ q2 ≤ ofR C_A0 * U1 * ofR Kτ := by
    have hle_M : ∑ p ∈ s, l2En (fun x => H M p x - wSc ψ φ J p.2 f x) ≤ ∑ m ∈ fRng M, ∑' q : Fin m → Idx J, l2En (fun
     x => wS τ (wSc ψ φ J q f) x - wSc ψ φ J q f x) := by
     rw [sum_congr rfl (fun p hp => by rw [hHM p hp]), ← Finset.sum_fiberwise_of_maps_to (g := fun p : Path J => p.1)
      (fun p hp => mem_range.mpr (hlt_M p hp))]; refine sum_le_sum fun m _ => ?_; let g_emb (p : {p // p ∈ s.filter (fun
      p => p.1 = m)}) : Fin m → Idx J := cast (congrArg (fun n => Fin n → Idx J) (mem_filter.mp p.2).2) p.1.2
     have hinj : Function.Injective g_emb := fun ⟨⟨mx, px⟩, hx'⟩ ⟨⟨my, py⟩, hy'⟩ hxy => by
      have hx := (mem_filter.mp hx').2; have hy := (mem_filter.mp hy').2; dsimp only at hx hy; subst hx; subst hy; exact
       Subtype.ext (Sigma.ext rfl (heq_of_eq hxy))
     have hsub_sum : ∑ p ∈ s.filter (fun p => p.1 = m), l2En (fun x => wS τ (wSc ψ φ J p.2 f) x - wSc ψ φ J p.2 f x) =
      ∑ p : {p // p ∈ s.filter (fun p => p.1 = m)}, l2En
      (fun x => wS τ (wSc ψ φ J (g_emb p) f) x - wSc ψ φ J (g_emb p) f x) :=
      (by
        rw [← sum_attach (s.filter (fun p => p.1 = m))]
        exact sum_congr rfl fun ⟨⟨mp, pp⟩, hp⟩ _ => by have hm : mp = m := (mem_filter.mp hp).2; subst hm; rfl)
     rw [hsub_sum, ← sum_image (f := fun q : Fin m → Idx J =>
      l2En (fun x => wS τ (windowedScattering ψ φ J q f) x - windowedScattering ψ φ J q f x)) (fun _ _ _ _ h => hinj h)]
     exact sum_le_tsum _
    have hterm_m : ∀ m : ℕ, ∑' q : Fin m → Idx J, l2En (fun x => wS τ (wSc ψ φ J q f) x - wSc ψ φ J q f x) ≤ ofR ((C_A0
     * Kτ) ^ 2) * ∑' q : Fin m → Idx J, l2En (propU ψ J q f) := fun m => by
     rw [← tsum_mul_left]; refine tsum_le_tsum fun q => ?_; refine (hA0 hτ hτ' hτ_bdd (pLp hsw J hf hreal q).1).trans
      (mR (ofRL ?_) bot_le); have ha_le : r2 ^ (-J) * a ≤ Kτ :=
      (by dsimp only [Kτ]; linarith [mul_nonneg hb0 (le_trans zero_le_one (le_max_right (log (Δ / b)) 1))])
     calc (C_A0 * r2 ^ (-J) * a) ^ 2 = (C_A0 * (r2 ^ (-J) * a)) ^ 2 := by ring
      _ ≤ (C_A0 * Kτ) ^ 2 := by gcongr
    refine (rpow_le_rpow hle_M (by norm_num)).trans ((l2L1 M _).trans ?_)
    have hstep_m : ∀ m ∈ fRng M, (∑' q : Fin m → Idx J, l2En (fun x => wS τ (wSc ψ φ J q f) x - wSc ψ φ J q f x)) ^ q2
     ≤ ofR C_A0 * ofR Kτ * (∑' q : Fin m → Idx J, l2En (propU ψ J q f)) ^ q2 := fun m _ =>
     (rpow_le_rpow (hterm_m m) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
     (by rw [rHM (by positivity), ofRM hCA0_pos.le]); refine (sum_le_sum hstep_m).trans ?_
    rw [← mul_sum, mul_right_comm]; exact mR (mL (sum_le_tsum _) bot_le) bot_le
  have hmink_tot := mLpF s (fun p x => H 0 p x - H M p x) (fun p x => H M p x - wSc ψ φ J p.2 f x) (fun p _ => (hH_mem 0
   p).sub (hH_mem M p)) (fun p _ => (hH_mem M p).sub (yLp (pLp hsw J hf hreal p.2).1 (hsw.integrable_lowPass_right
   J)).1); rw [sum_congr rfl fun p hp => lintegral_congr fun x => by rw [sub_add_sub_cancel, hH0 p hp]] at hmink_tot
  have hhalf_tot : (∑ p ∈ s, l2En (fun x => wSc ψ φ J p.2 (wS τ f) x - wSc ψ φ J p.2 f x)) ^ q2 ≤ (C_tot : ℝ≥0∞) * U1 *
   ofR Kτ := by
    refine hmink_tot.trans ((add_le_add hpart1 hpart2).trans_eq ?_); rw [← add_mul, ← add_mul, ← ofReal_add hC1_pos.le
     hCA0_pos.le]; congr 2; rw [ofReal_eq_coe_nnreal (by positivity)]; rfl
  simpa only [rHS] using rpow_le_rpow hhalf_tot (by norm_num : (0 : ℝ) ≤ 2)
 have hfinal := rpow_le_rpow hsq_tot (by norm_num : (0 : ℝ) ≤ 1 / 2); rw [rTH] at hfinal; exact hfinal

end DeformationStability

end PNP.MallatScatteringEnergyAndDeformationCore
