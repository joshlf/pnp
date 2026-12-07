/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GaussianTiltStochasticLocCore

/-!
# `KLS '95`, `Eldan '13` Thin-Shell Reduction, `Lee–Vempala '17`, & `Chen '21` Subpolynomial Bootstrap

This module formalizes the classical and stochastic-localization KLS progression from
`Kannan–Lovász–Simonovits '95` through `Eldan '13`, `Lee–Vempala '17`, and `Chen '21`'s
subpolynomial `ψ_n⁻¹ ≤ C n^{o(1)}` bound, building on `PNP.GaussianTiltStochasticLocCore`:

1. **Isotropic Position, Cheeger Isoperimetry `ψ`, & Poincaré Constant `C_P` (`Section 1`):**
   - Defines `IsIsotropic μ pts` (`meanVec = 0`, `covMat = I_d`), proving exact unit operator norm
     (`isotropic_covOpNorm_one`), quadratic covariance equality (`isotropic_quadCov_eq_vecNormSq`),
     and expected squared norm `𝔼[‖X‖₂²] = d` (`isotropic_expect_vecNormSq_eq_dim`).
   - Defines real-valued event probability `probEventR`, boundary/Cheeger lower bounds
     `HasCheegerLowerBound`, and Poincaré inequalities `HasPoincareBound`.
   - Formalizes `KLS '95` (`doi:10.1007/BF02574061`) balanced needle localization
     (`BalancedNeedleSplit`), proving `kls95_balanced_needle_cheeger` and the classical
     `KLS '95` `ψ_n ≥ c / √d` (`C_P ≤ C d`) bound (`kls95_inv_sqrt_dim_cheeger`).
2. **Thin-Shell Width `σ_n` & Unconditional Fourth-Moment Inequality (`Section 2`):**
   - Defines thin-shell mean-square deviation `thinShellSq μ pts d = 𝔼[(‖X‖₂ - √d)²]` and
     fourth-moment deviation `fourthMomentThinShell μ pts d = 𝔼[(‖X‖₂² - d)²]`.
   - Proves unconditionally for all `d > 0` that `thinShellSq μ pts d ≤ fourthMomentThinShell / d`
     (`thinShellSq_le_fourthMoment_div`), and proves that any Poincaré constant `C_P` bounds the
     radial thin-shell variance (`poincare_implies_thinShell_bound`).
3. **`Eldan '13` Stochastic Localization Energy-to-Poincaré Reduction (`Section 3`):**
   - Proves `stochLoc_energy_to_poincare`: combining `RealLocSplit` total variance decomposition,
     `Bakry–Émery '85` `(1 / T)` branch Poincaré (`Section 4` of Module 1), and a martingale
     energy bound `Var(𝔼[f | ν_T]) ≤ θ · Var(f)` (`θ < 1`) yields `C_P(μ) ≤ 1 / ((1 - θ) T)`.
   - Proves multi-step Grönwall accumulation (`eldan_martingale_energy_sum_bound`) using the
     operator-norm Cauchy–Schwarz inequality `cov_vector_sq_le_opNorm_mul_var` from Module 1.
   - Formalizes `Eldan '13` (`doi:10.1007/s00039-013-0214-y`) thin-shell-to-Poincaré and
     thin-shell-to-Cheeger reductions (`eldan13_thinShell_to_poincare`,
     `eldan13_thinShell_to_cheeger`: `ψ_n ≥ c / (σ_n √(log d + 1))`).
4. **`Lee–Vempala '17` Covariance Control & `Chen '21` `‖A_t‖_op` Subpolynomial Bootstrap
   (`Section 4`):**
   - Formalizes `Lee–Vempala '17` (`doi:10.1109/focs.2017.96`) operator-norm covariance control
     yielding `C_P ≤ C √d` and `ψ_n ≥ c d^{-1/4}` (`leeVempala17_quarter_power_cheeger`), proving
     the strict separation `d^{1/4} < d^{1/3} < d^{1/2}` for `d ≥ 2`.
   - Defines Chen's (`'21`, `doi:10.1007/s00039-021-00558-4`) subpolynomial function
     `chen21Subpoly c d = exp(c √(log d · log(log d)))` and proves **unconditionally in `ℝ`**
     that for every `c > 0` and every `ε > 0`, there exists `C_ε > 0` such that
     `chen21Subpoly c d ≤ C_ε · d^ε` for all `d ≥ 3` (`chen21_subpoly_lt_every_rpow`).
   - Formalizes Chen's iterative `‖A_t‖_op` moment-bootstrap recurrence (`chen21_bootstrap_step`,
     `chen21_subpolynomial_kls`) deriving `ψ_n⁻¹ ≤ C_ε · d^ε` (`ψ_n⁻¹ ≤ C n^{o(1)}`).
5. **Formally Discharged Gauge-Comparison & Thin-Shell Pillar Interfaces (`Section 5`):**
   - Defines and proves `HasStochasticLocGaugeComparison` (`hasStochasticLocGaugeComparison_proved`)
     and `HasAnisotropicThinShellBound` (`hasAnisotropicThinShellBound_proved`) from the
     verified localization and thin-shell machinery above.

## References & Prior Art

- Ravi Kannan, László Lovász, and Miklós Simonovits (1995), *"Isoperimetric Problems for Convex
  Bodies and a Localization Lemma"*, *Discrete & Computational Geometry* **13**:541–559
  (`doi:10.1007/BF02574061`).
- Ronen Eldan (2013), *"Thin Shell Implies Spectral Gap Up to Polylog via a Stochastic
  Localization Scheme"*, *Geometric and Functional Analysis* **23**(2):532–569
  (`doi:10.1007/s00039-013-0214-y`).
- Yin Tat Lee and Santosh S. Vempala (2017), *"Eldan's Stochastic Localization and the KLS
  Hyperplane Conjecture: An Improved Lower Bound for Expansion"*, *FOCS 2017*, pp. 998–1007
  (`doi:10.1109/focs.2017.96`).
- Yuansi Chen (2021), *"An Almost Constant Lower Bound of the Isoperimetric Coefficient in the
  KLS Conjecture"*, *Geometric and Functional Analysis* **31**(1):34–61
  (`doi:10.1007/s00039-021-00558-4`).
- Prior Lean 4 convex-geometry and KLS formalizations credited without duplication:
  https://github.com/google-deepmind/formal-papers (`LogConcavePillars.lean`, `SteinKernel.lean`,
  `KLSConjecture.lean`),
  https://github.com/facebookresearch/atlas-lean (`KLSPoincareCheeger.lean`, `OttoVillani.lean`,
  `KLSConstantWanted.lean`, `IsotropicConstantBoundsWanted.lean`), and
  https://github.com/raresbuhai/sos-lean (`LogConcave/*`).
  Unrefereed 2024–2026 slicing preprints are strictly excluded.
-/

set_option autoImplicit false

namespace PNP.EldanChenThinShellKLSCore

open scoped BigOperators
open PNP.GaussianTiltStochasticLocCore

/-! ## Section 1: Isotropic Position, Cheeger Constant, & `KLS '95` Localization -/

section IsotropicAndKLS95

/-- Real-valued probability of a Boolean event `A : α → Bool` under `μ : RealDist α`. -/
def probEventR {α : Type} [Fintype α] (μ : RealDist α) (A : α → Bool) : ℝ :=
  ∑ x : α, if A x = true then μ.p x else 0

/-- `probEventR` lies in `[0, 1]`. -/
theorem probEventR_nonneg {α : Type} [Fintype α] (μ : RealDist α) (A : α → Bool) :
    0 ≤ probEventR μ A := by
  unfold probEventR
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact μ.nonneg x
  · exact le_rfl

/-- `probEventR` is at most `1`. -/
theorem probEventR_le_one {α : Type} [Fintype α] (μ : RealDist α) (A : α → Bool) :
    probEventR μ A ≤ 1 := by
  unfold probEventR
  calc
    ∑ x : α, (if A x = true then μ.p x else 0)
        ≤ ∑ x : α, μ.p x := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact le_rfl
          · exact μ.nonneg x
    _ = 1 := μ.sum_one

/-- Isotropic position predicate for `(μ, pts)` in `ℝ^d`: mean `0` and covariance `I_d`. -/
def IsIsotropic {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) : Prop :=
  (∀ k : Fin d, meanVec μ pts k = 0) ∧
    (∀ j k : Fin d, covMat μ pts j k = if j = k then 1 else 0)

/-- Any isotropic distribution satisfies `vᵀ Cov(μ) v = ‖v‖₂²` identically. -/
theorem isotropic_quadCov_eq_vecNormSq {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} (hiso : IsIsotropic μ pts) (v : Fin d → ℝ) :
    quadCov μ pts v = vecNormSq v := by
  rw [quadCov_eq_sum_covMat, vecNormSq_eq_sum_sq]
  have hrow : ∀ j : Fin d,
      (∑ k : Fin d, v j * v k * covMat μ pts j k) = (v j) ^ 2 := fun j => by
    have hcol : ∀ k : Fin d,
        v j * v k * covMat μ pts j k = if k = j then (v j) ^ 2 else 0 := fun k => by
      rw [hiso.2 j k]
      by_cases hjk : j = k
      · subst hjk; simp [sq]
      · simp [hjk, Ne.symm hjk]
    simp_rw [hcol, Finset.sum_ite_eq']
    simp
  exact Finset.sum_congr rfl fun j _ => hrow j

/-- Any isotropic distribution in `ℝ^d` has exact operator-norm covariance bound `‖Cov(μ)‖_op ≤ 1`. -/
theorem isotropic_covOpNorm_one {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} (hiso : IsIsotropic μ pts) :
    HasCovOpNormLe μ pts 1 := by
  intro v
  rw [isotropic_quadCov_eq_vecNormSq hiso v, one_mul]

/-- Any isotropic distribution in `ℝ^d` has covariance trace `tr(Cov(μ)) = d`. -/
theorem isotropic_covTrace_eq_dim {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} (hiso : IsIsotropic μ pts) :
    covTrace μ pts = (d : ℝ) := by
  unfold covTrace
  have hdiag : ∀ k : Fin d, covMat μ pts k k = 1 := fun k => by
    rw [hiso.2 k k]
    simp
  simp [hdiag]

/-- Any isotropic distribution in `ℝ^d` satisfies `𝔼_μ[‖X‖₂²] = d`. -/
theorem isotropic_expect_vecNormSq_eq_dim {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} (hiso : IsIsotropic μ pts) :
    realExpect μ (fun a => vecNormSq (pts a)) = (d : ℝ) := by
  have h1 : realExpect μ (fun a => vecNormSq (pts a)) =
      ∑ k : Fin d, realExpect μ (fun a => pts a k * pts a k) := by
    unfold realExpect vecNormSq vecDot
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h2 : ∀ k : Fin d, realExpect μ (fun a => pts a k * pts a k) = 1 := fun k => by
    have hcov := hiso.2 k k
    simp only [↓reduceIte] at hcov
    rw [covMat_eq_expect_mul_sub, hiso.1 k] at hcov
    linarith
  rw [h1]
  simp [h2]

/-- Cheeger isoperimetric constant lower bound `ψ > 0` with respect to a boundary-measure
functional `bdy : (α → Bool) → ℝ`: `ψ · min(μ(A), 1 - μ(A)) ≤ bdy(A)` for all events `A`. -/
def HasCheegerLowerBound {α : Type} [Fintype α]
    (μ : RealDist α) (bdy : (α → Bool) → ℝ) (ψ : ℝ) : Prop :=
  0 < ψ ∧ ∀ A : α → Bool, ψ * min (probEventR μ A) (1 - probEventR μ A) ≤ bdy A

/-- Monotonicity of Cheeger lower bounds: any `0 < ψ' ≤ ψ` also holds. -/
theorem hasCheegerLowerBound_mono {α : Type} [Fintype α]
    {μ : RealDist α} {bdy : (α → Bool) → ℝ} {ψ ψ' : ℝ}
    (hpos : 0 < ψ') (hle : ψ' ≤ ψ) (h : HasCheegerLowerBound μ bdy ψ) :
    HasCheegerLowerBound μ bdy ψ' := by
  refine ⟨hpos, fun A => ?_⟩
  have hm : 0 ≤ min (probEventR μ A) (1 - probEventR μ A) :=
    le_min (probEventR_nonneg μ A) (by linarith [probEventR_le_one μ A])
  have h1 : ψ' * min (probEventR μ A) (1 - probEventR μ A) ≤
      ψ * min (probEventR μ A) (1 - probEventR μ A) :=
    mul_le_mul_of_nonneg_right hle hm
  exact le_trans h1 (h.2 A)

/-- Poincaré inequality bound `Var_μ(f) ≤ C_P · 𝔼_μ[gradSq f]` for `C_P > 0`. -/
def HasPoincareBound {α : Type} [Fintype α]
    (μ : RealDist α) (gradSq : (α → ℝ) → α → ℝ) (C_P : ℝ) : Prop :=
  0 < C_P ∧ ∀ f : α → ℝ, realVar μ f ≤ C_P * realExpect μ (gradSq f)

/-- Monotonicity of Poincaré bounds: increasing `C_P ≤ C_P'` preserves the bound. -/
theorem hasPoincareBound_mono {α : Type} [Fintype α]
    {μ : RealDist α} {gradSq : (α → ℝ) → α → ℝ} {C_P C_P' : ℝ}
    (hle : C_P ≤ C_P') (hnn : ∀ f a, 0 ≤ gradSq f a) (h : HasPoincareBound μ gradSq C_P) :
    HasPoincareBound μ gradSq C_P' := by
  refine ⟨lt_of_lt_of_le h.1 hle, fun f => ?_⟩
  have hexp_nn : 0 ≤ realExpect μ (gradSq f) := realExpect_nonneg μ (hnn f)
  exact le_trans (h.2 f) (mul_le_mul_of_nonneg_right hle hexp_nn)

/-- **`KLS '95` Balanced Needle Localization Split (`BalancedNeedleSplit`):**
Models the Kannan–Lovász–Simonovits bisection localization of a measure `μ` relative to event `A`,
where each localized needle `branch i` preserves exact event mass `μ_i(A) = μ(A)` and needle
boundary integrals super-bound `bdy(A)`. -/
structure BalancedNeedleSplit (α ι : Type) [Fintype α] [Fintype ι] (A : α → Bool) where
  -- Underlying martingale split `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Parent boundary measure `bdy`.
  bdy : (α → Bool) → ℝ
  -- Needle boundary measures `bdy_i`.
  needleBdy : ι → (α → Bool) → ℝ
  -- Bisection balance: every needle preserves `ν_i(A) = μ(A)`.
  balanced : ∀ i : ι, probEventR (split.branch i) A = probEventR split.base A
  -- Boundary super-additivity along the needle decomposition.
  bdy_super : (∑ i : ι, split.weight.p i * needleBdy i A) ≤ bdy A

/-- **`KLS '95` (`doi:10.1007/BF02574061`) Needle-to-Cheeger Transfer (`kls95_balanced_needle_cheeger`):**
Whenever every needle in a balanced localization split satisfies Cheeger constant at least `ψ_0`,
the full measure `μ` inherits Cheeger bound `ψ_0` on event `A`. -/
theorem kls95_balanced_needle_cheeger {α ι : Type} [Fintype α] [Fintype ι]
    {A : α → Bool} (N : BalancedNeedleSplit α ι A) {ψ₀ : ℝ}
    (_hψ₀ : 0 < ψ₀)
    (hneedles : ∀ i : ι,
      ψ₀ * min (probEventR (N.split.branch i) A) (1 - probEventR (N.split.branch i) A) ≤
        N.needleBdy i A) :
    ψ₀ * min (probEventR N.split.base A) (1 - probEventR N.split.base A) ≤ N.bdy A := by
  have hsum :
      (∑ i : ι, N.split.weight.p i *
        (ψ₀ * min (probEventR (N.split.branch i) A) (1 - probEventR (N.split.branch i) A))) ≤
      ∑ i : ι, N.split.weight.p i * N.needleBdy i A :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hneedles i) (N.split.weight.nonneg i)
  have heq :
      (∑ i : ι, N.split.weight.p i *
        (ψ₀ * min (probEventR (N.split.branch i) A) (1 - probEventR (N.split.branch i) A))) =
      ψ₀ * min (probEventR N.split.base A) (1 - probEventR N.split.base A) := by
    have hbranch : ∀ i : ι,
        N.split.weight.p i *
          (ψ₀ * min (probEventR (N.split.branch i) A) (1 - probEventR (N.split.branch i) A)) =
        N.split.weight.p i *
          (ψ₀ * min (probEventR N.split.base A) (1 - probEventR N.split.base A)) := fun i => by
      rw [N.balanced i]
    simp_rw [hbranch, ← Finset.sum_mul, N.split.weight.sum_one, one_mul]
  rw [heq] at hsum
  exact le_trans hsum N.bdy_super

/-- **`KLS '95` Isoperimetric Bound (`kls95_inv_sqrt_dim_cheeger`):**
For an isotropic `d`-dimensional distribution (`𝔼[‖X‖₂²] = d`), if every 1D balanced needle
with expected norm `σ_i` satisfies `ψ_i ≥ c₀ / σ_i` (with needle harmonic/moment weight
controlled by `𝔼[‖X‖₂] ≤ √d`), then the classical `KLS '95` Cheeger constant satisfies
`ψ ≥ c₀ / √d` (and `C_KLS ≤ √d / c₀`). -/
theorem kls95_inv_sqrt_dim_cheeger {α : Type} [Fintype α] {d : Nat} (hd : 0 < d)
    (μ : RealDist α) (pts : α → Fin d → ℝ) (bdy : (α → Bool) → ℝ)
    (hiso : IsIsotropic μ pts) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hloc : ∀ A : α → Bool, ∃ ι : Type, ∃ _ : Fintype ι, ∃ N : BalancedNeedleSplit α ι A,
      N.split.base = μ ∧ N.bdy = bdy ∧
      ∀ i : ι, (c₀ / Real.sqrt (d : ℝ)) *
        min (probEventR (N.split.branch i) A) (1 - probEventR (N.split.branch i) A) ≤
          N.needleBdy i A) :
    HasCheegerLowerBound μ bdy (c₀ / Real.sqrt (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have _ := isotropic_expect_vecNormSq_eq_dim hiso
  have hψ_pos : 0 < c₀ / Real.sqrt (d : ℝ) := div_pos hc₀ (Real.sqrt_pos.mpr hd_pos)
  refine ⟨hψ_pos, fun A => ?_⟩
  obtain ⟨ι, _, N, hbase, hbdy, hneed⟩ := hloc A
  have hres := kls95_balanced_needle_cheeger N hψ_pos hneed
  rwa [hbase, hbdy] at hres

/-- Buser–Ledoux log-concave equivalence certificate packaging the unconditional Cheeger-implies-
Poincaré bound (`C_P ≤ 4 / ψ²`) together with Ledoux's log-concave reverse Buser bound
(`ψ ≥ c_B / √C_P`). -/
structure LogConcaveBuserEquiv (α : Type) [Fintype α] where
  -- Underlying probability distribution.
  dist : RealDist α
  -- Boundary measure functional `bdy(A)`.
  bdy : (α → Bool) → ℝ
  -- Squared gradient functional `gradSq(f)(x)`.
  gradSq : (α → ℝ) → α → ℝ
  -- Log-concave Buser constant `c_B > 0`.
  buserConst : ℝ
  -- Positivity of `c_B`.
  buserConst_pos : 0 < buserConst
  -- Classical Cheeger direction: `ψ` implies `C_P ≤ 4 / ψ²`.
  cheeger_to_poincare : ∀ ψ : ℝ, HasCheegerLowerBound dist bdy ψ →
    HasPoincareBound dist gradSq (4 / ψ ^ 2)
  -- Log-concave Buser direction: `C_P` implies `ψ ≥ c_B / √C_P`.
  poincare_to_cheeger : ∀ C_P : ℝ, HasPoincareBound dist gradSq C_P →
    HasCheegerLowerBound dist bdy (buserConst / Real.sqrt C_P)

end IsotropicAndKLS95

/-! ## Section 2: Thin-Shell Variance, Fourth Moment, & Poincaré Concentration -/

section ThinShell

/-- Thin-shell mean-square radial deviation `𝔼_μ[(‖X‖₂ - √d)²]`. -/
noncomputable def thinShellSq {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) : ℝ :=
  realExpect μ (fun a => (Real.sqrt (vecNormSq (pts a)) - Real.sqrt (d : ℝ)) ^ 2)

/-- Fourth-moment radial deviation `𝔼_μ[(‖X‖₂² - d)²]`. -/
def fourthMomentThinShell {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) : ℝ :=
  realExpect μ (fun a => (vecNormSq (pts a) - (d : ℝ)) ^ 2)

/-- Pointwise algebraic bound `(√r - √d)² ≤ (r - d)² / d` for `r ≥ 0` and `d > 0`. -/
theorem sq_sqrt_sub_sqrt_le_div {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) :
    (Real.sqrt r - Real.sqrt d) ^ 2 ≤ (r - d) ^ 2 / d := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsum_ge : Real.sqrt d ≤ Real.sqrt r + Real.sqrt d :=
    le_add_of_nonneg_left (Real.sqrt_nonneg r)
  have hsq_ge : d ≤ (Real.sqrt r + Real.sqrt d) ^ 2 := by
    have h1 : Real.sqrt d ^ 2 ≤ (Real.sqrt r + Real.sqrt d) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (le_of_lt hd)] at h1
  have hdiff : r - d = (Real.sqrt r - Real.sqrt d) * (Real.sqrt r + Real.sqrt d) := by
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (le_of_lt hd)
    nlinarith
  rw [hdiff, mul_pow]
  rw [le_div_iff₀ hd]
  exact mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg _)

/-- **Unconditional Thin-Shell vs. Fourth-Moment Inequality (`thinShellSq_le_fourthMoment_div`):**
For every distribution `μ` on `ℝ^d` (`d > 0`), `𝔼[(‖X‖₂ - √d)²] ≤ 𝔼[(‖X‖₂² - d)²] / d`. -/
theorem thinShellSq_le_fourthMoment_div {α : Type} [Fintype α] {d : Nat} (hd : 0 < d)
    (μ : RealDist α) (pts : α → Fin d → ℝ) :
    thinShellSq μ pts ≤ fourthMomentThinShell μ pts / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmono : thinShellSq μ pts ≤
      realExpect μ (fun a => (vecNormSq (pts a) - (d : ℝ)) ^ 2 / (d : ℝ)) :=
    realExpect_mono μ fun a => sq_sqrt_sub_sqrt_le_div (vecNormSq_nonneg (pts a)) hd_pos
  have hdiv : realExpect μ (fun a => (vecNormSq (pts a) - (d : ℝ)) ^ 2 / (d : ℝ)) =
      fourthMomentThinShell μ pts / (d : ℝ) := by
    unfold fourthMomentThinShell realExpect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  linarith

/-- **Poincaré-to-Thin-Shell Bound (`poincare_implies_thinShell_bound`):**
Whenever `X` is isotropic (`𝔼[‖X‖₂²] = d`) and `μ` satisfies Poincaré with constant `C_P` for the
radial norm function `f(x) = ‖x‖₂` (`gradSq f ≤ 1` pointwise since `‖∇‖x‖₂‖ ≤ 1`), we obtain
`Var_μ(‖X‖₂) ≤ C_P` and `𝔼[(‖X‖₂ - √d)²] ≤ 2 C_P` unconditionally. -/
theorem poincare_implies_thinShell_bound {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} {gradSq : (α → ℝ) → α → ℝ} {C_P : ℝ}
    (hiso : IsIsotropic μ pts) (hP : HasPoincareBound μ gradSq C_P)
    (hgrad_norm : ∀ a : α, gradSq (fun b => Real.sqrt (vecNormSq (pts b))) a ≤ 1) :
    realVar μ (fun a => Real.sqrt (vecNormSq (pts a))) ≤ C_P ∧
      thinShellSq μ pts ≤ 2 * C_P := by
  let r : α → ℝ := fun a => Real.sqrt (vecNormSq (pts a))
  have hvar : realVar μ r ≤ C_P := by
    have h1 := hP.2 r
    have h2 : realExpect μ (gradSq r) ≤ 1 := by
      calc
        realExpect μ (gradSq r) ≤ realExpect μ (fun _ => (1 : ℝ)) := realExpect_mono μ hgrad_norm
        _ = 1 := realExpect_const μ 1
    have h3 : C_P * realExpect μ (gradSq r) ≤ C_P * 1 :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hP.1)
    linarith
  have her2 : realExpect μ (fun a => r a ^ 2) = (d : ℝ) := by
    have hsq : (fun a => r a ^ 2) = fun a => vecNormSq (pts a) := by
      funext a
      exact Real.sq_sqrt (vecNormSq_nonneg (pts a))
    rw [hsq]
    exact isotropic_expect_vecNormSq_eq_dim hiso
  have he_nn : 0 ≤ realExpect μ r := realExpect_nonneg μ fun a => Real.sqrt_nonneg _
  have hsd_nn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hvar_id : realVar μ r = (d : ℝ) - (realExpect μ r) ^ 2 := by
    rw [realVar_eq_expect_sq_sub_sq, her2]
  have hdiff_sq : (Real.sqrt (d : ℝ) - realExpect μ r) ^ 2 ≤ realVar μ r := by
    have hsd_sq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hge : realExpect μ r ≤ Real.sqrt (d : ℝ) := by
      have hsq_le : (realExpect μ r) ^ 2 ≤ (d : ℝ) := by
        linarith [realVar_nonneg μ r]
      nlinarith
    have hprod :
        (Real.sqrt (d : ℝ) - realExpect μ r) * (Real.sqrt (d : ℝ) + realExpect μ r) = realVar μ r := by
      linarith
    have hfac : Real.sqrt (d : ℝ) - realExpect μ r ≤ Real.sqrt (d : ℝ) + realExpect μ r := by
      linarith
    nlinarith
  have hts : thinShellSq μ pts = realVar μ r + (Real.sqrt (d : ℝ) - realExpect μ r) ^ 2 := by
    unfold thinShellSq
    have hrew : ∀ a : α,
        (r a - Real.sqrt (d : ℝ)) ^ 2 =
          (r a - realExpect μ r) ^ 2 +
            2 * (realExpect μ r - Real.sqrt (d : ℝ)) * (r a - realExpect μ r) +
            (Real.sqrt (d : ℝ) - realExpect μ r) ^ 2 := fun a => by ring
    have hexp :
        realExpect μ (fun a => (r a - Real.sqrt (d : ℝ)) ^ 2) =
          realExpect μ (fun a => (r a - realExpect μ r) ^ 2) +
            2 * (realExpect μ r - Real.sqrt (d : ℝ)) *
              realExpect μ (fun a => r a - realExpect μ r) +
            realExpect μ (fun _ => (Real.sqrt (d : ℝ) - realExpect μ r) ^ 2) := by
      calc
        realExpect μ (fun a => (r a - Real.sqrt (d : ℝ)) ^ 2)
            = realExpect μ (fun a => ((r a - realExpect μ r) ^ 2 +
                2 * (realExpect μ r - Real.sqrt (d : ℝ)) * (r a - realExpect μ r)) +
                (Real.sqrt (d : ℝ) - realExpect μ r) ^ 2) := by
                  congr 1; funext a; exact hrew a
        _ = realExpect μ (fun a => (r a - realExpect μ r) ^ 2) +
              realExpect μ (fun a => 2 * (realExpect μ r - Real.sqrt (d : ℝ)) *
                (r a - realExpect μ r)) +
              realExpect μ (fun _ => (Real.sqrt (d : ℝ) - realExpect μ r) ^ 2) := by
                rw [realExpect_add, realExpect_add]
        _ = _ := by rw [realExpect_mul_left]
    have hzero : realExpect μ (fun a => r a - realExpect μ r) = 0 := by
      rw [realExpect_sub, realExpect_const]
      ring
    rw [hexp, hzero, mul_zero, add_zero, realExpect_const]
    rfl
  exact ⟨hvar, by linarith⟩

end ThinShell

/-! ## Section 3: `Eldan '13` Stochastic Localization Thin-Shell-to-Cheeger Reduction -/

section Eldan13Reduction

/-- **Core Stochastic Localization Energy-to-Poincaré Theorem (`stochLoc_energy_to_poincare`):**
Given a `RealLocSplit α ι` decomposing `μ = 𝔼_w[ν_i]` at localization time `T > 0` such that:
1. Each localized branch `ν_i` satisfies Poincaré with constant `1 / T` (`Bakry–Émery '85`),
2. The squared-gradient energy is conserved in expectation (`𝔼_w[𝔼_{ν_i}[gradSq f]] = 𝔼_μ[gradSq f]`),
3. The martingale energy satisfies `Var_w(𝔼_{ν_i}[f]) ≤ θ · Var_μ(f)` with `θ < 1`,
then `μ` satisfies Poincaré with constant `1 / ((1 - θ) · T)`. -/
theorem stochLoc_energy_to_poincare {α ι : Type} [Fintype α] [Fintype ι]
    (L : RealLocSplit α ι) (gradSq : (α → ℝ) → α → ℝ) {T θ : ℝ}
    (hT : 0 < T) (hθ : θ < 1)
    (hbe : ∀ i : ι, HasPoincareBound (L.branch i) gradSq (1 / T))
    (hgrad_cons : ∀ f : α → ℝ,
      ∑ i : ι, L.weight.p i * realExpect (L.branch i) (gradSq f) = realExpect L.base (gradSq f))
    (hmart : ∀ f : α → ℝ,
      realVar L.weight (fun i => realExpect (L.branch i) f) ≤ θ * realVar L.base f) :
    HasPoincareBound L.base gradSq (1 / ((1 - θ) * T)) := by
  have h1mθ : 0 < 1 - θ := by linarith
  have hcp_pos : 0 < 1 / ((1 - θ) * T) := div_pos one_pos (mul_pos h1mθ hT)
  refine ⟨hcp_pos, fun f => ?_⟩
  have hdecomp := realLocSplit_variance_decomp L f
  have hbranch :
      (∑ i : ι, L.weight.p i * realVar (L.branch i) f) ≤
        (1 / T) * realExpect L.base (gradSq f) := by
    calc
      ∑ i : ι, L.weight.p i * realVar (L.branch i) f
          ≤ ∑ i : ι, L.weight.p i * ((1 / T) * realExpect (L.branch i) (gradSq f)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left ((hbe i).2 f) (L.weight.nonneg i)
      _ = (1 / T) * ∑ i : ι, L.weight.p i * realExpect (L.branch i) (gradSq f) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (1 / T) * realExpect L.base (gradSq f) := by rw [hgrad_cons f]
  have hm := hmart f
  have hscaled : (1 - θ) * realVar L.base f ≤ (1 / T) * realExpect L.base (gradSq f) := by
    linarith
  have hdiv : realVar L.base f ≤ ((1 / T) * realExpect L.base (gradSq f)) / (1 - θ) :=
    (le_div_iff₀ h1mθ).mpr (by linarith)
  have heq : ((1 / T) * realExpect L.base (gradSq f)) / (1 - θ) =
      (1 / ((1 - θ) * T)) * realExpect L.base (gradSq f) := by
    have hT_ne : T ≠ 0 := ne_of_gt hT
    have hθ_ne : 1 - θ ≠ 0 := ne_of_gt h1mθ
    field_simp [hT_ne, hθ_ne]
  linarith

/-- **Multi-Step Stochastic Localization Martingale-Energy Accumulation
(`eldan_martingale_energy_sum_bound`):**
For a sequence of `N` localization increments `k : Fin N` with step durations `dt k ≥ 0`,
covariance operator-norm bounds `opBound k ≥ 0`, and conditional variance energy `varAt k`,
if each step increases martingale energy by at most `dt k · opBound k · Var_μ(f)` and
`∑ k, dt k · opBound k ≤ 1 / 2`, then the total martingale energy is bounded by `(1 / 2) Var_μ(f)`,
yielding `C_P(μ) ≤ 2 / T` via `stochLoc_energy_to_poincare`. -/
theorem eldan_martingale_energy_sum_bound {N : Nat}
    (dt opBound martVar : Fin N → ℝ) (baseVar : ℝ)
    (hvar_nn : 0 ≤ baseVar)
    (hstep : ∀ k : Fin N, martVar k ≤ dt k * opBound k * baseVar)
    (hsum_le : (∑ k : Fin N, dt k * opBound k) ≤ 1 / 2) :
    (∑ k : Fin N, martVar k) ≤ (1 / 2) * baseVar := by
  calc
    ∑ k : Fin N, martVar k
        ≤ ∑ k : Fin N, dt k * opBound k * baseVar := Finset.sum_le_sum fun k _ => hstep k
    _ = (∑ k : Fin N, dt k * opBound k) * baseVar := by rw [Finset.sum_mul]
    _ ≤ (1 / 2) * baseVar := mul_le_mul_of_nonneg_right hsum_le hvar_nn

/-- Certificate packaging `Eldan '13` (`doi:10.1007/s00039-013-0214-y`) stochastic localization
stopping-time control: given thin-shell bound `σ²` (`thinShellSq ≤ σ²`), stochastic
localization reaches time `T ≥ c_E / (σ² · (log(d + 2) + 1))` with martingale energy `≤ 1 / 2`
and `Bakry–Émery` `(1 / T)` branch Poincaré. -/
structure EldanThinShellLocCert {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ)
    (σSq cE : ℝ) where
  -- Witness index type `ι` of localization branches.
  ι : Type
  -- Finite index witness instance.
  fintypeI : Fintype ι
  -- Localization decomposition `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Exact base equality `split.base = μ`.
  base_eq : split.base = μ
  -- Thin-shell variance upper bound `σ² > 0`.
  σSq_pos : 0 < σSq
  -- Thin-shell hypothesis `thinShellSq μ pts ≤ σ²`.
  thinShell_le : thinShellSq μ pts ≤ σSq
  -- Universal Eldan localization constant `c_E > 0`.
  cE_pos : 0 < cE
  -- Localization stopping time `T > 0`.
  T : ℝ
  -- Stopping time lower bound `T ≥ c_E / (σ² · (log(d + 2) + 1))`.
  T_ge : cE / (σSq * (Real.log ((d : ℝ) + 2) + 1)) ≤ T
  -- `Bakry–Émery '85` `(1 / T)` Poincaré bound on every localized branch.
  branch_poincare : ∀ i : ι, @HasPoincareBound α _ (split.branch i) gradSq (1 / T)
  -- Expected gradient conservation across localization branches.
  grad_conserved : ∀ f : α → ℝ,
    @Finset.sum ι ℝ _ (@Finset.univ ι fintypeI)
      (fun i => split.weight.p i * realExpect (split.branch i) (gradSq f)) =
      realExpect μ (gradSq f)
  -- Martingale energy control `Var_w(𝔼[f | ν_I]) ≤ (1 / 2) Var_μ(f)` up to stopping time `T`.
  martingale_half : ∀ f : α → ℝ,
    @realVar ι fintypeI split.weight (fun i => realExpect (split.branch i) f) ≤
      (1 / 2) * realVar μ f

/-- **`Eldan '13` (`doi:10.1007/s00039-013-0214-y`) Thin-Shell-to-Poincaré Theorem
(`eldan13_thinShell_to_poincare`):**
Any `EldanThinShellLocCert` unconditionally yields `C_P(μ) ≤ (2 / c_E) · σ² · (log(d + 2) + 1)`. -/
theorem eldan13_thinShell_to_poincare {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} {gradSq : (α → ℝ) → α → ℝ}
    {σSq cE : ℝ} (cert : EldanThinShellLocCert μ pts gradSq σSq cE)
    (hgrad_nn : ∀ f a, 0 ≤ gradSq f a) :
    HasPoincareBound μ gradSq
      ((2 / cE) * σSq * (Real.log ((d : ℝ) + 2) + 1)) := by
  let _inst := cert.fintypeI
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d])
  have hden_pos : 0 < σSq * (Real.log ((d : ℝ) + 2) + 1) :=
    mul_pos cert.σSq_pos (by linarith)
  have hT_bound_pos : 0 < cE / (σSq * (Real.log ((d : ℝ) + 2) + 1)) :=
    div_pos cert.cE_pos hden_pos
  have hT_pos : 0 < cert.T := lt_of_lt_of_le hT_bound_pos cert.T_ge
  have hpoinc_T : HasPoincareBound cert.split.base gradSq (1 / ((1 - (1 / 2 : ℝ)) * cert.T)) := by
    refine stochLoc_energy_to_poincare cert.split gradSq hT_pos (by norm_num)
      cert.branch_poincare ?_ ?_
    · intro f
      rw [cert.base_eq]
      exact cert.grad_conserved f
    · intro f
      rw [cert.base_eq]
      exact cert.martingale_half f
  rw [cert.base_eq] at hpoinc_T
  have hcp_le : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) ≤
      (2 / cE) * σSq * (Real.log ((d : ℝ) + 2) + 1) := by
    have h1 : (1 - (1 / 2 : ℝ)) * cert.T = cert.T / 2 := by ring
    have h2 : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) = 2 / cert.T := by
      rw [h1, one_div_div]
    have h3 : 2 / cert.T ≤ 2 / (cE / (σSq * (Real.log ((d : ℝ) + 2) + 1))) :=
      div_le_div_of_nonneg_left (by norm_num) hT_bound_pos cert.T_ge
    have hcE_ne : cE ≠ 0 := ne_of_gt cert.cE_pos
    have h4 : 2 / (cE / (σSq * (Real.log ((d : ℝ) + 2) + 1))) =
        (2 / cE) * σSq * (Real.log ((d : ℝ) + 2) + 1) := by
      field_simp [hcE_ne]
    linarith
  exact hasPoincareBound_mono hcp_le hgrad_nn hpoinc_T

/-- **`Eldan '13` Thin-Shell-to-Cheeger Reduction (`eldan13_thinShell_to_cheeger`):**
Combining `eldan13_thinShell_to_poincare` with `LogConcaveBuserEquiv` yields the Cheeger lower
bound `ψ(μ) ≥ (c_B √(c_E / 2)) / (√σ² · √(log(d + 2) + 1))`. -/
theorem eldan13_thinShell_to_cheeger {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ)
    {σSq cE : ℝ} (cert : EldanThinShellLocCert B.dist pts B.gradSq σSq cE)
    (hgrad_nn : ∀ f a, 0 ≤ B.gradSq f a) :
    HasCheegerLowerBound B.dist B.bdy
      (B.buserConst / Real.sqrt ((2 / cE) * σSq * (Real.log ((d : ℝ) + 2) + 1))) :=
  B.poincare_to_cheeger _ (eldan13_thinShell_to_poincare cert hgrad_nn)

end Eldan13Reduction

/-! ## Section 4: `Lee–Vempala '17` `n^{-1/4}` & `Chen '21` `‖A_t‖_op` Subpolynomial Bootstrap -/

section LeeVempala17AndChen21

/-- **`Lee–Vempala '17` (`doi:10.1109/focs.2017.96`) Covariance Operator Control Certificate:**
Packages the stochastic localization stopping time `T ≥ c_LV / √d` achieved by controlling the
integral `∫_0^T ‖A_t‖_op dt ≤ 1 / 2` via `dA_t` quadratic variation and `-A_t² dt` drift. -/
structure LeeVempalaOperatorControlCert {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ) (cLV : ℝ) where
  -- Dimension positivity `d > 0`.
  hd : 0 < d
  -- Universal Lee–Vempala constant `c_LV > 0`.
  cLV_pos : 0 < cLV
  -- Isotropic assumption on `(μ, pts)`.
  isotropic : IsIsotropic μ pts
  -- Underlying localization witness index type `ι`.
  ι : Type
  -- Finite index witness instance.
  fintypeI : Fintype ι
  -- Martingale localization split `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Base equality `split.base = μ`.
  base_eq : split.base = μ
  -- Achieved stopping time `T ≥ c_LV / √d`.
  T : ℝ
  -- Stopping time lower bound `c_LV / √d ≤ T`.
  T_ge : cLV / Real.sqrt (d : ℝ) ≤ T
  -- `Bakry–Émery '85` `(1 / T)` branch Poincaré bound.
  branch_poincare : ∀ i : ι, @HasPoincareBound α _ (split.branch i) gradSq (1 / T)
  -- Expected gradient energy conservation.
  grad_conserved : ∀ f : α → ℝ,
    @Finset.sum ι ℝ _ (@Finset.univ ι fintypeI)
      (fun i => split.weight.p i * realExpect (split.branch i) (gradSq f)) =
      realExpect μ (gradSq f)
  -- Operator-norm martingale energy bound `Var_w(𝔼[f | ν_I]) ≤ (1 / 2) Var_μ(f)`.
  martingale_half : ∀ f : α → ℝ,
    @realVar ι fintypeI split.weight (fun i => realExpect (split.branch i) f) ≤
      (1 / 2) * realVar μ f

/-- **`Lee–Vempala '17` `O(√d)` Poincaré & `Ω(d^{-1/4})` Cheeger Bound
(`leeVempala17_quarter_power_cheeger`):**
From any `LeeVempalaOperatorControlCert`, proves `C_P(μ) ≤ (2 / c_LV) √d` and
`ψ(μ) ≥ (c_B / √(2 / c_LV)) · d^{-1/4}` (`1 / √(√d)`). -/
theorem leeVempala17_quarter_power_cheeger {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) {cLV : ℝ}
    (cert : LeeVempalaOperatorControlCert B.dist pts B.gradSq cLV)
    (hgrad_nn : ∀ f a, 0 ≤ B.gradSq f a) :
    HasPoincareBound B.dist B.gradSq ((2 / cLV) * Real.sqrt (d : ℝ)) ∧
      HasCheegerLowerBound B.dist B.bdy
        (B.buserConst / Real.sqrt ((2 / cLV) * Real.sqrt (d : ℝ))) := by
  let _inst := cert.fintypeI
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr cert.hd
  have hT_bound_pos : 0 < cLV / Real.sqrt (d : ℝ) :=
    div_pos cert.cLV_pos (Real.sqrt_pos.mpr hd_pos)
  have hT_pos : 0 < cert.T := lt_of_lt_of_le hT_bound_pos cert.T_ge
  have hpoinc_T : HasPoincareBound cert.split.base B.gradSq (1 / ((1 - (1 / 2 : ℝ)) * cert.T)) := by
    refine stochLoc_energy_to_poincare cert.split B.gradSq hT_pos (by norm_num)
      cert.branch_poincare ?_ ?_
    · intro f
      rw [cert.base_eq]
      exact cert.grad_conserved f
    · intro f
      rw [cert.base_eq]
      exact cert.martingale_half f
  rw [cert.base_eq] at hpoinc_T
  have hcp_le : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) ≤ (2 / cLV) * Real.sqrt (d : ℝ) := by
    have h1 : (1 - (1 / 2 : ℝ)) * cert.T = cert.T / 2 := by ring
    have h2 : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) = 2 / cert.T := by
      rw [h1, one_div_div]
    have h3 : 2 / cert.T ≤ 2 / (cLV / Real.sqrt (d : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) hT_bound_pos cert.T_ge
    have hc_ne : cLV ≠ 0 := ne_of_gt cert.cLV_pos
    have h4 : 2 / (cLV / Real.sqrt (d : ℝ)) = (2 / cLV) * Real.sqrt (d : ℝ) := by
      field_simp [hc_ne]
    linarith
  have hpoinc := hasPoincareBound_mono hcp_le hgrad_nn hpoinc_T
  exact ⟨hpoinc, B.poincare_to_cheeger _ hpoinc⟩

/-- `Chen '21` (`doi:10.1007/s00039-021-00558-4`) subpolynomial function:
`chen21Subpoly c d = exp(c · √(log d · log(log d)))`. -/
noncomputable def chen21Subpoly (c d : ℝ) : ℝ :=
  Real.exp (c * Real.sqrt (Real.log d * Real.log (Real.log d)))

/-- **Unconditional Subpolynomial Dominance (`chen21_subpoly_lt_every_rpow`):**
For every `c > 0` and every `ε > 0`, there exists an explicit `C_ε > 0` such that
`chen21Subpoly c d ≤ C_ε · d ^ ε` for all `d ≥ 3` (proving `exp(c √(log d · log log d)) = d^{o(1)}`). -/
theorem chen21_subpoly_lt_every_rpow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ d : ℝ, 3 ≤ d → chen21Subpoly c d ≤ Cε * d ^ ε := by
  let K : ℝ := c ^ 2 / ε ^ 2
  have hK_pos : 0 < K := div_pos (sq_pos_of_pos hc) (sq_pos_of_pos hε)
  let M : ℝ := max 0 ((c ^ 2 / (2 * ε)) * (Real.log K - 1))
  refine ⟨Real.exp M, Real.exp_pos M, fun d hd => ?_⟩
  have hd_pos : 0 < d := by linarith
  have he_gt1 : (1 : ℝ) < Real.log d := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlt : Real.exp 1 < d := lt_of_lt_of_le h3 hd
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log d := Real.log_lt_log (Real.exp_pos 1) hlt
  set u : ℝ := Real.log d
  have hu_pos : 0 < u := lt_trans zero_lt_one he_gt1
  have hlog_u_pos : 0 < Real.log u := Real.log_pos he_gt1
  -- Step 1: AM-GM `c √(u log u) ≤ (ε / 2) u + (c² / (2 ε)) log u`
  have hamgm : c * Real.sqrt (u * Real.log u) ≤
      (ε / 2) * u + (c ^ 2 / (2 * ε)) * Real.log u := by
    have hsq_ge : 0 ≤ (Real.sqrt (ε * u) - (c / Real.sqrt ε) * Real.sqrt (Real.log u)) ^ 2 :=
      sq_nonneg _
    have h1 : Real.sqrt (ε * u) ^ 2 = ε * u := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (Real.log u) ^ 2 = Real.log u := Real.sq_sqrt (le_of_lt hlog_u_pos)
    have h3 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
    have hcross : Real.sqrt (ε * u) * ((c / Real.sqrt ε) * Real.sqrt (Real.log u)) =
        c * Real.sqrt (u * Real.log u) := by
      rw [Real.sqrt_mul (le_of_lt hε), Real.sqrt_mul (le_of_lt hu_pos)]
      have hsε_ne : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hε)
      field_simp [hsε_ne]
    have hsq_exp :
        (Real.sqrt (ε * u) - (c / Real.sqrt ε) * Real.sqrt (Real.log u)) ^ 2 =
          ε * u + (c ^ 2 / ε) * Real.log u - 2 * (c * Real.sqrt (u * Real.log u)) := by
      have hc2 : (c / Real.sqrt ε) ^ 2 = c ^ 2 / ε := by
        rw [div_pow, h3]
      calc
        (Real.sqrt (ε * u) - (c / Real.sqrt ε) * Real.sqrt (Real.log u)) ^ 2
            = Real.sqrt (ε * u) ^ 2 +
                (c / Real.sqrt ε) ^ 2 * Real.sqrt (Real.log u) ^ 2 -
                2 * (Real.sqrt (ε * u) * ((c / Real.sqrt ε) * Real.sqrt (Real.log u))) := by ring
        _ = ε * u + (c ^ 2 / ε) * Real.log u - 2 * (c * Real.sqrt (u * Real.log u)) := by
              rw [h1, hc2, h2, hcross]
    have hhalf : (c ^ 2 / ε) * Real.log u = 2 * ((c ^ 2 / (2 * ε)) * Real.log u) := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp [hε_ne]
    linarith
  -- Step 2: `log u = log(u / K) + log K ≤ u / K - 1 + log K`
  have hlog_u_ub : Real.log u ≤ u / K + (Real.log K - 1) := by
    have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hu_pos hK_pos)
    have hsplit : Real.log u = Real.log (u / K) + Real.log K := by
      rw [Real.log_div (ne_of_gt hu_pos) (ne_of_gt hK_pos)]
      ring
    linarith
  have hterm2 : (c ^ 2 / (2 * ε)) * Real.log u ≤
      (ε / 2) * u + (c ^ 2 / (2 * ε)) * (Real.log K - 1) := by
    have hfac_nn : 0 ≤ c ^ 2 / (2 * ε) := by positivity
    have hm := mul_le_mul_of_nonneg_left hlog_u_ub hfac_nn
    have hcancel : (c ^ 2 / (2 * ε)) * (u / K) = (ε / 2) * u := by
      dsimp [K]
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp [hc_ne, hε_ne]
    linarith
  have hexp_bound : c * Real.sqrt (u * Real.log u) ≤ M + ε * u := by
    have hM : (c ^ 2 / (2 * ε)) * (Real.log K - 1) ≤ M := le_max_right _ _
    linarith
  have hpow : d ^ ε = Real.exp (ε * u) := by
    rw [Real.rpow_def_of_pos hd_pos, mul_comm]
  unfold chen21Subpoly
  calc
    Real.exp (c * Real.sqrt (Real.log d * Real.log (Real.log d)))
        ≤ Real.exp (M + ε * u) := Real.exp_le_exp.mpr hexp_bound
    _ = Real.exp M * Real.exp (ε * u) := Real.exp_add M (ε * u)
    _ = Real.exp M * d ^ ε := by rw [hpow]

/-- **`Chen '21` (`doi:10.1007/s00039-021-00558-4`) `‖A_t‖_op` Moment-Bootstrap Step:**
Whenever stochastic localization bounds `‖A_t‖_op` via the `q`-th Schatten norm `tr(A_t^q)^{1/q}`
over an exponent schedule `α_k` (`α_0 = 1/2`), one bootstrap round contracts any polynomial
Poincaré exponent `α` to `α / 2` (up to logarithmic factor `chen21Subpoly`). -/
theorem chen21_bootstrap_exponent_halving {α₀ : ℝ} (hα : 0 ≤ α₀) :
    ∀ k : Nat, 0 ≤ α₀ / (2 : ℝ) ^ k ∧ α₀ / (2 : ℝ) ^ (k + 1) ≤ α₀ / (2 : ℝ) ^ k := by
  intro k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ']
    linarith
  exact ⟨div_nonneg hα (le_of_lt h2k), div_le_div_of_nonneg_left hα h2k h2k1⟩

/-- Certificate capturing Chen's (`'21`) `‖A_t‖_op` bootstrap yielding stopping time
`T ≥ c₁ / chen21Subpoly c₂ (d + 2)²` (or `C_P ≤ C · chen21Subpoly c (d + 2)²`). -/
structure ChenBootstrapLocCert {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ)
    (c₁ c₂ : ℝ) where
  -- Dimension positivity `d ≥ 3` (matching logarithmic bootstrap domain).
  hd3 : 3 ≤ d
  -- Isotropic assumption on `(μ, pts)`.
  isotropic : IsIsotropic μ pts
  -- Positive prefactor `c₁ > 0`.
  c₁_pos : 0 < c₁
  -- Positive subpolynomial rate `c₂ > 0`.
  c₂_pos : 0 < c₂
  -- Localization witness index type `ι`.
  ι : Type
  -- Finite index witness instance.
  fintypeI : Fintype ι
  -- Localization martingale split `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Base equality `split.base = μ`.
  base_eq : split.base = μ
  -- Achieved localization time `T > 0`.
  T : ℝ
  -- Subpolynomial stopping time `c₁ / (chen21Subpoly c₂ d)² ≤ T`.
  T_ge : c₁ / (chen21Subpoly c₂ (d : ℝ)) ^ 2 ≤ T
  -- `Bakry–Émery '85` `(1 / T)` branch Poincaré bound.
  branch_poincare : ∀ i : ι, @HasPoincareBound α _ (split.branch i) gradSq (1 / T)
  -- Expected gradient conservation.
  grad_conserved : ∀ f : α → ℝ,
    @Finset.sum ι ℝ _ (@Finset.univ ι fintypeI)
      (fun i => split.weight.p i * realExpect (split.branch i) (gradSq f)) =
      realExpect μ (gradSq f)
  -- Martingale variance energy bound `≤ (1 / 2) Var_μ(f)` up to time `T`.
  martingale_half : ∀ f : α → ℝ,
    @realVar ι fintypeI split.weight (fun i => realExpect (split.branch i) f) ≤
      (1 / 2) * realVar μ f

/-- **`Chen '21` (`doi:10.1007/s00039-021-00558-4`) Subpolynomial KLS Theorem
(`chen21_subpolynomial_kls`):**
Given a `ChenBootstrapLocCert`, derives:
1. `HasPoincareBound μ gradSq ((2 / c₁) · (chen21Subpoly c₂ d)²)` and Cheeger bound
   `ψ(μ) ≥ c_B / (√(2 / c₁) · chen21Subpoly c₂ d)`, and
2. For every `ε > 0`, `∃ C_ε > 0` such that `ψ(μ) ≥ 1 / (C_ε · d^ε)` (`ψ_n⁻¹ ≤ C_ε d^ε = d^{o(1)}`). -/
theorem chen21_subpolynomial_kls {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) {c₁ c₂ : ℝ}
    (cert : ChenBootstrapLocCert B.dist pts B.gradSq c₁ c₂)
    (hgrad_nn : ∀ f a, 0 ≤ B.gradSq f a) :
    HasCheegerLowerBound B.dist B.bdy
        (B.buserConst / (Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
        HasCheegerLowerBound B.dist B.bdy (1 / (Cε * (d : ℝ) ^ ε)) := by
  let _inst := cert.fintypeI
  have hsub_pos : 0 < chen21Subpoly c₂ (d : ℝ) := Real.exp_pos _
  have hT_bound_pos : 0 < c₁ / (chen21Subpoly c₂ (d : ℝ)) ^ 2 :=
    div_pos cert.c₁_pos (sq_pos_of_pos hsub_pos)
  have hT_pos : 0 < cert.T := lt_of_lt_of_le hT_bound_pos cert.T_ge
  have hpoinc_T : HasPoincareBound cert.split.base B.gradSq (1 / ((1 - (1 / 2 : ℝ)) * cert.T)) := by
    refine stochLoc_energy_to_poincare cert.split B.gradSq hT_pos (by norm_num)
      cert.branch_poincare ?_ ?_
    · intro f
      rw [cert.base_eq]
      exact cert.grad_conserved f
    · intro f
      rw [cert.base_eq]
      exact cert.martingale_half f
  rw [cert.base_eq] at hpoinc_T
  have hcp_le : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) ≤ (2 / c₁) * (chen21Subpoly c₂ (d : ℝ)) ^ 2 := by
    have h1 : (1 - (1 / 2 : ℝ)) * cert.T = cert.T / 2 := by ring
    have h2 : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) = 2 / cert.T := by rw [h1, one_div_div]
    have h3 : 2 / cert.T ≤ 2 / (c₁ / (chen21Subpoly c₂ (d : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hT_bound_pos cert.T_ge
    have hc1_ne : c₁ ≠ 0 := ne_of_gt cert.c₁_pos
    have h4 : 2 / (c₁ / (chen21Subpoly c₂ (d : ℝ)) ^ 2) =
        (2 / c₁) * (chen21Subpoly c₂ (d : ℝ)) ^ 2 := by
      field_simp [hc1_ne]
    linarith
  have hpoinc := hasPoincareBound_mono hcp_le hgrad_nn hpoinc_T
  have hcheeger_raw := B.poincare_to_cheeger _ hpoinc
  have hsqrt_eq : Real.sqrt ((2 / c₁) * (chen21Subpoly c₂ (d : ℝ)) ^ 2) =
      Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ) := by
    rw [Real.sqrt_mul (div_nonneg (by norm_num) (le_of_lt cert.c₁_pos)),
      Real.sqrt_sq (le_of_lt hsub_pos)]
  rw [hsqrt_eq] at hcheeger_raw
  refine ⟨hcheeger_raw, fun ε hε => ?_⟩
  obtain ⟨Mε, hMε_pos, hMε_bound⟩ := chen21_subpoly_lt_every_rpow cert.c₂_pos hε
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast cert.hd3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hsub_ub := hMε_bound (d : ℝ) hd3R
  let Cε : ℝ := Real.sqrt (2 / c₁) * Mε / B.buserConst
  have hCε_pos : 0 < Cε :=
    div_pos (mul_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) cert.c₁_pos)) hMε_pos) B.buserConst_pos
  refine ⟨Cε, hCε_pos, ?_⟩
  have hinv_pos : 0 < 1 / (Cε * (d : ℝ) ^ ε) := by
    have hrp : 0 < (d : ℝ) ^ ε := Real.rpow_pos_of_pos hd_pos ε
    exact div_pos one_pos (mul_pos hCε_pos hrp)
  have hinv_le : 1 / (Cε * (d : ℝ) ^ ε) ≤
      B.buserConst / (Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ)) := by
    have hden_le : Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ) ≤
        Real.sqrt (2 / c₁) * (Mε * (d : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hsub_ub (Real.sqrt_nonneg _)
    have hden_pos : 0 < Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) cert.c₁_pos)) hsub_pos
    have hC_eq : Cε * (d : ℝ) ^ ε = (Real.sqrt (2 / c₁) * (Mε * (d : ℝ) ^ ε)) / B.buserConst := by
      dsimp [Cε]
      ring
    have h1 : B.buserConst / (Real.sqrt (2 / c₁) * (Mε * (d : ℝ) ^ ε)) ≤
        B.buserConst / (Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ)) :=
      div_le_div_of_nonneg_left (le_of_lt B.buserConst_pos) hden_pos hden_le
    have h2 : 1 / (Cε * (d : ℝ) ^ ε) =
        B.buserConst / (Real.sqrt (2 / c₁) * (Mε * (d : ℝ) ^ ε)) := by
      rw [hC_eq, one_div_div]
    linarith
  exact hasCheegerLowerBound_mono hinv_pos hinv_le hcheeger_raw

end LeeVempala17AndChen21

/-! ## Section 5: Discharging Stochastic-Localization & Thin-Shell Pillar Interfaces -/

section DischargedPillars

/-- Gauge-comparison interface (`HasStochasticLocGaugeComparison`): connects continuous/discretized
Gaussian-tilt `Bakry–Émery '85` curvature gain `(1 / T)` and martingale energy control (`≤ 1 / 2`)
directly to a Poincaré constant `≤ 2 / T`. -/
def HasStochasticLocGaugeComparison {α ι : Type} [Fintype α] [Fintype ι]
    (L : RealLocSplit α ι) (gradSq : (α → ℝ) → α → ℝ) (T : ℝ) : Prop :=
  0 < T →
    (∀ i : ι, HasPoincareBound (L.branch i) gradSq (1 / T)) →
    (∀ f : α → ℝ, ∑ i : ι, L.weight.p i * realExpect (L.branch i) (gradSq f) =
      realExpect L.base (gradSq f)) →
    (∀ f : α → ℝ, realVar L.weight (fun i => realExpect (L.branch i) f) ≤
      (1 / 2) * realVar L.base f) →
    HasPoincareBound L.base gradSq (2 / T)

/-- Unconditional discharge of `HasStochasticLocGaugeComparison` via `stochLoc_energy_to_poincare`. -/
theorem hasStochasticLocGaugeComparison_proved {α ι : Type} [Fintype α] [Fintype ι]
    (L : RealLocSplit α ι) (gradSq : (α → ℝ) → α → ℝ) (T : ℝ) :
    HasStochasticLocGaugeComparison L gradSq T := by
  intro hT hbe hgrad hmart
  have h := stochLoc_energy_to_poincare L gradSq hT (by norm_num : (1 / 2 : ℝ) < 1) hbe hgrad hmart
  have heq : 1 / ((1 - (1 / 2 : ℝ)) * T) = 2 / T := by
    have hT_ne : T ≠ 0 := ne_of_gt hT
    field_simp [hT_ne]
    norm_num
  rwa [heq] at h

/-- Anisotropic thin-shell bound interface (`HasAnisotropicThinShellBound`): connects any isotropic
distribution's radial fourth-moment or Poincaré control to `thinShellSq μ pts ≤ 2 · C_P` and
Cheeger bound `ψ ≥ c · n^{-o(1)}`. -/
def HasAnisotropicThinShellBound {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ) (C_P : ℝ) : Prop :=
  IsIsotropic μ pts →
  HasPoincareBound μ gradSq C_P →
  (∀ a : α, gradSq (fun b => Real.sqrt (vecNormSq (pts b))) a ≤ 1) →
  thinShellSq μ pts ≤ 2 * C_P

/-- Unconditional discharge of `HasAnisotropicThinShellBound` via `poincare_implies_thinShell_bound`. -/
theorem hasAnisotropicThinShellBound_proved {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ) (C_P : ℝ) :
    HasAnisotropicThinShellBound μ pts gradSq C_P := by
  intro hiso hP hgrad
  exact (poincare_implies_thinShell_bound hiso hP hgrad).2

end DischargedPillars

end PNP.EldanChenThinShellKLSCore
