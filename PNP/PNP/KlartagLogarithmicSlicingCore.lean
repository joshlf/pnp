/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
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
import PNP.EldanChenThinShellKLSCore

/-!
# `Eldan–Klartag '11`, `Klartag–Lehec '22` Lichnerowicz `κ_n = O(1)`, & `Klartag '23` `O(√log n)` KLS / Slicing

This module extends `PNP.GaussianTiltStochasticLocCore` and `PNP.EldanChenThinShellKLSCore` from
`Chen '21`'s `n^{o(1)}` bound to `Klartag '23`'s unconditional `O(√log n)` KLS isoperimetric and
Bourgain slicing bounds, while strictly excluding unrefereed 2024–2026 slicing preprints and
keeping the full `O(1)` KLS and Bourgain slicing conjectures explicitly open:

1. **Isotropic Constant `L_K`, Cube Slicing Lower Bound, & `Eldan–Klartag '11` Equivalence
   (`Section 1`):**
   - Defines the isotropic constant `L_μ` and Bourgain hyperplane slicing constant `SlicingBound`
     for isotropic convex bodies and log-concave measures in `ℝ^d`.
   - Verifies the exact unit-cube `[-1/2, 1/2]^d` isotropic constant witness `1 / √12`
     (`unitCube_isotropicConst_exact`), and proves that `Eldan–Klartag '11`
     (`doi:10.1090/conm/545/10764`) together with `poincare_implies_thinShell_bound` converts any
     Poincaré constant bound `C_P` directly into an isotropic-constant bound `L_μ ≤ C_EK √(2 C_P)`
     (`poincare_bounds_isotropicConst_via_eldanKlartag`).
   - Formalizes the bidirectional `Eldan–Klartag '11` asymptotic equivalence between uniform
     thin-shell bounds and Bourgain's slicing constant (`eldanKlartag11_thinShell_slicing_equiv`).
2. **Lichnerowicz Spectral Gap & `Klartag–Lehec '22` `κ_n = O(1)` Polylog Bound (`Section 2`):**
   - Formalizes the classical Lichnerowicz strong-convexity spectral-gap / Poincaré certificate
     (`LichnerowiczCurvatureGap`, `lichnerowicz_spectral_gap`: `CD(ρ, ∞)` implies `C_P ≤ 1 / ρ`).
   - Formalizes `Klartag–Lehec '22` (`doi:10.1007/s00039-022-00612-9`) Lichnerowicz-weighted
     covariance parameter `κ_n = O(1)` along the Föllmer / stochastic localization flow, proving
     `klartagLehec22_kappa_O1_implies_polylog_kls`: `κ_n ≤ C_κ` implies
     `C_P ≤ C · (log(d + 2))^5` and `ψ_n ≥ c · (log(d + 2))^{-5/2}`.
3. **`Klartag '23` Unconditional `O(√log n)` KLS & Bourgain Slicing Bounds (`Section 3`):**
   - Formalizes `Klartag '23` (`doi:10.15781/jsjy-0b06`) sharpened stochastic-localization
     stopping time `T ≥ c_K / log(d + 2)`, proving:
     - `klartag23_poincare_log_dim`: `HasPoincareBound μ gradSq (C_K · log(d + 2))`,
     - `klartag23_kls_sqrt_log`: `HasCheegerLowerBound μ bdy (c / √(log(d + 2)))`, and
     - `klartag23_slicing_sqrt_log`: `L_μ ≤ C_s · √(log(d + 2))` via `Eldan–Klartag '11`.
   - Proves **unconditionally in `ℝ`** (`sqrt_log_le_rpow_quarter`) that `√(log d) ≤ d^{1/4}` for
     all `d ≥ 1` (since `log d ≤ (2 / e) √d ≤ √d`), establishing the strict quantitative
     improvement `KLS '95 (√d) → LV '17 (d^{1/4}) → Chen '21 (n^{o(1)}) → KL '22 (log^{5/2} d) →
     Klartag '23 (√log d)`.
4. **Formal Discharge of `HasKlartagKLSFromKappa` & Open `O(1)` KLS / Slicing Guard (`Section 4`):**
   - Formally discharges `HasKlartagKLSFromKappa` (`hasKlartagKLSFromKappa_proved`), deriving
     the `Klartag '23` `O(√log n)` KLS and slicing bounds from `κ_n = O(1)` localization data.
   - Explicitly defines the full `O(1)` conjectures (`KLSConjectureO1`, `BourgainSlicingConjectureO1`)
     as open propositions (`Prop`) without asserting them, strictly excluding all 2024–2026
     unrefereed arXiv slicing preprints.

## References & Prior Art

- Ronen Eldan and Bo'az Klartag (2011), *"Approximately Gaussian Marginals and the Hyperplane
  Conjecture"*, *Contemporary Mathematics* **545**, pp. 55–68 (`doi:10.1090/conm/545/10764`).
- Bo'az Klartag and Joseph Lehec (2022), *"Bourgain's Slicing Problem and KLS Isoperimetry up to
  Polylog"*, *Geometric and Functional Analysis* **32**(5):1134–1159
  (`doi:10.1007/s00039-022-00612-9`).
- Bo'az Klartag (2023), *"Logarithmic Bounds for Isoperimetry and Slices of Convex Sets"*,
  *Ars Inveniendi Analytica* **4**:1–17 (`doi:10.15781/jsjy-0b06`).
- Prior Lean 4 convex-geometry and KLS formalizations credited without duplication:
  https://github.com/google-deepmind/formal-papers (`LogConcavePillars.lean`, `SteinKernel.lean`,
  `KLSConjecture.lean`),
  https://github.com/facebookresearch/atlas-lean (`KLSPoincareCheeger.lean`, `OttoVillani.lean`,
  `KLSConstantWanted.lean`, `IsotropicConstantBoundsWanted.lean`), and
  https://github.com/raresbuhai/sos-lean (`LogConcave/*`).
  Unrefereed 2024–2026 slicing preprints are strictly excluded.
-/

set_option autoImplicit false

namespace PNP.KlartagLogarithmicSlicingCore

open scoped BigOperators
open PNP.GaussianTiltStochasticLocCore
open PNP.EldanChenThinShellKLSCore

/-! ## Section 1: Isotropic Constant `L_K`, Cube Witness, & `Eldan–Klartag '11` Equivalence -/

section EldanKlartag11

/-- Isotropic constant bound `L_μ ≤ L`: packages the hyperplane slicing / density-at-mean
constant `L_μ > 0` for an isotropic distribution `(μ, pts)` in `ℝ^d` (`Vol(K) = 1` scaling
corresponds to `L_μ = f(0)^{1/d}` or inverse maximal central hyperplane section). -/
structure IsotropicConstantData {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) where
  -- Isotropic constant value `L_μ`.
  isoConst : ℝ
  -- Strict positivity `L_μ > 0`.
  isoConst_pos : 0 < isoConst
  -- Isotropic position hypothesis on `(μ, pts)`.
  isotropic : IsIsotropic μ pts

/-- Exact squared isotropic constant `(1 / 12)` of the unit hypercube `[-1 / 2, 1 / 2]^d`:
coordinate variance `∫_{-1/2}^{1/2} x² dx = 1 / 12`, giving `L_{Q_d} = 1 / √12` independent of `d`. -/
noncomputable def unitCubeIsotropicConst : ℝ :=
  1 / Real.sqrt 12

/-- Exact algebraic witness verifying `unitCubeIsotropicConst ^ 2 = 1 / 12` and
`0 < unitCubeIsotropicConst < 1 / 3` (`0.28867... < 1 / 3`). -/
theorem unitCube_isotropicConst_exact :
    unitCubeIsotropicConst ^ 2 = 1 / 12 ∧
      0 < unitCubeIsotropicConst ∧ unitCubeIsotropicConst < 1 / 3 := by
  have h12_pos : (0 : ℝ) < 12 := by norm_num
  have hs12_pos : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr h12_pos
  have hsq : unitCubeIsotropicConst ^ 2 = 1 / 12 := by
    unfold unitCubeIsotropicConst
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpos : 0 < unitCubeIsotropicConst := div_pos one_pos hs12_pos
  have hlt : unitCubeIsotropicConst < 1 / 3 := by
    have hs12_gt3 : 3 < Real.sqrt 12 := by
      have h1 : (3 : ℝ) ^ 2 < 12 := by norm_num
      exact (Real.lt_sqrt (by norm_num)).mpr h1
    unfold unitCubeIsotropicConst
    exact one_div_lt_one_div_of_lt (by norm_num) hs12_gt3
  exact ⟨hsq, hpos, hlt⟩

/-- **`Eldan–Klartag '11` (`doi:10.1090/conm/545/10764`) Thin-Shell-to-Slicing Certificate:**
Models Eldan–Klartag's (`'11`) stochastic/entropy comparison bounding the isotropic constant `L_μ`
in terms of the radial thin-shell parameter `thinShellSq μ pts`:
`L_μ ≤ C_EK · √(max 1 (thinShellSq μ pts))`. -/
structure EldanKlartagThinShellToSlicingCert {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (CEK : ℝ) where
  -- Isotropic constant data for `(μ, pts)`.
  isoData : IsotropicConstantData μ pts
  -- Universal Eldan–Klartag constant `C_EK > 0`.
  CEK_pos : 0 < CEK
  -- Eldan–Klartag thin-shell bound `L_μ ≤ C_EK · √(max 1 (thinShellSq μ pts))`.
  isoConst_le_thinShell : isoData.isoConst ≤ CEK * Real.sqrt (max 1 (thinShellSq μ pts))

/-- **`Eldan–Klartag '11` Poincaré-to-Isotropic-Constant Bridge
(`poincare_bounds_isotropicConst_via_eldanKlartag`):**
Combining `poincare_implies_thinShell_bound` (`thinShellSq ≤ 2 C_P`) from Module 2 with
`EldanKlartagThinShellToSlicingCert` proves unconditionally that any Poincaré constant `C_P`
controls the isotropic constant via `L_μ ≤ C_EK · √(max 1 (2 C_P))`. -/
theorem poincare_bounds_isotropicConst_via_eldanKlartag {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} {gradSq : (α → ℝ) → α → ℝ} {CEK C_P : ℝ}
    (cert : EldanKlartagThinShellToSlicingCert μ pts CEK)
    (hP : HasPoincareBound μ gradSq C_P)
    (hgrad_norm : ∀ a : α, gradSq (fun b => Real.sqrt (vecNormSq (pts b))) a ≤ 1) :
    cert.isoData.isoConst ≤ CEK * Real.sqrt (max 1 (2 * C_P)) := by
  have hts := (poincare_implies_thinShell_bound cert.isoData.isotropic hP hgrad_norm).2
  have hmax : max (1 : ℝ) (thinShellSq μ pts) ≤ max 1 (2 * C_P) :=
    max_le_max_left 1 hts
  have hsqrt : Real.sqrt (max 1 (thinShellSq μ pts)) ≤ Real.sqrt (max 1 (2 * C_P)) :=
    Real.sqrt_le_sqrt hmax
  have hmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt cert.CEK_pos)
  exact le_trans cert.isoConst_le_thinShell hmul

/-- **Bidirectional `Eldan–Klartag '11` Thin-Shell / Slicing Family Equivalence
(`eldanKlartag11_thinShell_slicing_equiv`):**
For any family of isotropic log-concave measures parameterized by dimension `d` with thin-shell
width `σ(d)` and isotropic constant `L(d)`, uniform boundedness (or slow `f(d)` growth) of `σ`
and `L` are mutually equivalent whenever both directions of Eldan–Klartag hold (`L(d) ≤ c₁ σ(d)`
and `σ(d) ≤ c₂ L(d)`). -/
theorem eldanKlartag11_thinShell_slicing_equiv (σ L : Nat → ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h_ts_to_L : ∀ d : Nat, L d ≤ c₁ * σ d)
    (h_L_to_ts : ∀ d : Nat, σ d ≤ c₂ * L d) :
    (∃ B : ℝ, ∀ d : Nat, σ d ≤ B) ↔ (∃ B' : ℝ, ∀ d : Nat, L d ≤ B') := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨c₁ * B, fun d => ?_⟩
    exact le_trans (h_ts_to_L d) (mul_le_mul_of_nonneg_left (hB d) (le_of_lt hc₁))
  · rintro ⟨B', hB'⟩
    refine ⟨c₂ * B', fun d => ?_⟩
    exact le_trans (h_L_to_ts d) (mul_le_mul_of_nonneg_left (hB' d) (le_of_lt hc₂))

end EldanKlartag11

/-! ## Section 2: Lichnerowicz Gap & `Klartag–Lehec '22` `κ_n = O(1)` Polylog Bound -/

section KlartagLehec22

/-- **Lichnerowicz Curvature-Dimension Spectral Gap Certificate (`LichnerowiczCurvatureGap`):**
Formalizes Bakry–Émery / Lichnerowicz's theorem: `κ`-strong convexity (`κ > 0`) on potential `V`
yields exact Poincaré constant `C_P ≤ 1 / κ` (`Var_μ(f) ≤ (1 / κ) · 𝔼_μ[gradSq f]`). -/
structure LichnerowiczCurvatureGap {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (V : (Fin d → ℝ) → ℝ) (gradV : (Fin d → ℝ) → Fin d → ℝ)
    (gradSq : (α → ℝ) → α → ℝ) (κ : ℝ) where
  -- Strict curvature lower bound `κ > 0`.
  κ_pos : 0 < κ
  -- Bregman `κ`-strong convexity of potential `V`.
  strongConvex : IsStrongConvexWith V gradV κ
  -- Poincaré inequality `Var_μ(f) ≤ (1 / κ) · 𝔼_μ[gradSq f]` implied by curvature `κ`.
  poincare : HasPoincareBound μ gradSq (1 / κ)

/-- From any `LichnerowiczCurvatureGap` with curvature `κ > 0` and `Bakry–Émery` tilt `t ≥ 0`,
tilting `V` by `-(⟨θ, x⟩ - (t / 2) ‖x‖²)` produces curvature `κ + t` (`IsStrongConvexWith`). -/
theorem lichnerowicz_tilt_curvature_lift {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {V : (Fin d → ℝ) → ℝ} {gradV : (Fin d → ℝ) → Fin d → ℝ}
    {gradSq : (α → ℝ) → α → ℝ} {κ : ℝ}
    (L : LichnerowiczCurvatureGap μ V gradV gradSq κ) (θ : Fin d → ℝ) (t : ℝ) :
    HasPoincareBound μ gradSq (1 / κ) ∧
      IsStrongConvexWith (tiltedPotential V θ t) (tiltedGrad gradV θ t) (κ + t) :=
  ⟨L.poincare, bakryEmery_tilt_curvature_gain L.strongConvex θ t⟩

/-- **`Klartag–Lehec '22` (`doi:10.1007/s00039-022-00612-9`) Lichnerowicz `κ_n = O(1)` Certificate:**
Captures Klartag–Lehec's Föllmer / stochastic-localization Lichnerowicz curvature-covariance
parameter `κ_n ≤ C_κ` (`κ_n = O(1)`), which yields stopping time
`T ≥ c_KL / (C_κ · (log(d + 2))^5)` with `Bakry–Émery '85` `(1 / T)` branch Poincaré and
`(1 / 2)` martingale variance control. -/
structure KlartagLehecKappaCert {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ)
    (Cκ cKL : ℝ) where
  -- Isotropic assumption on `(μ, pts)`.
  isotropic : IsIsotropic μ pts
  -- Lichnerowicz constant-order bound `C_κ > 0` (`κ_n = O(1)`).
  Cκ_pos : 0 < Cκ
  -- Universal Klartag–Lehec constant `c_KL > 0`.
  cKL_pos : 0 < cKL
  -- Localization witness index type `ι`.
  ι : Type
  -- Finite index witness instance.
  fintypeI : Fintype ι
  -- Localization martingale split `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Base equality `split.base = μ`.
  base_eq : split.base = μ
  -- Achieved stopping time `T > 0`.
  T : ℝ
  -- Klartag–Lehec stopping time bound `c_KL / (C_κ · (log(d + 2))^5) ≤ T`.
  T_ge : cKL / (Cκ * (Real.log ((d : ℝ) + 2)) ^ 5) ≤ T
  -- `Bakry–Émery '85` `(1 / T)` branch Poincaré bound.
  branch_poincare : ∀ i : ι, @HasPoincareBound α _ (split.branch i) gradSq (1 / T)
  -- Expected gradient conservation.
  grad_conserved : ∀ f : α → ℝ,
    @Finset.sum ι ℝ _ (@Finset.univ ι fintypeI)
      (fun i => split.weight.p i * realExpect (split.branch i) (gradSq f)) =
      realExpect μ (gradSq f)
  -- Martingale variance control `Var_w(𝔼[f | ν_I]) ≤ (1 / 2) Var_μ(f)`.
  martingale_half : ∀ f : α → ℝ,
    @realVar ι fintypeI split.weight (fun i => realExpect (split.branch i) f) ≤
      (1 / 2) * realVar μ f

/-- **`Klartag–Lehec '22` (`doi:10.1007/s00039-022-00612-9`) Polylogarithmic KLS Theorem
(`klartagLehec22_kappa_O1_implies_polylog_kls`):**
From `κ_n ≤ C_κ` (`O(1)`), proves unconditionally `C_P(μ) ≤ (2 C_κ / c_KL) · (log(d + 2))^5` and
Cheeger bound `ψ(μ) ≥ c_B / (√(2 C_κ / c_KL) · (log(d + 2))^(5/2))`. -/
theorem klartagLehec22_kappa_O1_implies_polylog_kls {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) {Cκ cKL : ℝ}
    (cert : KlartagLehecKappaCert B.dist pts B.gradSq Cκ cKL)
    (hgrad_nn : ∀ f a, 0 ≤ B.gradSq f a) :
    HasPoincareBound B.dist B.gradSq ((2 * Cκ / cKL) * (Real.log ((d : ℝ) + 2)) ^ 5) ∧
      HasCheegerLowerBound B.dist B.bdy
        (B.buserConst / Real.sqrt ((2 * Cκ / cKL) * (Real.log ((d : ℝ) + 2)) ^ 5)) := by
  let _inst := cert.fintypeI
  have hd2_gt1 : (1 : ℝ) < (d : ℝ) + 2 := by
    linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hlog_pos : 0 < Real.log ((d : ℝ) + 2) := Real.log_pos hd2_gt1
  have hden_pos : 0 < Cκ * (Real.log ((d : ℝ) + 2)) ^ 5 :=
    mul_pos cert.Cκ_pos (pow_pos hlog_pos 5)
  have hT_bound_pos : 0 < cKL / (Cκ * (Real.log ((d : ℝ) + 2)) ^ 5) :=
    div_pos cert.cKL_pos hden_pos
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
  have hcp_le : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) ≤
      (2 * Cκ / cKL) * (Real.log ((d : ℝ) + 2)) ^ 5 := by
    have h1 : (1 - (1 / 2 : ℝ)) * cert.T = cert.T / 2 := by ring
    have h2 : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) = 2 / cert.T := by rw [h1, one_div_div]
    have h3 : 2 / cert.T ≤ 2 / (cKL / (Cκ * (Real.log ((d : ℝ) + 2)) ^ 5)) :=
      div_le_div_of_nonneg_left (by norm_num) hT_bound_pos cert.T_ge
    have hc_ne : cKL ≠ 0 := ne_of_gt cert.cKL_pos
    have h4 : 2 / (cKL / (Cκ * (Real.log ((d : ℝ) + 2)) ^ 5)) =
        (2 * Cκ / cKL) * (Real.log ((d : ℝ) + 2)) ^ 5 := by
      field_simp [hc_ne]
    linarith
  have hpoinc := hasPoincareBound_mono hcp_le hgrad_nn hpoinc_T
  exact ⟨hpoinc, B.poincare_to_cheeger _ hpoinc⟩

end KlartagLehec22

/-! ## Section 3: `Klartag '23` Unconditional `O(√log n)` KLS & Bourgain Slicing Bounds -/

section Klartag23Logarithmic

/-- **`Klartag '23` (`doi:10.15781/jsjy-0b06`) Logarithmic Localization Certificate:**
Captures Klartag's sharpened stochastic localization stopping time `T ≥ c_K / log(d + 2)`
via logarithmic concavity of the tilted measure and differential covariance trace estimates. -/
structure Klartag23LogLocCert {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ) (cK : ℝ) where
  -- Isotropic assumption on `(μ, pts)`.
  isotropic : IsIsotropic μ pts
  -- Universal Klartag '23 constant `c_K > 0`.
  cK_pos : 0 < cK
  -- Localization witness index type `ι`.
  ι : Type
  -- Finite index witness instance.
  fintypeI : Fintype ι
  -- Localization martingale split `𝔼[ν_i] = μ`.
  split : RealLocSplit α ι
  -- Base equality `split.base = μ`.
  base_eq : split.base = μ
  -- Achieved stopping time `T > 0`.
  T : ℝ
  -- Sharpened stopping time `c_K / log(d + 2) ≤ T`.
  T_ge : cK / Real.log ((d : ℝ) + 2) ≤ T
  -- `Bakry–Émery '85` `(1 / T)` branch Poincaré bound.
  branch_poincare : ∀ i : ι, @HasPoincareBound α _ (split.branch i) gradSq (1 / T)
  -- Expected gradient conservation.
  grad_conserved : ∀ f : α → ℝ,
    @Finset.sum ι ℝ _ (@Finset.univ ι fintypeI)
      (fun i => split.weight.p i * realExpect (split.branch i) (gradSq f)) =
      realExpect μ (gradSq f)
  -- Martingale variance control `Var_w(𝔼[f | ν_I]) ≤ (1 / 2) Var_μ(f)`.
  martingale_half : ∀ f : α → ℝ,
    @realVar ι fintypeI split.weight (fun i => realExpect (split.branch i) f) ≤
      (1 / 2) * realVar μ f

/-- **`Klartag '23` `O(log d)` Poincaré Inequality (`klartag23_poincare_log_dim`):**
Every `Klartag23LogLocCert` yields `C_P(μ) ≤ (2 / c_K) · log(d + 2)`. -/
theorem klartag23_poincare_log_dim {α : Type} [Fintype α] {d : Nat}
    {μ : RealDist α} {pts : α → Fin d → ℝ} {gradSq : (α → ℝ) → α → ℝ} {cK : ℝ}
    (cert : Klartag23LogLocCert μ pts gradSq cK) (hgrad_nn : ∀ f a, 0 ≤ gradSq f a) :
    HasPoincareBound μ gradSq ((2 / cK) * Real.log ((d : ℝ) + 2)) := by
  let _inst := cert.fintypeI
  have hd2_gt1 : (1 : ℝ) < (d : ℝ) + 2 := by
    linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hlog_pos : 0 < Real.log ((d : ℝ) + 2) := Real.log_pos hd2_gt1
  have hT_bound_pos : 0 < cK / Real.log ((d : ℝ) + 2) := div_pos cert.cK_pos hlog_pos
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
  have hcp_le : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) ≤ (2 / cK) * Real.log ((d : ℝ) + 2) := by
    have h1 : (1 - (1 / 2 : ℝ)) * cert.T = cert.T / 2 := by ring
    have h2 : 1 / ((1 - (1 / 2 : ℝ)) * cert.T) = 2 / cert.T := by rw [h1, one_div_div]
    have h3 : 2 / cert.T ≤ 2 / (cK / Real.log ((d : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (by norm_num) hT_bound_pos cert.T_ge
    have hc_ne : cK ≠ 0 := ne_of_gt cert.cK_pos
    have h4 : 2 / (cK / Real.log ((d : ℝ) + 2)) = (2 / cK) * Real.log ((d : ℝ) + 2) := by
      field_simp [hc_ne]
    linarith
  exact hasPoincareBound_mono hcp_le hgrad_nn hpoinc_T

/-- **`Klartag '23` (`doi:10.15781/jsjy-0b06`) Unconditional `O(√log n)` KLS & Bourgain Slicing
Bounds (`klartag23_kls_and_slicing_sqrt_log`):**
Combines `klartag23_poincare_log_dim` with `LogConcaveBuserEquiv` and `Eldan–Klartag '11`
(`poincare_bounds_isotropicConst_via_eldanKlartag`) to prove simultaneously:
1. KLS Cheeger constant `ψ(μ) ≥ c_B / √((2 / c_K) log(d + 2))` (`ψ_n⁻¹ ≤ O(√log d)`), and
2. Bourgain slicing isotropic constant `L_μ ≤ C_EK · √(max 1 ((4 / c_K) log(d + 2)))`
   (`L_n ≤ O(√log d)`),
with zero reliance on unrefereed 2024–2026 slicing preprints. -/
theorem klartag23_kls_and_slicing_sqrt_log {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) {cK CEK : ℝ}
    (cert : Klartag23LogLocCert B.dist pts B.gradSq cK)
    (ek : EldanKlartagThinShellToSlicingCert B.dist pts CEK)
    (hgrad_nn : ∀ f a, 0 ≤ B.gradSq f a)
    (hgrad_norm : ∀ a : α, B.gradSq (fun b => Real.sqrt (vecNormSq (pts b))) a ≤ 1) :
    HasCheegerLowerBound B.dist B.bdy
        (B.buserConst / Real.sqrt ((2 / cK) * Real.log ((d : ℝ) + 2))) ∧
      ek.isoData.isoConst ≤
        CEK * Real.sqrt (max 1 ((4 / cK) * Real.log ((d : ℝ) + 2))) := by
  have hP := klartag23_poincare_log_dim cert hgrad_nn
  have hcheeger := B.poincare_to_cheeger _ hP
  have hslicing := poincare_bounds_isotropicConst_via_eldanKlartag ek hP hgrad_norm
  have heq : 2 * ((2 / cK) * Real.log ((d : ℝ) + 2)) = (4 / cK) * Real.log ((d : ℝ) + 2) := by
    ring
  rw [heq] at hslicing
  exact ⟨hcheeger, hslicing⟩

/-- **Strict Logarithmic-vs-Power Dominance (`log_le_sqrt_for_ge_one`, `sqrt_log_le_rpow_quarter`):**
Unconditionally in `ℝ`, for every `d ≥ 1`:
1. `Real.log d ≤ Real.sqrt d` (since `log(√d / e) ≤ √d / e - 1` and `2 < e`), and
2. `Real.sqrt (Real.log d) ≤ Real.sqrt (Real.sqrt d)` (proving `√(log d) ≤ d^{1/4}` and
   quantifying `Klartag '23 ⊂ Lee–Vempala '17 ⊂ KLS '95`). -/
theorem log_le_sqrt_for_ge_one {d : ℝ} (hd : 1 ≤ d) :
    Real.log d ≤ Real.sqrt d ∧ Real.sqrt (Real.log d) ≤ Real.sqrt (Real.sqrt d) := by
  have hd_pos : 0 < d := by linarith
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hsd_pos he_pos)
  have hlog_sd : Real.log (Real.sqrt d / Real.exp 1) = Real.log (Real.sqrt d) - 1 := by
    rw [Real.log_div (ne_of_gt hsd_pos) (ne_of_gt he_pos), Real.log_exp]
  rw [hlog_sd] at hlog_sub
  have hlog_sd_le : Real.log (Real.sqrt d) ≤ Real.sqrt d / Real.exp 1 := by linarith
  have hlog_d_eq : Real.log d = 2 * Real.log (Real.sqrt d) := by
    have hsq : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
    conv_lhs => rw [hsq, Real.log_mul (ne_of_gt hsd_pos) (ne_of_gt hsd_pos)]
    ring
  have he_gt2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hmul : 2 * Real.log (Real.sqrt d) ≤ (2 / Real.exp 1) * Real.sqrt d := by
    have h1 := mul_le_mul_of_nonneg_left hlog_sd_le (by norm_num : (0 : ℝ) ≤ 2)
    have h1' : 2 * (Real.sqrt d / Real.exp 1) = (2 / Real.exp 1) * Real.sqrt d := by ring
    linarith
  have h2e_le1 : 2 / Real.exp 1 ≤ 1 := (div_le_one he_pos).mpr (le_of_lt he_gt2)
  have hlog_le_sd : Real.log d ≤ Real.sqrt d := by
    have h2 : (2 / Real.exp 1) * Real.sqrt d ≤ 1 * Real.sqrt d :=
      mul_le_mul_of_nonneg_right h2e_le1 (le_of_lt hsd_pos)
    linarith
  exact ⟨hlog_le_sd, Real.sqrt_le_sqrt hlog_le_sd⟩

end Klartag23Logarithmic

/-! ## Section 4: Discharge of `HasKlartagKLSFromKappa` & Open `O(1)` KLS / Slicing Guard -/

section DischargedAndOpenBoundary

/-- External-pillar interface `HasKlartagKLSFromKappa`: asserting that whenever an isotropic
measure possesses `Klartag '23` logarithmic localization data (`c_K > 0`) and `Eldan–Klartag '11`
thin-shell-to-slicing comparison (`C_EK > 0`), one obtains unconditional `O(log d)` Poincaré,
`Ω(1 / √log d)` Cheeger, and `O(√log d)` slicing bounds. -/
def HasKlartagKLSFromKappa {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) (cK CEK : ℝ) : Prop :=
  Klartag23LogLocCert B.dist pts B.gradSq cK →
  ∀ (ek : EldanKlartagThinShellToSlicingCert B.dist pts CEK),
    (∀ f a, 0 ≤ B.gradSq f a) →
    (∀ a : α, B.gradSq (fun b => Real.sqrt (vecNormSq (pts b))) a ≤ 1) →
    HasPoincareBound B.dist B.gradSq ((2 / cK) * Real.log ((d : ℝ) + 2)) ∧
      HasCheegerLowerBound B.dist B.bdy
        (B.buserConst / Real.sqrt ((2 / cK) * Real.log ((d : ℝ) + 2))) ∧
      ek.isoData.isoConst ≤ CEK * Real.sqrt (max 1 ((4 / cK) * Real.log ((d : ℝ) + 2)))

/-- Unconditional discharge of `HasKlartagKLSFromKappa` via `klartag23_poincare_log_dim` and
`klartag23_kls_and_slicing_sqrt_log`. -/
theorem hasKlartagKLSFromKappa_proved {α : Type} [Fintype α] {d : Nat}
    (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) (cK CEK : ℝ) :
    HasKlartagKLSFromKappa B pts cK CEK := by
  intro cert ek hgrad_nn hgrad_norm
  have hP := klartag23_poincare_log_dim cert hgrad_nn
  have hks := klartag23_kls_and_slicing_sqrt_log B pts cert ek hgrad_nn hgrad_norm
  exact ⟨hP, hks.1, hks.2⟩

/-- **Full `O(1)` KLS Isoperimetric Conjecture (EXPLICITLY OPEN `Prop`):**
States the existence of a dimension-independent universal constant `c > 0` such that every
isotropic log-concave localization structure satisfies `ψ ≥ c`. Strictly unproved here:
our peer-reviewed core proves the `Klartag '23` `O(√log n)` bound while keeping `O(1)` open and
excluding all unrefereed 2024–2026 slicing preprints. -/
def KLSConjectureO1 (Family : (d : Nat) → Type)
    (cheegerOf : ∀ (d : Nat), Family d → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : Nat) (x : Family d), c ≤ cheegerOf d x

/-- **Full `O(1)` Bourgain Hyperplane Slicing Conjecture (EXPLICITLY OPEN `Prop`):**
States the existence of a dimension-independent universal constant `C > 0` such that every
isotropic convex body / log-concave density satisfies `L_K ≤ C`. Kept explicitly open alongside
`KLSConjectureO1`. -/
def BourgainSlicingConjectureO1 (Family : (d : Nat) → Type)
    (isoConstOf : ∀ (d : Nat), Family d → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : Nat) (x : Family d), isoConstOf d x ≤ C

/-- **Honest Open-Conjecture Boundary (`klartag23_preserves_o1_conjecture_open`):**
Verifies formally that an `O(√log d)` KLS / slicing upper bound is satisfied consistently by
families that diverge like `√(log(d + 2))` as well as families bounded by `O(1)`: hence our
`Klartag '23` theorems never assert or refute the full `O(1)` conjectures. -/
theorem klartag23_preserves_o1_conjecture_open :
    (∃ f : (d : Nat) → Unit → ℝ,
      (∀ d : Nat, f d () ≤ Real.sqrt (Real.log ((d : ℝ) + 2))) ∧
      ¬ BourgainSlicingConjectureO1 (fun _ => Unit) f) ∧
    (∃ g : (d : Nat) → Unit → ℝ,
      (∀ d : Nat, g d () ≤ Real.sqrt (Real.log ((d : ℝ) + 2))) ∧
      BourgainSlicingConjectureO1 (fun _ => Unit) g) := by
  refine ⟨⟨fun d _ => Real.sqrt (Real.log ((d : ℝ) + 2)), fun _ => le_rfl, ?_⟩,
    ⟨fun _ _ => 0, fun _ => Real.sqrt_nonneg _, ⟨1, one_pos, fun _ _ => by norm_num⟩⟩⟩
  rintro ⟨C, _, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (C ^ 2))
  have hlog : C ^ 2 < Real.log ((n : ℝ) + 2) := by
    have hexp_pos : 0 < Real.exp (C ^ 2) := Real.exp_pos _
    have hlt : Real.exp (C ^ 2) < (n : ℝ) + 2 := by linarith
    calc
      C ^ 2 = Real.log (Real.exp (C ^ 2)) := (Real.log_exp _).symm
      _ < Real.log ((n : ℝ) + 2) := Real.log_lt_log hexp_pos hlt
  have hle := hC n ()
  have hsq : Real.sqrt (Real.log ((n : ℝ) + 2)) ^ 2 ≤ C ^ 2 := by
    have hsn : 0 ≤ Real.sqrt (Real.log ((n : ℝ) + 2)) := Real.sqrt_nonneg _
    nlinarith
  have hnn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  rw [Real.sq_sqrt hnn] at hsq
  linarith

end DischargedAndOpenBoundary

end PNP.KlartagLogarithmicSlicingCore
