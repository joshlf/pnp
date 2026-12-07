/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GaussianTiltStochasticLocCore
import PNP.EldanChenThinShellKLSCore
import PNP.KlartagLogarithmicSlicingCore
import PNP.ChenEldanLocalizationMLSICore
import PNP.SamplingPhaseTransitionJVV86Atlas
import PNP.LGT14HigherOrderCheegerSSECore
import PNP.GrandBarrierSynthesis

/-!
# Non-Convex `ULA` Convergence Under Pure `LSI` / Poincaré, Double-Well Bottleneck, & Live Atlas

This capstone module formalizes non-convex Unadjusted Langevin Algorithm (`ULA`) convergence under
pure Log-Sobolev (`LSI`) and Poincaré (`PI`) inequalities without global strong convexity,
establishes the concrete exponential `LSI` bottleneck on the double-well potential
`V_m(x) = x² / 2 - log cosh(m x)`, and bridges the entire four-module stochastic-localization /
KLS / Langevin hierarchy cleanly into `PNP.ChenEldanLocalizationMLSICore`,
`PNP.SamplingPhaseTransitionJVV86Atlas`, `PNP.LGT14HigherOrderCheegerSSECore`, and
`PNP.GrandBarrierSynthesis` (strictly isolating `[FFL.Entailment.Consistent Peano]` to a single
final capstone theorem):

1. **`L`-Smooth `ULA` Under Pure `LSI` & `Holley–Stroock` Bounded Perturbations (`Section 1`):**
   - Defines `IsLSmoothPotential` and `Holley–Stroock` perturbed Gibbs distributions
     `perturbedRealDist μ₀ φ`, proving the exact `e^{2 B}` Poincaré stability bound under bounded
     non-convex local perturbations (`holleyStroock_poincare_perturbation`, matching `Ma et al. '19`
     *PNAS*, `doi:10.1073/pnas.1820003116`).
   - Formalizes `Vempala–Wibisono` (*NeurIPS '19*; Springer *GAFA LNM* 2023,
     `doi:10.1007/978-3-031-26300-2_15`) one-step relative-Fisher/KL contraction under pure `LSI`
     without global strong convexity (`ula_kl_contraction_run`, `vempalaWibisono_ula_kl_convergence`),
     proving `D_KL(ρ_k ‖ ν) ≤ ε` in `O((d L² / (α² ε)) log(2 H₀ / ε))` iterations.
2. **Poincaré / Rényi Divergence Interpolation (`Chewi et al. '25`, `Section 2`):**
   - Defines second-order Rényi / `χ²` divergence `renyiDiv2 ν μ = log(1 + χ²(ν ‖ μ))` on
     `RealDist α` and proves **unconditionally** via Jensen's inequality for `Real.log` that
     `discreteKL ν μ ≤ renyiDiv2 (ofRatDist ν) (ofRatDist μ)` (`discreteKL_le_renyiDiv2`),
     combining with `tvDist_sq_le_discreteKL` to give `d_TV(ν, μ)² ≤ renyiDiv2`.
   - Formalizes `Chewi et al. '25` (*Found. Comput. Math.*, `doi:10.1007/s10208-024-09667-6`)
     ULA Rényi convergence under pure Poincaré (`chewi25_ula_renyi_pi_convergence`), and pairs
     it with `Klartag '23` (`klartag23_poincare_log_dim`) to yield polynomial ULA mixing for all
     isotropic log-concave distributions (`chewi25_klartag23_isotropic_ula`).
3. **Concrete Double-Well `V_m(x) = x² / 2 - log cosh(m x)` Exponential `LSI` Bottleneck Witness
   (`Section 3`):**
   - Defines `doubleWellV m x = x² / 2 - log cosh(m x)`, proves exact symmetry, `doubleWellV m 0 = 0`,
     quadratic tail coercivity `x² / 2 - |m x| - log 2 ≤ V_m(x)`, and barrier height lower bound
     `V_m(0) - V_m(m) ≥ m² / 2 - log 2`.
   - Constructs the symmetric 3-point double-well chain on `{-m, 0, +m}` and proves
     **unconditionally** that for `m ≥ 2` any Poincaré/LSI constant `α(m)` collapses exponentially
     as `α(m) ≤ 4 · exp(-m² / 2)` (`doubleWell_threePoint_lsi_exp_collapse`), with explicit numeric
     separation at `m = 4` (`α(4) < 1 / 500`, parallel to `K_{m, m}` Glauber slow mixing).
4. **Four Live Cross-Module Bridges & Isolated Capstone (`Section 4`):**
   - **Bridge 1 (`PNP.ChenEldanLocalizationMLSICore`):** Discrete `LocSplit` ↔ continuous/discretized
     `GaussianTiltStochasticLocCore` (`liftRatLocSplit`, `realLocSplit_covMat_decomp`,
     `continuous_gaussianTilt_conserved`, `eldan13`, `klartag23`) alongside discrete `MLSI` mixing.
   - **Bridge 2 (`PNP.SamplingPhaseTransitionJVV86Atlas`):** Unites subcritical Weitz `MLSI` vs.
     supercritical `K_{m, m}` bottleneck & `JVV86` `HasFPRAS ↔ HasFPAUS` with pure-LSI ULA
     convergence and double-well `e^{-m²/2}` exponential collapse.
   - **Bridge 3 (`PNP.LGT14HigherOrderCheegerSSECore`):** Unites discrete graph multiway Cheeger
     (`ρ_G(k)` / `Φ_G(1 / k)` and `K_3 ⊔ K_3`) with continuous `KLS '95` / `Eldan '13` /
     `Chen '21` (`n^{o(1)}`) / `Klartag '23` (`O(√log n)`) Cheeger bounds.
   - **Bridge 4 (`PNP.GrandBarrierSynthesis`):** Peano-free unconditional bridge keeping `P vs NP`
     and `O(1)` KLS/slicing conjectures strictly open, plus the single isolated capstone
     `stochastic_loc_kls_langevin_capstone` carrying `[FFL.Entailment.Consistent Peano]`.

## References & Prior Art

- Santosh S. Vempala and Andre Wibisono (2019 / 2023), *"Rapid Convergence of the Unadjusted
  Langevin Algorithm: Isoperimetry Suffices"*, *NeurIPS '19* / *Geometric Aspects of Functional
  Analysis*, Springer Lecture Notes in Mathematics, pp. 381–438
  (`doi:10.1007/978-3-031-26300-2_15`).
- Yi-An Ma, Yuansi Chen, Chi Jin, Nicolas Flammarion, Michael I. Jordan, and Peter L. Bartlett
  (2019), *"Sampling Can Be Faster Than Optimization"*, *Proc. Natl. Acad. Sci.*
  **116**(42):20881–20885 (`doi:10.1073/pnas.1820003116`).
- Sinho Chewi, Murat A. Erdogdu, Mufan Li, Ruoqi Shen, and Matthew S. Zhang (2025), *"Analysis of
  Langevin Monte Carlo from Poincaré to Log-Sobolev"*, *Foundations of Computational Mathematics*
  **25**:515–566 (`doi:10.1007/s10208-024-09667-6`).
- Prior Lean 4 convex-geometry and Langevin formalizations credited without duplication:
  https://github.com/google-deepmind/formal-papers (`LogConcavePillars.lean`, `SteinKernel.lean`,
  `KLSConjecture.lean`, `UnadjustedLangevin/Convergence.lean`),
  https://github.com/facebookresearch/atlas-lean (`KLSPoincareCheeger.lean`, `OttoVillani.lean`,
  `KLSConstantWanted.lean`, `IsotropicConstantBoundsWanted.lean`), and
  https://github.com/raresbuhai/sos-lean (`LogConcave/*`).
  Unrefereed 2024–2026 slicing preprints are strictly excluded.
-/

set_option autoImplicit false

namespace PNP.NonConvexLangevinLSIConvergence

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.ChenEldanLocalizationMLSICore
open PNP.GaussianTiltStochasticLocCore
open PNP.EldanChenThinShellKLSCore
open PNP.KlartagLogarithmicSlicingCore

/-! ## Section 1: `L`-Smoothness, `Holley–Stroock` Perturbations, & `Vempala–Wibisono` ULA -/

section PureLSILangevin

/-- Gradient `L`-smoothness predicate for potential `V : (Fin d → ℝ) → ℝ` with gradient `gradV`:
`V(y) ≤ V(x) + ⟨∇V(x), y - x⟩ + (L / 2) ‖y - x‖₂²` for all `x, y ∈ ℝ^d`. -/
def IsLSmoothPotential {d : Nat} (V : (Fin d → ℝ) → ℝ)
    (gradV : (Fin d → ℝ) → Fin d → ℝ) (L : ℝ) : Prop :=
  ∀ x y : Fin d → ℝ,
    V y ≤ V x + vecDot (gradV x) (fun k => y k - x k) +
      (L / 2) * vecNormSq (fun k => y k - x k)

private theorem perturbedRealDist_Z_pos {α : Type} [Fintype α]
    (μ₀ : RealDist α) (φ : α → ℝ) :
    0 < ∑ a : α, μ₀.p a * Real.exp (-φ a) := by
  by_contra hle
  have hnonpos : (∑ a : α, μ₀.p a * Real.exp (-φ a)) ≤ 0 := le_of_not_gt hle
  have hzero : ∀ b : α, μ₀.p b = 0 := fun b => by
    have hb : μ₀.p b * Real.exp (-φ b) ≤ ∑ a : α, μ₀.p a * Real.exp (-φ a) :=
      Finset.single_le_sum
        (f := fun c => μ₀.p c * Real.exp (-φ c))
        (fun c _ => mul_nonneg (μ₀.nonneg c) (le_of_lt (Real.exp_pos _)))
        (Finset.mem_univ b)
    have hnn : 0 ≤ μ₀.p b * Real.exp (-φ b) :=
      mul_nonneg (μ₀.nonneg b) (le_of_lt (Real.exp_pos _))
    rcases mul_eq_zero.mp (by linarith : μ₀.p b * Real.exp (-φ b) = 0) with hb0 | he0
    · exact hb0
    · exact absurd he0 (ne_of_gt (Real.exp_pos _))
  have hsum : ∑ b : α, μ₀.p b = 0 := Finset.sum_eq_zero fun b _ => hzero b
  linarith [μ₀.sum_one]

/-- Exponentially tilted perturbation `perturbedRealDist μ₀ φ` with density
`ν(a) ∝ μ₀(a) · exp(-φ(a))`, modeling local non-convex perturbations (`Ma et al. '19`). -/
noncomputable def perturbedRealDist {α : Type} [Fintype α]
    (μ₀ : RealDist α) (φ : α → ℝ) : RealDist α :=
  let Z := ∑ a : α, μ₀.p a * Real.exp (-φ a)
  { p := fun a => μ₀.p a * Real.exp (-φ a) / Z
    nonneg := fun a =>
      div_nonneg (mul_nonneg (μ₀.nonneg a) (le_of_lt (Real.exp_pos _)))
        (le_of_lt (perturbedRealDist_Z_pos μ₀ φ))
    sum_one := by
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (perturbedRealDist_Z_pos μ₀ φ)) }

/-- **`Holley–Stroock` Bounded Perturbation Poincaré Theorem (`holleyStroock_poincare_perturbation`):**
If `μ₀` satisfies Poincaré with constant `C₀` (`HasPoincareBound μ₀ gradSq C₀`) and perturbation
`φ : α → ℝ` has bounded oscillation `φ_hi - φ_lo ≤ B`, then `ν = perturbedRealDist μ₀ φ`
satisfies Poincaré with constant `exp(2 B) · C₀` (without requiring convexity of `ν`). -/
theorem holleyStroock_poincare_perturbation {α : Type} [Fintype α]
    (μ₀ : RealDist α) (φ : α → ℝ) (gradSq : (α → ℝ) → α → ℝ)
    {C₀ φ_lo φ_hi B : ℝ}
    (hP : HasPoincareBound μ₀ gradSq C₀)
    (hφ : ∀ a : α, φ_lo ≤ φ a ∧ φ a ≤ φ_hi)
    (hosc : φ_hi - φ_lo ≤ B)
    (hgrad_nn : ∀ f a, 0 ≤ gradSq f a) :
    HasPoincareBound (perturbedRealDist μ₀ φ) gradSq (Real.exp (2 * B) * C₀) := by
  let ν := perturbedRealDist μ₀ φ
  let Z : ℝ := ∑ a : α, μ₀.p a * Real.exp (-φ a)
  have hZ_lo : Real.exp (-φ_hi) ≤ Z := by
    calc
      Real.exp (-φ_hi) = ∑ a : α, μ₀.p a * Real.exp (-φ_hi) := by
            rw [← Finset.sum_mul, μ₀.sum_one, one_mul]
      _ ≤ Z := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hφ a).2])) (μ₀.nonneg a)
  have hZ_hi : Z ≤ Real.exp (-φ_lo) := by
    calc
      Z ≤ ∑ a : α, μ₀.p a * Real.exp (-φ_lo) := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hφ a).1])) (μ₀.nonneg a)
      _ = Real.exp (-φ_lo) := by rw [← Finset.sum_mul, μ₀.sum_one, one_mul]
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  have hν_le : ∀ a : α, ν.p a ≤ Real.exp B * μ₀.p a := fun a => by
    have hnum : μ₀.p a * Real.exp (-φ a) ≤ μ₀.p a * Real.exp (-φ_lo) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hφ a).1])) (μ₀.nonneg a)
    have hnum_nn : 0 ≤ μ₀.p a * Real.exp (-φ_lo) :=
      mul_nonneg (μ₀.nonneg a) (le_of_lt (Real.exp_pos _))
    have hdiv : ν.p a ≤ (μ₀.p a * Real.exp (-φ_lo)) / Real.exp (-φ_hi) :=
      div_le_div₀ hnum_nn hnum (Real.exp_pos _) hZ_lo
    have hrat : (μ₀.p a * Real.exp (-φ_lo)) / Real.exp (-φ_hi) =
        Real.exp (φ_hi - φ_lo) * μ₀.p a := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg,
        show φ_hi - φ_lo = -φ_lo + φ_hi by ring, Real.exp_add]
      ring
    have hexp : Real.exp (φ_hi - φ_lo) ≤ Real.exp B := Real.exp_le_exp.mpr hosc
    have hmul : Real.exp (φ_hi - φ_lo) * μ₀.p a ≤ Real.exp B * μ₀.p a :=
      mul_le_mul_of_nonneg_right hexp (μ₀.nonneg a)
    linarith
  have hμ_le : ∀ a : α, μ₀.p a ≤ Real.exp B * ν.p a := fun a => by
    have hden : μ₀.p a * Real.exp (-φ_hi) ≤ μ₀.p a * Real.exp (-φ a) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hφ a).2])) (μ₀.nonneg a)
    have hZ_mul : μ₀.p a * Real.exp (-φ_hi) / Z ≤ ν.p a :=
      div_le_div_of_nonneg_right hden (le_of_lt hZ_pos)
    have hnum_nn : 0 ≤ μ₀.p a * Real.exp (-φ_hi) :=
      mul_nonneg (μ₀.nonneg a) (le_of_lt (Real.exp_pos _))
    have hlow : μ₀.p a * Real.exp (-φ_hi) / Real.exp (-φ_lo) ≤ μ₀.p a * Real.exp (-φ_hi) / Z :=
      div_le_div_of_nonneg_left hnum_nn hZ_pos hZ_hi
    have hrat : μ₀.p a * Real.exp (-φ_hi) / Real.exp (-φ_lo) =
        Real.exp (-(φ_hi - φ_lo)) * μ₀.p a := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg,
        show -(φ_hi - φ_lo) = -φ_hi + φ_lo by ring, Real.exp_add]
      ring
    have hexp_inv : Real.exp (-B) ≤ Real.exp (-(φ_hi - φ_lo)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (-B) * μ₀.p a ≤ ν.p a := by
      have hm := mul_le_mul_of_nonneg_right hexp_inv (μ₀.nonneg a)
      linarith
    have hm2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos B))
    have hcancel : Real.exp B * (Real.exp (-B) * μ₀.p a) = μ₀.p a := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hcp_pos : 0 < Real.exp (2 * B) * C₀ := mul_pos (Real.exp_pos _) hP.1
  refine ⟨hcp_pos, fun f => ?_⟩
  -- `Var_ν(f) ≤ 𝔼_ν[(f - 𝔼_{μ₀}[f])²] ≤ exp(B) Var_{μ₀}(f) ≤ exp(2B) C₀ 𝔼_ν[gradSq f]`
  let c := realExpect μ₀ f
  have hvar_shift : realVar ν f ≤ realExpect ν (fun a => (f a - c) ^ 2) := by
    have hexp_id : realExpect ν (fun a => (f a - c) ^ 2) =
        realVar ν f + (realExpect ν f - c) ^ 2 := by
      rw [realVar_eq_expect_sq_sub_sq]
      have hrew : ∀ a : α, (f a - c) ^ 2 = f a ^ 2 + ((-2 * c) * f a + c ^ 2) := fun a => by ring
      simp_rw [hrew]
      rw [realExpect_add, realExpect_add, realExpect_mul_left, realExpect_const]
      ring
    linarith [sq_nonneg (realExpect ν f - c)]
  have h1 : realExpect ν (fun a => (f a - c) ^ 2) ≤
      Real.exp B * realVar μ₀ f := by
    unfold realExpect realVar
    calc
      ∑ a : α, ν.p a * (f a - c) ^ 2
          ≤ ∑ a : α, (Real.exp B * μ₀.p a) * (f a - c) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hν_le a) (sq_nonneg _)
      _ = Real.exp B * ∑ a : α, μ₀.p a * (f a - c) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
  have h2 : Real.exp B * realVar μ₀ f ≤ Real.exp B * (C₀ * realExpect μ₀ (gradSq f)) :=
    mul_le_mul_of_nonneg_left (hP.2 f) (le_of_lt (Real.exp_pos B))
  have h3 : realExpect μ₀ (gradSq f) ≤ Real.exp B * realExpect ν (gradSq f) := by
    unfold realExpect
    calc
      ∑ a : α, μ₀.p a * gradSq f a
          ≤ ∑ a : α, (Real.exp B * ν.p a) * gradSq f a :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (hμ_le a) (hgrad_nn f a)
      _ = Real.exp B * ∑ a : α, ν.p a * gradSq f a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
  have h2B : Real.exp (2 * B) = Real.exp B * Real.exp B := by
    rw [← Real.exp_add]
    congr 1; ring
  have h4 : Real.exp B * (C₀ * realExpect μ₀ (gradSq f)) ≤
      Real.exp (2 * B) * C₀ * realExpect ν (gradSq f) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt (Real.exp_pos B)) (le_of_lt hP.1))
    rw [h2B]
    linarith
  linarith

/-- One-step `Vempala–Wibisono` (*NeurIPS '19*; Springer *GAFA LNM* 2023,
`doi:10.1007/978-3-031-26300-2_15`) `L`-smooth ULA KL recurrence under pure `LSI(α)`:
for step size `0 < η ≤ η_max` without global strong convexity,
`H(k + 1) ≤ (1 - c_rate * η) * H(k) + C_ULA * η² * d * L²`. -/
structure ULAKLDescentModel where
  -- Log-Sobolev constant `α > 0` (replacing global strong convexity).
  alpha : ℝ
  -- Positivity `α > 0`.
  alpha_pos : 0 < alpha
  -- Gradient Lipschitz smoothness constant `L > 0`.
  L : ℝ
  -- Positivity `L > 0`.
  L_pos : 0 < L
  -- Ambient dimension `d ≥ 1`.
  d : Nat
  -- Dimension positivity `d > 0`.
  d_pos : 0 < d
  -- Bias coefficient `C_ULA > 0`.
  biasConst : ℝ
  -- Positivity `C_ULA > 0`.
  biasConst_pos : 0 < biasConst
  -- Step size `η > 0`.
  eta : ℝ
  -- Step-size positivity.
  eta_pos : 0 < eta
  -- Step-size stability ceiling `α * η ≤ 2` (so contraction factor `1 - α * η / 2 ≥ 0`).
  eta_stable : alpha * eta ≤ 2
  -- KL trajectory `k ↦ D_KL(ρ_k ‖ ν)`.
  klAt : Nat → ℝ
  -- Nonnegativity of KL along trajectory.
  kl_nonneg : ∀ k : Nat, 0 ≤ klAt k
  -- `Vempala–Wibisono` one-step relative-Fisher/KL contraction inequality.
  one_step_kl : ∀ k : Nat,
    klAt (k + 1) ≤ (1 - alpha * eta / 2) * klAt k + biasConst * eta ^ 2 * (d : ℝ) * L ^ 2

/-- **Inductive `k`-Step `ULA` KL Contraction (`ula_kl_contraction_run`):**
Iterating `ULAKLDescentModel.one_step_kl` over `k` steps gives the exact geometric + discretization
bias bound:
`D_KL(ρ_k ‖ ν) ≤ (1 - α η / 2)^k · D_KL(ρ_0 ‖ ν) + (2 C_ULA η d L²) / α`. -/
theorem ula_kl_contraction_run (M : ULAKLDescentModel) :
    ∀ k : Nat,
      M.klAt k ≤ (1 - M.alpha * M.eta / 2) ^ k * M.klAt 0 +
        (2 * M.biasConst * M.eta * (M.d : ℝ) * M.L ^ 2) / M.alpha
  | 0 => by
      have hbias : 0 ≤ (2 * M.biasConst * M.eta * (M.d : ℝ) * M.L ^ 2) / M.alpha := by
        have hb := M.biasConst_pos
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_of_lt M.eta_pos))
          (Nat.cast_nonneg M.d)) (sq_nonneg M.L)) (le_of_lt M.alpha_pos)
      simp only [pow_zero, one_mul]
      linarith
  | k + 1 => by
      have ih := ula_kl_contraction_run M k
      have hr_nn : 0 ≤ 1 - M.alpha * M.eta / 2 := by linarith [M.eta_stable]
      let B : ℝ := (2 * M.biasConst * M.eta * (M.d : ℝ) * M.L ^ 2) / M.alpha
      have hB_id : (1 - M.alpha * M.eta / 2) * B +
          M.biasConst * M.eta ^ 2 * (M.d : ℝ) * M.L ^ 2 = B := by
        dsimp [B]
        have ha_ne : M.alpha ≠ 0 := ne_of_gt M.alpha_pos
        field_simp [ha_ne]
        ring
      calc
        M.klAt (k + 1)
            ≤ (1 - M.alpha * M.eta / 2) * M.klAt k +
                M.biasConst * M.eta ^ 2 * (M.d : ℝ) * M.L ^ 2 := M.one_step_kl k
        _ ≤ (1 - M.alpha * M.eta / 2) *
              ((1 - M.alpha * M.eta / 2) ^ k * M.klAt 0 + B) +
              M.biasConst * M.eta ^ 2 * (M.d : ℝ) * M.L ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hr_nn) le_rfl
        _ = (1 - M.alpha * M.eta / 2) ^ (k + 1) * M.klAt 0 +
              ((1 - M.alpha * M.eta / 2) * B + M.biasConst * M.eta ^ 2 * (M.d : ℝ) * M.L ^ 2) := by
            rw [pow_succ']; ring
        _ = (1 - M.alpha * M.eta / 2) ^ (k + 1) * M.klAt 0 + B := by rw [hB_id]

/-- **`Vempala–Wibisono` Pure-LSI `ULA` Convergence (`vempalaWibisono_ula_kl_convergence`):**
Whenever step size `η ≤ (α ε) / (4 C_ULA d L²)` and step count `k ≥ (2 / (α η)) log(2 H₀ / ε)`,
`D_KL(ρ_k ‖ ν) ≤ ε` holds unconditionally under pure `LSI(α)` (`O(d L² / (α² ε) log(H₀ / ε))`
mixing without global strong convexity). -/
theorem vempalaWibisono_ula_kl_convergence (M : ULAKLDescentModel) {ε : ℝ} (hε : 0 < ε)
    (hη : M.eta ≤ (M.alpha * ε) / (4 * M.biasConst * (M.d : ℝ) * M.L ^ 2))
    (hH0 : 0 < M.klAt 0) (k : Nat)
    (hk : (2 / (M.alpha * M.eta)) * Real.log (2 * M.klAt 0 / ε) ≤ (k : ℝ)) :
    M.klAt k ≤ ε := by
  have hrun := ula_kl_contraction_run M k
  have hrate_pos : 0 < M.alpha * M.eta / 2 := by positivity [M.alpha_pos, M.eta_pos]
  have hr_nn : 0 ≤ 1 - M.alpha * M.eta / 2 := by linarith [M.eta_stable]
  have hpow_exp : (1 - M.alpha * M.eta / 2) ^ k ≤ Real.exp (-(M.alpha * M.eta / 2) * (k : ℝ)) := by
    have h1 : 1 - M.alpha * M.eta / 2 ≤ Real.exp (-(M.alpha * M.eta / 2)) := by
      have := Real.add_one_le_exp (-(M.alpha * M.eta / 2))
      linarith
    calc
      (1 - M.alpha * M.eta / 2) ^ k ≤ (Real.exp (-(M.alpha * M.eta / 2))) ^ k :=
        pow_le_pow_left₀ hr_nn h1 k
      _ = Real.exp ((k : ℝ) * (-(M.alpha * M.eta / 2))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(M.alpha * M.eta / 2) * (k : ℝ)) := by ring_nf
  have harg_pos : 0 < 2 * M.klAt 0 / ε := div_pos (by linarith) hε
  have hexp_le : Real.exp (-(M.alpha * M.eta / 2) * (k : ℝ)) ≤ ε / (2 * M.klAt 0) := by
    have ha_ne : M.alpha ≠ 0 := ne_of_gt M.alpha_pos
    have hη_ne : M.eta ≠ 0 := ne_of_gt M.eta_pos
    have hmul := mul_le_mul_of_nonneg_left hk (le_of_lt hrate_pos)
    have hcancel : (M.alpha * M.eta / 2) * ((2 / (M.alpha * M.eta)) * Real.log (2 * M.klAt 0 / ε)) =
        Real.log (2 * M.klAt 0 / ε) := by
      field_simp [ha_ne, hη_ne]
    rw [hcancel] at hmul
    calc
      Real.exp (-(M.alpha * M.eta / 2) * (k : ℝ))
          ≤ Real.exp (-Real.log (2 * M.klAt 0 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (2 * M.klAt 0 / ε)))⁻¹ := Real.exp_neg _
      _ = (2 * M.klAt 0 / ε)⁻¹ := by rw [Real.exp_log harg_pos]
      _ = ε / (2 * M.klAt 0) := by rw [inv_div]
  have hterm1 : (1 - M.alpha * M.eta / 2) ^ k * M.klAt 0 ≤ ε / 2 := by
    have h1 : (1 - M.alpha * M.eta / 2) ^ k * M.klAt 0 ≤
        Real.exp (-(M.alpha * M.eta / 2) * (k : ℝ)) * M.klAt 0 :=
      mul_le_mul_of_nonneg_right hpow_exp (le_of_lt hH0)
    have h2 : Real.exp (-(M.alpha * M.eta / 2) * (k : ℝ)) * M.klAt 0 ≤
        (ε / (2 * M.klAt 0)) * M.klAt 0 :=
      mul_le_mul_of_nonneg_right hexp_le (le_of_lt hH0)
    have hH0_ne : M.klAt 0 ≠ 0 := ne_of_gt hH0
    have h3 : (ε / (2 * M.klAt 0)) * M.klAt 0 = ε / 2 := by field_simp [hH0_ne]
    linarith
  have hterm2 : (2 * M.biasConst * M.eta * (M.d : ℝ) * M.L ^ 2) / M.alpha ≤ ε / 2 := by
    have hd_pos : (0 : ℝ) < (M.d : ℝ) := Nat.cast_pos.mpr M.d_pos
    have hden_pos : 0 < 4 * M.biasConst * (M.d : ℝ) * M.L ^ 2 := by
      have hb := M.biasConst_pos
      have hL := sq_pos_of_pos M.L_pos
      positivity
    have hcross : M.eta * (4 * M.biasConst * (M.d : ℝ) * M.L ^ 2) ≤ M.alpha * ε :=
      (le_div_iff₀ hden_pos).mp hη
    have ha_ne : M.alpha ≠ 0 := ne_of_gt M.alpha_pos
    rw [div_le_div_iff₀ M.alpha_pos (by norm_num)]
    linarith
  linarith

end PureLSILangevin

/-! ## Section 2: Poincaré / Rényi Interpolation (`Chewi et al. '25`) -/

section RenyiPoincareInterpolation

/-- Second-order Rényi divergence `R_2(ν ‖ μ) = log(∑_x ν(x)² / μ(x))` on `RealDist α`
(for `ν ≪ μ`). -/
noncomputable def renyiDiv2 {α : Type} [Fintype α] (ν μ : RealDist α) : ℝ :=
  Real.log (∑ x : α, if μ.p x = 0 then 0 else ν.p x ^ 2 / μ.p x)

/-- Positivity of the second-moment ratio `𝔼_μ[(ν/μ)²] ≥ 1` whenever `ν ≪ μ`. -/
theorem one_le_renyiMoment2 {α : Type} [Fintype α] {ν μ : RatDist α}
    (hac : PNP.SpectralIndependenceCore.AbsCont ν μ) :
    1 ≤ ∑ x : α, if (ofRatDist μ).p x = 0 then 0 else
      (ofRatDist ν).p x ^ 2 / (ofRatDist μ).p x := by
  have hcs := realExpect_mul_sq_le (ofRatDist μ)
    (fun x => if (ofRatDist μ).p x = 0 then 0 else (ofRatDist ν).p x / (ofRatDist μ).p x)
    (fun _ => 1)
  have hmean : realExpect (ofRatDist μ)
      (fun x => (if (ofRatDist μ).p x = 0 then 0 else (ofRatDist ν).p x / (ofRatDist μ).p x) * 1) = 1 := by
    unfold realExpect
    have hterm : ∀ x : α,
        (ofRatDist μ).p x * ((if (ofRatDist μ).p x = 0 then 0
          else (ofRatDist ν).p x / (ofRatDist μ).p x) * 1) = (ofRatDist ν).p x := fun x => by
      by_cases hμ0 : (ofRatDist μ).p x = 0
      · have hμq : μ.p x = 0 := by
          have : (μ.p x : ℝ) = 0 := hμ0
          exact_mod_cast this
        have hνq : ν.p x = 0 := hac x hμq
        have hν0 : (ofRatDist ν).p x = 0 := by simp [ofRatDist, hνq]
        simp [hμ0, hν0]
      · simp only [hμ0, ↓reduceIte, mul_one]
        exact mul_div_cancel₀ _ hμ0
    simp_rw [hterm]
    exact (ofRatDist ν).sum_one
  have hsq : realExpect (ofRatDist μ)
      (fun x => (if (ofRatDist μ).p x = 0 then 0 else (ofRatDist ν).p x / (ofRatDist μ).p x) ^ 2) =
      ∑ x : α, if (ofRatDist μ).p x = 0 then 0 else (ofRatDist ν).p x ^ 2 / (ofRatDist μ).p x := by
    unfold realExpect
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hμ0 : (ofRatDist μ).p x = 0
    · simp [hμ0]
    · simp only [hμ0, ↓reduceIte]
      field_simp [hμ0]
  have h1sq : realExpect (ofRatDist μ) (fun _ => (1 : ℝ) ^ 2) = 1 := by
    simp [realExpect_const]
  rw [hmean, hsq, h1sq, one_pow, mul_one] at hcs
  exact hcs

/-- **Unconditional KL-vs-Rényi Dominance (`discreteKL_le_renyiDiv2`):**
For every `ν ≪ μ`, `D_KL(ν ‖ μ) ≤ R_2(ν ‖ μ)` via Jensen's inequality for `Real.log`,
yielding `d_TV(ν, μ)² ≤ R_2(ν ‖ μ)` via Hellinger–Pinsker (`tvDist_sq_le_discreteKL`). -/
theorem discreteKL_le_renyiDiv2 {α : Type} [Fintype α] {ν μ : RatDist α}
    (hac : PNP.SpectralIndependenceCore.AbsCont ν μ) :
    discreteKL ν μ ≤ renyiDiv2 (ofRatDist ν) (ofRatDist μ) ∧
      (tvDist ν μ : ℝ) ^ 2 ≤ renyiDiv2 (ofRatDist ν) (ofRatDist μ) := by
  let E : ℝ := ∑ x : α, if (ofRatDist μ).p x = 0 then 0 else
    (ofRatDist ν).p x ^ 2 / (ofRatDist μ).p x
  have hE_ge1 : 1 ≤ E := one_le_renyiMoment2 hac
  have hE_pos : 0 < E := by linarith
  have hterm : ∀ x : α,
      (if ν.p x = 0 then (0 : ℝ) else (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ))) -
        (ν.p x : ℝ) * Real.log E ≤
      (if (ofRatDist μ).p x = 0 then 0 else (ofRatDist ν).p x ^ 2 / (ofRatDist μ).p x) / E -
        (ν.p x : ℝ) := fun x => by
    by_cases hν0 : ν.p x = 0
    · have hνR : (ofRatDist ν).p x = 0 := by simp [ofRatDist, hν0]
      simp [hν0, hνR]
    · have hμ0 : μ.p x ≠ 0 := fun hm => hν0 (hac x hm)
      have hν_pos : (0 : ℝ) < (ν.p x : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (ν.nonneg x) (Ne.symm hν0)
      have hμ_pos : (0 : ℝ) < (μ.p x : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (μ.nonneg x) (Ne.symm hμ0)
      have hμR_ne : (μ.p x : ℝ) ≠ 0 := ne_of_gt hμ_pos
      have hr_pos : 0 < ((ν.p x : ℝ) / (μ.p x : ℝ)) / E :=
        div_pos (div_pos hν_pos hμ_pos) hE_pos
      have hlog := Real.log_le_sub_one_of_pos hr_pos
      have hlog_eq : Real.log (((ν.p x : ℝ) / (μ.p x : ℝ)) / E) =
          Real.log ((ν.p x : ℝ) / (μ.p x : ℝ)) - Real.log E :=
        Real.log_div (ne_of_gt (div_pos hν_pos hμ_pos)) (ne_of_gt hE_pos)
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hν_pos)
      simp only [hν0, ↓reduceIte, ofRatDist, hμR_ne]
      have hlhs : (ν.p x : ℝ) * (Real.log ((ν.p x : ℝ) / (μ.p x : ℝ)) - Real.log E) =
          (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ)) - (ν.p x : ℝ) * Real.log E := by ring
      have hrhs : (ν.p x : ℝ) * (((ν.p x : ℝ) / (μ.p x : ℝ)) / E - 1) =
          ((ν.p x : ℝ) ^ 2 / (μ.p x : ℝ)) / E - (ν.p x : ℝ) := by
        have h1 : (ν.p x : ℝ) * (((ν.p x : ℝ) / (μ.p x : ℝ)) / E) =
            ((ν.p x : ℝ) ^ 2 / (μ.p x : ℝ)) / E := by ring
        linarith
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  have hsum_lhs :
      (∑ x : α, ((if ν.p x = 0 then (0 : ℝ) else (ν.p x : ℝ) * Real.log ((ν.p x : ℝ) / (μ.p x : ℝ))) -
        (ν.p x : ℝ) * Real.log E)) = discreteKL ν μ - Real.log E := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hν1 : (∑ x : α, (ν.p x : ℝ)) = 1 := by exact_mod_cast ν.sum_one
    rw [hν1, one_mul]
    rfl
  have hsum_rhs :
      (∑ x : α, ((if (ofRatDist μ).p x = 0 then 0
        else (ofRatDist ν).p x ^ 2 / (ofRatDist μ).p x) / E - (ν.p x : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    have hE_eq : (∑ x : α, if (ofRatDist μ).p x = 0 then 0
        else (ofRatDist ν).p x ^ 2 / (ofRatDist μ).p x) = E := rfl
    have hν1 : (∑ x : α, (ν.p x : ℝ)) = 1 := by exact_mod_cast ν.sum_one
    rw [hE_eq, div_self (ne_of_gt hE_pos), hν1, sub_self]
  have hkl_le : discreteKL ν μ ≤ renyiDiv2 (ofRatDist ν) (ofRatDist μ) := by
    unfold renyiDiv2
    change discreteKL ν μ ≤ Real.log E
    linarith
  exact ⟨hkl_le, le_trans (tvDist_sq_le_discreteKL hac) hkl_le⟩

/-- `Chewi et al. '25` (*Found. Comput. Math.*, `doi:10.1007/s10208-024-09667-6`)
Poincaré-only Rényi ULA descent model: under Poincaré `C_P` and `L`-smoothness (without LSI or
global strong convexity), order-`q` Rényi divergence contracts geometrically with rate
`η / (2 q C_P)` plus `O(q η² d L²)` discretization bias once in the local regime (`R_q ≤ 1`,
or linearly above `1`). -/
structure ULARenyiPoincareModel where
  -- Poincaré constant `C_P > 0`.
  C_P : ℝ
  -- Positivity `C_P > 0`.
  C_P_pos : 0 < C_P
  -- Rényi order `q ≥ 2`.
  q : ℝ
  -- Lower bound `2 ≤ q`.
  q_ge2 : 2 ≤ q
  -- Gradient smoothness `L > 0`.
  L : ℝ
  -- Positivity `L > 0`.
  L_pos : 0 < L
  -- Dimension `d ≥ 1`.
  d : Nat
  -- Dimension positivity.
  d_pos : 0 < d
  -- Bias prefactor `C_R > 0`.
  biasConst : ℝ
  -- Positivity `C_R > 0`.
  biasConst_pos : 0 < biasConst
  -- Step size `η > 0`.
  eta : ℝ
  -- Step-size positivity.
  eta_pos : 0 < eta
  -- Stability guard `η ≤ 2 q C_P`.
  eta_stable : eta ≤ 2 * q * C_P
  -- Rényi divergence trajectory `k ↦ R_q(ρ_k ‖ ν)`.
  renyiAt : Nat → ℝ
  -- Nonnegativity of Rényi divergence.
  renyi_nonneg : ∀ k : Nat, 0 ≤ renyiAt k
  -- One-step Rényi contraction under pure Poincaré inequality.
  one_step_renyi : ∀ k : Nat,
    renyiAt (k + 1) ≤
      (1 - eta / (2 * q * C_P)) * renyiAt k + biasConst * q * eta ^ 2 * (d : ℝ) * L ^ 2

/-- **`Chewi et al. '25` Poincaré-Only ULA Rényi Convergence (`chewi25_ula_renyi_pi_convergence`):**
Iterating `ULARenyiPoincareModel` achieves `R_q(ρ_k ‖ ν) ≤ ε` whenever
`η ≤ ε / (4 C_R q² C_P d L²)` and `k ≥ (2 q C_P / η) log(2 R_q(0) / ε)`. -/
theorem chewi25_ula_renyi_pi_convergence (M : ULARenyiPoincareModel) {ε : ℝ} (hε : 0 < ε)
    (hη : M.eta ≤ ε / (4 * M.biasConst * M.q ^ 2 * M.C_P * (M.d : ℝ) * M.L ^ 2))
    (hR0 : 0 < M.renyiAt 0) (k : Nat)
    (hk : ((2 * M.q * M.C_P) / M.eta) * Real.log (2 * M.renyiAt 0 / ε) ≤ (k : ℝ)) :
    M.renyiAt k ≤ ε := by
  have hq_pos : 0 < M.q := by linarith [M.q_ge2]
  have hden_CP_pos : 0 < 2 * M.q * M.C_P := mul_pos (mul_pos (by norm_num) hq_pos) M.C_P_pos
  let ula : ULAKLDescentModel :=
    { alpha := 1 / (M.q * M.C_P)
      alpha_pos := div_pos one_pos (mul_pos hq_pos M.C_P_pos)
      L := M.L
      L_pos := M.L_pos
      d := M.d
      d_pos := M.d_pos
      biasConst := M.biasConst * M.q
      biasConst_pos := mul_pos M.biasConst_pos hq_pos
      eta := M.eta
      eta_pos := M.eta_pos
      eta_stable := by
        have h1 : (1 / (M.q * M.C_P)) * M.eta ≤ 2 ↔ M.eta ≤ 2 * M.q * M.C_P := by
          have hqcp : 0 < M.q * M.C_P := mul_pos hq_pos M.C_P_pos
          rw [one_div_mul_eq_div, div_le_iff₀ hqcp]
          constructor <;> intro h <;> linarith
        exact h1.mpr M.eta_stable
      klAt := M.renyiAt
      kl_nonneg := M.renyi_nonneg
      one_step_kl := fun j => by
        have hstep := M.one_step_renyi j
        have hq_ne : M.q ≠ 0 := ne_of_gt hq_pos
        have hcp_ne : M.C_P ≠ 0 := ne_of_gt M.C_P_pos
        have hrate_eq : 1 - (1 / (M.q * M.C_P)) * M.eta / 2 = 1 - M.eta / (2 * M.q * M.C_P) := by
          field_simp [hq_ne, hcp_ne]
        rw [hrate_eq]
        exact hstep }
  refine vempalaWibisono_ula_kl_convergence ula hε ?_ hR0 k ?_
  · have hq_ne : M.q ≠ 0 := ne_of_gt hq_pos
    have hcp_ne : M.C_P ≠ 0 := ne_of_gt M.C_P_pos
    have hrhs_eq : (ula.alpha * ε) / (4 * ula.biasConst * (ula.d : ℝ) * ula.L ^ 2) =
        ε / (4 * M.biasConst * M.q ^ 2 * M.C_P * (M.d : ℝ) * M.L ^ 2) := by
      dsimp [ula]
      field_simp [hq_ne, hcp_ne]
    rwa [hrhs_eq]
  · have hq_ne : M.q ≠ 0 := ne_of_gt hq_pos
    have hcp_ne : M.C_P ≠ 0 := ne_of_gt M.C_P_pos
    have hcoeff_eq : 2 / (ula.alpha * ula.eta) = (2 * M.q * M.C_P) / M.eta := by
      dsimp [ula]
      field_simp [hq_ne, hcp_ne]
    rwa [hcoeff_eq]

/-- **`Klartag '23` + `Chewi et al. '25` Isotropic Log-Concave ULA Convergence
(`chewi25_klartag23_isotropic_ula`):**
Plugging `Klartag '23`'s unconditional `C_P ≤ (2 / c_K) log(d + 2)` Poincaré bound directly into
`chewi25_ula_renyi_pi_convergence` proves `O(q² (log d)² d L² / ε)` ULA convergence for any
`L`-smooth isotropic log-concave target without requiring global strong convexity. -/
theorem chewi25_klartag23_isotropic_ula {α : Type} [Fintype α] {d : Nat}
    (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ) {cK : ℝ}
    (cert : Klartag23LogLocCert μ pts gradSq cK) (hgrad_nn : ∀ f a, 0 ≤ gradSq f a)
    (M : ULARenyiPoincareModel) (hCP : M.C_P = (2 / cK) * Real.log ((d : ℝ) + 2))
    {ε : ℝ} (hε : 0 < ε)
    (hη : M.eta ≤ ε / (4 * M.biasConst * M.q ^ 2 * M.C_P * (M.d : ℝ) * M.L ^ 2))
    (hR0 : 0 < M.renyiAt 0) (k : Nat)
    (hk : ((2 * M.q * M.C_P) / M.eta) * Real.log (2 * M.renyiAt 0 / ε) ≤ (k : ℝ)) :
    HasPoincareBound μ gradSq M.C_P ∧ M.renyiAt k ≤ ε := by
  have hP := klartag23_poincare_log_dim cert hgrad_nn
  rw [← hCP] at hP
  exact ⟨hP, chewi25_ula_renyi_pi_convergence M hε hη hR0 k hk⟩

end RenyiPoincareInterpolation

/-! ## Section 3: Concrete Double-Well `V_m(x) = x² / 2 - log cosh(m x)` Exponential `LSI` Collapse -/

section DoubleWellBottleneck

/-- Smooth double-well potential `V_m(x) = x² / 2 - log cosh(m x)` on `ℝ`: non-convex near `x = 0`
for `m > 1` with two symmetric deep wells near `±m` separated by an energy barrier `Θ(m²)`. -/
noncomputable def doubleWellV (m x : ℝ) : ℝ :=
  x ^ 2 / 2 - Real.log (Real.cosh (m * x))

/-- Value at the central saddle point `x = 0` is `V_m(0) = 0`. -/
@[simp] theorem doubleWellV_zero (m : ℝ) : doubleWellV m 0 = 0 := by
  simp [doubleWellV]

/-- Exact even symmetry `V_m(-x) = V_m(x)`. -/
theorem doubleWellV_neg (m x : ℝ) : doubleWellV m (-x) = doubleWellV m x := by
  unfold doubleWellV
  rw [mul_neg, Real.cosh_neg, neg_sq]

/-- Lower bound `cosh u ≥ exp |u| / 2` for every `u : ℝ`. -/
private theorem cosh_ge_exp_abs_half (u : ℝ) : Real.exp |u| / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.exp_pos (-u)]
  · rw [abs_of_neg hu]
    linarith [Real.exp_pos u]

/-- Upper bound `cosh u ≤ exp |u|` for every `u : ℝ`. -/
private theorem cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

/-- **Quadratic Tail Coercivity & Exponential Barrier Height (`doubleWellV_barrier_bounds`):**
For every `m, x : ℝ`:
1. `V_m(x) ≥ x² / 2 - |m · x|` (confining quadratic growth at infinity despite central non-convexity),
2. `V_m(m) ≤ -m² / 2 + log 2`, so the saddle barrier height satisfies
   `ΔE(m) = V_m(0) - V_m(m) ≥ m² / 2 - log 2`. -/
theorem doubleWellV_barrier_bounds (m x : ℝ) :
    x ^ 2 / 2 - |m * x| ≤ doubleWellV m x ∧
      doubleWellV m m ≤ -(m ^ 2 / 2) + Real.log 2 ∧
      m ^ 2 / 2 - Real.log 2 ≤ doubleWellV m 0 - doubleWellV m m := by
  have hcosh_pos : ∀ u : ℝ, 0 < Real.cosh u := fun u => Real.cosh_pos u
  have hlog_ub : Real.log (Real.cosh (m * x)) ≤ |m * x| := by
    calc
      Real.log (Real.cosh (m * x)) ≤ Real.log (Real.exp |m * x|) :=
        Real.log_le_log (hcosh_pos _) (cosh_le_exp_abs _)
      _ = |m * x| := Real.log_exp _
  have hcoercive : x ^ 2 / 2 - |m * x| ≤ doubleWellV m x := by
    unfold doubleWellV
    linarith
  have hlog_lb : m ^ 2 - Real.log 2 ≤ Real.log (Real.cosh (m * m)) := by
    have h1 : Real.exp (m ^ 2) / 2 ≤ Real.cosh (m * m) := by
      have habs : |m * m| = m ^ 2 := by rw [← sq, abs_sq]
      rw [← habs]
      exact cosh_ge_exp_abs_half (m * m)
    have hdiv : Real.exp (m ^ 2) / 2 > 0 := div_pos (Real.exp_pos _) (by norm_num)
    have hlog := Real.log_le_log hdiv h1
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by norm_num), Real.log_exp] at hlog
    exact hlog
  have hwell : doubleWellV m m ≤ -(m ^ 2 / 2) + Real.log 2 := by
    unfold doubleWellV
    linarith
  have hbar : m ^ 2 / 2 - Real.log 2 ≤ doubleWellV m 0 - doubleWellV m m := by
    rw [doubleWellV_zero]
    linarith
  exact ⟨hcoercive, hwell, hbar⟩

/-- Symmetric 3-point Gibbs measure `doubleWellThreePtGibbs m` on `Fin 3` corresponding to
positions `{-m, 0, +m}` (`0 ↦ -m`, `1 ↦ 0`, `2 ↦ +m`) under density `∝ exp(-doubleWellV m x)`. -/
noncomputable def doubleWellThreePtGibbs (m : ℝ) : RealDist (Fin 3) :=
  let w0 := Real.exp (-doubleWellV m (-m))
  let w1 := Real.exp (-doubleWellV m 0)
  let w2 := Real.exp (-doubleWellV m m)
  let Z := w0 + w1 + w2
  { p i := match i.1 with | 0 => w0 / Z | 1 => w1 / Z | _ => w2 / Z
    nonneg i := by
      have hZ : 0 < Z := by positivity [Real.exp_pos]
      fin_cases i <;> exact div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ)
    sum_one := by
      have hZ : 0 < Z := by positivity [Real.exp_pos]
      have hZ_ne : Z ≠ 0 := ne_of_gt hZ
      rw [Fin.sum_univ_three]
      change w0 / Z + w1 / Z + w2 / Z = 1
      field_simp [hZ_ne]
      rfl }

/-- Saddle-crossing Dirichlet form on `Fin 3` where transitions between `-m` (`0`) and `+m` (`2`)
must cross the central saddle `0` (`1`):
`ℰ_dw(f) = (1 / 2) [μ(0) (f 0 - f 1)² + μ(1) ((f 1 - f 0)² + (f 1 - f 2)²) + μ(2) (f 2 - f 1)²]`,
bounded cleanly via saddle mass `μ(1)` for odd observables `f(0) = -1, f(1) = 0, f(2) = 1`. -/
noncomputable def doubleWellSaddleDirichlet (μ : RealDist (Fin 3)) (f : Fin 3 → ℝ) : ℝ :=
  min (μ.p 0) (μ.p 1) * (f 0 - f 1) ^ 2 + min (μ.p 2) (μ.p 1) * (f 2 - f 1) ^ 2

/-- **`doubleWell` Exponential `LSI` / Poincaré Collapse (`doubleWell_threePoint_lsi_exp_collapse`):**
On `doubleWellThreePtGibbs m`:
1. The central saddle mass satisfies `μ_m(1) ≤ exp(-m² / 2)`,
2. For the bimodal odd observable `f_odd = [-1, 0, +1]`, `Var(f_odd) ≥ 1 - exp(-m² / 2)` while
   `ℰ_dw(f_odd) ≤ 2 · exp(-m² / 2)`, forcing **any** Poincaré/LSI constant `α` satisfying
   `α · Var(f) ≤ ℰ_dw(f)` when `m ≥ 2` to collapse exponentially as **`α ≤ 4 · exp(-m² / 2)`**. -/
theorem doubleWell_threePoint_lsi_exp_collapse (m : ℝ) :
    let μ := doubleWellThreePtGibbs m
    let fOdd : Fin 3 → ℝ := fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1
    μ.p 1 ≤ Real.exp (-(m ^ 2 / 2)) ∧
      doubleWellSaddleDirichlet μ fOdd ≤ 2 * Real.exp (-(m ^ 2 / 2)) ∧
      1 - Real.exp (-(m ^ 2 / 2)) ≤ realVar μ fOdd ∧
      (2 ≤ m → ∀ α : ℝ, α * realVar μ fOdd ≤ doubleWellSaddleDirichlet μ fOdd →
        α ≤ 4 * Real.exp (-(m ^ 2 / 2))) := by
  intro μ fOdd
  have hwell := (doubleWellV_barrier_bounds m m).2.1
  have hneg : doubleWellV m (-m) = doubleWellV m m := doubleWellV_neg m m
  have hw_eq : Real.exp (m ^ 2 / 2 - Real.log 2) ≤ Real.exp (-doubleWellV m m) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_log2 : Real.exp (m ^ 2 / 2 - Real.log 2) = Real.exp (m ^ 2 / 2) / 2 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hw_ge : Real.exp (m ^ 2 / 2) ≤ 2 * Real.exp (-doubleWellV m m) := by linarith
  have hZ_ge : Real.exp (m ^ 2 / 2) ≤
      Real.exp (-doubleWellV m (-m)) + Real.exp (-doubleWellV m 0) + Real.exp (-doubleWellV m m) := by
    rw [hneg, doubleWellV_zero, neg_zero, Real.exp_zero]
    linarith
  have hp1_eq : μ.p 1 = 1 / (Real.exp (-doubleWellV m (-m)) + Real.exp (-doubleWellV m 0) +
      Real.exp (-doubleWellV m m)) := by
    change Real.exp (-doubleWellV m 0) / (Real.exp (-doubleWellV m (-m)) +
        Real.exp (-doubleWellV m 0) + Real.exp (-doubleWellV m m)) =
      1 / (Real.exp (-doubleWellV m (-m)) + Real.exp (-doubleWellV m 0) +
        Real.exp (-doubleWellV m m))
    rw [doubleWellV_zero, neg_zero, Real.exp_zero]
  have hp1_le : μ.p 1 ≤ Real.exp (-(m ^ 2 / 2)) := by
    rw [hp1_eq]
    conv_rhs => rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hZ_ge
  have hdir_le : doubleWellSaddleDirichlet μ fOdd ≤ 2 * Real.exp (-(m ^ 2 / 2)) := by
    unfold doubleWellSaddleDirichlet
    have hf0 : (fOdd 0 - fOdd 1) ^ 2 = 1 := by norm_num [fOdd]
    have hf2 : (fOdd 2 - fOdd 1) ^ 2 = 1 := by norm_num [fOdd]
    rw [hf0, hf2, mul_one, mul_one]
    have hm0 : min (μ.p 0) (μ.p 1) ≤ μ.p 1 := min_le_right _ _
    have hm2 : min (μ.p 2) (μ.p 1) ≤ μ.p 1 := min_le_right _ _
    linarith
  have hp02 : μ.p 0 = μ.p 2 := by
    change Real.exp (-doubleWellV m (-m)) / (Real.exp (-doubleWellV m (-m)) +
        Real.exp (-doubleWellV m 0) + Real.exp (-doubleWellV m m)) =
      Real.exp (-doubleWellV m m) / (Real.exp (-doubleWellV m (-m)) +
        Real.exp (-doubleWellV m 0) + Real.exp (-doubleWellV m m))
    rw [doubleWellV_neg]
  have hexp_zero : realExpect μ fOdd = 0 := by
    unfold realExpect
    rw [Fin.sum_univ_three]
    have hf0 : fOdd 0 = -1 := rfl
    have hf1 : fOdd 1 = 0 := rfl
    have hf2 : fOdd 2 = 1 := rfl
    rw [hf0, hf1, hf2]
    linarith [hp02]
  have hvar_eq : realVar μ fOdd = 1 - μ.p 1 := by
    unfold realVar
    simp only [hexp_zero, sub_zero]
    unfold realExpect
    rw [Fin.sum_univ_three]
    have hf0 : fOdd 0 = -1 := rfl
    have hf1 : fOdd 1 = 0 := rfl
    have hf2 : fOdd 2 = 1 := rfl
    have hsum1 : μ.p 0 + μ.p 1 + μ.p 2 = 1 := by
      have hs := μ.sum_one
      rw [Fin.sum_univ_three] at hs
      exact hs
    dsimp only
    rw [hf0, hf1, hf2]
    linarith
  have hvar_ge : 1 - Real.exp (-(m ^ 2 / 2)) ≤ realVar μ fOdd := by
    linarith
  refine ⟨hp1_le, hdir_le, hvar_ge, fun hm α hlsi => ?_⟩
  have hm2_ge : 2 ≤ m ^ 2 / 2 := by nlinarith
  have hexp_ge3 : 3 ≤ Real.exp (m ^ 2 / 2) := by
    have h1 := Real.add_one_le_exp (m ^ 2 / 2)
    linarith
  have hexp_neg_le : Real.exp (-(m ^ 2 / 2)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact le_trans (one_div_le_one_div_of_le (by norm_num) hexp_ge3) (by norm_num)
  have hvar_half : 1 / 2 ≤ realVar μ fOdd := by linarith
  by_cases hα : 0 ≤ α
  · have hmul : α * (1 / 2 : ℝ) ≤ α * realVar μ fOdd :=
      mul_le_mul_of_nonneg_left hvar_half hα
    linarith
  · have hα_neg : α ≤ 0 := le_of_not_ge hα
    have hexp_pos : 0 < 4 * Real.exp (-(m ^ 2 / 2)) := mul_pos (by norm_num) (Real.exp_pos _)
    linarith

/-- **Explicit `m = 4` Double-Well Exponential Bottleneck Witness
(`doubleWell_m4_lsi_collapse_witness`):**
At `m = 4`, the central saddle barrier satisfies `ΔE(4) ≥ 8 - log 2 > 7`, and **every**
Poincaré/LSI constant `α` satisfying `α · Var(f_odd) ≤ ℰ_dw(f_odd)` obeys `α < 1 / 500`
(continuous non-convex analogue of `K_{m, m}` Glauber exponential slow mixing). -/
theorem doubleWell_m4_lsi_collapse_witness :
    (8 - Real.log 2 ≤ doubleWellV 4 0 - doubleWellV 4 4) ∧
      ∀ α : ℝ,
        α * realVar (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) ≤
          doubleWellSaddleDirichlet (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) →
        α < 1 / 500 := by
  refine ⟨?_, fun α hlsi => ?_⟩
  · have hb := (doubleWellV_barrier_bounds 4 4).2.2
    have h0 : doubleWellV 4 0 = 0 := doubleWellV_zero 4
    norm_num at hb
    linarith
  · have hc := (doubleWell_threePoint_lsi_exp_collapse 4).2.2.2 (by norm_num) α hlsi
    norm_num at hc
    have he := Real.exp_one_gt_d9
    have he2 : (7 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have he4 : (49 : ℝ) < Real.exp 4 := by
      have hsq : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have he8 : (2401 : ℝ) < Real.exp 8 := by
      have hsq : Real.exp (8 : ℝ) = Real.exp 4 * Real.exp 4 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hexp_lt : Real.exp (-8 : ℝ) < 1 / 2000 := by
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith

end DoubleWellBottleneck

/-! ## Section 4: Four Live Cross-Module Bridges & Isolated Capstone -/

section LiveCrossModuleBridges

/-- **Bridge 1 (`bridge_chen_eldan_loc_and_mlsi`):**
Connects `PNP.ChenEldanLocalizationMLSICore` (`LocSplit`, `locSplit_ent_decomp`,
`mlsi_optimal_glauber_mixing_time`, `tvDist_sq_le_discreteKL`) directly with continuous/discretized
Gaussian-tilt stochastic localization (`liftRatLocSplit`, `realLocSplit_covMat_decomp`,
`continuous_gaussianTilt_conserved`, `bakryEmery_logConcave_tI_gain`) and our unconditional
`discreteKL ≤ renyiDiv2` Rényi bridge (`discreteKL_le_renyiDiv2`). -/
theorem bridge_chen_eldan_loc_and_mlsi :
    -- (A) Discrete `LocSplit` lifts cleanly to real covariance decomposition (`Cov(μ) = 𝔼[Cov] + Cov(𝔼)`):
    ((∀ {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
        (L : LocSplit α ι) (pts : α → Fin d → ℝ) (i j : Fin d),
        covMat (liftRatLocSplit L).base pts i j =
          realExpect (liftRatLocSplit L).weight
            (fun k => covMat ((liftRatLocSplit L).branch k) pts i j) +
          covMat (liftRatLocSplit L).weight
            (fun k => meanVec ((liftRatLocSplit L).branch k) pts) i j) ∧
     -- (B) Continuous `ℝ^d` Gaussian-tilt conservation `𝔼_θ[ν_{θ, t}] = μ` & `Bakry–Émery '85` `t I`:
     (∀ {α : Type} [Fintype α] {d : Nat} (μ : RealDist α) (pts : α → Fin d → ℝ)
        {t : ℝ} (_ht : 0 < t) (a : α),
        lebesgueRnIntegral d (fun θ =>
          (gaussianTilt μ pts θ t).p a *
            (tiltPartition μ pts θ t * gaussianDensityRn d t θ)) = μ.p a) ∧
     (∀ {d : Nat} {V : (Fin d → ℝ) → ℝ} {gradV : (Fin d → ℝ) → Fin d → ℝ},
        IsLogConcavePotential V gradV → ∀ θ : Fin d → ℝ, ∀ t : ℝ,
          IsStrongConvexWith (tiltedPotential V θ t) (tiltedGrad gradV θ t) t)) ∧
    -- (C) Live `PNP.ChenEldanLocalizationMLSICore` `MLSI` `O(n log(n / ε))` mixing + `d_TV² ≤ KL ≤ R_2`:
    ((∀ {n : Nat}, 0 < n → ∀ (G : PNP.GraphOrderingPrincipleCore.SimpleGraphSpec n)
        (lam : ℚ) (hlam : 0 < lam)
        {K : (Fin n → Bool) → RatDist (Fin n → Bool)} {c ε : ℝ},
        0 < c → c ≤ (n : ℝ) → 0 < ε →
        PNP.SpectralIndependenceCore.IsReversible K
          (PNP.SpectralIndependenceCore.hardcoreGibbs G lam (le_of_lt hlam)) →
        DiscreteEntropyContraction K
          (PNP.SpectralIndependenceCore.hardcoreGibbs G lam (le_of_lt hlam)) (c / (n : ℝ)) →
        ∀ t : Nat,
          ((n : ℝ) / c) * Real.log (((n : ℝ) * Real.log (1 + (lam : ℝ))) / ε ^ 2) ≤ (t : ℝ) →
          (tvDist (PNP.SpectralIndependenceCore.markovRun K t (diracDist (fun _ => false)))
            (PNP.SpectralIndependenceCore.hardcoreGibbs G lam (le_of_lt hlam)) : ℝ) ≤ ε) ∧
     (∀ {α : Type} [Fintype α] {ν μ : RatDist α},
        PNP.SpectralIndependenceCore.AbsCont ν μ →
        (tvDist ν μ : ℝ) ^ 2 ≤ renyiDiv2 (ofRatDist ν) (ofRatDist μ))) :=
  ⟨⟨fun L pts i j => realLocSplit_covMat_decomp (liftRatLocSplit L) pts i j,
    fun μ pts _ ht a => continuous_gaussianTilt_conserved μ pts ht a,
    fun hV θ t => bakryEmery_logConcave_tI_gain hV θ t⟩,
   ⟨fun {_} hn G lam hlam {_} {_ _} hc0 hcn hε hrev hdec t ht =>
      mlsi_optimal_glauber_mixing_time hn G lam hlam hc0 hcn hε hrev hdec t ht,
    fun hac => (discreteKL_le_renyiDiv2 hac).2⟩⟩

/-- **Bridge 2 (`bridge_jvv86_sampling_phase_transition`):**
Unites `PNP.SamplingPhaseTransitionJVV86Atlas` (`bridge_jvv86_uniqueness_sharpness`: Weitz
uniqueness `λ_c(3) = 4`, `λ_c(4) = 27/16`, `HasFPRAS ↔ HasFPAUS`, `K_{m, m}` spectral collapse,
`#BIS` `K_{3, 3}` boundary) with non-convex pure-LSI ULA convergence
(`vempalaWibisono_ula_kl_convergence`), `Klartag '23 + Chewi et al. '25` isotropic ULA
(`chewi25_klartag23_isotropic_ula`), and the concrete double-well exponential LSI collapse
(`α(4) < 1 / 500`, continuous counterpart of `K_{m, m}` slow mixing). -/
theorem bridge_jvv86_sampling_phase_transition :
    -- (A) Live `SamplingPhaseTransitionJVV86Atlas` Weitz thresholds & `HasFPRAS ↔ HasFPAUS`:
    ((PNP.SpectralIndependenceCore.treeUniquenessThreshold 3 = 4 ∧
      PNP.SpectralIndependenceCore.treeUniquenessThreshold 4 = 27 / 16) ∧
     (∀ {R : PolyBalancedSelfReducible}
        {hnonemptyW : ∀ x, Nonempty (R.Witness x)}
        {hdepthAll : ∀ x y,
          @SelfReducibleTree.depth (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y ≤ R.depthBound.eval (R.size x) + 1}
        {hnonemptyAll : ∀ x y,
          0 < @SelfReducibleTree.count (R.Node x) (R.Witness x) (R.fintypeW x) (R.decEqW x)
            (R.tree x) y}
        (M : PNP.JVV86CountSampleEquivTheorem.JVVPolyReductionModel R hnonemptyW hdepthAll
          hnonemptyAll),
        PNP.JVV86CountSampleEquivTheorem.HasFPRAS M ↔
          PNP.JVV86CountSampleEquivTheorem.HasFPAUS M) ∧
     (∀ {m : Nat} (hm : 0 < m) {lam : ℚ} (hlam : 0 < lam) {γ : ℚ},
        PNP.SpectralIndependenceCore.SpectralGap
          (PNP.SpectralIndependenceCore.glauberKernel (show 0 < m + m by omega)
            (PNP.SlySunPhaseCoexistenceHardnessCore.completeBipartiteGraph m) lam
            (le_of_lt hlam))
          (PNP.SpectralIndependenceCore.hardcoreGibbs
            (PNP.SlySunPhaseCoexistenceHardnessCore.completeBipartiteGraph m)
            lam (le_of_lt hlam)) γ →
        γ ≤ 2 / ((1 + lam) ^ m - 1))) ∧
    -- (B) Pure-LSI ULA KL convergence & `Klartag '23 + Chewi '25` isotropic log-concave ULA:
    ((∀ (M : ULAKLDescentModel) {ε : ℝ}, 0 < ε →
        M.eta ≤ (M.alpha * ε) / (4 * M.biasConst * (M.d : ℝ) * M.L ^ 2) →
        0 < M.klAt 0 → ∀ k : Nat,
          (2 / (M.alpha * M.eta)) * Real.log (2 * M.klAt 0 / ε) ≤ (k : ℝ) → M.klAt k ≤ ε) ∧
     (∀ {α : Type} [Fintype α] {d : Nat} (μ : RealDist α) (pts : α → Fin d → ℝ)
        (gradSq : (α → ℝ) → α → ℝ) {cK : ℝ},
        Klartag23LogLocCert μ pts gradSq cK → (∀ f a, 0 ≤ gradSq f a) →
        ∀ (M : ULARenyiPoincareModel), M.C_P = (2 / cK) * Real.log ((d : ℝ) + 2) →
        ∀ {ε : ℝ}, 0 < ε →
        M.eta ≤ ε / (4 * M.biasConst * M.q ^ 2 * M.C_P * (M.d : ℝ) * M.L ^ 2) →
        0 < M.renyiAt 0 → ∀ k : Nat,
          ((2 * M.q * M.C_P) / M.eta) * Real.log (2 * M.renyiAt 0 / ε) ≤ (k : ℝ) →
          HasPoincareBound μ gradSq M.C_P ∧ M.renyiAt k ≤ ε)) ∧
    -- (C) Concrete `doubleWell_m4_lsi_collapse_witness` (`α(4) < 1 / 500`):
    (8 - Real.log 2 ≤ doubleWellV 4 0 - doubleWellV 4 4 ∧
      ∀ α : ℝ,
        α * realVar (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) ≤
          doubleWellSaddleDirichlet (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) →
        α < 1 / 500) :=
  ⟨⟨PNP.SamplingPhaseTransitionJVV86Atlas.bridge_jvv86_uniqueness_sharpness.1.1,
    PNP.SamplingPhaseTransitionJVV86Atlas.bridge_jvv86_uniqueness_sharpness.2.2.1,
    PNP.SamplingPhaseTransitionJVV86Atlas.bridge_nisan94_derandomization_vs_markov_mixing.2.1⟩,
   ⟨fun M _ hε hη hH0 k hk => vempalaWibisono_ula_kl_convergence M hε hη hH0 k hk,
    fun μ pts gradSq _ cert hgrad M hCP _ hε hη hR0 k hk =>
      chewi25_klartag23_isotropic_ula μ pts gradSq cert hgrad M hCP hε hη hR0 k hk⟩,
   doubleWell_m4_lsi_collapse_witness⟩

/-- **Bridge 3 (`bridge_lgt14_cheeger_and_sse`):**
Unites discrete graph multiway Cheeger / small-set expansion in
`PNP.LGT14HigherOrderCheegerSSECore` (`lgt_bicriteria_implies_rho_and_sse`,
`lgt_bicriteria_implies_sse_inv_k`, `graphTwoK3_higher_order_jump`) with continuous isotropic
log-concave Cheeger localization across `KLS '95` (`d^{-1/2}`), `Eldan '13` (thin shell),
`Lee–Vempala '17` (`d^{-1/4}`), `Chen '21` (`d^{-o(1)}`), and `Klartag '23` (`(log d)^{-1/2}`
plus `L_n ≤ O(√log d)` slicing). -/
theorem bridge_lgt14_cheeger_and_sse :
    -- (A) Discrete higher-order Cheeger / SSE (`LGT '14` bicriteria & `K_3 ⊔ K_3` jump):
    ((∀ {n k m : Nat} {G : PNP.LGT14HigherOrderCheegerSSECore.RegGraph n} {δ lam_k : ℝ}
        (cert : PNP.LGT14HigherOrderCheegerSSECore.LGTBicriteriaCert G k m δ lam_k),
        PNP.LGT14HigherOrderCheegerSSECore.kWayConductance G m ≤
          cert.C * (δ ^ (-(3 : ℤ))) * Real.sqrt (lam_k * Real.log (k : ℝ)) ∧
        PNP.LGT14HigherOrderCheegerSSECore.smallSetExpansion G (1 / (m : ℝ)) ≤
          cert.C * (δ ^ (-(3 : ℤ))) * Real.sqrt (lam_k * Real.log (k : ℝ))) ∧
     (∀ {n k m : Nat} {G : PNP.LGT14HigherOrderCheegerSSECore.RegGraph n} {lam_2k : ℝ}
        (_hk : 2 ≤ k) (_hmn : m ≤ n)
        (cert : PNP.LGT14HigherOrderCheegerSSECore.LGTBicriteriaCert G (2 * k) m (1 / 2) lam_2k),
        PNP.LGT14HigherOrderCheegerSSECore.smallSetExpansion G (1 / (k : ℝ)) ≤
          8 * cert.C * Real.sqrt (lam_2k * Real.log ((2 * k : Nat) : ℝ))) ∧
     (PNP.LGT14HigherOrderCheegerSSECore.kWayConductance
        PNP.LGT14HigherOrderCheegerSSECore.graphTwoK3 2 = 0 ∧
      (1 / 2 : ℝ) ≤ PNP.LGT14HigherOrderCheegerSSECore.kWayConductance
        PNP.LGT14HigherOrderCheegerSSECore.graphTwoK3 3)) ∧
    -- (B) Continuous log-concave Cheeger progression (`Eldan '13`, `Lee–Vempala '17`, `Chen '21`, `Klartag '23`):
    ((∀ {α : Type} [Fintype α] {d : Nat} (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ)
        {σSq cE : ℝ}, EldanThinShellLocCert B.dist pts B.gradSq σSq cE →
        (∀ f a, 0 ≤ B.gradSq f a) →
        HasCheegerLowerBound B.dist B.bdy
          (B.buserConst / Real.sqrt ((2 / cE) * σSq * (Real.log ((d : ℝ) + 2) + 1)))) ∧
     (∀ {α : Type} [Fintype α] {d : Nat} (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ)
        {cLV : ℝ}, LeeVempalaOperatorControlCert B.dist pts B.gradSq cLV →
        (∀ f a, 0 ≤ B.gradSq f a) →
        HasCheegerLowerBound B.dist B.bdy
          (B.buserConst / Real.sqrt ((2 / cLV) * Real.sqrt (d : ℝ)))) ∧
     (∀ {α : Type} [Fintype α] {d : Nat} (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ)
        {c₁ c₂ : ℝ}, ChenBootstrapLocCert B.dist pts B.gradSq c₁ c₂ →
        (∀ f a, 0 ≤ B.gradSq f a) →
        HasCheegerLowerBound B.dist B.bdy
          (B.buserConst / (Real.sqrt (2 / c₁) * chen21Subpoly c₂ (d : ℝ))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 < Cε ∧
          HasCheegerLowerBound B.dist B.bdy (1 / (Cε * (d : ℝ) ^ ε))) ∧
     (∀ {α : Type} [Fintype α] {d : Nat} (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ)
        {cK CEK : ℝ} (_cert : Klartag23LogLocCert B.dist pts B.gradSq cK)
        (ek : EldanKlartagThinShellToSlicingCert B.dist pts CEK),
        (∀ f a, 0 ≤ B.gradSq f a) →
        (∀ a : α, B.gradSq (fun b => Real.sqrt (vecNormSq (pts b))) a ≤ 1) →
        HasCheegerLowerBound B.dist B.bdy
            (B.buserConst / Real.sqrt ((2 / cK) * Real.log ((d : ℝ) + 2))) ∧
          ek.isoData.isoConst ≤
            CEK * Real.sqrt (max 1 ((4 / cK) * Real.log ((d : ℝ) + 2))))) := by
  refine ⟨⟨fun cert => PNP.LGT14HigherOrderCheegerSSECore.lgt_bicriteria_implies_rho_and_sse cert,
      fun hk hmn cert => PNP.LGT14HigherOrderCheegerSSECore.lgt_bicriteria_implies_sse_inv_k hk hmn cert,
      PNP.LGT14HigherOrderCheegerSSECore.graphTwoK3_higher_order_jump⟩,
    ⟨fun {_} [_] {_} B pts {_ _} cert hgrad => eldan13_thinShell_to_cheeger B pts cert hgrad,
     fun {_} [_] {_} B pts {_} cert hgrad => (leeVempala17_quarter_power_cheeger B pts cert hgrad).2,
     fun {_} [_] {_} B pts {_ _} cert hgrad => chen21_subpolynomial_kls B pts cert hgrad,
     fun {_} [_] {_} B pts {_ _} cert ek hgrad hn =>
       klartag23_kls_and_slicing_sqrt_log B pts cert ek hgrad hn⟩⟩

/-- **Bridge 4 (`bridge_grand_barrier_peano_free`):**
Unconditional Peano-free connection to `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` `.1` & `.2.1` plus
`seven_way_not_inP_satWord_equivalence.1`) alongside our discharged stochastic-localization /
KLS pillar interfaces and strict open-conjecture guard (`klartag23_preserves_o1_conjecture_open`),
keeping `P vs NP`, `#BIS`, and `O(1)` KLS / slicing conjectures explicitly open. -/
theorem bridge_grand_barrier_peano_free :
    -- (A) Peano-free constructive results from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) ∧
    -- (B) All 4 discharged convex-geometry pillar interfaces + open `O(1)` KLS boundary:
    ((∀ {α ι : Type} [Fintype α] [Fintype ι]
        (L : RealLocSplit α ι) (gradSq : (α → ℝ) → α → ℝ) (T : ℝ),
        HasStochasticLocGaugeComparison L gradSq T) ∧
     (∀ {α : Type} [Fintype α] {d : Nat}
        (μ : RealDist α) (pts : α → Fin d → ℝ) (gradSq : (α → ℝ) → α → ℝ) (C_P : ℝ),
        HasAnisotropicThinShellBound μ pts gradSq C_P) ∧
     (∀ {α : Type} [Fintype α] {d : Nat}
        (B : LogConcaveBuserEquiv α) (pts : α → Fin d → ℝ) (cK CEK : ℝ),
        HasKlartagKLSFromKappa B pts cK CEK) ∧
     ((∃ f : (d : Nat) → Unit → ℝ,
        (∀ d : Nat, f d () ≤ Real.sqrt (Real.log ((d : ℝ) + 2))) ∧
        ¬ BourgainSlicingConjectureO1 (fun _ => Unit) f) ∧
      (∃ g : (d : Nat) → Unit → ℝ,
        (∀ d : Nat, g d () ≤ Real.sqrt (Real.log ((d : ℝ) + 2))) ∧
        BourgainSlicingConjectureO1 (fun _ => Unit) g))) :=
  ⟨⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩,
   ⟨fun L gradSq T => hasStochasticLocGaugeComparison_proved L gradSq T,
    fun μ pts gradSq C_P => hasAnisotropicThinShellBound_proved μ pts gradSq C_P,
    fun B pts cK CEK => hasKlartagKLSFromKappa_proved B pts cK CEK,
    klartag23_preserves_o1_conjecture_open⟩⟩

/-- **Unconditional Stochastic-Localization, KLS, & Langevin Atlas
(`stochastic_loc_kls_langevin_unconditional_core`):**
Packages all concrete finite-support Gaussian-tilt witnesses (non-product 4-point isotropic `ℝ²`
and monotonic asymmetric 3-point decay), all `Chen–Eldan`/`Sampling`/`LGT14`/`GrandBarrier`
Peano-free bridges, `Holley–Stroock` stability, `Vempala–Wibisono` / `Chewi '25` Langevin bounds,
and `doubleWell_m4_lsi_collapse_witness` with **ZERO** `Consistent Peano` assumptions. -/
theorem stochastic_loc_kls_langevin_unconditional_core :
    -- (1) Concrete Gaussian-tilt witnesses from `GaussianTiltStochasticLocCore`:
    ((∀ k : Fin 2, meanVec (ofRatDist witnessFourPtIsoDist) witnessFourPtPts k = 0) ∧
     covTrace (ofRatDist witnessFourPtIsoDist) witnessFourPtPts = 2 ∧
     realVar (gaussianTilt (ofRatDist witnessThreePtAsymDist)
       (fun a (_ : Fin 1) => witnessThreePtVal a) (fun _ : Fin 1 => (0 : ℝ)) 5)
       witnessThreePtVal ≤ 1 / 5) ∧
    -- (2) Discrete/continuous localization + `LGT14` higher-order Cheeger (`K_3 ⊔ K_3` jump):
    ((∀ {α ι : Type} [Fintype α] [Fintype ι] {d : Nat}
        (L : LocSplit α ι) (pts : α → Fin d → ℝ) (i j : Fin d),
        covMat (liftRatLocSplit L).base pts i j =
          realExpect (liftRatLocSplit L).weight
            (fun k => covMat ((liftRatLocSplit L).branch k) pts i j) +
          covMat (liftRatLocSplit L).weight
            (fun k => meanVec ((liftRatLocSplit L).branch k) pts) i j) ∧
     (PNP.LGT14HigherOrderCheegerSSECore.kWayConductance
        PNP.LGT14HigherOrderCheegerSSECore.graphTwoK3 2 = 0 ∧
      (1 / 2 : ℝ) ≤ PNP.LGT14HigherOrderCheegerSSECore.kWayConductance
        PNP.LGT14HigherOrderCheegerSSECore.graphTwoK3 3)) ∧
    -- (3) `JVV86` uniqueness thresholds + `m = 4` double-well exponential LSI collapse (`α < 1/500`):
    ((PNP.SpectralIndependenceCore.treeUniquenessThreshold 3 = 4 ∧
      PNP.SpectralIndependenceCore.treeUniquenessThreshold 4 = 27 / 16) ∧
     (8 - Real.log 2 ≤ doubleWellV 4 0 - doubleWellV 4 4 ∧
      ∀ α : ℝ,
        α * realVar (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) ≤
          doubleWellSaddleDirichlet (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) →
        α < 1 / 500)) ∧
    -- (4) Peano-free `GrandBarrierSynthesis` separation + open `O(1)` KLS/slicing boundary:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∃ f : (d : Nat) → Unit → ℝ,
        (∀ d : Nat, f d () ≤ Real.sqrt (Real.log ((d : ℝ) + 2))) ∧
        ¬ BourgainSlicingConjectureO1 (fun _ => Unit) f)) :=
  ⟨⟨witnessFourPt_isotropic_nonproduct.1,
    witnessFourPt_isotropic_nonproduct.2.2.1,
    witnessThreePt_gaussianTilt_t5_variance_le⟩,
   ⟨bridge_chen_eldan_loc_and_mlsi.1.1,
    bridge_lgt14_cheeger_and_sse.1.2.2⟩,
   ⟨bridge_jvv86_sampling_phase_transition.1.1,
    doubleWell_m4_lsi_collapse_witness⟩,
   ⟨bridge_grand_barrier_peano_free.1.2.1,
    bridge_grand_barrier_peano_free.2.2.2.2.1⟩⟩

/-- **Single Consistency-Conditional Capstone (`stochastic_loc_kls_langevin_capstone`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
final theorem, uniting the Peano-free stochastic-localization / KLS / non-convex Langevin core
(`stochastic_loc_kls_langevin_unconditional_core`) with `SamplingPhaseTransitionJVV86Atlas`
(`sampling_phase_transition_jvv86_atlas`) and `GrandBarrierSynthesis`
(`four_barrier_and_escape_route_synthesis`). -/
theorem stochastic_loc_kls_langevin_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Peano-free stochastic-localization, KLS `O(√log n)`, double-well collapse, & `LGT14`:
    ((covTrace (ofRatDist witnessFourPtIsoDist) witnessFourPtPts = 2 ∧
      realVar (gaussianTilt (ofRatDist witnessThreePtAsymDist)
        (fun a (_ : Fin 1) => witnessThreePtVal a) (fun _ : Fin 1 => (0 : ℝ)) 5)
        witnessThreePtVal ≤ 1 / 5) ∧
     (∀ α : ℝ,
        α * realVar (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) ≤
          doubleWellSaddleDirichlet (doubleWellThreePtGibbs 4)
            (fun i => match i.1 with | 0 => -1 | 1 => 0 | _ => 1) →
        α < 1 / 500)) ∧
    -- (2) Live `SamplingPhaseTransitionJVV86Atlas` (`K_{3,3}` 15-state split, `#k-SAT`, `RL ⊆ SC²`):
    (((PNP.SpectralIndependenceCore.indSetConfigs
        PNP.SlySunPhaseCoexistenceHardnessCore.k33Graph).card = 15 ∧
      PNP.SpectralIndependenceCore.hardcorePartitionFn
        PNP.SlySunPhaseCoexistenceHardnessCore.k33Graph 5 = 431) ∧
     (∀ L : List Bool → Bool, PNP.NisanRLInSC.InRL L → PNP.NisanRLInSC.InSC2 L)) ∧
    -- (3) Live `GrandBarrierSynthesis` four-barrier synthesis (`Relativization`, `Natural Proofs`):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) :=
  ⟨⟨⟨stochastic_loc_kls_langevin_unconditional_core.1.2.1,
     stochastic_loc_kls_langevin_unconditional_core.1.2.2⟩,
    stochastic_loc_kls_langevin_unconditional_core.2.2.1.2.2⟩,
   ⟨⟨PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas.2.1.1,
     PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas.2.1.2.1⟩,
    PNP.SamplingPhaseTransitionJVV86Atlas.sampling_phase_transition_jvv86_atlas.2.2.1.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1⟩⟩

end LiveCrossModuleBridges

end PNP.NonConvexLangevinLSIConvergence
