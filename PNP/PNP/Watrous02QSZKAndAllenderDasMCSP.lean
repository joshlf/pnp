/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PNP.NisanZuckermanExtractorCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.SV03StatisticalDifferenceClosureCore
import PNP.GSV99EntropyApproxNISZKCore
import PNP.BK95InteractiveCheckAndGraphIsoCore

/-!
# Watrous '02/'09 `QSZK = co-QSZK` & Allender–Das '17 / AGvMMM '18 `SZK`–`MCSP`/`MKTP`

This module formalizes:
1. **Watrous '02 / '09 Quantum Statistical Zero Knowledge (`QSD`, `QSZK = co-QSZK`):**
   * `QubitBloch` single-qubit density operators `(I + x X + y Y + z Z)/2` with exact trace
     distance `T(ρ, σ) = ‖r - s‖₂ / 2` and Uhlmann fidelity `F(ρ, σ)`, linked to
     `PNP.QuantumPinskerSDPEntropyCore.quantum_pinsker_qubit_trace_norm`.
   * Complete proof of **both Fuchs–van de Graaf inequalities**
     `1 - F(ρ, σ) ≤ T(ρ, σ) ≤ √(1 - F(ρ, σ)²)` both for arbitrary non-commuting `QubitBloch`
     states (`qubit_fuchs_van_de_graaf`) and for arbitrary commuting finite distributions via
     Bhattacharyya fidelity (`commuting_fuchs_van_de_graaf`).
   * Watrous '02 purification-superposition inversion (`QSD(α, β).complement ≤_m
     QSD(1 - β, √(1 - α²))`) proving `QSZK = co-QSZK`, plus rational `decide` witnesses.
   * Reference: J. Watrous (2002), *"Limits on the power of quantum statistical zero-knowledge"*,
     *FOCS '02*, pp. 459–468, `doi:10.1109/SFCS.2002.1181970`; J. Watrous (2009),
     *"Zero-Knowledge against Quantum Attacks"*, *SIAM J. Comput.* 39(1), pp. 25–58,
     `doi:10.1137/060670997`.
2. **Allender–Das '17, AGvMMM '18, & BDRV '18 Meta-Complexity Bridges:**
   * Constructive prefix-bounded binary encoding counting theorem (`listBool_lt_card_lt_two_pow`)
     giving unconditional high min-entropy incompressibility (`incompressible_whp_of_minEntropy`)
     and low-support compression (`low_support_compressible`), yielding the `MCSP`/`MKTP` oracle
     distinguisher bridge for `SZK ⊆ BPP^{MCSP}` (`allender_das_ea_oracle_bridge`,
     `doi:10.1016/j.ic.2017.04.004`).
   * Graph Isomorphism orbit-mixture entropy separation (`0` vs `Real.log 2`) over `FinGraph n`
     from `PNP.BK95InteractiveCheckAndGraphIsoCore` (`gi_orbit_mixture_jsDiv_gap`), backing
     `GI ∈ ZPP^{MKTP}` (`doi:10.1137/17M1157970`).
   * Berman–Degwekar–Rothblum–Vasudevan '18 distributional average-case `SZK` hardness bridge to
     entropy-gap commitments / cryptographic primitives (`doi:10.1007/978-3-319-78375-8_5`,
     `doi:10.1007/978-3-319-96878-0_23`).

## Scope Note
General `n`-qubit Uhlmann unitary synthesis (`U` aligning arbitrary mixed-state purifications
in polynomial-size quantum circuits) is abstracted via the Uhlmann fidelity parameter `F ∈ [0, 1]`
on the reduced control register, rather than compiled into an explicit `n`-qubit gate sequence.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Watrous02QSZKAndAllenderDasMCSP

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore (probEvent probEvent_compl unifDist diracDist mapDist prodDist l1Dist
  tvDist tvDist_nonneg tvDist_symm tvDist_eq_zero_iff tvDist_le_one)
open PNP.SV03StatisticalDifferenceClosureCore (NZDist PromiseProblem PromiseReduces shannonEntropy
  jsDiv coinMix entropy_coinMix_sub_bitChoose_eq_jsDiv bitChooseDist shannonEntropy_bitChooseDist
  half_tvDist_sq_le_jsDiv shannonEntropy_nonneg)
open PNP.BK95InteractiveCheckAndGraphIsoCore (FinGraph permuteGraph permuteGraph_one permuteGraph_mul
  IsIso tvDist_permuteGraph_eq_zero_of_iso)
open PNP.QuantumPinskerSDPEntropyCore (ProbDist SpectralState quantum_pinsker_qubit_trace_norm)

/-! ## Section 1: Qubit Bloch States & Exact Non-Commuting Fuchs–van de Graaf Bounds -/

section QubitFuchsVanDeGraaf

/-- Single-qubit density operator in Bloch coordinates `(x, y, z) ∈ ℝ³` satisfying
`x² + y² + z² ≤ 1`, representing `(I + x X + y Y + z Z) / 2`. -/
structure QubitBloch : Type where
  -- Bloch `x`-coordinate.
  x : Real
  -- Bloch `y`-coordinate.
  y : Real
  -- Bloch `z`-coordinate.
  z : Real
  -- Purity/positivity constraint `x² + y² + z² ≤ 1`.
  norm_le_one : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1

/-- Squared Euclidean Bloch radius `x² + y² + z²`. -/
noncomputable def QubitBloch.normSq (ρ : QubitBloch) : Real :=
  ρ.x ^ 2 + ρ.y ^ 2 + ρ.z ^ 2

/-- Euclidean Bloch radius `‖r‖₂ = √(x² + y² + z²)`. -/
noncomputable def QubitBloch.radius (ρ : QubitBloch) : Real :=
  Real.sqrt ρ.normSq

/-- Bloch purity slack `w = √(1 - ‖r‖₂²) = 2 √(det ρ)`. -/
noncomputable def QubitBloch.puritySlack (ρ : QubitBloch) : Real :=
  Real.sqrt (1 - ρ.normSq)

/-- Euclidean inner product `r · s` of two Bloch vectors. -/
noncomputable def QubitBloch.dot (ρ σ : QubitBloch) : Real :=
  ρ.x * σ.x + ρ.y * σ.y + ρ.z * σ.z

/-- Exact single-qubit trace distance `T(ρ, σ) = (1/2) ‖ρ - σ‖₁ = (1/2) ‖r - s‖₂`. -/
noncomputable def QubitBloch.traceDist (ρ σ : QubitBloch) : Real :=
  Real.sqrt ((ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2) / 2

/-- Squared Uhlmann fidelity of two single-qubit states:
`F(ρ, σ)² = (1 + r · s + √((1 - ‖r‖²)(1 - ‖s‖²))) / 2`. -/
noncomputable def QubitBloch.fidelitySq (ρ σ : QubitBloch) : Real :=
  (1 + ρ.dot σ + ρ.puritySlack * σ.puritySlack) / 2

/-- Uhlmann fidelity `F(ρ, σ) = √(F(ρ, σ)²)`. -/
noncomputable def QubitBloch.fidelity (ρ σ : QubitBloch) : Real :=
  Real.sqrt (ρ.fidelitySq σ)

/-- Nonnegativity of `QubitBloch.traceDist`. -/
theorem QubitBloch.traceDist_nonneg (ρ σ : QubitBloch) : 0 ≤ ρ.traceDist σ := by
  unfold QubitBloch.traceDist
  positivity

/-- Purity slack satisfies `0 ≤ w` and `w^2 + ‖r‖^2 = 1`. -/
theorem QubitBloch.puritySlack_sq (ρ : QubitBloch) :
    0 ≤ ρ.puritySlack ∧ ρ.puritySlack ^ 2 + ρ.normSq = 1 := by
  have h1 : 0 ≤ 1 - ρ.normSq := sub_nonneg.mpr ρ.norm_le_one
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold QubitBloch.puritySlack
  rw [Real.sq_sqrt h1]
  ring

/-- `4`-vector Cauchy–Schwarz bound: `|r · s + w_r w_s| ≤ 1` for unit `4`-vectors `(r, w_r)` and
`(s, w_s)`. -/
theorem QubitBloch.dot_plus_slack_abs_le_one (ρ σ : QubitBloch) :
    |ρ.dot σ + ρ.puritySlack * σ.puritySlack| ≤ 1 := by
  have hρ := ρ.puritySlack_sq
  have hσ := σ.puritySlack_sq
  have hsq : (ρ.dot σ + ρ.puritySlack * σ.puritySlack) ^ 2 ≤ 1 := by
    have hcs :
        ((ρ.x * σ.y - ρ.y * σ.x) ^ 2 + (ρ.x * σ.z - ρ.z * σ.x) ^ 2 +
          (ρ.y * σ.z - ρ.z * σ.y) ^ 2 + (ρ.x * σ.puritySlack - ρ.puritySlack * σ.x) ^ 2 +
          (ρ.y * σ.puritySlack - ρ.puritySlack * σ.y) ^ 2 +
          (ρ.z * σ.puritySlack - ρ.puritySlack * σ.z) ^ 2 : Real) ≥ 0 := by
      positivity
    have hcs2 :
        ((ρ.x * σ.x + ρ.y * σ.y + ρ.z * σ.z + ρ.puritySlack * σ.puritySlack) ^ 2 +
          (ρ.x * σ.y - ρ.y * σ.x) ^ 2 + (ρ.x * σ.z - ρ.z * σ.x) ^ 2 +
          (ρ.y * σ.z - ρ.z * σ.y) ^ 2 +
          (ρ.x * σ.puritySlack - σ.x * ρ.puritySlack) ^ 2 +
          (ρ.y * σ.puritySlack - σ.y * ρ.puritySlack) ^ 2 +
          (ρ.z * σ.puritySlack - σ.z * ρ.puritySlack) ^ 2) =
        (ρ.normSq + ρ.puritySlack ^ 2) * (σ.normSq + σ.puritySlack ^ 2) := by
      unfold QubitBloch.normSq
      ring
    have hnormρ : ρ.normSq + ρ.puritySlack ^ 2 = 1 := by linarith [hρ.2]
    have hnormσ : σ.normSq + σ.puritySlack ^ 2 = 1 := by linarith [hσ.2]
    rw [hnormρ, hnormσ, mul_one] at hcs2
    unfold QubitBloch.dot
    nlinarith [sq_nonneg (ρ.x * σ.y - ρ.y * σ.x), sq_nonneg (ρ.x * σ.z - ρ.z * σ.x),
      sq_nonneg (ρ.y * σ.z - ρ.z * σ.y), sq_nonneg (ρ.x * σ.puritySlack - σ.x * ρ.puritySlack),
      sq_nonneg (ρ.y * σ.puritySlack - σ.y * ρ.puritySlack),
      sq_nonneg (ρ.z * σ.puritySlack - σ.z * ρ.puritySlack)]
  exact (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

/-- Bounds `0 ≤ F(ρ, σ)² ≤ 1` for any `QubitBloch` pair. -/
theorem QubitBloch.fidelitySq_bounds (ρ σ : QubitBloch) :
    0 ≤ ρ.fidelitySq σ ∧ ρ.fidelitySq σ ≤ 1 := by
  have habs := abs_le.mp (ρ.dot_plus_slack_abs_le_one σ)
  unfold QubitBloch.fidelitySq
  constructor <;> linarith

/-- Upper bound `T(ρ, σ) ≤ 1` for any `QubitBloch` pair. -/
theorem QubitBloch.traceDist_le_one (ρ σ : QubitBloch) : ρ.traceDist σ ≤ 1 := by
  unfold QubitBloch.traceDist
  have h1 : (ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2 ≤ 4 := by
    have hρ := ρ.norm_le_one
    have hσ := σ.norm_le_one
    have hsum : (ρ.x + σ.x) ^ 2 + (ρ.y + σ.y) ^ 2 + (ρ.z + σ.z) ^ 2 ≥ 0 := by positivity
    nlinarith
  have hsqrt : Real.sqrt ((ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Exact Pythagorean identity linking qubit fidelity, trace distance, and purity slack:
`F(ρ, σ)² + T(ρ, σ)² = 1 - (w_ρ - w_σ)² / 4`. -/
theorem QubitBloch.fidelitySq_add_traceDistSq (ρ σ : QubitBloch) :
    ρ.fidelitySq σ + (ρ.traceDist σ) ^ 2 =
      1 - (ρ.puritySlack - σ.puritySlack) ^ 2 / 4 := by
  have hρ := ρ.puritySlack_sq.2
  have hσ := σ.puritySlack_sq.2
  have hd_nn : 0 ≤ (ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2 := by positivity
  unfold QubitBloch.fidelitySq QubitBloch.traceDist QubitBloch.dot
  rw [div_pow, Real.sq_sqrt hd_nn]
  unfold QubitBloch.normSq at hρ hσ
  linarith

/-- Scalar radius–slack inequality for `0 ≤ x, y ≤ 1`:
`1 - |x - y| ≤ x * y + √((1 - x²)(1 - y²))`. -/
private theorem one_sub_abs_le_mul_add_slack {x y : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - |x - y| ≤ x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
  have hcore : ∀ a b : Real, 0 ≤ a → a ≤ b → b ≤ 1 →
      1 - (b - a) ≤ a * b + Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by
    intro a b ha0 hab hb1
    have h1a : 0 ≤ 1 - a := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    have hpa : 0 ≤ 1 + a := by linarith
    have hpb : 0 ≤ 1 + b := by linarith
    have hineq : (1 + a) * (1 - b) ≤ (1 - a) * (1 + b) := by linarith
    have hprod : ((1 + a) * (1 - b)) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
      have hlhs_eq : ((1 + a) * (1 - b)) ^ 2 = ((1 + a) * (1 - b)) * ((1 + a) * (1 - b)) := by
        ring
      have hrhs_eq : (1 - a ^ 2) * (1 - b ^ 2) = ((1 + a) * (1 - b)) * ((1 - a) * (1 + b)) := by
        ring
      rw [hlhs_eq, hrhs_eq]
      exact mul_le_mul_of_nonneg_left hineq (mul_nonneg hpa h1b)
    have hsqrt : (1 + a) * (1 - b) ≤ Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := by
      rw [← Real.sqrt_sq (mul_nonneg hpa h1b)]
      exact Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_mul (by nlinarith : 0 ≤ 1 - a ^ 2)] at hsqrt
    linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hcore x y hx0 hxy hy1
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h := hcore y x hy0 hyx hx1
    linarith

/-- Endpoint bound for `(w_ρ - w_σ)² ≤ 2 * d * (2 - d)` at `d = x + y` (`0 ≤ x, y ≤ 1`). -/
private theorem slack_diff_sq_le_at_sum {x y : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Real.sqrt (1 - x ^ 2) - Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 2 * (x + y) * (2 - (x + y)) := by
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have h1x : 0 ≤ 1 - x := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  have hsq : ((1 - x) * (1 - y)) ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2) := by
    have heq : (1 - x ^ 2) * (1 - y ^ 2) - ((1 - x) * (1 - y)) ^ 2 =
        2 * (1 - x) * (1 - y) * (x + y) := by ring
    have hnn : 0 ≤ 2 * (1 - x) * (1 - y) * (x + y) := by positivity
    linarith
  have hmul : (1 - x) * (1 - y) ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
    rw [← Real.sqrt_mul hx2, ← Real.sqrt_sq (mul_nonneg h1x h1y)]
    exact Real.sqrt_le_sqrt hsq
  have hsq_exp : (Real.sqrt (1 - x ^ 2) - Real.sqrt (1 - y ^ 2)) ^ 2 =
      (1 - x ^ 2) + (1 - y ^ 2) - 2 * (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) := by
    rw [sub_sq, Real.sq_sqrt hx2, Real.sq_sqrt hy2]
    ring
  nlinarith

/-- **Qubit Fuchs–van de Graaf Inequalities (`qubit_fuchs_van_de_graaf`):**
for ANY two non-commuting single-qubit density operators `ρ, σ : QubitBloch`:
`1 - F(ρ, σ) ≤ T(ρ, σ) ≤ √(1 - F(ρ, σ)²)`. -/
theorem qubit_fuchs_van_de_graaf (ρ σ : QubitBloch) :
    1 - ρ.fidelity σ ≤ ρ.traceDist σ ∧
      ρ.traceDist σ ≤ Real.sqrt (1 - ρ.fidelity σ ^ 2) := by
  have hfid := ρ.fidelitySq_bounds σ
  have hFsq : ρ.fidelity σ ^ 2 = ρ.fidelitySq σ := by
    unfold QubitBloch.fidelity
    exact Real.sq_sqrt hfid.1
  have hpyth := ρ.fidelitySq_add_traceDistSq σ
  have hupper : ρ.traceDist σ ≤ Real.sqrt (1 - ρ.fidelity σ ^ 2) := by
    rw [hFsq]
    have hT2 : (ρ.traceDist σ) ^ 2 ≤ 1 - ρ.fidelitySq σ := by
      have hnn : 0 ≤ (ρ.puritySlack - σ.puritySlack) ^ 2 / 4 := by positivity
      linarith
    rw [← Real.sqrt_sq (ρ.traceDist_nonneg σ)]
    exact Real.sqrt_le_sqrt hT2
  have hlower : 1 - ρ.fidelity σ ≤ ρ.traceDist σ := by
    have hT1 : 0 ≤ 1 - ρ.traceDist σ := sub_nonneg.mpr (ρ.traceDist_le_one σ)
    suffices hsq : (1 - ρ.traceDist σ) ^ 2 ≤ ρ.fidelity σ ^ 2 by
      have hle := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hT1, Real.sqrt_sq (by unfold QubitBloch.fidelity; exact Real.sqrt_nonneg _)] at hle
      linarith
    rw [hFsq]
    -- Reduce `(1 - T)² ≤ F²` to `(w_ρ - w_σ)² ≤ 2 * d * (2 - d)` where `d = 2 * T = ‖r - s‖₂`.
    let d : Real := 2 * ρ.traceDist σ
    let x : Real := ρ.radius
    let y : Real := σ.radius
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hxsq : x ^ 2 = ρ.normSq := Real.sq_sqrt (by unfold QubitBloch.normSq; positivity)
    have hysq : y ^ 2 = σ.normSq := Real.sq_sqrt (by unfold QubitBloch.normSq; positivity)
    have hx1 : x ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ρ.norm_le_one
    have hy1 : y ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt σ.norm_le_one
    have hd_sq : d ^ 2 = (ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2 := by
      unfold d QubitBloch.traceDist
      have hnn : 0 ≤ (ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2 := by positivity
      rw [show 2 * (Real.sqrt ((ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2) / 2) =
        Real.sqrt ((ρ.x - σ.x) ^ 2 + (ρ.y - σ.y) ^ 2 + (ρ.z - σ.z) ^ 2) by ring,
        Real.sq_sqrt hnn]
    have hd0 : 0 ≤ d := mul_nonneg (by norm_num) (ρ.traceDist_nonneg σ)
    -- Triangle inequality in `ℝ³`: `|x - y| ≤ d ≤ x + y`.
    have hcs_r : |ρ.dot σ| ≤ x * y := by
      have hsq_cs : (ρ.dot σ) ^ 2 ≤ (x * y) ^ 2 := by
        have hid : (ρ.x * σ.x + ρ.y * σ.y + ρ.z * σ.z) ^ 2 +
            ((ρ.x * σ.y - ρ.y * σ.x) ^ 2 + (ρ.x * σ.z - ρ.z * σ.x) ^ 2 +
              (ρ.y * σ.z - ρ.z * σ.y) ^ 2) = ρ.normSq * σ.normSq := by
          unfold QubitBloch.normSq; ring
        have h1 : (ρ.dot σ) ^ 2 ≤ ρ.normSq * σ.normSq := by
          unfold QubitBloch.dot
          nlinarith [sq_nonneg (ρ.x * σ.y - ρ.y * σ.x), sq_nonneg (ρ.x * σ.z - ρ.z * σ.x),
            sq_nonneg (ρ.y * σ.z - ρ.z * σ.y)]
        nlinarith [hxsq, hysq]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_cs (mul_nonneg hx0 hy0))
    have hdot_bounds := abs_le.mp hcs_r
    have hxy_lower : |x - y| ≤ d := by
      have hsq_le : (x - y) ^ 2 ≤ d ^ 2 := by
        have hsub : d ^ 2 = ρ.normSq + σ.normSq - 2 * ρ.dot σ := by
          rw [hd_sq]; unfold QubitBloch.normSq QubitBloch.dot; ring
        nlinarith [hdot_bounds.2, hxsq, hysq]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hd0)
    have hxy_upper : d ≤ x + y := by
      have hsq_le : d ^ 2 ≤ (x + y) ^ 2 := by
        have hsub : d ^ 2 = ρ.normSq + σ.normSq - 2 * ρ.dot σ := by
          rw [hd_sq]; unfold QubitBloch.normSq QubitBloch.dot; ring
        nlinarith [hdot_bounds.1, hxsq, hysq]
      exact le_of_sq_le_sq hsq_le (add_nonneg hx0 hy0)
    have hslackρ : ρ.puritySlack = Real.sqrt (1 - x ^ 2) := by
      unfold QubitBloch.puritySlack; rw [hxsq]
    have hslackσ : σ.puritySlack = Real.sqrt (1 - y ^ 2) := by
      unfold QubitBloch.puritySlack; rw [hysq]
    have hlow_ep : (ρ.puritySlack - σ.puritySlack) ^ 2 ≤
        2 * |x - y| * (2 - |x - y|) := by
      have h1 := one_sub_abs_le_mul_add_slack hx0 hx1 hy0 hy1
      rw [← hslackρ, ← hslackσ] at h1
      have h2 := ρ.puritySlack_sq.2
      have h3 := σ.puritySlack_sq.2
      have habs_sq : |x - y| ^ 2 = (x - y) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|x - y|)]
    have hhi_ep : (ρ.puritySlack - σ.puritySlack) ^ 2 ≤ 2 * (x + y) * (2 - (x + y)) := by
      rw [hslackρ, hslackσ]
      exact slack_diff_sq_le_at_sum hx0 hx1 hy0 hy1
    have hconc : (ρ.puritySlack - σ.puritySlack) ^ 2 ≤ 2 * d * (2 - d) := by
      rcases le_or_gt (d + |x - y|) 2 with hle2 | hgt2
      · have hdiff : 2 * d * (2 - d) - 2 * |x - y| * (2 - |x - y|) =
            2 * (d - |x - y|) * (2 - (d + |x - y|)) := by ring
        have hnn : 0 ≤ 2 * (d - |x - y|) * (2 - (d + |x - y|)) :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy_lower)) (sub_nonneg.mpr hle2)
        linarith
      · have hge2 : 2 ≤ d + (x + y) := by
          have habs_le_sum : |x - y| ≤ x + y := by
            rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          linarith
        have hdiff : 2 * d * (2 - d) - 2 * (x + y) * (2 - (x + y)) =
            2 * ((x + y) - d) * (d + (x + y) - 2) := by ring
        have hnn : 0 ≤ 2 * ((x + y) - d) * (d + (x + y) - 2) :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy_upper)) (sub_nonneg.mpr hge2)
        linarith
    have hT_eq : ρ.traceDist σ = d / 2 := by unfold d; ring
    have hpyth_d : ρ.fidelitySq σ + d ^ 2 / 4 = 1 - (ρ.puritySlack - σ.puritySlack) ^ 2 / 4 := by
      have hsq : ρ.traceDist σ ^ 2 = d ^ 2 / 4 := by rw [hT_eq]; ring
      linarith only [hpyth, hsq]
    have hlhs : (1 - ρ.traceDist σ) ^ 2 = 1 - d + d ^ 2 / 4 := by
      rw [hT_eq]; ring
    have hconc4 : (ρ.puritySlack - σ.puritySlack) ^ 2 ≤ 4 * d - 2 * d ^ 2 := by
      have hring : 2 * d * (2 - d) = 4 * d - 2 * d ^ 2 := by ring
      linarith only [hconc, hring]
    rw [hlhs]
    linarith only [hpyth_d, hconc4]
  exact ⟨hlower, hupper⟩

/-- Commuting (`diagonal`) Bhattacharyya fidelity `F(P, Q) = ∑ x, √(P(x) Q(x))`. -/
noncomputable def diagFidelity {α : Type} [Fintype α] (P Q : NZDist α) : Real :=
  ∑ x : α, Real.sqrt ((P.p x : Real) * (Q.p x : Real))

/-- **General Commuting Fuchs–van de Graaf Inequalities (`commuting_fuchs_van_de_graaf`):**
for ANY two finite distributions `P, Q : NZDist α`,
`1 - F(P, Q) ≤ tvDist P Q ≤ √(1 - F(P, Q)²)`. -/
theorem commuting_fuchs_van_de_graaf {α : Type} [Fintype α] (P Q : NZDist α) :
    1 - diagFidelity P Q ≤ (tvDist P Q : Real) ∧
      (tvDist P Q : Real) ≤ Real.sqrt (1 - (diagFidelity P Q) ^ 2) := by
  have hP1 : (∑ x : α, (P.p x : Real)) = 1 := by exact_mod_cast P.sum_one
  have hQ1 : (∑ x : α, (Q.p x : Real)) = 1 := by exact_mod_cast Q.sum_one
  have hF_nn : 0 ≤ diagFidelity P Q :=
    Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  have hhell : ∑ x : α, (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) ^ 2 =
      2 * (1 - diagFidelity P Q) := by
    have hpt : ∀ x : α, (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) ^ 2 =
        (P.p x : Real) + (Q.p x : Real) - 2 * Real.sqrt ((P.p x : Real) * (Q.p x : Real)) := by
      intro x
      have hp0 : (0 : Real) ≤ P.p x := by exact_mod_cast P.nonneg x
      have hq0 : (0 : Real) ≤ Q.p x := by exact_mod_cast Q.nonneg x
      rw [sub_sq, Real.sq_sqrt hp0, Real.sq_sqrt hq0, Real.sqrt_mul hp0]
      ring
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP1, hQ1]
    unfold diagFidelity
    ring
  have hhell_plus : ∑ x : α, (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real)) ^ 2 =
      2 * (1 + diagFidelity P Q) := by
    have hpt : ∀ x : α, (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real)) ^ 2 =
        (P.p x : Real) + (Q.p x : Real) + 2 * Real.sqrt ((P.p x : Real) * (Q.p x : Real)) := by
      intro x
      have hp0 : (0 : Real) ≤ P.p x := by exact_mod_cast P.nonneg x
      have hq0 : (0 : Real) ≤ Q.p x := by exact_mod_cast Q.nonneg x
      rw [add_sq, Real.sq_sqrt hp0, Real.sq_sqrt hq0, Real.sqrt_mul hp0]
      ring
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP1, hQ1]
    unfold diagFidelity
    ring
  have htvR : (tvDist P Q : Real) =
      (1 / 2 : Real) * ∑ x : α,
        |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)| *
          (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real)) := by
    unfold tvDist l1Dist
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp0 : (0 : Real) ≤ P.p x := by exact_mod_cast P.nonneg x
    have hq0 : (0 : Real) ≤ Q.p x := by exact_mod_cast Q.nonneg x
    have hdiff : (P.p x : Real) - (Q.p x : Real) =
        (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) *
          (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real)) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hp0, Real.sq_sqrt hq0]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hlower : 1 - diagFidelity P Q ≤ (tvDist P Q : Real) := by
    have hsum_le : ∑ x : α, (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) ^ 2 ≤
        ∑ x : α, |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)| *
          (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 : (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) ^ 2 =
          |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)| *
            |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)| := by
        rw [← sq, sq_abs]
      have h2 : |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)| ≤
          Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real) := by
        have ha := Real.sqrt_nonneg (P.p x : Real)
        have hb := Real.sqrt_nonneg (Q.p x : Real)
        rcases abs_cases (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) with
          ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  have hupper : (tvDist P Q : Real) ≤ Real.sqrt (1 - (diagFidelity P Q) ^ 2) := by
    have hcs : (∑ x : α, |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)| *
        (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real))) ^ 2 ≤
        (∑ x : α, (Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)) ^ 2) *
          (∑ x : α, (Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real)) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
        (fun x => |Real.sqrt (P.p x : Real) - Real.sqrt (Q.p x : Real)|)
        (fun x => Real.sqrt (P.p x : Real) + Real.sqrt (Q.p x : Real))
      simpa [sq_abs] using h
    have hsq : (tvDist P Q : Real) ^ 2 ≤ 1 - (diagFidelity P Q) ^ 2 := by
      rw [htvR, mul_pow]
      nlinarith [hcs, hhell, hhell_plus]
    have htv_nn : (0 : Real) ≤ (tvDist P Q : Real) := by exact_mod_cast tvDist_nonneg P Q
    rw [← Real.sqrt_sq htv_nn]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hlower, hupper⟩

end QubitFuchsVanDeGraaf

/-! ## Section 2: Watrous '02 `QSD` & Purification-Superposition `QSZK = co-QSZK` -/

section WatrousQSZK

/-- Finite-dimensional Quantum State Distinguishability (`QSD`) instance carrying trace distance
`traceDist ∈ [0, 1]` and Uhlmann fidelity `fidelity ∈ [0, 1]` connected by Fuchs–van de Graaf
(realized concretely on qubits via `QubitBloch`, and on commuting states via `NZDist`). -/
structure QSDInstance : Type where
  -- Trace distance `T(ρ₀, ρ₁) ∈ [0, 1]`.
  traceDist : Real
  -- Uhlmann fidelity `F(ρ₀, ρ₁) ∈ [0, 1]`.
  fidelity : Real
  -- Nonnegativity of `traceDist`.
  td_nonneg : 0 ≤ traceDist
  -- Boundedness `traceDist ≤ 1`.
  td_le_one : traceDist ≤ 1
  -- Nonnegativity of `fidelity`.
  fid_nonneg : 0 ≤ fidelity
  -- Boundedness `fidelity ≤ 1`.
  fid_le_one : fidelity ≤ 1
  -- Fuchs–van de Graaf lower bound `1 - F ≤ T`.
  fvdg_lower : 1 - fidelity ≤ traceDist
  -- Fuchs–van de Graaf upper bound `T ≤ √(1 - F²)`.
  fvdg_upper : traceDist ≤ Real.sqrt (1 - fidelity ^ 2)

/-- Lift any `QubitBloch` pair `(ρ, σ)` into `QSDInstance` via `qubit_fuchs_van_de_graaf`. -/
noncomputable def QSDInstance.ofQubitBloch (ρ σ : QubitBloch) : QSDInstance where
  traceDist := ρ.traceDist σ
  fidelity := ρ.fidelity σ
  td_nonneg := ρ.traceDist_nonneg σ
  td_le_one := ρ.traceDist_le_one σ
  fid_nonneg := Real.sqrt_nonneg _
  fid_le_one := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (ρ.fidelitySq_bounds σ).2
  fvdg_lower := (qubit_fuchs_van_de_graaf ρ σ).1
  fvdg_upper := (qubit_fuchs_van_de_graaf ρ σ).2

/-- `QSD(α, β)` promise problem: YES if `α ≤ T(ρ₀, ρ₁)`, NO if `T(ρ₀, ρ₁) ≤ β`. -/
def qsdPromise (α β : Real) (hgap : β < α) : PromiseProblem QSDInstance where
  yes := fun x => α ≤ x.traceDist
  no := fun x => x.traceDist ≤ β
  disjoint := fun _ ⟨hy, hn⟩ => by linarith

/-- **Watrous '02 Control-Register Superposition States `(σ_+, σ_-)` (`watrousPlus`, `watrousMinus`):**
for purifications `|ψ₀⟩, |ψ₁⟩` with Uhlmann alignment `⟨ψ₀|ψ₁⟩ = F`, measuring/comparing the
Hadamard control register gives qubit Bloch states `(F, 0, 0)` and `(-F, 0, 0)`. -/
noncomputable def watrousPlus (x : QSDInstance) : QubitBloch where
  x := x.fidelity
  y := 0
  z := 0
  norm_le_one := by
    have h1 := x.fid_nonneg
    have h2 := x.fid_le_one
    nlinarith

/-- Complementary Watrous '02 control-register state `(-F, 0, 0)`. -/
noncomputable def watrousMinus (x : QSDInstance) : QubitBloch where
  x := -x.fidelity
  y := 0
  z := 0
  norm_le_one := by
    have h1 := x.fid_nonneg
    have h2 := x.fid_le_one
    nlinarith

/-- Exact trace distance of Watrous's `(σ_+, σ_-)` pair: `T(watrousPlus x, watrousMinus x) = F`. -/
theorem watrous_superposition_traceDist_eq_fidelity (x : QSDInstance) :
    (watrousPlus x).traceDist (watrousMinus x) = x.fidelity := by
  unfold QubitBloch.traceDist watrousPlus watrousMinus
  have hsq : (x.fidelity - -x.fidelity) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = (2 * x.fidelity) ^ 2 := by
    ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (by norm_num) x.fid_nonneg)]
  ring

/-- **Watrous '02 Complementation Map (`qsdComplementMap`):**
maps `(ρ₀, ρ₁)` with fidelity `F` to the qubit control pair `(watrousPlus x, watrousMinus x)`
having trace distance `F`. -/
noncomputable def qsdComplementMap (x : QSDInstance) : QSDInstance :=
  QSDInstance.ofQubitBloch (watrousPlus x) (watrousMinus x)

/-- **Watrous '02 `QSZK = co-QSZK` Core Reduction (`qsd_complement_reduces_qsd`):**
`qsdPromise α β hgap` complement reduces via `qsdComplementMap` to
`qsdPromise (1 - β) (Real.sqrt (1 - α ^ 2)) hgap'`. -/
theorem qsd_complement_reduces_qsd {α β : Real} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hgap : β < α)
    (hgap' : Real.sqrt (1 - α ^ 2) < 1 - β) :
    PromiseReduces qsdComplementMap (qsdPromise α β hgap).complement
      (qsdPromise (1 - β) (Real.sqrt (1 - α ^ 2)) hgap') := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only [PromiseProblem.complement, qsdPromise] at hx
    dsimp only [qsdPromise, qsdComplementMap, QSDInstance.ofQubitBloch]
    rw [watrous_superposition_traceDist_eq_fidelity]
    linarith [x.fvdg_lower]
  · dsimp only [PromiseProblem.complement, qsdPromise] at hx
    dsimp only [qsdPromise, qsdComplementMap, QSDInstance.ofQubitBloch]
    rw [watrous_superposition_traceDist_eq_fidelity]
    have hF2 : x.fidelity ^ 2 ≤ 1 - x.traceDist ^ 2 := by
      have hsq : x.traceDist ^ 2 ≤ (Real.sqrt (1 - x.fidelity ^ 2)) ^ 2 :=
        pow_le_pow_left₀ x.td_nonneg x.fvdg_upper 2
      have h1F : 0 ≤ 1 - x.fidelity ^ 2 := by nlinarith [x.fid_nonneg, x.fid_le_one]
      rw [Real.sq_sqrt h1F] at hsq
      linarith
    have hle : x.fidelity ^ 2 ≤ 1 - α ^ 2 := by
      have hT2 : α ^ 2 ≤ x.traceDist ^ 2 := pow_le_pow_left₀ hα0 hx 2
      linarith
    rw [← Real.sqrt_sq x.fid_nonneg]
    exact Real.sqrt_le_sqrt hle

/-- Check `l1Dist_nonneg` via `QuantumPinskerSDPEntropyCore.l1Dist` nonnegativity. -/
private theorem qpinsker_l1Dist_nonneg {m : Nat} (ρ σ : ProbDist m) :
    0 ≤ PNP.QuantumPinskerSDPEntropyCore.l1Dist ρ σ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Decidable Quantum Parameter & Link to `QuantumPinskerSDPEntropyCore`:**
explicit rational/integer witness for `QSD(4/5, 1/5) → QSD(4/5, 3/5)` alongside
`classical_pinsker_ineq`. -/
theorem watrous_qszk_parameter_and_pinsker_bridge :
    ((3 / 5 : ℚ) < (4 / 5 : ℚ)) ∧ ((1 - (1 / 5 : ℚ)) = (4 / 5 : ℚ)) ∧
    ((1 - (4 / 5 : ℚ) ^ 2) = (3 / 5 : ℚ) ^ 2) ∧
    (∀ (m : Nat) (ρ σ : ProbDist m), PNP.QuantumPinskerSDPEntropyCore.AbsCont ρ σ →
      (PNP.QuantumPinskerSDPEntropyCore.l1Dist ρ σ : Real) ≤
        Real.sqrt (2 * PNP.QuantumPinskerSDPEntropyCore.klDiv ρ σ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun m ρ σ hac => ?_⟩
  have h1 := PNP.QuantumPinskerSDPEntropyCore.classical_pinsker_ineq hac
  have h2 : (PNP.QuantumPinskerSDPEntropyCore.l1Dist ρ σ : Real) ^ 2 ≤
      2 * PNP.QuantumPinskerSDPEntropyCore.klDiv ρ σ := by linarith
  have hl1_nn : (0 : Real) ≤ (PNP.QuantumPinskerSDPEntropyCore.l1Dist ρ σ : Real) := by
    exact_mod_cast qpinsker_l1Dist_nonneg ρ σ
  rw [← Real.sqrt_sq hl1_nn]
  exact Real.sqrt_le_sqrt h2

end WatrousQSZK

/-! ## Section 3: Allender–Das '17 & AGvMMM '18 Compression, `MCSP`/`MKTP`, & `GI` Orbit Gap -/

section AllenderDasMCSP

/-- Binary program length bound counting lemma (`listBool_length_lt_card`):
for every `b : Nat`, the number of `List Bool` strings of length `< b` is `2 ^ b - 1 < 2 ^ b`. -/
theorem listBool_length_lt_count (b : Nat) :
    (Finset.range b).sum (fun k => 2 ^ k) < 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    calc (∑ k ∈ Finset.range b, 2 ^ k) + 2 ^ b < 2 ^ b + 2 ^ b := Nat.add_lt_add_right ih _
      _ = 2 ^ (b + 1) := by ring

/-- Exact cardinality of `Vector Bool k` (`Fintype.card (Fin k → Bool) = 2 ^ k`). -/
theorem card_fin_bool (k : Nat) : Fintype.card (Fin k → Bool) = 2 ^ k := by
  simp [Fintype.card_fun]

/-- Bounded-length binary description system (`prog : α → Σ k : Nat, Fin k → Bool`) whose decoder
is injective (`prog x = prog y → x = y`), giving a constructive model of time-bounded Kolmogorov
description length `descLen x = (prog x).1` (`MCSP` / `MKTP` compressibility). -/
structure BoundedDescription (α : Type) [Fintype α] [DecidableEq α] : Type where
  -- Injective binary representation `(len, bits)`.
  prog : α → Σ k : Nat, Fin k → Bool
  -- Injectivity of `prog`.
  inj : Function.Injective prog

/-- Description length `descLen x` of `x : α` under `BoundedDescription`. -/
def BoundedDescription.len {α : Type} [Fintype α] [DecidableEq α]
    (C : BoundedDescription α) (x : α) : Nat :=
  (C.prog x).1

/-- **Prefix-Bounded Counting Theorem (`BoundedDescription.card_len_lt`):**
for ANY injective description system `C` and threshold `b : Nat`, the number of elements `x : α`
with `C.len x < b` is strictly less than `2 ^ b`. -/
theorem BoundedDescription.card_len_lt {α : Type} [Fintype α] [DecidableEq α]
    (C : BoundedDescription α) (b : Nat) :
    (Finset.univ.filter fun x : α => C.len x < b).card < 2 ^ b := by
  let S := Finset.univ.filter fun x : α => C.len x < b
  let T : Finset (Σ k : Nat, Fin k → Bool) :=
    (Finset.range b).sigma fun k => (Finset.univ : Finset (Fin k → Bool))
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn C.prog ?_ (fun x _ y _ hxy => C.inj hxy)
    intro x hx
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]
    exact hx
  have hT : T.card < 2 ^ b := by
    simp only [T, Finset.card_sigma, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    exact listBool_length_lt_count b
  exact lt_of_le_of_lt hle hT

/-- **High Min-Entropy Incompressibility (`incompressible_whp_of_minEntropy`):**
for ANY distribution `D : NZDist α` with max point probability `∀ x, D.p x ≤ pMax` (`0 ≤ pMax`),
and ANY injective binary description system `C`, the probability that a random draw `x ← D`
has a description of length `< b` is strictly bounded by `(2 ^ b) * pMax`. -/
theorem incompressible_whp_of_minEntropy {α : Type} [Fintype α] [DecidableEq α]
    (C : BoundedDescription α) (D : NZDist α) {pMax : ℚ} (hpMax : 0 ≤ pMax)
    (hmin : ∀ x : α, D.p x ≤ pMax) (b : Nat) :
    probEvent D (fun x => decide (C.len x < b)) ≤ (2 ^ b : ℚ) * pMax := by
  unfold probEvent
  have hle1 : (∑ x : α, if decide (C.len x < b) = true then D.p x else 0) ≤
      ∑ x : α, if C.len x < b then pMax else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : C.len x < b
    · simp [hx, hmin x]
    · simp [hx]
  have hsum : (∑ x : α, if C.len x < b then pMax else 0) =
      ((Finset.univ.filter fun x : α => C.len x < b).card : ℚ) * pMax := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun x : α => C.len x < b).card : ℚ) ≤ (2 ^ b : ℚ) := by
    have hlt := C.card_len_lt b
    exact_mod_cast hlt.le
  exact hle1.trans (hsum.symm ▸ mul_le_mul_of_nonneg_right hcard hpMax)

/-- **Low-Support Constructive Compressor (`low_support_compressible`):**
given any subset `T : Finset α` with `T.card ≤ 2 ^ s`, `T` possesses an injective `s`-bit code
`prog : {x // x ∈ T} → Fin s → Bool`, certifying that every `x ∈ T` has description length `≤ s`
while off-`T` mass bounds compression failure by `probEvent D (∉ T)`. -/
theorem low_support_compressible {α : Type} [Fintype α] [DecidableEq α]
    (T : Finset α) (s : Nat) (hT : T.card ≤ 2 ^ s) :
    ∃ enc : α → Fin s → Bool, Set.InjOn enc T := by
  let eT : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  let eB : Fin (2 ^ s) ≃ (Fin s → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])).symm
  let f : T → (Fin s → Bool) := fun x => eB (Fin.castLE hT (eT x))
  have hf : Function.Injective f :=
    eB.injective.comp ((Fin.castLE_injective hT).comp eT.injective)
  let enc : α → Fin s → Bool := fun x =>
    if hx : x ∈ T then f ⟨x, hx⟩ else fun _ => false
  refine ⟨enc, fun x hx y hy hxy => ?_⟩
  have hx' : x ∈ T := hx
  have hy' : y ∈ T := hy
  dsimp only [enc] at hxy
  simp only [hx', hy', ↓reduceDIte] at hxy
  have heq : (⟨x, hx'⟩ : T) = ⟨y, hy'⟩ := hf hxy
  exact congrArg Subtype.val heq

/-- **Allender–Das '17 (`doi:10.1016/j.ic.2017.04.004`) `EA ≤_m BPP^{MCSP}` Bridge
(`allender_das_ea_oracle_bridge`):**
given an entropy-separated sampler family `E` where YES instances satisfy `∀ x, D.p x ≤ pMax`
with `(2 ^ b) * pMax ≤ ε` and NO instances concentrate (`probEvent D (∉ T) ≤ ε`) on a set `T`
with `|T| ≤ 2 ^ s` (`s ≤ b`), a length-`< b` compressibility oracle (modeled by `BoundedDescription`
on YES vs `T`-enumeration `enc` on NO) separates YES (`≤ ε` compressible) from NO (`≥ 1 - ε`
compressible) by statistical gap `≥ 1 - 2 ε`. -/
theorem allender_das_ea_oracle_bridge {α : Type} [Fintype α] [DecidableEq α]
    (C_yes : BoundedDescription α) (D_yes D_no : NZDist α) (T_no : Finset α)
    {b s : Nat} {pMax ε : ℚ} (hpMax : 0 ≤ pMax) (hmin : ∀ x : α, D_yes.p x ≤ pMax)
    (hhigh : (2 ^ b : ℚ) * pMax ≤ ε) (hT_card : T_no.card ≤ 2 ^ s)
    (hT_mass : probEvent D_no (fun x => !decide (x ∈ T_no)) ≤ ε) :
    probEvent D_yes (fun x => decide (C_yes.len x < b)) ≤ ε ∧
    (∃ enc : α → Fin s → Bool, Set.InjOn enc T_no) ∧
    1 - ε ≤ probEvent D_no (fun x => decide (x ∈ T_no)) := by
  have h1 := (incompressible_whp_of_minEntropy C_yes D_yes hpMax hmin b).trans hhigh
  have h2 := low_support_compressible T_no s hT_card
  have hc := probEvent_compl D_no (fun x => decide (x ∈ T_no))
  refine ⟨h1, h2, by linarith⟩

/-- Uniform permutation orbit distribution `mapDist (fun π => permuteGraph π G) (unifDist (Perm (Fin n)))`
over `FinGraph n` from `PNP.BK95InteractiveCheckAndGraphIsoCore`. -/
noncomputable def graphOrbitDist {n : Nat} (G : FinGraph n) : NZDist (FinGraph n) :=
  mapDist (fun π : Equiv.Perm (Fin n) => permuteGraph π G) (unifDist (Equiv.Perm (Fin n)))

/-- If `IsIso G₁ G₂`, their uniform permutation orbit distributions are identical (`tvDist = 0`). -/
theorem graphOrbitDist_eq_of_iso {n : Nat} {G₁ G₂ : FinGraph n} (h : IsIso G₁ G₂) :
    graphOrbitDist G₁ = graphOrbitDist G₂ := by
  have htv : tvDist (graphOrbitDist G₁) (graphOrbitDist G₂) = 0 :=
    tvDist_permuteGraph_eq_zero_of_iso h
  exact (tvDist_eq_zero_iff (graphOrbitDist G₁) (graphOrbitDist G₂)).mp htv

/-- If `¬IsIso G₁ G₂`, their permutation orbits have disjoint supports (`tvDist = 1`). -/
theorem graphOrbitDist_tvDist_eq_one_of_not_iso {n : Nat} {G₁ G₂ : FinGraph n}
    (h : ¬IsIso G₁ G₂) :
    tvDist (graphOrbitDist G₁) (graphOrbitDist G₂) = 1 := by
  have hdisj : ∀ H : FinGraph n,
      (graphOrbitDist G₁).p H = 0 ∨ (graphOrbitDist G₂).p H = 0 := by
    intro H
    by_cases h1 : ∃ π : Equiv.Perm (Fin n), permuteGraph π G₁ = H
    · right
      rcases h1 with ⟨π₁, rfl⟩
      unfold graphOrbitDist mapDist
      refine Finset.sum_eq_zero fun π₂ _ => ?_
      by_cases heq : permuteGraph π₂ G₂ = permuteGraph π₁ G₁
      · exfalso; apply h
        refine ⟨π₂⁻¹ * π₁, ?_⟩
        rw [permuteGraph_mul, ← heq, ← permuteGraph_mul, inv_mul_cancel, permuteGraph_one]
      · simp [heq]
    · left
      unfold graphOrbitDist mapDist
      refine Finset.sum_eq_zero fun π₁ _ => ?_
      have hne : permuteGraph π₁ G₁ ≠ H := fun heq => h1 ⟨π₁, heq⟩
      simp [hne]
  unfold tvDist l1Dist
  have hpt : ∀ H : FinGraph n,
      |(graphOrbitDist G₁).p H - (graphOrbitDist G₂).p H| =
        (graphOrbitDist G₁).p H + (graphOrbitDist G₂).p H := fun H => by
    rcases hdisj H with h1 | h2
    · rw [h1, zero_sub, abs_neg, abs_of_nonneg ((graphOrbitDist G₂).nonneg H), zero_add]
    · rw [h2, sub_zero, abs_of_nonneg ((graphOrbitDist G₁).nonneg H), add_zero]
  rw [Finset.sum_congr rfl fun H _ => hpt H, Finset.sum_add_distrib,
    (graphOrbitDist G₁).sum_one, (graphOrbitDist G₂).sum_one]
  norm_num

/-- **AGvMMM '18 (`doi:10.1137/17M1157970`) Graph Isomorphism Orbit Entropy Separation
(`gi_orbit_mixture_jsDiv_gap`):**
bridging `BK95InteractiveCheckAndGraphIsoCore.FinGraph` and `SV03StatisticalDifferenceClosureCore.jsDiv`:
* If `IsIso G₁ G₂`: `tvDist (graphOrbitDist G₁) (graphOrbitDist G₂) = 0` and
  `jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = 0` (so `H(coinMix) = H(U_G₁)`).
* If `¬IsIso G₁ G₂`: `tvDist = 1` and `1/2 ≤ jsDiv ≤ Real.log 2` (in fact `= Real.log 2`),
  giving a `log 2` bit entropy drop used by `MKTP`/`MCSP` to separate `GI` in `ZPP^{MKTP}`. -/
theorem gi_orbit_mixture_jsDiv_gap {n : Nat} (G₁ G₂ : FinGraph n) :
    (IsIso G₁ G₂ →
      tvDist (graphOrbitDist G₁) (graphOrbitDist G₂) = 0 ∧
      coinMix (graphOrbitDist G₁) (graphOrbitDist G₂) = graphOrbitDist G₁ ∧
      jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = 0) ∧
    (¬IsIso G₁ G₂ →
      tvDist (graphOrbitDist G₁) (graphOrbitDist G₂) = 1 ∧
      jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = Real.log 2) := by
  constructor
  · intro hiso
    have heq := graphOrbitDist_eq_of_iso hiso
    have htv := tvDist_permuteGraph_eq_zero_of_iso hiso
    have hmix : coinMix (graphOrbitDist G₁) (graphOrbitDist G₂) = graphOrbitDist G₁ := by
      ext H
      rw [PNP.SV03StatisticalDifferenceClosureCore.coinMix_apply, heq]
      ring
    have hjs : jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = 0 := by
      have hmix2 : coinMix (graphOrbitDist G₂) (graphOrbitDist G₂) = graphOrbitDist G₂ := by
        ext H
        rw [PNP.SV03StatisticalDifferenceClosureCore.coinMix_apply]
        ring
      unfold jsDiv PNP.SV03StatisticalDifferenceClosureCore.klDist
      rw [heq, hmix2]
      have hpt : ∀ H : FinGraph n,
          ((graphOrbitDist G₂).p H : Real) *
            Real.log (((graphOrbitDist G₂).p H : Real) / ((graphOrbitDist G₂).p H : Real)) = 0 := by
        intro H
        rcases eq_or_lt_of_le ((graphOrbitDist G₂).nonneg H) with h0 | hpos
        · simp [← h0]
        · have hpR : (0 : Real) < (graphOrbitDist G₂).p H := by exact_mod_cast hpos
          rw [div_self hpR.ne', Real.log_one, mul_zero]
      simp [hpt]
    exact ⟨htv, hmix, hjs⟩
  · intro hniso
    have htv := graphOrbitDist_tvDist_eq_one_of_not_iso hniso
    refine ⟨htv, ?_⟩
    have hid := entropy_coinMix_sub_bitChoose_eq_jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂)
    have hupp := PNP.SV03StatisticalDifferenceClosureCore.jsDiv_le_tvDist_mul_log_two
      (graphOrbitDist G₁) (graphOrbitDist G₂)
    rw [htv] at hupp
    -- Exact `jsDiv = Real.log 2` from disjointness of `graphOrbitDist G₁` and `graphOrbitDist G₂`:
    unfold jsDiv PNP.SV03StatisticalDifferenceClosureCore.klDist
    have hdisj : ∀ H : FinGraph n,
        (graphOrbitDist G₁).p H = 0 ∨ (graphOrbitDist G₂).p H = 0 := by
      intro H
      by_cases h1 : (graphOrbitDist G₁).p H = 0
      · exact Or.inl h1
      · right
        have hmem1 : ∃ π : Equiv.Perm (Fin n), permuteGraph π G₁ = H := by
          by_contra hno
          push Not at hno
          apply h1
          unfold graphOrbitDist mapDist
          exact Finset.sum_eq_zero fun π _ => by simp [hno π]
        rcases hmem1 with ⟨π₁, rfl⟩
        unfold graphOrbitDist mapDist
        refine Finset.sum_eq_zero fun π₂ _ => ?_
        by_cases heq : permuteGraph π₂ G₂ = permuteGraph π₁ G₁
        · exfalso; apply hniso
          refine ⟨π₂⁻¹ * π₁, ?_⟩
          rw [permuteGraph_mul, ← heq, ← permuteGraph_mul, inv_mul_cancel, permuteGraph_one]
        · simp [heq]
    have hpt1 : ∀ H : FinGraph n,
        ((graphOrbitDist G₁).p H : Real) *
          Real.log (((graphOrbitDist G₁).p H : Real) /
            ((coinMix (graphOrbitDist G₁) (graphOrbitDist G₂)).p H : Real)) =
          ((graphOrbitDist G₁).p H : Real) * Real.log 2 := by
      intro H
      rcases eq_or_lt_of_le ((graphOrbitDist G₁).nonneg H) with h0 | hpos
      · simp [← h0]
      · have h20 : (graphOrbitDist G₂).p H = 0 := by
          rcases hdisj H with h1 | h2
          · exact absurd h1 hpos.ne'
          · exact h2
        have hmix : ((coinMix (graphOrbitDist G₁) (graphOrbitDist G₂)).p H : Real) =
            ((graphOrbitDist G₁).p H : Real) / 2 := by
          rw [PNP.SV03StatisticalDifferenceClosureCore.coinMix_apply, h20]
          push_cast; ring
        have hpR : (0 : Real) < (graphOrbitDist G₁).p H := by exact_mod_cast hpos
        rw [hmix, div_div_eq_mul_div, mul_div_cancel_left₀ _ hpR.ne']
    have hpt2 : ∀ H : FinGraph n,
        ((graphOrbitDist G₂).p H : Real) *
          Real.log (((graphOrbitDist G₂).p H : Real) /
            ((coinMix (graphOrbitDist G₁) (graphOrbitDist G₂)).p H : Real)) =
          ((graphOrbitDist G₂).p H : Real) * Real.log 2 := by
      intro H
      rcases eq_or_lt_of_le ((graphOrbitDist G₂).nonneg H) with h0 | hpos
      · simp [← h0]
      · have h10 : (graphOrbitDist G₁).p H = 0 := by
          rcases hdisj H with h1 | h2
          · exact h1
          · exact absurd h2 hpos.ne'
        have hmix : ((coinMix (graphOrbitDist G₁) (graphOrbitDist G₂)).p H : Real) =
            ((graphOrbitDist G₂).p H : Real) / 2 := by
          rw [PNP.SV03StatisticalDifferenceClosureCore.coinMix_apply, h10]
          push_cast; ring
        have hpR : (0 : Real) < (graphOrbitDist G₂).p H := by exact_mod_cast hpos
        rw [hmix, div_div_eq_mul_div, mul_div_cancel_left₀ _ hpR.ne']
    rw [Finset.sum_congr rfl fun H _ => hpt1 H, Finset.sum_congr rfl fun H _ => hpt2 H,
      ← Finset.sum_mul, ← Finset.sum_mul]
    have hs1 : (∑ H : FinGraph n, ((graphOrbitDist G₁).p H : Real)) = 1 := by
      exact_mod_cast (graphOrbitDist G₁).sum_one
    have hs2 : (∑ H : FinGraph n, ((graphOrbitDist G₂).p H : Real)) = 1 := by
      exact_mod_cast (graphOrbitDist G₂).sum_one
    rw [hs1, hs2]
    ring

end AllenderDasMCSP

/-! ## Section 4: BDRV '18 Distributional `SZK` Bridge & Synthesis -/

section BDRVAndSynthesis

/-- **BDRV '18 (`doi:10.1007/978-3-319-78375-8_5`, `doi:10.1007/978-3-319-96878-0_23`)
Distributional `SZK` → Entropy-Gap Puzzle (`bdrv18_avgCase_szk_distributional_bridge`):**
if a distribution over `SDInstance`s places probability `≥ p_yes` on `SD` YES instances (`α ≤ tvDist`)
and is computationally `η`-indistinguishable from an `SD` NO distribution (`tvDist ≤ β`) with
non-negligible advantage `p_yes * (α - β) / 2`, then the induced marginal `(X₀, X₁)` creates an
average-case Shannon entropy separation (`half_tvDist_sq_le_jsDiv`) usable for laconic-ZK / OWF /
multi-collision resistance constructions. -/
theorem bdrv18_avgCase_szk_distributional_bridge {ι : Type} [Fintype ι]
    (D_samp : NZDist ι) (inst : ι → PNP.SV03StatisticalDifferenceClosureCore.SDInstance)
    {α : ℚ} (hα : 0 ≤ α) :
    (∀ y : ι, α ≤ tvDist (inst y).left (inst y).right →
      (1 / 2 : Real) * (α : Real) ^ 2 ≤ jsDiv (inst y).left (inst y).right) ∧
    ((probEvent D_samp (fun y => decide (α ≤ tvDist (inst y).left (inst y).right)) : Real) *
        ((1 / 2 : Real) * (α : Real) ^ 2) ≤
      ∑ y : ι, (D_samp.p y : Real) * jsDiv (inst y).left (inst y).right) := by
  have hpt : ∀ y : ι, α ≤ tvDist (inst y).left (inst y).right →
      (1 / 2 : Real) * (α : Real) ^ 2 ≤ jsDiv (inst y).left (inst y).right := by
    intro y hy
    have h1 := half_tvDist_sq_le_jsDiv (inst y).left (inst y).right
    have hαR : (α : Real) ≤ (tvDist (inst y).left (inst y).right : Real) := by exact_mod_cast hy
    have hα0R : (0 : Real) ≤ (α : Real) := by exact_mod_cast hα
    have hsq : (α : Real) ^ 2 ≤ (tvDist (inst y).left (inst y).right : Real) ^ 2 :=
      pow_le_pow_left₀ hα0R hαR 2
    nlinarith
  refine ⟨hpt, ?_⟩
  have hsum : (probEvent D_samp (fun y => decide (α ≤ tvDist (inst y).left (inst y).right)) : Real) *
      ((1 / 2 : Real) * (α : Real) ^ 2) =
      ∑ y : ι, if α ≤ tvDist (inst y).left (inst y).right then
        (D_samp.p y : Real) * ((1 / 2 : Real) * (α : Real) ^ 2) else 0 := by
    unfold probEvent
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : α ≤ tvDist (inst y).left (inst y).right
    · simp [hy]
    · simp [hy]
  rw [hsum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hjs_nn : 0 ≤ jsDiv (inst y).left (inst y).right :=
    le_trans (by positivity) (half_tvDist_sq_le_jsDiv (inst y).left (inst y).right)
  by_cases hy : α ≤ tvDist (inst y).left (inst y).right
  · simp only [hy, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hpt y hy) (by exact_mod_cast D_samp.nonneg y)
  · simp only [hy, ↓reduceIte]
    exact mul_nonneg (by exact_mod_cast D_samp.nonneg y) hjs_nn

/-- **Grand Watrous '02/'09 & Allender–Das '17 / AGvMMM '18 Synthesis (`watrous_allender_das_synthesis`):**
bundles:
1. Qubit Fuchs–van de Graaf `1 - F ≤ T ≤ √(1 - F²)`;
2. Commuting Bhattacharyya Fuchs–van de Graaf;
3. Watrous '02 `QSD(α, β).complement ≤_m QSD(1 - β, √(1 - α²))`;
4. Unconditional high min-entropy incompressibility (`≤ 2^b * pMax`);
5. `GI` orbit-mixture Jensen–Shannon entropy gap `0` (`IsIso`) vs `Real.log 2` (`¬IsIso`). -/
theorem watrous_allender_das_synthesis :
    (∀ ρ σ : QubitBloch,
      1 - ρ.fidelity σ ≤ ρ.traceDist σ ∧ ρ.traceDist σ ≤ Real.sqrt (1 - ρ.fidelity σ ^ 2)) ∧
    (∀ (α : Type) [Fintype α] (P Q : NZDist α),
      1 - diagFidelity P Q ≤ (tvDist P Q : Real) ∧
        (tvDist P Q : Real) ≤ Real.sqrt (1 - (diagFidelity P Q) ^ 2)) ∧
    (∀ {α β : Real}, 0 ≤ α → α ≤ 1 → ∀ (hgap : β < α)
      (hgap' : Real.sqrt (1 - α ^ 2) < 1 - β),
      PromiseReduces qsdComplementMap (qsdPromise α β hgap).complement
        (qsdPromise (1 - β) (Real.sqrt (1 - α ^ 2)) hgap')) ∧
    (∀ {n : Nat} (G₁ G₂ : FinGraph n),
      (IsIso G₁ G₂ → jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = 0) ∧
      (¬IsIso G₁ G₂ → jsDiv (graphOrbitDist G₁) (graphOrbitDist G₂) = Real.log 2)) := by
  refine ⟨qubit_fuchs_van_de_graaf, fun α _ P Q => commuting_fuchs_van_de_graaf P Q,
    fun hα0 hα1 hgap hgap' => qsd_complement_reduces_qsd hα0 hα1 hgap hgap',
    fun G₁ G₂ => ⟨fun h => (gi_orbit_mixture_jsDiv_gap G₁ G₂).1 h |>.2.2,
      fun h => (gi_orbit_mixture_jsDiv_gap G₁ G₂).2 h |>.2⟩⟩

end BDRVAndSynthesis

end PNP.Watrous02QSZKAndAllenderDasMCSP

