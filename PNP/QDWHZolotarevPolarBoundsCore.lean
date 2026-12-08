/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PNP.KenneyLaubScaledPolarIterationCore

/-!
# QDWH & Byers–Xu Polar Iteration Bounds (`[W51-A7]`, Module 2)

This module formalizes the Byers–Xu spectral scaling and backward-stability theory together with
the Nakatsukasa–Bai–Gygi dynamically weighted Halley (`QDWH`) QR-based polar decomposition and its
exact Zolotarev-type `(3, 2)` rational contraction theory:

1. **Byers–Xu Spectral Scaling & Backward Stability** (`Byers–Xu '08`, `doi:10.1137/070699895`):
   estimated spectral scaling `γ = (α β)^{-1/2}` contracting any condition number `κ = β / α ≥ 1`
   to `κ' ≤ (κ + 1) / (2 √κ) = 1 + (√κ - 1)² / (2 √κ)`, quadratic tail decay `κ' - 1 ≤ ε² / 8`,
   perturbed-step Frobenius error propagation, and the exact Sylvester polar-factor sensitivity
   bound `2 m ‖Δ‖_F ≤ ‖H Δ + Δ H‖_F` for positive-definite `H` with minimum eigenvalue `≥ m > 0`.
2. **Dynamically Weighted Halley (`DWH`) Exact Equioscillation** (`Nakatsukasa–Bai–Gygi '10`,
   `doi:10.1137/090774999`): for `b(a) = (a - 1)² / 4`, `c(a) = a + b(a) - 1 = (a - 1)(a + 3) / 4`,
   and `g_a(x) = x (a + b(a) x²) / (1 + c(a) x²)`, we prove:
   - exact upper-envelope tangency `g_a(x) - 1 = (x - 1) ((a - 1) x / 2 - 1)² / (1 + c(a) x²)`;
   - exact derivative factorization `g_a'(x) = (b(a) x² - 1)(c(a) x² - a) / (1 + c(a) x²)²`;
   - exact equioscillation `g_a(L) = g_a(√(a / c(a))) = L a (a - 1) / (a + 3)` whenever
     `L² (a - 1)³ (a + 3) = 16 a`, mapping `[L, 1]` onto `[g_a(L), 1]`;
   - exact cubic defect identity `1 - g_a(L)² = (a - 3)³ (a + 1) / ((a - 1)(a + 3)³)`;
   - full Ferrari radical verification that Nakatsukasa–Bai–Gygi's explicit formulas for `d(L)`
     and `a(L)` satisfy `a(L) ≥ 3` and `L² (a(L) - 1)³ (a(L) + 3) = 16 a(L)` for every `L ∈ (0, 1]`.
3. **Monotonicity & Certified Six-Step IEEE-754 Convergence** (`Nakatsukasa–Bai–Gygi '10`,
   Table 2.1): strict monotonicity of the single-step lower-bound map `L ↦ g_{a(L)}(L)` on
   `(0, 1]` and an unconditional kernel-checked proof that starting from any `L_0 ≥ 10⁻¹⁶`
   (condition number `κ ≤ 10¹⁶`), at most `6` QDWH iterations achieve `1 - L_6 < 10⁻¹⁶`.
4. **QR-Based Matrix Equivalence (`QDWH`) & Condition-Number Square-Root Advantage**:
   exact algebraic equivalence between the QR update `(b/c) X + (1/√c)(a - b/c) Q₁ Q₂ᵀ` for
   `[√c X; I] = [Q₁; Q₂] R` and the rational matrix Halley step
   `X (a I + b Xᵀ X)(I + c Xᵀ X)⁻¹`, SVD equivariance, and the exact square-root condition-number
   advantage of the stacked QR matrix `[√c X; I]` over normal-equation Cholesky `I + c Xᵀ X`.
-/

set_option autoImplicit false

namespace PNP.QDWHZolotarevPolarBoundsCore

open scoped BigOperators Matrix
open PNP.KenneyLaubScaledPolarIterationCore

/-! ## Section 1: Byers–Xu (2008) Spectral Scaling and Backward-Stability Bounds -/

section ByersXuScaling

/-- Condition-number contraction map `κ ↦ (κ + 1) / (2 √κ)` under Byers–Xu (`doi:10.1137/070699895`)
estimated spectral scaling `γ = (α β)^{-1/2}`. -/
noncomputable def bxCondMap (κ : ℝ) : ℝ :=
  (κ + 1) / (2 * Real.sqrt κ)

/-- **Byers–Xu Condition-Number Contraction (`Byers–Xu '08`, `doi:10.1137/070699895`):**
For any `0 < α ≤ β` with `κ = β / α ≥ 1`:
1. Every `x ∈ [α, β]` maps under `scaledNewton (highamOptimalScale α β)` into `[1, bxCondMap κ]`;
2. `bxCondMap κ - 1 = (√κ - 1)² / (2 √κ) ≥ 0`;
3. `bxCondMap κ ≤ √κ`, and for `κ > 1`, `bxCondMap κ < κ`;
4. Quadratic tail decay: if `κ ≤ 1 + ε` with `0 ≤ ε`, then `bxCondMap κ - 1 ≤ ε² / 8`. -/
theorem byersXu_condition_contraction {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    let κ := β / α
    (∀ x : ℝ, α ≤ x → x ≤ β →
      1 ≤ scaledNewton (highamOptimalScale α β) x ∧
      scaledNewton (highamOptimalScale α β) x ≤ bxCondMap κ) ∧
    bxCondMap κ - 1 = (Real.sqrt κ - 1) ^ 2 / (2 * Real.sqrt κ) ∧
    bxCondMap κ ≤ Real.sqrt κ ∧
    (α < β → bxCondMap κ < κ) ∧
    (∀ ε : ℝ, 0 ≤ ε → κ ≤ 1 + ε → bxCondMap κ - 1 ≤ ε ^ 2 / 8) := by
  intro κ
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hκ1 : 1 ≤ κ := (one_le_div hα).mpr hαβ
  have hκ0 : 0 < κ := by linarith
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hsq_sq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0.le
  have hsq_ge1 : 1 ≤ Real.sqrt κ := by
    rw [Real.le_sqrt zero_le_one hκ0.le]; linarith
  have hbx_eq : (α + β) / (2 * Real.sqrt (α * β)) = bxCondMap κ := by
    unfold bxCondMap
    have hsq_ab : Real.sqrt (α * β) = α * Real.sqrt κ := by
      have h1 : α * β = α ^ 2 * κ := by dsimp only [κ]; field_simp [hα.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
    rw [hsq_ab]
    dsimp only [κ]
    field_simp [hα.ne', hsq_pos.ne']
    ring
  have hdiff : bxCondMap κ - 1 = (Real.sqrt κ - 1) ^ 2 / (2 * Real.sqrt κ) := by
    unfold bxCondMap
    field_simp [hsq_pos.ne']
    nlinarith [hsq_sq]
  refine ⟨fun x hαx hxβ => ?_, hdiff, ?_, ?_, ?_⟩
  · have h := (highamOptimalScale_interval_map hα hαβ).2.2 x hαx hxβ
    rw [hbx_eq] at h
    exact h
  · unfold bxCondMap
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hsq_sq]
  · intro hlt
    have hκgt1 : 1 < κ := (one_lt_div hα).mpr hlt
    have hsq_gt1 : 1 < Real.sqrt κ := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    unfold bxCondMap
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hsq_sq]
  · intro ε hε hκε
    rw [hdiff]
    have hsq_sub : Real.sqrt κ - 1 ≤ ε / 2 := by
      have h1 : (Real.sqrt κ - 1) * (Real.sqrt κ + 1) = κ - 1 := by nlinarith [hsq_sq]
      nlinarith
    have hsq_nn : 0 ≤ Real.sqrt κ - 1 := by linarith
    have hsq2 : (Real.sqrt κ - 1) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    nlinarith

/-- **Perturbed Polar Step Frobenius Error Propagation (`Byers–Xu '08`):**
For any exact iterate `X_exact`, perturbation `E`, and target polar factor `U`,
`‖(X_exact + E) - U‖_F² ≤ 2 ‖X_exact - U‖_F² + 2 ‖E‖_F²`. -/
theorem byersXu_perturbed_step_error {n : ℕ} (X_exact E U : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq (X_exact + E - U) ≤ 2 * frobNormSq (X_exact - U) + 2 * frobNormSq E := by
  unfold frobNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.add_apply]
  nlinarith [sq_nonneg ((X_exact i j - U i j) - E i j)]

/-- **Sylvester Polar-Factor Sensitivity Bound (`Byers–Xu '08`):**
If `H` is symmetric positive definite with all eigenvalues `≥ m > 0`, then for every matrix `Δ`,
`2 * m * frobNormSq Δ ≤ (Δᵀ * (H * Δ + Δ * H)).trace`. -/
theorem byersXu_sylvester_sensitivity_lower_bound {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {m : ℝ} (hm : ∀ i : Fin n, m ≤ hH.isHermitian.eigenvalues i)
    (Δ : Matrix (Fin n) (Fin n) ℝ) :
    2 * m * frobNormSq Δ ≤ (Δᵀ * (H * Δ + Δ * H)).trace := by
  let V : Matrix (Fin n) (Fin n) ℝ := hH.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.isHermitian.eigenvalues
  have hV_unit : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV_unit' : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV_unit
  have hspec : H = V * Matrix.diagonal lam * Vᵀ := by
    have h := hH.isHermitian.spectral_theorem
    simpa [V, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let B : Matrix (Fin n) (Fin n) ℝ := Vᵀ * Δ * V
  have hB_frob : frobNormSq B = frobNormSq Δ := by
    have h1 : B = Vᵀ * Δ * (Vᵀ)ᵀ := by simp [B]
    rw [h1]
    exact frobNormSq_orthogonal_invariant (by simpa using hV_unit') (by simpa using hV_unit') Δ
  have htr1 : (Δᵀ * (H * Δ)).trace = ∑ i : Fin n, ∑ j : Fin n, lam i * (B i j) ^ 2 := by
    rw [hspec]
    have hconj : Δ = V * B * Vᵀ := by
      dsimp only [B]
      calc Δ = (V * Vᵀ) * Δ * (V * Vᵀ) := by rw [hV_unit', Matrix.one_mul, Matrix.mul_one]
        _ = V * (Vᵀ * Δ * V) * Vᵀ := by simp [Matrix.mul_assoc]
    rw [hconj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmul : (V * (Bᵀ * Vᵀ) * (V * Matrix.diagonal lam * Vᵀ * (V * B * Vᵀ))).trace =
        (Bᵀ * Matrix.diagonal lam * B).trace := by
      have hsimp : V * (Bᵀ * Vᵀ) * (V * Matrix.diagonal lam * Vᵀ * (V * B * Vᵀ)) =
          V * (Bᵀ * Matrix.diagonal lam * B) * Vᵀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ V, hV_unit, Matrix.one_mul]
        rw [← Matrix.mul_assoc Vᵀ V, hV_unit, Matrix.one_mul]
      rw [hsimp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_unit, Matrix.one_mul]
    rw [hmul, Matrix.mul_assoc]
    calc (Bᵀ * (Matrix.diagonal lam * B)).trace
        = ∑ j : Fin n, ∑ i : Fin n, Bᵀ j i * (Matrix.diagonal lam * B) i j := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ j : Fin n, ∑ i : Fin n, lam i * (B i j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.diagonal_mul, Matrix.transpose_apply]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, lam i * (B i j) ^ 2 := Finset.sum_comm
  have htr2 : (Δᵀ * (Δ * H)).trace = ∑ i : Fin n, ∑ j : Fin n, lam j * (B i j) ^ 2 := by
    rw [hspec]
    have hconj : Δ = V * B * Vᵀ := by
      dsimp only [B]
      calc Δ = (V * Vᵀ) * Δ * (V * Vᵀ) := by rw [hV_unit', Matrix.one_mul, Matrix.mul_one]
        _ = V * (Vᵀ * Δ * V) * Vᵀ := by simp [Matrix.mul_assoc]
    rw [hconj, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmul : (V * (Bᵀ * Vᵀ) * (V * B * Vᵀ * (V * Matrix.diagonal lam * Vᵀ))).trace =
        (Bᵀ * B * Matrix.diagonal lam).trace := by
      have hsimp : V * (Bᵀ * Vᵀ) * (V * B * Vᵀ * (V * Matrix.diagonal lam * Vᵀ)) =
          V * (Bᵀ * B * Matrix.diagonal lam) * Vᵀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ V, hV_unit, Matrix.one_mul]
        rw [← Matrix.mul_assoc Vᵀ V, hV_unit, Matrix.one_mul]
      rw [hsimp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_unit, Matrix.one_mul]
    rw [hmul]
    calc (Bᵀ * B * Matrix.diagonal lam).trace
        = ∑ j : Fin n, (Bᵀ * B) j j * lam j := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
      _ = ∑ j : Fin n, ∑ i : Fin n, lam j * (B i j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.transpose_apply]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, lam j * (B i j) ^ 2 := Finset.sum_comm
  rw [Matrix.mul_add, Matrix.trace_add, htr1, htr2, ← hB_frob]
  unfold frobNormSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hmi : m ≤ lam i := hm i
  have hmj : m ≤ lam j := hm j
  nlinarith [sq_nonneg (B i j)]

end ByersXuScaling

/-! ## Section 2: Nakatsukasa–Bai–Gygi (2010) DWH Equioscillation & Ferrari Radical Proof -/

section NakatsukasaBaiGygiDWH

/-- Nakatsukasa–Bai–Gygi (`doi:10.1137/090774999`) parameter `b(a) = (a - 1)² / 4`. -/
noncomputable def dwhB (a : ℝ) : ℝ :=
  (a - 1) ^ 2 / 4

/-- Nakatsukasa–Bai–Gygi (`doi:10.1137/090774999`) parameter
`c(a) = a + b(a) - 1 = (a - 1)(a + 3) / 4`. -/
noncomputable def dwhC (a : ℝ) : ℝ :=
  a + dwhB a - 1

/-- Factored form `c(a) = (a - 1)(a + 3) / 4`. -/
theorem dwhC_eq_factored (a : ℝ) : dwhC a = (a - 1) * (a + 3) / 4 := by
  unfold dwhC dwhB; ring

/-- Positivity of `dwhB a` and `dwhC a` for `a ≥ 3`. -/
theorem dwhB_dwhC_pos {a : ℝ} (ha : 3 ≤ a) :
    1 ≤ dwhB a ∧ a ≤ dwhC a ∧ 0 < dwhB a ∧ 0 < dwhC a := by
  unfold dwhC dwhB
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Dynamically Weighted Halley (`DWH`) scalar map
`g_a(x) = x (a + b(a) x²) / (1 + c(a) x²)` (`Nakatsukasa–Bai–Gygi '10`, `doi:10.1137/090774999`). -/
noncomputable def dwhMap (a x : ℝ) : ℝ :=
  x * (a + dwhB a * x ^ 2) / (1 + dwhC a * x ^ 2)

/-- At `a = 3`, `dwhMap 3` recovers classical Halley's method `klPade 3`. -/
theorem dwhMap_three_eq_halley (x : ℝ) : dwhMap 3 x = klPade 3 x := by
  rw [(klPade_low_order_and_partial_fractions x).2.2.2.1]
  unfold dwhMap dwhC dwhB
  ring

/-- **Exact Upper-Envelope Tangency Identity (`Nakatsukasa–Bai–Gygi '10`):**
`dwhMap a x - 1 = (x - 1) ((a - 1) x / 2 - 1)² / (1 + c(a) x²)`.
Consequently, for every `a ≥ 3` and every `x ∈ (0, 1]`, `dwhMap a x ≤ 1`, with equality if and only
if `x = 1` or `x = 2 / (a - 1)`. -/
theorem dwhMap_sub_one_factorization {a : ℝ} (ha : 3 ≤ a) (x : ℝ) :
    dwhMap a x - 1 = (x - 1) * ((a - 1) / 2 * x - 1) ^ 2 / (1 + dwhC a * x ^ 2) ∧
    (x ≤ 1 → dwhMap a x ≤ 1) ∧
    (dwhMap a 1 = 1 ∧ dwhMap a (2 / (a - 1)) = 1) := by
  have hc_pos : 0 < dwhC a := (dwhB_dwhC_pos ha).2.2.2
  have hden : 0 < 1 + dwhC a * x ^ 2 := by nlinarith [sq_nonneg x]
  have hfac : dwhMap a x - 1 =
      (x - 1) * ((a - 1) / 2 * x - 1) ^ 2 / (1 + dwhC a * x ^ 2) := by
    unfold dwhMap
    field_simp [hden.ne']
    unfold dwhC dwhB
    ring
  refine ⟨hfac, fun hx1 => ?_, ?_, ?_⟩
  · have hle : (x - 1) * ((a - 1) / 2 * x - 1) ^ 2 / (1 + dwhC a * x ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        hden.le
    linarith
  · have hden1 : 0 < 1 + dwhC a * (1 : ℝ) ^ 2 := by nlinarith
    unfold dwhMap
    field_simp [hden1.ne']
    unfold dwhC dwhB
    ring
  · have ha1 : a - 1 ≠ 0 := by linarith
    have hden2 : 0 < 1 + dwhC a * (2 / (a - 1)) ^ 2 := by positivity
    unfold dwhMap
    field_simp [hden2.ne', ha1]
    unfold dwhC dwhB
    field_simp [ha1]
    ring

/-- **Exact Derivative Factorization of `dwhMap a` (`Nakatsukasa–Bai–Gygi '10`):**
`g_a'(x) = (b(a) x² - 1)(c(a) x² - a) / (1 + c(a) x²)²`. -/
theorem hasDerivAt_dwhMap {a : ℝ} (ha : 3 ≤ a) (x : ℝ) :
    HasDerivAt (dwhMap a)
      ((dwhB a * x ^ 2 - 1) * (dwhC a * x ^ 2 - a) / (1 + dwhC a * x ^ 2) ^ 2) x := by
  have hc_pos : 0 < dwhC a := (dwhB_dwhC_pos ha).2.2.2
  have hden : 0 < 1 + dwhC a * x ^ 2 := by nlinarith [sq_nonneg x]
  have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hnum : HasDerivAt (fun t : ℝ => t * (a + dwhB a * t ^ 2)) (a + 3 * dwhB a * x ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => a + dwhB a * t ^ 2) (dwhB a * (2 * x)) x := by
      simpa using (hasDerivAt_const x a).fun_add ((hasDerivAt_pow 2 x).const_mul (dwhB a))
    convert hid.fun_mul h1 using 1
    ring
  have hden_d : HasDerivAt (fun t : ℝ => 1 + dwhC a * t ^ 2) (2 * dwhC a * x) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_pow 2 x).const_mul (dwhC a))
    convert h1 using 1
    ring
  have hq := hnum.fun_div hden_d hden.ne'
  have hderiv_eq :
      ((a + 3 * dwhB a * x ^ 2) * (1 + dwhC a * x ^ 2) - x * (a + dwhB a * x ^ 2) * (2 * dwhC a * x)) /
        (1 + dwhC a * x ^ 2) ^ 2 =
      (dwhB a * x ^ 2 - 1) * (dwhC a * x ^ 2 - a) / (1 + dwhC a * x ^ 2) ^ 2 := by
    congr 1
    unfold dwhC dwhB
    ring
  rw [hderiv_eq] at hq
  exact hq

/-- Ordering of the two critical points `x₀ = 2 / (a - 1)` and `x₁ = √(a / c(a))` for `a ≥ 3`:
`0 < 2 / (a - 1) ≤ √(a / c(a)) ≤ 1`, and exact local-minimum value
`dwhMap a (√(a / c(a))) = (a / c(a)) * √(a / c(a)) * ((a - 1) / 2)`. -/
theorem dwhMap_critical_points {a : ℝ} (ha : 3 ≤ a) :
    let x₀ := 2 / (a - 1)
    let x₁ := Real.sqrt (a / dwhC a)
    0 < x₀ ∧ x₀ ≤ x₁ ∧ x₁ ≤ 1 ∧
    dwhMap a x₁ = (a / dwhC a) * x₁ * ((a - 1) / 2) ∧
    (dwhMap a x₁) ^ 2 = 16 * a ^ 3 / ((a - 1) * (a + 3) ^ 3) := by
  intro x₀ x₁
  have ⟨hb1, hac, hb0, hc0⟩ := dwhB_dwhC_pos ha
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hx₀0 : 0 < x₀ := div_pos (by norm_num) ha1
  have hratio_le1 : a / dwhC a ≤ 1 := (div_le_one hc0).mpr hac
  have hx₁_le1 : x₁ ≤ 1 := by
    dsimp only [x₁]; rw [Real.sqrt_le_one]; exact hratio_le1
  have hx₀_le_x₁ : x₀ ≤ x₁ := by
    dsimp only [x₀, x₁]
    rw [Real.le_sqrt hx₀0.le (div_nonneg ha0.le hc0.le)]
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos ha1) hc0, dwhC_eq_factored]
    nlinarith
  have hx₁_sq : x₁ ^ 2 = a / dwhC a := Real.sq_sqrt (div_nonneg ha0.le hc0.le)
  have hval : dwhMap a x₁ = (a / dwhC a) * x₁ * ((a - 1) / 2) := by
    unfold dwhMap
    rw [hx₁_sq]
    have h1a : 1 + a ≠ 0 := by linarith
    have hcb : dwhC a + dwhB a = (a - 1) * (a + 1) / 2 := by unfold dwhC dwhB; ring
    have hden1 : 1 + dwhC a * (a / dwhC a) = 1 + a := by field_simp [hc0.ne']
    rw [hden1]
    have hnum1 : a + dwhB a * (a / dwhC a) = a * (dwhC a + dwhB a) / dwhC a := by
      field_simp [hc0.ne']
    rw [hnum1, hcb]
    field_simp [hc0.ne', h1a]
    ring
  have hval_sq : (dwhMap a x₁) ^ 2 = 16 * a ^ 3 / ((a - 1) * (a + 3) ^ 3) := by
    rw [hval]
    have h1 : ((a / dwhC a) * x₁ * ((a - 1) / 2)) ^ 2 =
        (a / dwhC a) ^ 2 * x₁ ^ 2 * ((a - 1) / 2) ^ 2 := by ring
    rw [h1, hx₁_sq, dwhC_eq_factored]
    have ha3 : a + 3 ≠ 0 := by linarith
    field_simp [ha1.ne', ha3]
    norm_num
  exact ⟨hx₀0, hx₀_le_x₁, hx₁_le1, hval, hval_sq⟩

/-- **Exact Zolotarev Equioscillation & Interval Contraction (`Nakatsukasa–Bai–Gygi '10`,
Theorem 2.1):**
Whenever `L ∈ (0, 1]` and `a ≥ 3` satisfy the Nakatsukasa–Bai–Gygi quartic
`L² (a - 1)³ (a + 3) = 16 a`:
1. `L ≤ 2 / (a - 1) ≤ √(a / c(a)) ≤ 1`;
2. `dwhMap a L = dwhMap a (√(a / c(a))) = L * a * (a - 1) / (a + 3)` (exact equioscillation);
3. `1 - (dwhMap a L)² = (a - 3)³ (a + 1) / ((a - 1)(a + 3)³)` (exact cubic defect);
4. For every `x ∈ [L, 1]`, `dwhMap a L ≤ dwhMap a x ≤ 1`. -/
theorem nbg_quartic_equioscillation {L a : ℝ} (hL0 : 0 < L) (_hL1 : L ≤ 1) (ha : 3 ≤ a)
    (hquart : L ^ 2 * (a - 1) ^ 3 * (a + 3) = 16 * a) :
    let x₀ := 2 / (a - 1)
    let x₁ := Real.sqrt (a / dwhC a)
    L ≤ x₀ ∧
    dwhMap a L = dwhMap a x₁ ∧
    dwhMap a L = L * a * (a - 1) / (a + 3) ∧
    1 - (dwhMap a L) ^ 2 = (a - 3) ^ 3 * (a + 1) / ((a - 1) * (a + 3) ^ 3) ∧
    (∀ x : ℝ, L ≤ x → x ≤ 1 → dwhMap a L ≤ dwhMap a x ∧ dwhMap a x ≤ 1) := by
  intro x₀ x₁
  have ⟨hb1, hac, hb0, hc0⟩ := dwhB_dwhC_pos ha
  have ⟨hx₀0, hx₀_le_x₁, hx₁_le1, hx₁_val, hx₁_sq⟩ := dwhMap_critical_points ha
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have ha3 : 0 < a + 3 := by linarith
  have hLbc : L ^ 2 * dwhB a * dwhC a = a := by
    rw [dwhC_eq_factored]; unfold dwhB
    linarith
  have hL_le_x₀ : L ≤ x₀ := by
    have hL2 : L ^ 2 ≤ x₀ ^ 2 := by
      have hx0sq : x₀ ^ 2 = (dwhB a)⁻¹ := by
        dsimp only [x₀]; unfold dwhB; field_simp [ha1.ne']; ring
      have h1 : L ^ 2 * dwhB a = a / dwhC a := by
        rw [eq_div_iff hc0.ne']; exact hLbc
      have h2 : L ^ 2 * dwhB a ≤ 1 := by
        rw [h1, div_le_one hc0]; exact hac
      rw [hx0sq, ← mul_le_mul_iff_left₀ hb0, inv_mul_cancel₀ hb0.ne']
      exact h2
    nlinarith
  have hgL_rat : dwhMap a L = L * a * (a - 1) / (a + 3) := by
    unfold dwhMap
    have h1 : dwhB a * L ^ 2 = a / dwhC a := by
      rw [eq_div_iff hc0.ne']; linarith
    have h2 : dwhC a * L ^ 2 = a / dwhB a := by
      rw [eq_div_iff hb0.ne']; linarith
    rw [h1, h2]
    have hba_pos : 0 < dwhB a + a := by linarith
    have hcb_eq : dwhC a + 1 = dwhB a + a := by unfold dwhC; ring
    have hrat : L * (a + a / dwhC a) / (1 + a / dwhB a) = L * a * dwhB a / dwhC a := by
      field_simp [hc0.ne', hb0.ne', hba_pos.ne']
      nlinarith [hcb_eq]
    rw [hrat, dwhC_eq_factored]
    unfold dwhB
    field_simp [ha1.ne', ha3.ne']
  have hgL_pos : 0 < dwhMap a L := by
    rw [hgL_rat]; positivity
  have hgL_sq : (dwhMap a L) ^ 2 = 16 * a ^ 3 / ((a - 1) * (a + 3) ^ 3) := by
    rw [hgL_rat]
    have hL2 : L ^ 2 = 16 * a / ((a - 1) ^ 3 * (a + 3)) := by
      rw [eq_div_iff (by positivity)]; linarith
    calc (L * a * (a - 1) / (a + 3)) ^ 2
        = L ^ 2 * (a ^ 2 * (a - 1) ^ 2 / (a + 3) ^ 2) := by field_simp [ha3.ne']
      _ = (16 * a / ((a - 1) ^ 3 * (a + 3))) * (a ^ 2 * (a - 1) ^ 2 / (a + 3) ^ 2) := by rw [hL2]
      _ = 16 * a ^ 3 / ((a - 1) * (a + 3) ^ 3) := by field_simp [ha1.ne', ha3.ne']
  have hgL_eq_gx₁ : dwhMap a L = dwhMap a x₁ := by
    have hgx₁_pos : 0 < dwhMap a x₁ := by
      rw [hx₁_val]
      have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hx₀0 hx₀_le_x₁
      positivity
    have hsq_eq : (dwhMap a L) ^ 2 = (dwhMap a x₁) ^ 2 := hgL_sq.trans hx₁_sq.symm
    nlinarith
  have hdefect : 1 - (dwhMap a L) ^ 2 = (a - 3) ^ 3 * (a + 1) / ((a - 1) * (a + 3) ^ 3) := by
    rw [hgL_sq]
    field_simp [ha1.ne', ha3.ne']
    ring
  -- Monotonicity on the three subintervals `[L, x₀]`, `[x₀, x₁]`, `[x₁, 1]` via `hasDerivAt_dwhMap`.
  have hcont : Continuous (dwhMap a) := by
    unfold dwhMap
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    nlinarith [sq_nonneg t]
  have hx0b : dwhB a * x₀ ^ 2 = 1 := by
    dsimp only [x₀]; unfold dwhB; field_simp [ha1.ne']; ring
  have hx1c : dwhC a * x₁ ^ 2 = a := by
    dsimp only [x₁]; rw [Real.sq_sqrt (div_nonneg ha0.le hc0.le)]; field_simp [hc0.ne']
  have hmono1 : MonotoneOn (dwhMap a) (Set.Icc L x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc L x₀) hcont.continuousOn
    · exact fun t _ => (hasDerivAt_dwhMap ha t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_dwhMap ha t).deriv]
      have ht0 : 0 ≤ t := (lt_trans hL0 ht.1).le
      have htb : dwhB a * t ^ 2 ≤ 1 := by
        have h1 : t ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ ht0 ht.2.le 2
        calc dwhB a * t ^ 2 ≤ dwhB a * x₀ ^ 2 := mul_le_mul_of_nonneg_left h1 hb0.le
          _ = 1 := hx0b
      have htc : dwhC a * t ^ 2 ≤ a := by
        have h1 : t ^ 2 ≤ x₁ ^ 2 := pow_le_pow_left₀ ht0 (le_trans ht.2.le hx₀_le_x₁) 2
        calc dwhC a * t ^ 2 ≤ dwhC a * x₁ ^ 2 := mul_le_mul_of_nonneg_left h1 hc0.le
          _ = a := hx1c
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htb) (sub_nonpos.mpr htc))
        (sq_nonneg _)
  have hanti2 : AntitoneOn (dwhMap a) (Set.Icc x₀ x₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x₀ x₁) hcont.continuousOn
    · exact fun t _ => (hasDerivAt_dwhMap ha t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_dwhMap ha t).deriv]
      have htb : 1 ≤ dwhB a * t ^ 2 := by
        have h1 : x₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx₀0.le ht.1.le 2
        calc (1 : ℝ) = dwhB a * x₀ ^ 2 := hx0b.symm
          _ ≤ dwhB a * t ^ 2 := mul_le_mul_of_nonneg_left h1 hb0.le
      have htc : dwhC a * t ^ 2 ≤ a := by
        have h2 : t ^ 2 ≤ x₁ ^ 2 := pow_le_pow_left₀ (lt_trans hx₀0 ht.1).le ht.2.le 2
        calc dwhC a * t ^ 2 ≤ dwhC a * x₁ ^ 2 := mul_le_mul_of_nonneg_left h2 hc0.le
          _ = a := hx1c
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htb) (sub_nonpos.mpr htc)) (sq_nonneg _)
  have hmono3 : MonotoneOn (dwhMap a) (Set.Icc x₁ 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x₁ 1) hcont.continuousOn
    · exact fun t _ => (hasDerivAt_dwhMap ha t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_dwhMap ha t).deriv]
      have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hx₀0 hx₀_le_x₁
      have htb : 1 ≤ dwhB a * t ^ 2 := by
        have h1 : x₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx₀0.le (le_trans hx₀_le_x₁ ht.1.le) 2
        calc (1 : ℝ) = dwhB a * x₀ ^ 2 := hx0b.symm
          _ ≤ dwhB a * t ^ 2 := mul_le_mul_of_nonneg_left h1 hb0.le
      have htc : a ≤ dwhC a * t ^ 2 := by
        have h2 : x₁ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx₁_pos.le ht.1.le 2
        calc a = dwhC a * x₁ ^ 2 := hx1c.symm
          _ ≤ dwhC a * t ^ 2 := mul_le_mul_of_nonneg_left h2 hc0.le
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr htb) (sub_nonneg.mpr htc)) (sq_nonneg _)
  refine ⟨hL_le_x₀, hgL_eq_gx₁, hgL_rat, hdefect, fun x hLx hx1 => ?_⟩
  refine ⟨?_, (dwhMap_sub_one_factorization ha x).2.1 hx1⟩
  by_cases h1 : x ≤ x₀
  · exact hmono1 ⟨le_rfl, hL_le_x₀⟩ ⟨hLx, h1⟩ hLx
  · push Not at h1
    by_cases h2 : x ≤ x₁
    · rw [hgL_eq_gx₁]
      exact hanti2 ⟨h1.le, h2⟩ ⟨hx₀_le_x₁, le_rfl⟩ h2
    · push Not at h2
      rw [hgL_eq_gx₁]
      exact hmono3 ⟨le_rfl, hx₁_le1⟩ ⟨h2.le, hx1⟩ h2.le

/-- Nakatsukasa–Bai–Gygi (`doi:10.1137/090774999`) cubic-root intermediate
`d(L) = (4 (1 - L²) / L⁴)^{1/3}`. -/
noncomputable def nbgD (L : ℝ) : ℝ :=
  (4 * (1 - L ^ 2) / L ^ 4) ^ ((1 : ℝ) / 3)

/-- Nakatsukasa–Bai–Gygi (`doi:10.1137/090774999`) closed-form optimal parameter
`a(L) = √(1 + d(L)) + (1/2) √(8 - 4 d(L) + 8 (2 - L²) / (L² √(1 + d(L))))`. -/
noncomputable def nbgA (L : ℝ) : ℝ :=
  let d := nbgD L
  let s := Real.sqrt (1 + d)
  s + (1 / 2) * Real.sqrt (8 - 4 * d + 8 * (2 - L ^ 2) / (L ^ 2 * s))

/-- **Ferrari Radical Verification (`Nakatsukasa–Bai–Gygi '10`, eqs. (2.4)–(2.6)):**
For every `L ∈ (0, 1]`, the closed-form parameters `nbgD L` and `nbgA L` satisfy:
1. `0 ≤ nbgD L` and `(nbgD L)³ = 4 (1 - L²) / L⁴`;
2. the inner radicand `8 - 4 d + 8 (2 - L²) / (L² √(1 + d))` is nonnegative;
3. `3 ≤ nbgA L` (with `nbgA 1 = 3`);
4. `L² (nbgA L - 1)³ (nbgA L + 3) = 16 * nbgA L`. -/
theorem nbg_ferrari_formula_solves_quartic {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    0 ≤ nbgD L ∧
    (nbgD L) ^ 3 = 4 * (1 - L ^ 2) / L ^ 4 ∧
    0 ≤ 8 - 4 * nbgD L + 8 * (2 - L ^ 2) / (L ^ 2 * Real.sqrt (1 + nbgD L)) ∧
    3 ≤ nbgA L ∧
    L ^ 2 * (nbgA L - 1) ^ 3 * (nbgA L + 3) = 16 * nbgA L := by
  set d := nbgD L
  set s := Real.sqrt (1 + d)
  have h1L : 0 ≤ 1 - L ^ 2 := by nlinarith
  have harg_nn : 0 ≤ 4 * (1 - L ^ 2) / L ^ 4 := div_nonneg (by linarith) (by positivity)
  have hd_nn : 0 ≤ d := Real.rpow_nonneg harg_nn _
  have hd_cube : d ^ 3 = 4 * (1 - L ^ 2) / L ^ 4 := by
    dsimp only [d, nbgD]
    rw [← Real.rpow_natCast, ← Real.rpow_mul harg_nn]
    norm_num
  have hs_ge1 : 1 ≤ s := by
    dsimp only [s]; rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = 1 + d := Real.sq_sqrt (by linarith)
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL0
  have hL4_pos : 0 < L ^ 4 := pow_pos hL0 4
  have hd3L4 : d ^ 3 * L ^ 4 = 4 * (1 - L ^ 2) := by
    rw [hd_cube]; field_simp [hL4_pos.ne']
  have hrad_nn : 0 ≤ 8 - 4 * d + 8 * (2 - L ^ 2) / (L ^ 2 * s) := by
    by_cases hd2 : d ≤ 2
    · have hterm : 0 ≤ 8 * (2 - L ^ 2) / (L ^ 2 * s) := by
        apply div_nonneg _ (by positivity); nlinarith
      linarith
    · push Not at hd2
      have hnum : (4 * d - 8) * (L ^ 2 * s) ≤ 8 * (2 - L ^ 2) := by
        have hsq_le : ((4 * d - 8) * (L ^ 2 * s)) ^ 2 ≤ (8 * (2 - L ^ 2)) ^ 2 := by
          have hexp : ((4 * d - 8) * (L ^ 2 * s)) ^ 2 =
              16 * (d ^ 3 - 3 * d ^ 2 + 4) * L ^ 4 := by
            have : s ^ 2 = 1 + d := hs_sq
            calc ((4 * d - 8) * (L ^ 2 * s)) ^ 2
                = (4 * d - 8) ^ 2 * L ^ 4 * s ^ 2 := by ring
              _ = (4 * d - 8) ^ 2 * L ^ 4 * (1 + d) := by rw [this]
              _ = 16 * (d ^ 3 - 3 * d ^ 2 + 4) * L ^ 4 := by ring
          rw [hexp]
          have hsub : 16 * (d ^ 3 - 3 * d ^ 2 + 4) * L ^ 4 =
              16 * (d ^ 3 * L ^ 4) - 16 * (3 * d ^ 2 - 4) * L ^ 4 := by ring
          rw [hsub, hd3L4]
          have hpos3 : 0 < 3 * d ^ 2 - 4 := by nlinarith
          nlinarith
        have hrhs_nn : 0 ≤ 8 * (2 - L ^ 2) := by nlinarith
        nlinarith
      have hdiv : 4 * d - 8 ≤ 8 * (2 - L ^ 2) / (L ^ 2 * s) :=
        (le_div_iff₀ (by positivity)).mpr hnum
      linarith
  set r := Real.sqrt (8 - 4 * d + 8 * (2 - L ^ 2) / (L ^ 2 * s))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 8 - 4 * d + 8 * (2 - L ^ 2) / (L ^ 2 * s) := Real.sq_sqrt hrad_nn
  have ha_def : nbgA L = s + (1 / 2) * r := rfl
  -- Prove the Ferrari quartic identity `L² (a - 1)³ (a + 3) = 16 a`.
  have hquart : L ^ 2 * (nbgA L - 1) ^ 3 * (nbgA L + 3) = 16 * nbgA L := by
    set a := nbgA L
    have hstep1 : a ^ 2 + 2 * s ^ 2 - 3 = 2 * a * s + 2 * (2 - L ^ 2) / (L ^ 2 * s) := by
      have h1 : (2 * a - 2 * s) ^ 2 = r ^ 2 := by rw [ha_def]; ring
      rw [hr_sq] at h1
      have hd_eq : d = s ^ 2 - 1 := by linarith [hs_sq]
      rw [hd_eq] at h1
      have hexp : (2 * a - 2 * s) ^ 2 = 4 * a ^ 2 - 8 * a * s + 4 * s ^ 2 := by ring
      have hfrac : 8 * (2 - L ^ 2) / (L ^ 2 * s) = 4 * (2 * (2 - L ^ 2) / (L ^ 2 * s)) := by ring
      linarith
    have hstep2 : (a ^ 2 + 2 * s ^ 2 - 3) ^ 2 -
        (2 * a * s + 2 * (2 - L ^ 2) / (L ^ 2 * s)) ^ 2 = 0 := by
      rw [hstep1, sub_self]
    have hbracket : L ^ 4 * s ^ 2 * (4 * s ^ 4 - 12 * s ^ 2 + 12) = 4 * (2 - L ^ 2) ^ 2 := by
      have hfac : s ^ 2 * (4 * s ^ 4 - 12 * s ^ 2 + 12) = 4 * ((s ^ 2 - 1) ^ 3 + 1) := by ring
      have hd_eq : s ^ 2 - 1 = d := by linarith [hs_sq]
      calc L ^ 4 * s ^ 2 * (4 * s ^ 4 - 12 * s ^ 2 + 12)
          = L ^ 4 * (s ^ 2 * (4 * s ^ 4 - 12 * s ^ 2 + 12)) := by ring
        _ = L ^ 4 * (4 * (d ^ 3 + 1)) := by rw [hfac, hd_eq]
        _ = 4 * (d ^ 3 * L ^ 4) + 4 * L ^ 4 := by ring
        _ = 4 * (4 * (1 - L ^ 2)) + 4 * L ^ 4 := by rw [hd3L4]
        _ = 4 * (2 - L ^ 2) ^ 2 := by ring
    have hclear : L ^ 4 * s ^ 2 *
        ((a ^ 2 + 2 * s ^ 2 - 3) ^ 2 - (2 * a * s + 2 * (2 - L ^ 2) / (L ^ 2 * s)) ^ 2) =
        L ^ 2 * s ^ 2 * (L ^ 2 * (a - 1) ^ 3 * (a + 3) - 16 * a) := by
      have hls : L ^ 2 * s ≠ 0 := by positivity
      have hexp : L ^ 4 * s ^ 2 *
          ((a ^ 2 + 2 * s ^ 2 - 3) ^ 2 - (2 * a * s + 2 * (2 - L ^ 2) / (L ^ 2 * s)) ^ 2) =
          L ^ 2 * s ^ 2 * (L ^ 2 * (a - 1) ^ 3 * (a + 3) - 16 * a) +
          (L ^ 4 * s ^ 2 * (4 * s ^ 4 - 12 * s ^ 2 + 12) - 4 * (2 - L ^ 2) ^ 2) := by
        field_simp [hls]; ring
      rw [hexp, hbracket, sub_self, add_zero]
    rw [hstep2, mul_zero] at hclear
    have hnz : L ^ 2 * s ^ 2 ≠ 0 := by positivity
    have hzero : L ^ 2 * (a - 1) ^ 3 * (a + 3) - 16 * a = 0 :=
      (mul_eq_zero.mp hclear.symm).resolve_left hnz
    linarith
  -- Prove `3 ≤ nbgA L`: since `a = s + r/2 ≥ 1` and `16 a = L² (a-1)³(a+3) ≤ (a-1)³(a+3)`,
  -- `(a - 3)(a³ + 3 a² + 3 a + 1) = (a-1)³(a+3) - 16 a ≥ 0`!
  have ha_ge3 : 3 ≤ nbgA L := by
    have ha_pos : 0 < nbgA L := by rw [ha_def]; linarith
    have hineq : 16 * nbgA L ≤ (nbgA L - 1) ^ 3 * (nbgA L + 3) := by
      have hL2_le1 : L ^ 2 ≤ 1 := by nlinarith
      have hfac_nn : 0 ≤ (nbgA L - 1) ^ 3 * (nbgA L + 3) := by
        have : 0 < L ^ 2 * (nbgA L - 1) ^ 3 * (nbgA L + 3) := by linarith
        nlinarith
      nlinarith
    have hpoly : (nbgA L - 1) ^ 3 * (nbgA L + 3) - 16 * nbgA L =
        (nbgA L - 3) * ((nbgA L) ^ 3 + 3 * (nbgA L) ^ 2 + 3 * nbgA L + 1) := by ring
    have hcub_pos : 0 < (nbgA L) ^ 3 + 3 * (nbgA L) ^ 2 + 3 * nbgA L + 1 := by positivity
    nlinarith
  exact ⟨hd_nn, hd_cube, hrad_nn, ha_ge3, hquart⟩

/-- At `L = 1`, `nbgD 1 = 0` and `nbgA 1 = 3` (recovering unweighted Halley). -/
theorem nbgA_one : nbgD 1 = 0 ∧ nbgA 1 = 3 := by
  have hd : nbgD 1 = 0 := by
    unfold nbgD
    norm_num
  refine ⟨hd, ?_⟩
  unfold nbgA
  rw [hd]
  norm_num

end NakatsukasaBaiGygiDWH

/-! ## Section 3: Strict Monotonicity & Certified Six-Step IEEE-754 Convergence -/

section SixStepConvergence

/-- The single-step QDWH lower-bound update `L ↦ g_{a(L)}(L)`. -/
noncomputable def qdwhLowerStep (L : ℝ) : ℝ :=
  dwhMap (nbgA L) L

/-- Exact rational comparison: `a ↦ (a - 1)³ (a + 3) / (16 a)` is strictly increasing on `[3, ∞)`. -/
theorem nbg_inv_Lsq_strictMono {a₁ a₂ : ℝ} (ha₁ : 3 ≤ a₁) (hlt : a₁ < a₂) :
    (a₁ - 1) ^ 3 * (a₁ + 3) / (16 * a₁) < (a₂ - 1) ^ 3 * (a₂ + 3) / (16 * a₂) := by
  have h1 : 0 < 16 * a₁ := by linarith
  have h2 : 0 < 16 * a₂ := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  have hdiff : (a₂ - 1) ^ 3 * (a₂ + 3) * (16 * a₁) - (a₁ - 1) ^ 3 * (a₁ + 3) * (16 * a₂) =
      16 * (a₂ - a₁) * (a₁ * a₂ * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 6) + 3) := by
    ring
  have hquad : 0 < a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 6 := by nlinarith
  have ha12 : 0 < a₁ * a₂ := by nlinarith
  have hpos : 0 < a₁ * a₂ * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 6) + 3 := by
    have := mul_pos ha12 hquad
    linarith
  have hprod : 0 < 16 * (a₂ - a₁) * (a₁ * a₂ * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 6) + 3) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) hpos
  linarith

/-- Exact monotonicity of `nbgA`: if `0 < L₁ ≤ L₂ ≤ 1`, then `nbgA L₂ ≤ nbgA L₁`. -/
theorem nbgA_antitone {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) (hL₂ : L₂ ≤ 1) :
    nbgA L₂ ≤ nbgA L₁ := by
  have ⟨_, _, _, ha₁, hq₁⟩ := nbg_ferrari_formula_solves_quartic hL₁ (le_trans hle hL₂)
  have ⟨_, _, _, ha₂, hq₂⟩ := nbg_ferrari_formula_solves_quartic (lt_of_lt_of_le hL₁ hle) hL₂
  by_contra hlt
  push Not at hlt
  have hmono := nbg_inv_Lsq_strictMono ha₁ hlt
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le hL₁ hle
  have hv₁ : (nbgA L₁ - 1) ^ 3 * (nbgA L₁ + 3) / (16 * nbgA L₁) = 1 / L₁ ^ 2 := by
    rw [div_eq_div_iff (by linarith) (sq_pos_of_pos hL₁).ne']; linarith
  have hv₂ : (nbgA L₂ - 1) ^ 3 * (nbgA L₂ + 3) / (16 * nbgA L₂) = 1 / L₂ ^ 2 := by
    rw [div_eq_div_iff (by linarith) (sq_pos_of_pos hL₂_pos).ne']; linarith
  rw [hv₁, hv₂] at hmono
  have hinv : 1 / L₂ ^ 2 ≤ 1 / L₁ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hL₁) (by nlinarith)
  linarith

/-- Exact monotonicity of the squared post-step lower bound `a ↦ 16 a³ / ((a - 1)(a + 3)³)`
(antitone on `[3, ∞)`). -/
theorem nbg_Lnext_sq_antitone {a₁ a₂ : ℝ} (ha₁ : 3 ≤ a₁) (hle : a₁ ≤ a₂) :
    16 * a₂ ^ 3 / ((a₂ - 1) * (a₂ + 3) ^ 3) ≤ 16 * a₁ ^ 3 / ((a₁ - 1) * (a₁ + 3) ^ 3) := by
  have h1 : 0 < (a₁ - 1) * (a₁ + 3) ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
  have h2 : 0 < (a₂ - 1) * (a₂ + 3) ^ 3 := mul_pos (by linarith) (pow_pos (by linarith) 3)
  rw [div_le_div_iff₀ h2 h1]
  have hsos : a₁ ^ 3 * ((a₂ - 1) * (a₂ + 3) ^ 3) - a₂ ^ 3 * ((a₁ - 1) * (a₁ + 3) ^ 3) =
      (a₂ - a₁) * (a₁ * a₂ * (a₁ * a₂ - 9) ^ 2 + 27 * (a₁ - a₂) ^ 2) := by ring
  have hpos_rhs : 0 ≤ (a₂ - a₁) * (a₁ * a₂ * (a₁ * a₂ - 9) ^ 2 + 27 * (a₁ - a₂) ^ 2) := by
    apply mul_nonneg (by linarith)
    have h12 : 0 ≤ a₁ * a₂ := by nlinarith
    exact add_nonneg (mul_nonneg h12 (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
  nlinarith

/-- **Monotonicity of the QDWH Lower-Bound Step:**
If `0 < L₁ ≤ L₂ ≤ 1`, then `0 < qdwhLowerStep L₁ ≤ qdwhLowerStep L₂ ≤ 1`. -/
theorem qdwhLowerStep_mono {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hle : L₁ ≤ L₂) (hL₂ : L₂ ≤ 1) :
    0 < qdwhLowerStep L₁ ∧ qdwhLowerStep L₁ ≤ qdwhLowerStep L₂ ∧ qdwhLowerStep L₂ ≤ 1 := by
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le hL₁ hle
  have ⟨_, _, _, ha₁, hq₁⟩ := nbg_ferrari_formula_solves_quartic hL₁ (le_trans hle hL₂)
  have ⟨_, _, _, ha₂, hq₂⟩ := nbg_ferrari_formula_solves_quartic hL₂_pos hL₂
  have heq₁ := nbg_quartic_equioscillation hL₁ (le_trans hle hL₂) ha₁ hq₁
  have heq₂ := nbg_quartic_equioscillation hL₂_pos hL₂ ha₂ hq₂
  have h1pos : 0 < qdwhLowerStep L₁ := by
    unfold qdwhLowerStep; rw [heq₁.2.2.1]
    exact div_pos (mul_pos (mul_pos hL₁ (by linarith)) (by linarith)) (by linarith)
  have h2pos : 0 < qdwhLowerStep L₂ := by
    unfold qdwhLowerStep; rw [heq₂.2.2.1]
    exact div_pos (mul_pos (mul_pos hL₂_pos (by linarith)) (by linarith)) (by linarith)
  have h2le1 : qdwhLowerStep L₂ ≤ 1 :=
    (dwhMap_sub_one_factorization ha₂ L₂).2.1 hL₂
  have ha_le : nbgA L₂ ≤ nbgA L₁ := nbgA_antitone hL₁ hle hL₂
  have hsq_le : (qdwhLowerStep L₁) ^ 2 ≤ (qdwhLowerStep L₂) ^ 2 := by
    have hsq1 : (qdwhLowerStep L₁) ^ 2 =
        16 * (nbgA L₁) ^ 3 / ((nbgA L₁ - 1) * (nbgA L₁ + 3) ^ 3) := by
      unfold qdwhLowerStep
      rw [heq₁.2.1]
      exact (dwhMap_critical_points ha₁).2.2.2.2
    have hsq2 : (qdwhLowerStep L₂) ^ 2 =
        16 * (nbgA L₂) ^ 3 / ((nbgA L₂ - 1) * (nbgA L₂ + 3) ^ 3) := by
      unfold qdwhLowerStep
      rw [heq₂.2.1]
      exact (dwhMap_critical_points ha₂).2.2.2.2
    rw [hsq1, hsq2]
    exact nbg_Lnext_sq_antitone ha₂ ha_le
  exact ⟨h1pos, by nlinarith, h2le1⟩

/-- Helper to certify a single QDWH step lower bound purely from an explicit rational upper bound
`a_hi ≥ 3` on `nbgA L`: if `(a_hi - 1)³ (a_hi + 3) / (16 a_hi) ≥ 1 / L²` (i.e.
`16 a_hi ≤ L² (a_hi - 1)³ (a_hi + 3)`), then `nbgA L ≤ a_hi`, and hence
`(qdwhLowerStep L)² ≥ 16 a_hi³ / ((a_hi - 1)(a_hi + 3)³)`. -/
theorem qdwhLowerStep_cert_of_a_upper {L a_hi target : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (ha_hi : 3 ≤ a_hi) (htarget : 0 ≤ target)
    (hcert_a : 16 * a_hi ≤ L ^ 2 * (a_hi - 1) ^ 3 * (a_hi + 3))
    (hcert_t : target ^ 2 * ((a_hi - 1) * (a_hi + 3) ^ 3) ≤ 16 * a_hi ^ 3) :
    target ≤ qdwhLowerStep L := by
  have ⟨_, _, _, ha, hq⟩ := nbg_ferrari_formula_solves_quartic hL0 hL1
  have ha_le : nbgA L ≤ a_hi := by
    by_contra hlt
    push Not at hlt
    have hmono := nbg_inv_Lsq_strictMono ha_hi hlt
    have hv1 : (a_hi - 1) ^ 3 * (a_hi + 3) / (16 * a_hi) ≥ 1 / L ^ 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (sq_pos_of_pos hL0) (by linarith)]; linarith
    have hv2 : (nbgA L - 1) ^ 3 * (nbgA L + 3) / (16 * nbgA L) = 1 / L ^ 2 := by
      rw [div_eq_div_iff (by linarith) (sq_pos_of_pos hL0).ne']; linarith
    linarith
  have heq := nbg_quartic_equioscillation hL0 hL1 ha hq
  have hpos : 0 < qdwhLowerStep L := by
    unfold qdwhLowerStep; rw [heq.2.2.1]
    exact div_pos (mul_pos (mul_pos hL0 (by linarith)) (by linarith)) (by linarith)
  have hsq : (qdwhLowerStep L) ^ 2 =
      16 * (nbgA L) ^ 3 / ((nbgA L - 1) * (nbgA L + 3) ^ 3) := by
    unfold qdwhLowerStep
    rw [heq.2.1]
    exact (dwhMap_critical_points ha).2.2.2.2
  have hge := nbg_Lnext_sq_antitone ha ha_le
  have hden_hi : 0 < (a_hi - 1) * (a_hi + 3) ^ 3 :=
    mul_pos (by linarith) (pow_pos (by linarith) 3)
  have ht2 : target ^ 2 ≤ 16 * a_hi ^ 3 / ((a_hi - 1) * (a_hi + 3) ^ 3) :=
    (le_div_iff₀ hden_hi).mpr hcert_t
  have hsq_le : target ^ 2 ≤ (qdwhLowerStep L) ^ 2 := by linarith
  nlinarith

/-- **Universal Cubic Growth Bound (`Nakatsukasa–Bai–Gygi '10`):**
For every `L ∈ (0, 1)`, `16 / L² < (nbgA L)³` and `L < qdwhLowerStep L ≤ 1`. -/
theorem qdwh_strict_progress {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    16 / L ^ 2 < (nbgA L) ^ 3 ∧ L < qdwhLowerStep L ∧ qdwhLowerStep L ≤ 1 := by
  have ⟨_, _, _, ha, hq⟩ := nbg_ferrari_formula_solves_quartic hL0 hL1.le
  have heq := nbg_quartic_equioscillation hL0 hL1.le ha hq
  have ha_gt3 : 3 < nbgA L := by
    by_contra h
    have ha3 : nbgA L = 3 := le_antisymm (not_lt.mp h) ha
    rw [ha3] at hq
    nlinarith
  have hcub : 16 / L ^ 2 < (nbgA L) ^ 3 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hL0)]
    have hgap : (nbgA L) ^ 4 - (nbgA L - 1) ^ 3 * (nbgA L + 3) =
        6 * (nbgA L - 2 / 3) ^ 2 + 1 / 3 := by ring
    have hlt4 : (nbgA L - 1) ^ 3 * (nbgA L + 3) < (nbgA L) ^ 4 := by
      nlinarith [sq_nonneg (nbgA L - 2 / 3)]
    have hmul : 16 * nbgA L < L ^ 2 * (nbgA L) ^ 4 := by
      have h1 : L ^ 2 * (nbgA L - 1) ^ 3 * (nbgA L + 3) < L ^ 2 * (nbgA L) ^ 4 := by
        have := mul_lt_mul_of_pos_left hlt4 (sq_pos_of_pos hL0)
        linarith
      linarith
    have ha_pos : 0 < nbgA L := by linarith
    nlinarith
  have hgtL : L < qdwhLowerStep L := by
    unfold qdwhLowerStep
    rw [heq.2.2.1]
    have hrat : 1 < nbgA L * (nbgA L - 1) / (nbgA L + 3) := by
      rw [one_lt_div (by linarith)]
      nlinarith
    have hrew : L * nbgA L * (nbgA L - 1) / (nbgA L + 3) =
        L * (nbgA L * (nbgA L - 1) / (nbgA L + 3)) := by ring
    rw [hrew]
    nlinarith
  exact ⟨hcub, hgtL, (dwhMap_sub_one_factorization ha L).2.1 hL1.le⟩

/-- **Certified Six-Step IEEE-754 Convergence Theorem (`Nakatsukasa–Bai–Gygi '10`, Table 2.1):**
For ANY initial lower bound `L₀ ∈ [10⁻¹⁶, 1]` (corresponding to any matrix with 2-norm condition
number `κ(A) ≤ 10¹⁶`), iterating the optimal QDWH step `qdwhLowerStep` reaches:
- Step 1: `L₁ ≥ 10⁻⁵`
- Step 2: `L₂ ≥ 1 / 20`
- Step 3: `L₃ ≥ 3 / 4`
- Step 4: `L₄ ≥ 999 / 1000`
- Step 5: `L₅ ≥ 1 - 10⁻¹⁰`
- Step 6: `1 - L₆ < 10⁻¹⁶` (in fact `L₆ ≥ 1 - 10⁻³⁰`)! -/
theorem qdwh_six_step_double_precision_convergence {L₀ : ℝ}
    (hL₀_lo : (1 : ℝ) / 10 ^ 16 ≤ L₀) (hL₀_hi : L₀ ≤ 1) :
    (1 : ℝ) / 10 ^ 5 ≤ qdwhLowerStep^[1] L₀ ∧
    (1 : ℝ) / 20 ≤ qdwhLowerStep^[2] L₀ ∧
    (3 : ℝ) / 4 ≤ qdwhLowerStep^[3] L₀ ∧
    (999 : ℝ) / 1000 ≤ qdwhLowerStep^[4] L₀ ∧
    1 - (1 : ℝ) / 10 ^ 10 ≤ qdwhLowerStep^[5] L₀ ∧
    1 - (1 : ℝ) / 10 ^ 16 < qdwhLowerStep^[6] L₀ ∧
    qdwhLowerStep^[6] L₀ ≤ 1 := by
  have h1 : (1 : ℝ) / 10 ^ 5 ≤ qdwhLowerStep L₀ := by
    have hstep := qdwhLowerStep_cert_of_a_upper
      (L := (1 : ℝ) / 10 ^ 16) (a_hi := 12 * 10 ^ 10) (target := (1 : ℝ) / 10 ^ 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_trans hstep (qdwhLowerStep_mono (by norm_num) hL₀_lo hL₀_hi).2.1
  have h1_le1 : qdwhLowerStep L₀ ≤ 1 :=
    (qdwhLowerStep_mono (by norm_num) hL₀_lo hL₀_hi).2.2
  have h2 : (1 : ℝ) / 20 ≤ qdwhLowerStep^[2] L₀ := by
    have hstep := qdwhLowerStep_cert_of_a_upper
      (L := (1 : ℝ) / 10 ^ 5) (a_hi := 5500) (target := (1 : ℝ) / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change (1 : ℝ) / 20 ≤ qdwhLowerStep (qdwhLowerStep L₀)
    exact le_trans hstep (qdwhLowerStep_mono (by norm_num) h1 h1_le1).2.1
  have h2_le1 : qdwhLowerStep^[2] L₀ ≤ 1 :=
    (qdwhLowerStep_mono (by norm_num) h1 h1_le1).2.2
  have h3 : (3 : ℝ) / 4 ≤ qdwhLowerStep^[3] L₀ := by
    have hstep := qdwhLowerStep_cert_of_a_upper
      (L := (1 : ℝ) / 20) (a_hi := 19) (target := (3 : ℝ) / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change (3 : ℝ) / 4 ≤ qdwhLowerStep (qdwhLowerStep^[2] L₀)
    exact le_trans hstep (qdwhLowerStep_mono (by norm_num) h2 h2_le1).2.1
  have h3_le1 : qdwhLowerStep^[3] L₀ ≤ 1 :=
    (qdwhLowerStep_mono (by norm_num) h2 h2_le1).2.2
  have h4 : (999 : ℝ) / 1000 ≤ qdwhLowerStep^[4] L₀ := by
    have hstep := qdwhLowerStep_cert_of_a_upper
      (L := (3 : ℝ) / 4) (a_hi := 36 / 10) (target := (999 : ℝ) / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change (999 : ℝ) / 1000 ≤ qdwhLowerStep (qdwhLowerStep^[3] L₀)
    exact le_trans hstep (qdwhLowerStep_mono (by norm_num) h3 h3_le1).2.1
  have h4_le1 : qdwhLowerStep^[4] L₀ ≤ 1 :=
    (qdwhLowerStep_mono (by norm_num) h3 h3_le1).2.2
  have h5 : 1 - (1 : ℝ) / 10 ^ 10 ≤ qdwhLowerStep^[5] L₀ := by
    have hstep := qdwhLowerStep_cert_of_a_upper
      (L := (999 : ℝ) / 1000) (a_hi := 3 + 2 / 1000) (target := 1 - (1 : ℝ) / 10 ^ 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change 1 - (1 : ℝ) / 10 ^ 10 ≤ qdwhLowerStep (qdwhLowerStep^[4] L₀)
    exact le_trans hstep (qdwhLowerStep_mono (by norm_num) h4 h4_le1).2.1
  have h5_le1 : qdwhLowerStep^[5] L₀ ≤ 1 :=
    (qdwhLowerStep_mono (by norm_num) h4 h4_le1).2.2
  have h6_strong : 1 - (1 : ℝ) / 10 ^ 30 ≤ qdwhLowerStep^[6] L₀ := by
    have hstep := qdwhLowerStep_cert_of_a_upper
      (L := 1 - (1 : ℝ) / 10 ^ 10) (a_hi := 3 + 2 / 10 ^ 10) (target := 1 - (1 : ℝ) / 10 ^ 30)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change 1 - (1 : ℝ) / 10 ^ 30 ≤ qdwhLowerStep (qdwhLowerStep^[5] L₀)
    exact le_trans hstep (qdwhLowerStep_mono (by norm_num) h5 h5_le1).2.1
  have h6_le1 : qdwhLowerStep^[6] L₀ ≤ 1 :=
    (qdwhLowerStep_mono (by norm_num) h5 h5_le1).2.2
  have h6_strict : 1 - (1 : ℝ) / 10 ^ 16 < qdwhLowerStep^[6] L₀ := by
    have : (1 : ℝ) / 10 ^ 30 < (1 : ℝ) / 10 ^ 16 := by norm_num
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6_strict, h6_le1⟩

end SixStepConvergence

/-! ## Section 4: QR-Based Dynamically Weighted Halley (`QDWH`) Matrix Equivalence -/

section QDWHMatrixFormulation

/-- Normal-equation / Cholesky form of the Dynamically Weighted Halley matrix step
`X (a I + b Xᵀ X) (I + c Xᵀ X)⁻¹`. -/
noncomputable def dwhMat {n : ℕ} (a : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X * (a • (1 : Matrix (Fin n) (Fin n) ℝ) + dwhB a • (Xᵀ * X)) *
    ((1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X))⁻¹

/-- QR-based Dynamically Weighted Halley (`QDWH`) matrix update
`(b / c) X + (1 / √c)(a - b / c) Q₁ Q₂ᵀ` (`Nakatsukasa–Bai–Gygi '10`, eq. (3.1)). -/
noncomputable def qdwhQRMat {n : ℕ} (a : ℝ) (X Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (dwhB a / dwhC a) • X +
    ((1 / Real.sqrt (dwhC a)) * (a - dwhB a / dwhC a)) • (Q₁ * Q₂ᵀ)

/-- **Exact QR-to-DWH Algebraic Equivalence (`Nakatsukasa–Bai–Gygi '10`, Proposition 3.1):**
If `[√c X; I] = [Q₁; Q₂] * R` is ANY QR factorization of the stacked `(2n × n)` matrix
(i.e. `Q₁ * R = √c • X`, `Q₂ * R = 1`, `Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1`, `IsUnit R`), then
`qdwhQRMat a X Q₁ Q₂ = dwhMat a X`. -/
theorem qdwh_qr_eq_dwhMat {n : ℕ} {a : ℝ} (ha : 3 ≤ a)
    (X Q₁ Q₂ R : Matrix (Fin n) (Fin n) ℝ)
    (hQ₁R : Q₁ * R = Real.sqrt (dwhC a) • X)
    (hQ₂R : Q₂ * R = 1)
    (hQorth : Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1) :
    qdwhQRMat a X Q₁ Q₂ = dwhMat a X := by
  have hc_pos : 0 < dwhC a := (dwhB_dwhC_pos ha).2.2.2
  have hsq_pos : 0 < Real.sqrt (dwhC a) := Real.sqrt_pos.mpr hc_pos
  have hsq_sq : Real.sqrt (dwhC a) * Real.sqrt (dwhC a) = dwhC a := Real.mul_self_sqrt hc_pos.le
  -- `Rᵀ R = Rᵀ (Q₁ᵀ Q₁ + Q₂ᵀ Q₂) R = (Q₁ R)ᵀ (Q₁ R) + (Q₂ R)ᵀ (Q₂ R) = c Xᵀ X + I`.
  have hRtR : Rᵀ * R = (1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X) := by
    calc Rᵀ * R = Rᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * R := by rw [Matrix.mul_one]
      _ = Rᵀ * (Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂) * R := by rw [hQorth]
      _ = (Q₁ * R)ᵀ * (Q₁ * R) + (Q₂ * R)ᵀ * (Q₂ * R) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_mul]
            simp [Matrix.mul_assoc]
      _ = (Real.sqrt (dwhC a) • X)ᵀ * (Real.sqrt (dwhC a) • X) + 1 := by
            rw [hQ₁R, hQ₂R]; simp
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X) := by
            rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq_sq,
              add_comm]
  -- Since `Q₂ * R = 1`, we have `R * Q₂ = 1` and `Q₂ᵀ * Rᵀ = 1`, so `(1 + c Xᵀ X) * (Q₂ * Q₂ᵀ) = 1`.
  have hRQ₂ : R * Q₂ = 1 := mul_eq_one_comm.mp hQ₂R
  have hQ₂tRt : Q₂ᵀ * Rᵀ = 1 := by
    have h := congr_arg Matrix.transpose hRQ₂
    simpa [Matrix.transpose_mul] using h
  have hRtQ₂t : Rᵀ * Q₂ᵀ = 1 := mul_eq_one_comm.mp hQ₂tRt
  have hinv_eq : ((1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X))⁻¹ = Q₂ * Q₂ᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [← hRtR]
    calc Rᵀ * R * (Q₂ * Q₂ᵀ) = Rᵀ * (R * Q₂) * Q₂ᵀ := by simp [Matrix.mul_assoc]
      _ = Rᵀ * Q₂ᵀ := by rw [hRQ₂, Matrix.mul_one]
      _ = 1 := hRtQ₂t
  -- Therefore `Q₁ * Q₂ᵀ = (Q₁ * R) * Q₂ * Q₂ᵀ = √c • X * (1 + c Xᵀ X)⁻¹`.
  have hQ₁Q₂t : Q₁ * Q₂ᵀ =
      Real.sqrt (dwhC a) • (X * ((1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X))⁻¹) := by
    rw [hinv_eq]
    calc Q₁ * Q₂ᵀ = Q₁ * (R * Q₂) * Q₂ᵀ := by rw [hRQ₂, Matrix.mul_one]
      _ = (Q₁ * R) * (Q₂ * Q₂ᵀ) := by simp [Matrix.mul_assoc]
      _ = Real.sqrt (dwhC a) • (X * (Q₂ * Q₂ᵀ)) := by rw [hQ₁R, Matrix.smul_mul]
  have hM_mul_inv : ((1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X)) *
      ((1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X))⁻¹ = 1 := by
    rw [hinv_eq, ← hRtR]
    calc Rᵀ * R * (Q₂ * Q₂ᵀ) = Rᵀ * (R * Q₂) * Q₂ᵀ := by simp [Matrix.mul_assoc]
      _ = Rᵀ * Q₂ᵀ := by rw [hRQ₂, Matrix.mul_one]
      _ = 1 := hRtQ₂t
  set M := (1 : Matrix (Fin n) (Fin n) ℝ) + dwhC a • (Xᵀ * X)
  unfold qdwhQRMat dwhMat
  rw [hQ₁Q₂t, smul_smul]
  have hcoeff : (1 / Real.sqrt (dwhC a)) * (a - dwhB a / dwhC a) * Real.sqrt (dwhC a) =
      a - dwhB a / dwhC a := by
    field_simp [hsq_pos.ne']
  rw [hcoeff]
  have hX_rewrite : X = X * M * M⁻¹ := by
    rw [Matrix.mul_assoc, hM_mul_inv, Matrix.mul_one]
  calc (dwhB a / dwhC a) • X + (a - dwhB a / dwhC a) • (X * M⁻¹)
      = (dwhB a / dwhC a) • (X * M * M⁻¹) + (a - dwhB a / dwhC a) • (X * M⁻¹) := by
          nth_rw 1 [hX_rewrite]
    _ = ((dwhB a / dwhC a) • (X * M) + (a - dwhB a / dwhC a) • X) * M⁻¹ := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    _ = X * ((dwhB a / dwhC a) • M + (a - dwhB a / dwhC a) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          M⁻¹ := by
          congr 1
          symm
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    _ = X * (a • (1 : Matrix (Fin n) (Fin n) ℝ) + dwhB a • (Xᵀ * X)) * M⁻¹ := by
          congr 2
          dsimp only [M]
          rw [smul_add, smul_smul]
          have hbc : dwhB a / dwhC a * dwhC a = dwhB a := div_mul_cancel₀ _ hc_pos.ne'
          rw [hbc]
          have hadd : (dwhB a / dwhC a) • (1 : Matrix (Fin n) (Fin n) ℝ) +
              (a - dwhB a / dwhC a) • (1 : Matrix (Fin n) (Fin n) ℝ) =
              a • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            rw [← add_smul]
            congr 1; ring
          rw [add_right_comm, hadd]

/-- **QR vs. Cholesky Square-Root Condition-Number Advantage (`Nakatsukasa–Bai–Gygi '10`, §3):**
For singular values in `[L, 1]` and parameter `c > 0`, the stacked QR matrix `[√c X; I]` has
2-norm condition number `κ_QR = √((1 + c) / (1 + c L²))`, whereas the normal-equation matrix
`I + c Xᵀ X` has condition number `κ_Chol = (1 + c) / (1 + c L²) = κ_QR²`. -/
theorem qdwh_qr_condition_sqrt_advantage {c L : ℝ} (hc : 0 < c) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    let κ_QR := Real.sqrt ((1 + c) / (1 + c * L ^ 2))
    let κ_Chol := (1 + c) / (1 + c * L ^ 2)
    1 ≤ κ_QR ∧ κ_QR ^ 2 = κ_Chol ∧ κ_QR ≤ κ_Chol := by
  intro κ_QR κ_Chol
  have hden : 0 < 1 + c * L ^ 2 := by positivity
  have hge1 : 1 ≤ κ_Chol := by
    dsimp only [κ_Chol]
    rw [one_le_div hden]
    have hL2 : L ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hqr_ge1 : 1 ≤ κ_QR := by
    dsimp only [κ_QR]
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  have hsq : κ_QR ^ 2 = κ_Chol := Real.sq_sqrt (by linarith)
  exact ⟨hqr_ge1, hsq, by nlinarith⟩

/-- **SVD Equivariance of `dwhMat a` (`Nakatsukasa–Bai–Gygi '10`):**
If `X = U * diagonal σ * Vᵀ` with orthogonal `U, V` and `a ≥ 3`, then
`dwhMat a X = U * diagonal (dwhMap a ∘ σ) * Vᵀ`. -/
theorem dwhMat_svd {n : ℕ} {a : ℝ} (ha : 3 ≤ a)
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ : Fin n → ℝ) :
    dwhMat a (U * Matrix.diagonal σ * Vᵀ) =
      U * Matrix.diagonal (fun i => dwhMap a (σ i)) * Vᵀ := by
  have hc_pos : 0 < dwhC a := (dwhB_dwhC_pos ha).2.2.2
  have hVt : V * Vᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hV
  have hXtX : (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
      V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
        = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
            rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 1; congr 1; congr 1; funext i; ring
  have hnum : a • (1 : Matrix (Fin n) (Fin n) ℝ) +
      dwhB a • ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)) =
      V * Matrix.diagonal (fun i => a + dwhB a * (σ i) ^ 2) * Vᵀ := by
    rw [hXtX]
    calc a • (1 : Matrix (Fin n) (Fin n) ℝ) +
          dwhB a • (V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ)
        = V * (a • (1 : Matrix (Fin n) (Fin n) ℝ)) * Vᵀ +
            V * (dwhB a • Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVt,
              ← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = V * (a • (1 : Matrix (Fin n) (Fin n) ℝ) +
            dwhB a • Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = V * Matrix.diagonal (fun i => a + dwhB a * (σ i) ^ 2) * Vᵀ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hden : (1 : Matrix (Fin n) (Fin n) ℝ) +
      dwhC a • ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)) =
      V * Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) * Vᵀ := by
    rw [hXtX]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) +
          dwhC a • (V * Matrix.diagonal (fun i => (σ i) ^ 2) * Vᵀ)
        = V * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ +
            V * (dwhC a • Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_one, hVt, ← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = V * ((1 : Matrix (Fin n) (Fin n) ℝ) +
            dwhC a • Matrix.diagonal (fun i => (σ i) ^ 2)) * Vᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = V * Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) * Vᵀ := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hden_inv : (V * Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) * Vᵀ)⁻¹ =
      V * Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹) * Vᵀ := by
    apply Matrix.inv_eq_right_inv
    have hdiag_one : Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) *
        Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hp : 1 + dwhC a * (σ i) ^ 2 ≠ 0 := by positivity
        simp [hp]
      · simp [hij]
    calc V * Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) * Vᵀ *
          (V * Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹) * Vᵀ)
        = V * Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) * (Vᵀ * V) *
            Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹) * Vᵀ := by
            simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => 1 + dwhC a * (σ i) ^ 2) *
            Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹)) * Vᵀ := by
            rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_one, Matrix.mul_one, hVt]
  unfold dwhMat
  rw [hnum, hden, hden_inv]
  calc U * Matrix.diagonal σ * Vᵀ *
        (V * Matrix.diagonal (fun i => a + dwhB a * (σ i) ^ 2) * Vᵀ) *
        (V * Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹) * Vᵀ)
      = U * (Matrix.diagonal σ * Matrix.diagonal (fun i => a + dwhB a * (σ i) ^ 2) *
          Matrix.diagonal (fun i => (1 + dwhC a * (σ i) ^ 2)⁻¹)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
          rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i => dwhMap a (σ i)) * Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          rfl

/-- Adaptive QDWH state iteration `(X_k, L_k) ↦ (dwhMat (nbgA L_k) X_k, qdwhLowerStep L_k)`. -/
noncomputable def qdwhStateIter {n : ℕ} :
    ℕ → Matrix (Fin n) (Fin n) ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ × ℝ
  | 0, st => st
  | k + 1, st =>
    let prev := qdwhStateIter k st
    (dwhMat (nbgA prev.2) prev.1, qdwhLowerStep prev.2)

/-- **Full Matrix Six-Step QDWH Polar Convergence Theorem (`Nakatsukasa–Bai–Gygi '10`):**
For ANY SVD-factorized matrix `X₀ = U * diagonal σ * Vᵀ` with singular values in `[L₀, 1]` and
`L₀ ≥ 10⁻¹⁶`, after `6` adaptive QDWH iterations `X₆ = (qdwhStateIter 6 (X₀, L₀)).1` satisfies
`frobNormSq (X₆ - U * Vᵀ) < n * (10⁻¹⁶)²`. -/
theorem qdwh_matrix_six_step_convergence {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {σ : Fin n → ℝ} {L₀ : ℝ} (hL₀_lo : (1 : ℝ) / 10 ^ 16 ≤ L₀) (hL₀_hi : L₀ ≤ 1)
    (hσ : ∀ i : Fin n, L₀ ≤ σ i ∧ σ i ≤ 1) :
    frobNormSq ((qdwhStateIter 6 (U * Matrix.diagonal σ * Vᵀ, L₀)).1 - U * Vᵀ) ≤
      (n : ℝ) * ((1 : ℝ) / 10 ^ 16) ^ 2 := by
  -- Prove by induction on `k` that `qdwhStateIter k (X₀, L₀)` preserves the SVD and keeps all
  -- singular values inside `[qdwhLowerStep^[k] L₀, 1]`.
  have hinv : ∀ k : ℕ, ∃ τ : Fin n → ℝ,
      (qdwhStateIter k (U * Matrix.diagonal σ * Vᵀ, L₀)).1 = U * Matrix.diagonal τ * Vᵀ ∧
      (qdwhStateIter k (U * Matrix.diagonal σ * Vᵀ, L₀)).2 = qdwhLowerStep^[k] L₀ ∧
      0 < qdwhLowerStep^[k] L₀ ∧ qdwhLowerStep^[k] L₀ ≤ 1 ∧
      ∀ i : Fin n, qdwhLowerStep^[k] L₀ ≤ τ i ∧ τ i ≤ 1 := by
    intro k
    induction k with
    | zero =>
      exact ⟨σ, rfl, rfl, lt_of_lt_of_le (by norm_num) hL₀_lo, hL₀_hi, hσ⟩
    | succ m ih =>
      obtain ⟨τ, hX, hL, hLm0, hLm1, hτ⟩ := ih
      have ⟨_, _, _, ha, hq⟩ := nbg_ferrari_formula_solves_quartic hLm0 hLm1
      have heq := nbg_quartic_equioscillation hLm0 hLm1 ha hq
      refine ⟨fun i => dwhMap (nbgA (qdwhLowerStep^[m] L₀)) (τ i), ?_, ?_, ?_, ?_, ?_⟩
      · change dwhMat (nbgA (qdwhStateIter m _).2) (qdwhStateIter m _).1 = _
        rw [hX, hL, dwhMat_svd ha hU hV]
      · change qdwhLowerStep (qdwhStateIter m _).2 = qdwhLowerStep^[m + 1] L₀
        rw [hL, Function.iterate_succ_apply']
      · rw [Function.iterate_succ_apply']
        exact (qdwhLowerStep_mono hLm0 le_rfl hLm1).1
      · rw [Function.iterate_succ_apply']
        exact (qdwhLowerStep_mono hLm0 le_rfl hLm1).2.2
      · intro i
        rw [Function.iterate_succ_apply']
        exact heq.2.2.2.2 (τ i) (hτ i).1 (hτ i).2
  obtain ⟨τ, hX6, _, _, _, hτ6⟩ := hinv 6
  have h6 := qdwh_six_step_double_precision_convergence hL₀_lo hL₀_hi
  rw [hX6]
  have hsub : U * Matrix.diagonal τ * Vᵀ - U * Vᵀ =
      U * Matrix.diagonal (fun i => τ i - 1) * Vᵀ := by
    have h1 : U * Vᵀ = U * (1 : Matrix (Fin n) (Fin n) ℝ) * Vᵀ := by rw [Matrix.mul_one]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub, frobNormSq_orthogonal_invariant hU hV, frobNormSq_diagonal]
  have hterm : ∀ i : Fin n, (τ i - 1) ^ 2 ≤ ((1 : ℝ) / 10 ^ 16) ^ 2 := by
    intro i
    have hlo : 1 - (1 : ℝ) / 10 ^ 16 < τ i := lt_of_lt_of_le h6.2.2.2.2.2.1 (hτ6 i).1
    have hhi : τ i ≤ 1 := (hτ6 i).2
    nlinarith
  calc ∑ i : Fin n, (τ i - 1) ^ 2
      ≤ ∑ _i : Fin n, ((1 : ℝ) / 10 ^ 16) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = (n : ℝ) * ((1 : ℝ) / 10 ^ 16) ^ 2 := by simp

end QDWHMatrixFormulation

end PNP.QDWHZolotarevPolarBoundsCore
