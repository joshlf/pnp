/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MOO10HypercontractivityInvarianceCore

/-!
# MOO10 Non-Linear Lindeberg Invariance Principle and Noise-Operator Truncation Bridge

This module formalizes the core non-linear Lindeberg invariance principle (Theorems 3.18 and
3.19) and the Bonami–Beckner noise-operator truncation bridge of Elchanan Mossel,
Ryan O'Donnell, and Krzysztof Oleszkiewicz, *"Noise Stability of Functions with Low Influences:
Invariance and Optimality"*, *Annals of Mathematics* 171(1):295–341 (2010),
`doi:10.4007/annals.2010.171.295` (preliminary version *FOCS 2005*,
`doi:10.1109/sfcs.2005.53`).

## Contents

1. **Lindeberg hybrid interpolation.** The `n`-step hybrid sequence `hybridEnsemble X Y k`
   interpolating coordinate-by-coordinate between arbitrary independent product ensembles
   `X` and `Y`, telescoping identities, and single-coordinate 3rd- and 4th-order Taylor
   cancellation lemmas.
2. **Unconditional MOO10 Non-Linear Lindeberg Invariance.**
   - `moo10_lindeberg_invariance_order3`: for ANY two `(2, 4)`-hypercontractive standardized
     ensembles `X, Y` with 3rd absolute moments `≤ B₃`, any degree-`≤ d` multilinear `Q` with
     `max_i Inf_i(Q) ≤ τ`, and any `ψ` satisfying `HasTaylorBound3 ψ ψ₁ ψ₂ C₃`,
     `|𝔼[ψ(Q(X))] - 𝔼[ψ(Q(Y))]| ≤ (C₃ / 3) · B₃ · C^(d - 1) · √τ · I(Q)`
     (and `≤ (C₃ / 3) · B₃ · C^(d - 1) · d · √τ` when `Var(Q) ≤ 1`).
   - `moo10_lindeberg_invariance_order4`: when `X` and `Y` additionally match third moments
     (`𝔼[X_i^3] = 𝔼[Y_i^3]`) with fourth moments `≤ B₄` and `ψ` satisfies `HasTaylorBound4`,
     `|𝔼[ψ(Q(X))] - 𝔼[ψ(Q(Y))]| ≤ (C₄ / 12) · B₄ · C^(2 (d - 1)) · τ · I(Q)`
     (specialized directly to Rademacher vs. three-point discrete Gaussian `{-√3, 0, +√3}`
     and Rademacher vs. standardized `m`-bit binomial CLT ensembles!).
3. **Boolean Fourier expansion, `T_ρ` noise operator, and truncation bridge.**
   Exact Fourier inversion and Parseval on `{0, 1}^n`, the Markov kernel representation of
   `T_ρ` proving `[0, 1]`-contraction (`noiseOp_mem_Icc`), noise stability `noiseStab ρ f`,
   truncation `L^2` error `‖T_ρ Q - (T_ρ Q)^(≤ d)‖_2^2 ≤ ρ^(2 d) ‖Q‖_2^2`, and monotonicity
   of coordinate influences and variance under `truncPoly d ∘ noisePoly ρ`.

## Scope

Every theorem in this module is proved unconditionally from the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace PNP.MOO10LowInfluenceGaussianInvarianceCore

open Finset PNP.MOO10HypercontractivityInvarianceCore

noncomputable section

/-! ## Section 1: Lindeberg hybrid interpolation and single-step Taylor cancellation -/

/-- The `k`-th Lindeberg hybrid ensemble replacing the first `k` coordinates of `X` with `Y`. -/
def hybridEnsemble {n : ℕ} (X Y : Ensemble n) (k : ℕ) : Ensemble n :=
  fun i => if (i : ℕ) < k then Y i else X i

/-- At `k = 0`, `hybridEnsemble X Y 0 = X`. -/
theorem hybridEnsemble_zero {n : ℕ} (X Y : Ensemble n) :
    hybridEnsemble X Y 0 = X := by
  ext i
  simp [hybridEnsemble]

/-- At `k = n`, `hybridEnsemble X Y n = Y`. -/
theorem hybridEnsemble_self {n : ℕ} (X Y : Ensemble n) :
    hybridEnsemble X Y n = Y := by
  ext i
  simp [hybridEnsemble, i.isLt]

/-- Consecutive hybrids `k = i` and `k = i + 1` agree on every coordinate `j ≠ i`. -/
theorem hybridEnsemble_agree_ne {n : ℕ} (X Y : Ensemble n) (i j : Fin n) (hji : j ≠ i) :
    hybridEnsemble X Y i.1 j = hybridEnsemble X Y (i.1 + 1) j := by
  unfold hybridEnsemble
  have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
  by_cases hlt : j.1 < i.1
  · have hlt' : j.1 < i.1 + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt']
  · have hgt : i.1 < j.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
    have hnot : ¬ j.1 < i.1 + 1 := by omega
    simp [hlt, hnot]

/-- At step `i`, the `i`-th coordinate of `hybridEnsemble X Y i` is `X i`. -/
theorem hybridEnsemble_at_left {n : ℕ} (X Y : Ensemble n) (i : Fin n) :
    hybridEnsemble X Y i.1 i = X i := by
  simp [hybridEnsemble]

/-- At step `i`, the `i`-th coordinate of `hybridEnsemble X Y (i + 1)` is `Y i`. -/
theorem hybridEnsemble_at_right {n : ℕ} (X Y : Ensemble n) (i : Fin n) :
    hybridEnsemble X Y (i.1 + 1) i = Y i := by
  simp [hybridEnsemble]

/-- Every Lindeberg hybrid inherits coordinatewise `(2, 4)`-hypercontractivity. -/
theorem hybridEnsemble_isHypercontractive24 {n : ℕ} {X Y : Ensemble n} {C : ℝ}
    (hX : ∀ i : Fin n, IsHypercontractive24 (X i) C)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C) (k : ℕ) (i : Fin n) :
    IsHypercontractive24 (hybridEnsemble X Y k i) C := by
  unfold hybridEnsemble
  split_ifs
  · exact hY i
  · exact hX i

/-- Telescoping identity across the `n`-step Lindeberg hybrid path from `X` to `Y`. -/
theorem expectProd_telescope {n : ℕ} (X Y : Ensemble n) (F : (Fin n → ℝ) → ℝ) :
    expectProd X F - expectProd Y F =
      ∑ i : Fin n,
        (expectProd (hybridEnsemble X Y i.1) F - expectProd (hybridEnsemble X Y (i.1 + 1)) F) := by
  have hrange : ∀ m : ℕ,
      expectProd (hybridEnsemble X Y 0) F - expectProd (hybridEnsemble X Y m) F =
        ∑ k ∈ Finset.range m,
          (expectProd (hybridEnsemble X Y k) F - expectProd (hybridEnsemble X Y (k + 1)) F) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  have hfin := hrange n
  rw [hybridEnsemble_zero, hybridEnsemble_self] at hfin
  rw [hfin]
  exact (Fin.sum_univ_eq_sum_range (fun k =>
    expectProd (hybridEnsemble X Y k) F - expectProd (hybridEnsemble X Y (k + 1)) F) n).symm

/-- Single-coordinate 3rd-order Taylor comparison when `X_i` and `Y_i` are standardized. -/
theorem lindeberg_single_step_order3 {X Y : FinRV} (hX : IsStandardRV X) (hY : IsStandardRV Y)
    {ψ ψ₁ ψ₂ : ℝ → ℝ} {C₃ : ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) (u v : ℝ) :
    |X.expect (fun t => ψ (u + t * v)) - Y.expect (fun t => ψ (u + t * v))| ≤
      (C₃ / 6) * (X.expect (fun t => |t| ^ 3) + Y.expect (fun t => |t| ^ 3)) * |v| ^ 3 := by
  let P : ℝ → ℝ := fun t => ψ u + ψ₁ u * (t * v) + (1 / 2) * ψ₂ u * (t * v) ^ 2
  have hP : ∀ (Z : FinRV), IsStandardRV Z → Z.expect P = ψ u + (1 / 2) * ψ₂ u * v ^ 2 := by
    intro Z hZ
    have hpt : P = fun t => (ψ u + (ψ₁ u * v) * t) + ((1 / 2) * ψ₂ u * v ^ 2) * t ^ 2 := by
      ext t; simp only [P]; ring
    rw [hpt, Z.expect_add, Z.expect_add, Z.expect_const, Z.expect_const_mul, Z.expect_const_mul,
      hZ.mean_zero, hZ.second_moment_one]
    ring
  have hrem : ∀ (Z : FinRV),
      |Z.expect (fun t => ψ (u + t * v) - P t)| ≤
        (C₃ / 6) * Z.expect (fun t => |t| ^ 3) * |v| ^ 3 := by
    intro Z
    calc
      |Z.expect (fun t => ψ (u + t * v) - P t)|
          ≤ Z.expect (fun t => |ψ (u + t * v) - P t|) := Z.abs_expect_le _
      _ ≤ Z.expect (fun t => (C₃ / 6) * |t * v| ^ 3) :=
            Z.expect_mono fun t => hψ.remainder_le u (t * v)
      _ = (C₃ / 6) * Z.expect (fun t => |t| ^ 3) * |v| ^ 3 := by
            have hpt : (fun t => (C₃ / 6) * |t * v| ^ 3) =
                fun t => ((C₃ / 6) * |v| ^ 3) * |t| ^ 3 := by
              ext t
              rw [abs_mul, mul_pow]
              ring
            rw [hpt, Z.expect_const_mul]
            ring
  have hsub :
      X.expect (fun t => ψ (u + t * v)) - Y.expect (fun t => ψ (u + t * v)) =
        X.expect (fun t => ψ (u + t * v) - P t) - Y.expect (fun t => ψ (u + t * v) - P t) := by
    rw [X.expect_sub, Y.expect_sub, hP X hX, hP Y hY]
    ring
  rw [hsub]
  calc
    |X.expect (fun t => ψ (u + t * v) - P t) - Y.expect (fun t => ψ (u + t * v) - P t)|
        ≤ |X.expect (fun t => ψ (u + t * v) - P t)| + |Y.expect (fun t => ψ (u + t * v) - P t)| :=
          abs_sub _ _
    _ ≤ (C₃ / 6) * X.expect (fun t => |t| ^ 3) * |v| ^ 3 +
        (C₃ / 6) * Y.expect (fun t => |t| ^ 3) * |v| ^ 3 :=
          add_le_add (hrem X) (hrem Y)
    _ = (C₃ / 6) * (X.expect (fun t => |t| ^ 3) + Y.expect (fun t => |t| ^ 3)) * |v| ^ 3 := by
          ring

/-- Single-coordinate 4th-order Taylor comparison when `X_i` and `Y_i` are standardized and
match third moments (`𝔼[X_i^3] = 𝔼[Y_i^3]`). -/
theorem lindeberg_single_step_order4 {X Y : FinRV} (hX : IsStandardRV X) (hY : IsStandardRV Y)
    (h3 : X.expect (fun t => t ^ 3) = Y.expect (fun t => t ^ 3))
    {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {C₄ : ℝ} (hψ : HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄) (u v : ℝ) :
    |X.expect (fun t => ψ (u + t * v)) - Y.expect (fun t => ψ (u + t * v))| ≤
      (C₄ / 24) * (X.expect (fun t => t ^ 4) + Y.expect (fun t => t ^ 4)) * v ^ 4 := by
  let P : ℝ → ℝ := fun t =>
    ψ u + ψ₁ u * (t * v) + (1 / 2) * ψ₂ u * (t * v) ^ 2 + (1 / 6) * ψ₃ u * (t * v) ^ 3
  have hP : ∀ (Z : FinRV), IsStandardRV Z →
      Z.expect P = ψ u + (1 / 2) * ψ₂ u * v ^ 2 +
        (1 / 6) * ψ₃ u * v ^ 3 * Z.expect (fun t => t ^ 3) := by
    intro Z hZ
    have hpt : P = fun t =>
        ((ψ u + (ψ₁ u * v) * t) + ((1 / 2) * ψ₂ u * v ^ 2) * t ^ 2) +
          ((1 / 6) * ψ₃ u * v ^ 3) * t ^ 3 := by
      ext t; simp only [P]; ring
    rw [hpt, Z.expect_add, Z.expect_add, Z.expect_add, Z.expect_const, Z.expect_const_mul,
      Z.expect_const_mul, Z.expect_const_mul, hZ.mean_zero, hZ.second_moment_one]
    ring
  have hrem : ∀ (Z : FinRV),
      |Z.expect (fun t => ψ (u + t * v) - P t)| ≤
        (C₄ / 24) * Z.expect (fun t => t ^ 4) * v ^ 4 := by
    intro Z
    calc
      |Z.expect (fun t => ψ (u + t * v) - P t)|
          ≤ Z.expect (fun t => |ψ (u + t * v) - P t|) := Z.abs_expect_le _
      _ ≤ Z.expect (fun t => (C₄ / 24) * (t * v) ^ 4) :=
            Z.expect_mono fun t => hψ.remainder_le u (t * v)
      _ = (C₄ / 24) * Z.expect (fun t => t ^ 4) * v ^ 4 := by
            have hpt : (fun t => (C₄ / 24) * (t * v) ^ 4) =
                fun t => ((C₄ / 24) * v ^ 4) * t ^ 4 := by
              ext t; ring
            rw [hpt, Z.expect_const_mul]
            ring
  have hsub :
      X.expect (fun t => ψ (u + t * v)) - Y.expect (fun t => ψ (u + t * v)) =
        X.expect (fun t => ψ (u + t * v) - P t) - Y.expect (fun t => ψ (u + t * v) - P t) := by
    rw [X.expect_sub, Y.expect_sub, hP X hX, hP Y hY, h3]
    ring
  rw [hsub]
  calc
    |X.expect (fun t => ψ (u + t * v) - P t) - Y.expect (fun t => ψ (u + t * v) - P t)|
        ≤ |X.expect (fun t => ψ (u + t * v) - P t)| + |Y.expect (fun t => ψ (u + t * v) - P t)| :=
          abs_sub _ _
    _ ≤ (C₄ / 24) * X.expect (fun t => t ^ 4) * v ^ 4 +
        (C₄ / 24) * Y.expect (fun t => t ^ 4) * v ^ 4 :=
          add_le_add (hrem X) (hrem Y)
    _ = (C₄ / 24) * (X.expect (fun t => t ^ 4) + Y.expect (fun t => t ^ 4)) * v ^ 4 := by
          ring

/-! ## Section 2: Unconditional MOO10 Non-Linear Lindeberg Invariance Theorems -/

/-- **MOO10 Non-Linear Lindeberg Invariance Principle (3rd-order, Theorem 3.18 / 3.19):**
For any two `(2, 4)`-hypercontractive standardized product ensembles `X, Y` with 3rd absolute
moments `≤ B₃`, any degree-`≤ d` multilinear polynomial `Q` with `max_i Inf_i(Q) ≤ τ`, and
any `C^3`-bounded test function `ψ` with `HasTaylorBound3 ψ ψ₁ ψ₂ C₃`:
`|𝔼[ψ(Q(X))] - 𝔼[ψ(Q(Y))]| ≤ (C₃ / 3) · B₃ · C^(d - 1) · √τ · totalInf Q`. -/
theorem moo10_lindeberg_invariance_order3 {n d : ℕ} {X Y : Ensemble n} {C B₃ τ C₃ : ℝ}
    (hC : 1 ≤ C) (hB₃ : 0 ≤ B₃)
    (hX : ∀ i : Fin n, IsHypercontractive24 (X i) C)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (hX3 : ∀ i : Fin n, (X i).expect (fun t => |t| ^ 3) ≤ B₃)
    (hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ : ℝ → ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) :
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
      (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ * totalInf Q := by
  rw [expectProd_telescope X Y (fun x => ψ (evalPoly Q x))]
  have htri := Finset.abs_sum_le_sum_abs
    (fun i : Fin n =>
      expectProd (hybridEnsemble X Y i.1) (fun x => ψ (evalPoly Q x)) -
      expectProd (hybridEnsemble X Y (i.1 + 1)) (fun x => ψ (evalPoly Q x)))
    Finset.univ
  refine htri.trans ?_
  unfold totalInf
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let E₁ := hybridEnsemble X Y i.1
  let E₂ := hybridEnsemble X Y (i.1 + 1)
  let U := evalPoly (polyWithout Q i)
  let V := evalPoly (polyDeriv Q i)
  let Φ : ℝ → (Fin n → ℝ) → ℝ := fun t x => ψ (U x + t * V x)
  have hindep : ∀ t x s, Φ t (Function.update x i s) = Φ t x := by
    intro t x s
    simp only [Φ, U, V, evalPoly_polyWithout_update, evalPoly_polyDeriv_update]
  have hQeq : (fun x => ψ (evalPoly Q x)) = fun x => Φ (x i) x := by
    ext x
    simp only [Φ, U, V, evalPoly_decomp Q i x]
  have hrep :
      expectProd E₁ (fun x => ψ (evalPoly Q x)) - expectProd E₂ (fun x => ψ (evalPoly Q x)) =
        expectProd E₁ (fun x => (E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)) := by
    rw [hQeq]
    exact expectProd_replace_coord E₁ E₂ i (hybridEnsemble_agree_ne X Y i) Φ hindep
  rw [hrep]
  have hE1i : E₁ i = X i := hybridEnsemble_at_left X Y i
  have hE2i : E₂ i = Y i := hybridEnsemble_at_right X Y i
  have hstep_pt : ∀ x : Fin n → ℝ,
      |(E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)| ≤
        ((C₃ / 3) * B₃) * |V x| ^ 3 := by
    intro x
    rw [hE1i, hE2i]
    have h1 := lindeberg_single_step_order3 (hX i).toIsStandardRV (hY i).toIsStandardRV hψ
      (U x) (V x)
    have hsum3 : (X i).expect (fun t => |t| ^ 3) + (Y i).expect (fun t => |t| ^ 3) ≤ 2 * B₃ := by
      linarith [hX3 i, hY3 i]
    have hC3nn : 0 ≤ C₃ / 6 := div_nonneg hψ.const_nonneg (by norm_num)
    calc
      |(X i).expect (fun t => ψ (U x + t * V x)) - (Y i).expect (fun t => ψ (U x + t * V x))|
          ≤ (C₃ / 6) * ((X i).expect (fun t => |t| ^ 3) + (Y i).expect (fun t => |t| ^ 3)) *
              |V x| ^ 3 := h1
      _ ≤ (C₃ / 6) * (2 * B₃) * |V x| ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum3 hC3nn) (by positivity)
      _ = ((C₃ / 3) * B₃) * |V x| ^ 3 := by ring
  have hE1hc : ∀ j : Fin n, IsHypercontractive24 (E₁ j) C :=
    hybridEnsemble_isHypercontractive24 hX hY i.1
  have hV3 :
      expectProd E₁ (fun x => |V x| ^ 3) ≤
        C ^ (d - 1) * infCoord Q i * Real.sqrt (infCoord Q i) := by
    have hcube := expectProd_abs_cube_le_of_hypercontractive hC hE1hc (hasDegLe_polyDeriv hdeg i)
    rwa [l2Sq_polyDeriv] at hcube
  have hsqrt_le : Real.sqrt (infCoord Q i) ≤ Real.sqrt τ := Real.sqrt_le_sqrt (hinf i)
  have hCnn : 0 ≤ C ^ (d - 1) := pow_nonneg (le_trans (by norm_num) hC) _
  have hcoeff_nn : 0 ≤ (C₃ / 3) * B₃ := mul_nonneg (div_nonneg hψ.const_nonneg (by norm_num)) hB₃
  calc
    |expectProd E₁ (fun x => (E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x))|
        ≤ expectProd E₁ (fun x => |(E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)|) :=
          abs_expectProd_le _ _
    _ ≤ expectProd E₁ (fun x => ((C₃ / 3) * B₃) * |V x| ^ 3) :=
          expectProd_mono E₁ hstep_pt
    _ = ((C₃ / 3) * B₃) * expectProd E₁ (fun x => |V x| ^ 3) :=
          expectProd_const_mul _ _ _
    _ ≤ ((C₃ / 3) * B₃) * (C ^ (d - 1) * infCoord Q i * Real.sqrt (infCoord Q i)) :=
          mul_le_mul_of_nonneg_left hV3 hcoeff_nn
    _ ≤ ((C₃ / 3) * B₃) * (C ^ (d - 1) * infCoord Q i * Real.sqrt τ) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          exact mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hCnn (infCoord_nonneg Q i))
    _ = (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ * infCoord Q i := by ring

/-- Variance-normalized corollary of 3rd-order MOO10 Lindeberg invariance (`Var(Q) ≤ 1`):
error is `≤ (C₃ / 3) · B₃ · C^(d - 1) · d · √τ`. -/
theorem moo10_lindeberg_invariance_order3_var_le_one {n d : ℕ} {X Y : Ensemble n} {C B₃ τ C₃ : ℝ}
    (hC : 1 ≤ C) (hB₃ : 0 ≤ B₃)
    (hX : ∀ i : Fin n, IsHypercontractive24 (X i) C)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (hX3 : ∀ i : Fin n, (X i).expect (fun t => |t| ^ 3) ≤ B₃)
    (hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d) (hvar : variance Q ≤ 1)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ : ℝ → ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) :
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
      (C₃ / 3) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ := by
  have hbase := moo10_lindeberg_invariance_order3 hC hB₃ hX hY hX3 hY3 hdeg hinf hψ
  have hI : totalInf Q ≤ (d : ℝ) := by
    calc
      totalInf Q ≤ (d : ℝ) * variance Q := totalInf_le_deg_mul_variance hdeg
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
      _ = (d : ℝ) := mul_one _
  have hpre : 0 ≤ (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ := by
    have hCnn : 0 ≤ C := le_trans (by norm_num) hC
    have hC3 : 0 ≤ C₃ := hψ.const_nonneg
    positivity
  calc
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))|
        ≤ (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ * totalInf Q := hbase
    _ ≤ (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hI hpre
    _ = (C₃ / 3) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ := by ring

/-- Fourth-moment-only version of 3rd-order MOO10 Lindeberg invariance (no symmetry required):
assuming only standardized `X, Y` with `𝔼[X_i^4], 𝔼[Y_i^4] ≤ B`, automatically deduces
`C = 3 + √B` and `B₃ = √B`. -/
theorem moo10_lindeberg_invariance_order3_of_fourth_moment {n d : ℕ} {X Y : Ensemble n}
    {B τ C₃ : ℝ}
    (hX : IsStandardEnsemble X) (hY : IsStandardEnsemble Y)
    (hX4 : ∀ i : Fin n, (X i).expect (fun t => t ^ 4) ≤ B)
    (hY4 : ∀ i : Fin n, (Y i).expect (fun t => t ^ 4) ≤ B)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ : ℝ → ℝ} (hψ : HasTaylorBound3 ψ ψ₁ ψ₂ C₃) :
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
      (C₃ / 3) * Real.sqrt B * (3 + Real.sqrt B) ^ (d - 1) * Real.sqrt τ * totalInf Q := by
  exact moo10_lindeberg_invariance_order3
    (by linarith [Real.sqrt_nonneg B])
    (Real.sqrt_nonneg B)
    (fun i => isHypercontractive24_of_fourth_moment (hX i) (hX4 i))
    (fun i => isHypercontractive24_of_fourth_moment (hY i) (hY4 i))
    (fun i => (hX i).expect_abs_cube_le_sqrt (hX4 i))
    (fun i => (hY i).expect_abs_cube_le_sqrt (hY4 i))
    hdeg hinf hψ

/-- `ContDiff ℝ 3` specialization of 3rd-order MOO10 Lindeberg invariance. -/
theorem moo10_lindeberg_invariance_order3_contDiff {n d : ℕ} {X Y : Ensemble n}
    {C B₃ τ C₃ : ℝ} (hC : 1 ≤ C) (hB₃ : 0 ≤ B₃)
    (hX : ∀ i : Fin n, IsHypercontractive24 (X i) C)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (hX3 : ∀ i : Fin n, (X i).expect (fun t => |t| ^ 3) ≤ B₃)
    (hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (hbd : ∀ t, |iteratedDeriv 3 ψ t| ≤ C₃) :
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
      (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ * totalInf Q :=
  moo10_lindeberg_invariance_order3 hC hB₃ hX hY hX3 hY3 hdeg hinf
    (hasTaylorBound3_of_contDiff hψ hbd)

/-- **MOO10 Sharp 4th-Order Non-Linear Lindeberg Invariance (moment-3 matching):**
When `X` and `Y` match third moments (`𝔼[X_i^3] = 𝔼[Y_i^3]`, e.g., symmetric ensembles) with
fourth moments `≤ B₄` and `ψ` satisfies `HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄`:
`|𝔼[ψ(Q(X))] - 𝔼[ψ(Q(Y))]| ≤ (C₄ / 12) · B₄ · C^(2 (d - 1)) · τ · totalInf Q`. -/
theorem moo10_lindeberg_invariance_order4 {n d : ℕ} {X Y : Ensemble n} {C B₄ τ C₄ : ℝ}
    (hC : 1 ≤ C) (hB₄ : 0 ≤ B₄)
    (hX : ∀ i : Fin n, IsHypercontractive24 (X i) C)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (h3match : ∀ i : Fin n, (X i).expect (fun t => t ^ 3) = (Y i).expect (fun t => t ^ 3))
    (hX4 : ∀ i : Fin n, (X i).expect (fun t => t ^ 4) ≤ B₄)
    (hY4 : ∀ i : Fin n, (Y i).expect (fun t => t ^ 4) ≤ B₄)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ} (hψ : HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄) :
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
      (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * τ * totalInf Q := by
  rw [expectProd_telescope X Y (fun x => ψ (evalPoly Q x))]
  have htri := Finset.abs_sum_le_sum_abs
    (fun i : Fin n =>
      expectProd (hybridEnsemble X Y i.1) (fun x => ψ (evalPoly Q x)) -
      expectProd (hybridEnsemble X Y (i.1 + 1)) (fun x => ψ (evalPoly Q x)))
    Finset.univ
  refine htri.trans ?_
  unfold totalInf
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let E₁ := hybridEnsemble X Y i.1
  let E₂ := hybridEnsemble X Y (i.1 + 1)
  let U := evalPoly (polyWithout Q i)
  let V := evalPoly (polyDeriv Q i)
  let Φ : ℝ → (Fin n → ℝ) → ℝ := fun t x => ψ (U x + t * V x)
  have hindep : ∀ t x s, Φ t (Function.update x i s) = Φ t x := by
    intro t x s
    simp only [Φ, U, V, evalPoly_polyWithout_update, evalPoly_polyDeriv_update]
  have hQeq : (fun x => ψ (evalPoly Q x)) = fun x => Φ (x i) x := by
    ext x
    simp only [Φ, U, V, evalPoly_decomp Q i x]
  have hrep :
      expectProd E₁ (fun x => ψ (evalPoly Q x)) - expectProd E₂ (fun x => ψ (evalPoly Q x)) =
        expectProd E₁ (fun x => (E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)) := by
    rw [hQeq]
    exact expectProd_replace_coord E₁ E₂ i (hybridEnsemble_agree_ne X Y i) Φ hindep
  rw [hrep]
  have hE1i : E₁ i = X i := hybridEnsemble_at_left X Y i
  have hE2i : E₂ i = Y i := hybridEnsemble_at_right X Y i
  have hstep_pt : ∀ x : Fin n → ℝ,
      |(E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)| ≤
        ((C₄ / 12) * B₄) * (V x) ^ 4 := by
    intro x
    rw [hE1i, hE2i]
    have h1 := lindeberg_single_step_order4 (hX i).toIsStandardRV (hY i).toIsStandardRV
      (h3match i) hψ (U x) (V x)
    have hsum4 : (X i).expect (fun t => t ^ 4) + (Y i).expect (fun t => t ^ 4) ≤ 2 * B₄ := by
      linarith [hX4 i, hY4 i]
    have hC4nn : 0 ≤ C₄ / 24 := div_nonneg hψ.const_nonneg (by norm_num)
    calc
      |(X i).expect (fun t => ψ (U x + t * V x)) - (Y i).expect (fun t => ψ (U x + t * V x))|
          ≤ (C₄ / 24) * ((X i).expect (fun t => t ^ 4) + (Y i).expect (fun t => t ^ 4)) *
              (V x) ^ 4 := h1
      _ ≤ (C₄ / 24) * (2 * B₄) * (V x) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum4 hC4nn) (by positivity)
      _ = ((C₄ / 12) * B₄) * (V x) ^ 4 := by ring
  have hE1hc : ∀ j : Fin n, IsHypercontractive24 (E₁ j) C :=
    hybridEnsemble_isHypercontractive24 hX hY i.1
  have hV4 :
      expectProd E₁ (fun x => (V x) ^ 4) ≤
        C ^ (2 * (d - 1)) * (infCoord Q i) ^ 2 := by
    have h4 := moo10_bonami_2_4_hypercontractivity hC hE1hc (hasDegLe_polyDeriv hdeg i)
    rwa [l2Sq_polyDeriv] at h4
  have hCnn : 0 ≤ C ^ (2 * (d - 1)) := pow_nonneg (le_trans (by norm_num) hC) _
  have hcoeff_nn : 0 ≤ (C₄ / 12) * B₄ := mul_nonneg (div_nonneg hψ.const_nonneg (by norm_num)) hB₄
  have hsq_le : (infCoord Q i) ^ 2 ≤ τ * infCoord Q i := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hinf i) (infCoord_nonneg Q i)
  calc
    |expectProd E₁ (fun x => (E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x))|
        ≤ expectProd E₁ (fun x => |(E₁ i).expect (fun t => Φ t x) - (E₂ i).expect (fun t => Φ t x)|) :=
          abs_expectProd_le _ _
    _ ≤ expectProd E₁ (fun x => ((C₄ / 12) * B₄) * (V x) ^ 4) :=
          expectProd_mono E₁ hstep_pt
    _ = ((C₄ / 12) * B₄) * expectProd E₁ (fun x => (V x) ^ 4) :=
          expectProd_const_mul _ _ _
    _ ≤ ((C₄ / 12) * B₄) * (C ^ (2 * (d - 1)) * (infCoord Q i) ^ 2) :=
          mul_le_mul_of_nonneg_left hV4 hcoeff_nn
    _ ≤ ((C₄ / 12) * B₄) * (C ^ (2 * (d - 1)) * (τ * infCoord Q i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hCnn) hcoeff_nn
    _ = (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * τ * infCoord Q i := by ring

/-- Variance-normalized corollary of 4th-order MOO10 Lindeberg invariance (`Var(Q) ≤ 1`):
linear-in-`τ` error `≤ (C₄ / 12) · B₄ · C^(2 (d - 1)) · d · τ`. -/
theorem moo10_lindeberg_invariance_order4_var_le_one {n d : ℕ} {X Y : Ensemble n}
    {C B₄ τ C₄ : ℝ} (hC : 1 ≤ C) (hB₄ : 0 ≤ B₄) (hτ : 0 ≤ τ)
    (hX : ∀ i : Fin n, IsHypercontractive24 (X i) C)
    (hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
    (h3match : ∀ i : Fin n, (X i).expect (fun t => t ^ 3) = (Y i).expect (fun t => t ^ 3))
    (hX4 : ∀ i : Fin n, (X i).expect (fun t => t ^ 4) ≤ B₄)
    (hY4 : ∀ i : Fin n, (Y i).expect (fun t => t ^ 4) ≤ B₄)
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d) (hvar : variance Q ≤ 1)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ} (hψ : HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄) :
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
      (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * (d : ℝ) * τ := by
  have hbase := moo10_lindeberg_invariance_order4 hC hB₄ hX hY h3match hX4 hY4 hdeg hinf hψ
  have hI : totalInf Q ≤ (d : ℝ) := by
    calc
      totalInf Q ≤ (d : ℝ) * variance Q := totalInf_le_deg_mul_variance hdeg
      _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d)
      _ = (d : ℝ) := mul_one _
  have hpre : 0 ≤ (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * τ := by
    have hCnn : 0 ≤ C := le_trans (by norm_num) hC
    have hC4 : 0 ≤ C₄ := hψ.const_nonneg
    positivity
  calc
    |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))|
        ≤ (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * τ * totalInf Q := hbase
    _ ≤ (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * τ * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hI hpre
    _ = (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * (d : ℝ) * τ := by ring

/-- Concrete 4th-order invariance comparing `±1` Rademacher bits against three-point
`N(0, 1)`-moment-matched discrete Gaussians `{-√3, 0, +√3}`. -/
theorem moo10_rademacher_vs_discreteGauss3_order4 {n d : ℕ} {τ C₄ : ℝ}
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ} (hψ : HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄) :
    |expectProd (rademacherEnsemble n) (fun x => ψ (evalPoly Q x)) -
        expectProd (discreteGauss3Ensemble n) (fun x => ψ (evalPoly Q x))| ≤
      (C₄ / 4) * 3 ^ (2 * (d - 1)) * τ * totalInf Q := by
  have h := moo10_lindeberg_invariance_order4 (C := 3) (B₄ := 3)
    (by norm_num) (by norm_num)
    (fun _ => rademacherRV_hypercontractive)
    (fun _ => discreteGauss3RV_hypercontractive)
    (fun _ => by rw [rademacherRV_third_moment, discreteGauss3RV_third_moment])
    (fun _ => by rw [rademacherRV_fourth_moment]; norm_num)
    (fun _ => le_of_eq discreteGauss3RV_fourth_moment)
    hdeg hinf hψ
  calc
    |expectProd (rademacherEnsemble n) (fun x => ψ (evalPoly Q x)) -
        expectProd (discreteGauss3Ensemble n) (fun x => ψ (evalPoly Q x))|
        ≤ (C₄ / 12) * 3 * 3 ^ (2 * (d - 1)) * τ * totalInf Q := h
    _ = (C₄ / 4) * 3 ^ (2 * (d - 1)) * τ * totalInf Q := by ring

/-- Concrete 4th-order invariance comparing `±1` Rademacher bits against `m`-bit standardized
binomial CLT approximations `stdBinomEnsemble m n` (uniform in `m ≥ 1`!). -/
theorem moo10_rademacher_vs_stdBinom_order4 {n m d : ℕ} (hm : 1 ≤ m) {τ C₄ : ℝ}
    {Q : Finset (Fin n) → ℝ} (hdeg : HasDegLe Q d)
    (hinf : ∀ i : Fin n, infCoord Q i ≤ τ)
    {ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ} (hψ : HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄) :
    |expectProd (rademacherEnsemble n) (fun x => ψ (evalPoly Q x)) -
        expectProd (stdBinomEnsemble m n) (fun x => ψ (evalPoly Q x))| ≤
      (C₄ / 4) * 3 ^ (2 * (d - 1)) * τ * totalInf Q := by
  have h := moo10_lindeberg_invariance_order4 (C := 3) (B₄ := 3)
    (by norm_num) (by norm_num)
    (fun _ => rademacherRV_hypercontractive)
    (fun _ => stdBinomRV_hypercontractive hm)
    (fun _ => by rw [rademacherRV_third_moment, stdBinomRV_third_moment])
    (fun _ => by rw [rademacherRV_fourth_moment]; norm_num)
    (fun _ => stdBinomRV_fourth_moment_le_three hm)
    hdeg hinf hψ
  calc
    |expectProd (rademacherEnsemble n) (fun x => ψ (evalPoly Q x)) -
        expectProd (stdBinomEnsemble m n) (fun x => ψ (evalPoly Q x))|
        ≤ (C₄ / 12) * 3 * 3 ^ (2 * (d - 1)) * τ * totalInf Q := h
    _ = (C₄ / 4) * 3 ^ (2 * (d - 1)) * τ * totalInf Q := by ring

/-! ## Section 3: Boolean Fourier expansion, `T_ρ` noise operator, and truncation bridge -/

/-- Map Boolean `false ↦ +1`, `true ↦ -1`. -/
def boolToSign (b : Bool) : ℝ := if b then -1 else 1

/-- Coordinatewise sign encoding `Fin n → Bool` into `{-1, +1}^n ⊆ (Fin n → ℝ)`. -/
def boolVecToSign {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ := fun i => boolToSign (x i)

/-- Uniform expectation on the Boolean hypercube `{0, 1}^n`. -/
def expectBool {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x

/-- Product expectation over `rademacherEnsemble n` coincides with `expectBool`. -/
theorem expectProd_rademacher_eq_expectBool {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    expectProd (rademacherEnsemble n) F = expectBool (fun x => F (boolVecToSign x)) := by
  unfold expectProd expectBool prodProb prodVal rademacherEnsemble rademacherRV
  let e : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
        invFun := fun k => k.1 == 1
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun k => by
          match k with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl }
  rw [← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp : (∏ i : Fin n, (![1 / 2, 1 / 2] : Fin 2 → ℝ) (e x i)) = ((2 : ℝ) ^ n)⁻¹ := by
    have hpt : ∀ i : Fin n, (![1 / 2, 1 / 2] : Fin 2 → ℝ) (e x i) = (2 : ℝ)⁻¹ := by
      intro i
      cases h : x i <;> simp [e, h]
    simp_rw [hpt]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hv : (fun i : Fin n => (![1, -1] : Fin 2 → ℝ) (e x i)) = boolVecToSign x := by
    ext i
    cases h : x i <;> simp [e, h, boolVecToSign, boolToSign]
  rw [hp, hv]

/-- Fourier coefficient `f̂(S) = 𝔼_{x ∈ {0,1}^n}[f(x) χ_S(x)]`. -/
def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  expectBool (fun x => f x * monomial S (boolVecToSign x))

/-- Every Boolean character squares to `1`. -/
theorem monomial_boolVecToSign_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomial S (boolVecToSign x) * monomial S (boolVecToSign x) = 1 := by
  unfold monomial boolVecToSign boolToSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  cases x i <;> norm_num

/-- Sum of products of characters over all subsets `S ⊆ Fin n` equals `2^n` if `y = x`
and `0` otherwise. -/
theorem sum_monomial_boolVecToSign_mul {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), monomial S (boolVecToSign y) * monomial S (boolVecToSign x)) =
      if y = x then (2 : ℝ) ^ n else 0 := by
  have hfactor :
      (∑ S : Finset (Fin n), monomial S (boolVecToSign y) * monomial S (boolVecToSign x)) =
        ∏ i : Fin n, (boolToSign (y i) * boolToSign (x i) + 1) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold monomial boolVecToSign
    rw [← Finset.prod_mul_distrib]
    simp only [Finset.prod_const_one, mul_one]
  rw [hfactor]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    have hpt : ∀ i : Fin n, boolToSign (y i) * boolToSign (y i) + 1 = 2 := by
      intro i; unfold boolToSign; cases y i <;> norm_num
    simp_rw [hpt]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hyx, ite_false]
    have hdiff : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    rcases hdiff with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold boolToSign
    cases hy : y i <;> cases hx : x i <;> simp_all

/-- Exact Fourier expansion on the Boolean hypercube: `evalPoly (fourierCoeff f) (boolVecToSign x) = f x`. -/
theorem fourier_expansion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    evalPoly (fourierCoeff f) (boolVecToSign x) = f x := by
  unfold evalPoly fourierCoeff expectBool
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hswap :
      (∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
          f y * (monomial S (boolVecToSign y) * monomial S (boolVecToSign x))) =
        ∑ y : Fin n → Bool,
          f y * ∑ S : Finset (Fin n),
            monomial S (boolVecToSign y) * monomial S (boolVecToSign x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  have h1 :
      (∑ S : Finset (Fin n),
          (∑ y : Fin n → Bool, f y * monomial S (boolVecToSign y)) *
            monomial S (boolVecToSign x)) =
        ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
          f y * (monomial S (boolVecToSign y) * monomial S (boolVecToSign x)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, hswap]
  simp_rw [sum_monomial_boolVecToSign_mul]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    have h2ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    field_simp [h2ne]
  · intro y _ hyx
    simp [hyx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Parseval's identity on the Boolean hypercube: `l2Sq (fourierCoeff f) = 𝔼[f(x)^2]`. -/
theorem fourier_parseval {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    l2Sq (fourierCoeff f) = expectBool (fun x => (f x) ^ 2) := by
  have hstd : IsStandardEnsemble (rademacherEnsemble n) := fun _ => rademacherRV_isStandard
  rw [← expectProd_evalPoly_sq hstd (fourierCoeff f), expectProd_rademacher_eq_expectBool]
  congr 1
  ext x
  rw [fourier_expansion]

/-- Any `[-1, 1]`-valued Boolean function has `l2Sq (fourierCoeff f) ≤ 1`. -/
theorem fourier_l2Sq_le_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    l2Sq (fourierCoeff f) ≤ 1 := by
  rw [fourier_parseval]
  unfold expectBool
  have hsum : (∑ x : Fin n → Bool, (f x) ^ 2) ≤ (2 : ℝ) ^ n := by
    calc
      (∑ x : Fin n → Bool, (f x) ^ 2) ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hsq : (f x) ^ 2 = |f x| ^ 2 := (sq_abs (f x)).symm
        rw [hsq]
        nlinarith [hf x, abs_nonneg (f x)]
      _ = (2 : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rfl
  have hpos : 0 ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  calc
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (f x) ^ 2
        ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum hpos
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- Any `[0, 1]`-valued Boolean function has `l2Sq (fourierCoeff f) ≤ 1` and `variance ≤ 1`. -/
theorem fourier_l2Sq_le_one_of_Icc {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    l2Sq (fourierCoeff f) ≤ 1 ∧ variance (fourierCoeff f) ≤ 1 := by
  have hl2 : l2Sq (fourierCoeff f) ≤ 1 :=
    fourier_l2Sq_le_one fun x => abs_le.mpr ⟨by linarith [(hf x).1], (hf x).2⟩
  exact ⟨hl2, (variance_le_l2Sq _).trans hl2⟩

/-- Bonami–Beckner Markov transition kernel `P_ρ(x, y) = ∏_i ((1 ± ρ) / 2)`. -/
def noiseKernel {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- For `-1 ≤ ρ ≤ 1`, every kernel weight `noiseKernel ρ x y` is nonnegative. -/
theorem noiseKernel_nonneg {n : ℕ} {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    (x y : Fin n → Bool) : 0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

/-- The Markov kernel weights sum to `1` over `y : Fin n → Bool`. -/
theorem sum_noiseKernel_eq_one {n : ℕ} (ρ : ℝ) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, noiseKernel ρ x y) = 1 := by
  unfold noiseKernel
  rw [← Fintype.prod_sum (fun i b => if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

/-- Eigenfunction action of `noiseKernel ρ` on multilinear characters:
`∑_y P_ρ(x, y) χ_S(y) = ρ^|S| χ_S(x)`. -/
theorem sum_noiseKernel_monomial {n : ℕ} (ρ : ℝ) (x : Fin n → Bool) (S : Finset (Fin n)) :
    (∑ y : Fin n → Bool, noiseKernel ρ x y * monomial S (boolVecToSign y)) =
      ρ ^ S.card * monomial S (boolVecToSign x) := by
  let g : Fin n → Bool → ℝ := fun i b =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if i ∈ S then boolToSign b else 1)
  have hpt : ∀ y : Fin n → Bool,
      noiseKernel ρ x y * monomial S (boolVecToSign y) = ∏ i : Fin n, g i (y i) := by
    intro y
    unfold noiseKernel monomial boolVecToSign
    simp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hpt]
  rw [← Fintype.prod_sum g]
  have hcoord : ∀ i : Fin n,
      (∑ b : Bool, g i b) = if i ∈ S then ρ * boolToSign (x i) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S
    · simp only [g, hi, ite_true, boolToSign]
      cases x i <;> simp <;> ring
    · simp only [g, hi, ite_false, mul_one]
      cases x i <;> simp <;> ring
  simp_rw [hcoord]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]
  rfl

/-- Bonami–Beckner noise operator `T_ρ f(x) = ∑_S ρ^|S| f̂(S) χ_S(x)`. -/
def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  evalPoly (noisePoly ρ (fourierCoeff f)) (boolVecToSign x)

/-- Exact equivalence between the spectral and Markov-kernel forms of `T_ρ`. -/
theorem noiseOp_eq_kernel_sum {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    noiseOp ρ f x = ∑ y : Fin n → Bool, noiseKernel ρ x y * f y := by
  have hfx : ∀ y : Fin n → Bool, f y = evalPoly (fourierCoeff f) (boolVecToSign y) :=
    fun y => (fourier_expansion f y).symm
  conv_rhs =>
    arg 2; ext y; rw [hfx y]
  unfold evalPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold noiseOp evalPoly noisePoly
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 :
      (∑ y : Fin n → Bool, noiseKernel ρ x y * (fourierCoeff f S * monomial S (boolVecToSign y))) =
        fourierCoeff f S * ∑ y : Fin n → Bool, noiseKernel ρ x y * monomial S (boolVecToSign y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, sum_noiseKernel_monomial]
  ring

/-- `T_ρ` is a contraction on `[0, 1]`-valued Boolean functions whenever `-1 ≤ ρ ≤ 1`. -/
theorem noiseOp_mem_Icc {n : ℕ} {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : Fin n → Bool) :
    0 ≤ noiseOp ρ f x ∧ noiseOp ρ f x ≤ 1 := by
  rw [noiseOp_eq_kernel_sum]
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (noiseKernel_nonneg hρ1 hρ2 x y) (hf y).1
  · calc
      (∑ y : Fin n → Bool, noiseKernel ρ x y * f y)
          ≤ ∑ y : Fin n → Bool, noiseKernel ρ x y * 1 := by
            refine Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hf y).2 (noiseKernel_nonneg hρ1 hρ2 x y)
      _ = 1 := by simp [sum_noiseKernel_eq_one]

/-- `T_ρ` is a contraction on `[-1, 1]`-valued Boolean functions whenever `-1 ≤ ρ ≤ 1`. -/
theorem noiseOp_abs_le_one {n : ℕ} {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ y, |f y| ≤ 1) (x : Fin n → Bool) :
    |noiseOp ρ f x| ≤ 1 := by
  rw [noiseOp_eq_kernel_sum]
  calc
    |∑ y : Fin n → Bool, noiseKernel ρ x y * f y|
        ≤ ∑ y : Fin n → Bool, |noiseKernel ρ x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Fin n → Bool, noiseKernel ρ x y * |f y| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ1 hρ2 x y)]
    _ ≤ ∑ y : Fin n → Bool, noiseKernel ρ x y * 1 := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hf y) (noiseKernel_nonneg hρ1 hρ2 x y)
    _ = 1 := by simp [sum_noiseKernel_eq_one]

/-- Noise stability `Stab_ρ(f) = ∑_S ρ^|S| f̂(S)^2`. -/
def noiseStab {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * (fourierCoeff f S) ^ 2

/-- Noise stability equals `𝔼[f(x) · T_ρ f(x)]`. -/
theorem noiseStab_eq_expectBool_mul {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    noiseStab ρ f = expectBool (fun x => f x * noiseOp ρ f x) := by
  have hstd : IsStandardEnsemble (rademacherEnsemble n) := fun _ => rademacherRV_isStandard
  have h := expectProd_evalPoly_mul hstd (fourierCoeff f) (noisePoly ρ (fourierCoeff f))
  rw [expectProd_rademacher_eq_expectBool] at h
  have hpt : (fun x => evalPoly (fourierCoeff f) (boolVecToSign x) *
        evalPoly (noisePoly ρ (fourierCoeff f)) (boolVecToSign x)) =
      fun x => f x * noiseOp ρ f x := by
    ext x
    rw [fourier_expansion]
    rfl
  rw [hpt] at h
  rw [h]
  unfold noiseStab noisePoly
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Semigroup identity for `0 ≤ ρ`: `Stab_ρ(f) = l2Sq (noisePoly (√ρ) (fourierCoeff f))`. -/
theorem noiseStab_eq_l2Sq_sqrt {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (f : (Fin n → Bool) → ℝ) :
    noiseStab ρ f = l2Sq (noisePoly (Real.sqrt ρ) (fourierCoeff f)) := by
  unfold noiseStab l2Sq noisePoly
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt hρ]

/-- Truncating `T_ρ Q` to degree `≤ d` incurs squared `L^2` error at most `ρ^(2 d) · ‖Q‖_2^2`. -/
theorem l2Sq_noisePoly_sub_trunc {n d : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (Q : Finset (Fin n) → ℝ) :
    l2Sq (fun S => noisePoly ρ Q S - truncPoly d (noisePoly ρ Q) S) ≤ ρ ^ (2 * d) * l2Sq Q := by
  unfold l2Sq noisePoly truncPoly
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hcard : S.card ≤ d
  · simp only [hcard, ite_true, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    have hρ2 : 0 ≤ ρ ^ (2 * d) := by rw [pow_mul]; positivity
    exact mul_nonneg hρ2 (sq_nonneg _)
  · simp only [hcard, ite_false, sub_zero, mul_pow, ← pow_mul, mul_comm S.card 2]
    have hρ2_le : ρ ^ 2 ≤ 1 := by
      have hsq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      rw [hsq]
      nlinarith [abs_nonneg ρ]
    have hdeg_ge : d ≤ S.card := Nat.le_of_not_ge hcard
    have hpow : (ρ ^ 2) ^ S.card ≤ (ρ ^ 2) ^ d :=
      pow_le_pow_of_le_one (sq_nonneg ρ) hρ2_le hdeg_ge
    rw [pow_mul, pow_mul]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- Truncating `T_ρ Q` to degree `≤ d` never increases any coordinate influence (for `|ρ| ≤ 1`). -/
theorem infCoord_trunc_noise_le {n d : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (Q : Finset (Fin n) → ℝ) (i : Fin n) :
    infCoord (truncPoly d (noisePoly ρ Q)) i ≤ infCoord Q i := by
  unfold infCoord truncPoly noisePoly
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hcard : S.card ≤ d
  · simp only [hcard, ite_true, mul_pow, ← pow_mul, mul_comm S.card 2]
    have hρ2_le : ρ ^ 2 ≤ 1 := by
      have hsq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      rw [hsq]; nlinarith [abs_nonneg ρ]
    have hpow : (ρ ^ 2) ^ S.card ≤ 1 := pow_le_one₀ (sq_nonneg ρ) hρ2_le
    rw [pow_mul]
    calc
      (ρ ^ 2) ^ S.card * (Q S) ^ 2 ≤ 1 * (Q S) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (Q S) ^ 2 := one_mul _
  · simp only [hcard, ite_false, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _

/-- Truncating `T_ρ Q` to degree `≤ d` never increases `variance` (for `|ρ| ≤ 1`). -/
theorem variance_trunc_noise_le {n d : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (Q : Finset (Fin n) → ℝ) :
    variance (truncPoly d (noisePoly ρ Q)) ≤ variance Q := by
  unfold variance truncPoly noisePoly
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hcard : S.card ≤ d
  · simp only [hcard, ite_true, mul_pow, ← pow_mul, mul_comm S.card 2]
    have hρ2_le : ρ ^ 2 ≤ 1 := by
      have hsq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      rw [hsq]; nlinarith [abs_nonneg ρ]
    have hpow : (ρ ^ 2) ^ S.card ≤ 1 := pow_le_one₀ (sq_nonneg ρ) hρ2_le
    rw [pow_mul]
    calc
      (ρ ^ 2) ^ S.card * (Q S) ^ 2 ≤ 1 * (Q S) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (Q S) ^ 2 := one_mul _
  · simp only [hcard, ite_false, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _

/-- Truncating `T_ρ Q` to degree `≤ d` never increases `l2Sq` (for `|ρ| ≤ 1`). -/
theorem l2Sq_trunc_noise_le {n d : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (Q : Finset (Fin n) → ℝ) :
    l2Sq (truncPoly d (noisePoly ρ Q)) ≤ l2Sq Q := by
  unfold l2Sq truncPoly noisePoly
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hcard : S.card ≤ d
  · simp only [hcard, ite_true, mul_pow, ← pow_mul, mul_comm S.card 2]
    have hρ2_le : ρ ^ 2 ≤ 1 := by
      have hsq : ρ ^ 2 = |ρ| ^ 2 := (sq_abs ρ).symm
      rw [hsq]; nlinarith [abs_nonneg ρ]
    have hpow : (ρ ^ 2) ^ S.card ≤ 1 := pow_le_one₀ (sq_nonneg ρ) hρ2_le
    rw [pow_mul]
    calc
      (ρ ^ 2) ^ S.card * (Q S) ^ 2 ≤ 1 * (Q S) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (Q S) ^ 2 := one_mul _
  · simp only [hcard, ite_false, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _

end

end PNP.MOO10LowInfluenceGaussianInvarianceCore
