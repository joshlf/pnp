/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure-Rational Chebyshev Moment-Matching, `AC⁰ ∘ MOD₂` Circuits, & Codimension Trimming

This module provides the algebraic, probabilistic, and circuit-structural foundation for the
`AC⁰ ∘ MOD₂` circuit lower bounds of Mahdi Cheraghchi, Elena Grigorescu, Brendan Juba, Karl Wimmer,
and Ning Xie (*AC⁰ ∘ MOD₂ Lower Bounds for the Boolean Inner Product*, ICALP 2016,
`https://doi.org/10.4230/LIPIcs.ICALP.2016.35`, ECCC TR15-030 Rev #1,
`https://eccc.weizmann.ac.il/report/2015/030/`, and JCSS 2018,
`https://doi.org/10.1016/j.jcss.2018.04.006`):

1. **Pure-`ℚ[X]` Chebyshev Polynomials (`Section 1`):**
   - Defines `chebT d` and `chebU d` via the exact polynomial pair recurrence
     `T_{d+1} = X T_d + (X^2 - 1) U_{d-1}`, `U_d = T_d + X U_{d-1}`.
   - Proves `chebT_recurrence` (`T_{d+2} = 2 X T_{d+1} - T_d`), the polynomial Pell identity
     `T_d^2 - (X^2 - 1) U_{d-1}^2 = 1` (yielding `|T_d(w)| ≤ 1` on `[-1, 1]` without `cos` or
     `Real.sqrt`), degree bound `deg(T_d) ≤ d`, and the exact binomial lower bound
     `T_d(1 + μ) ≥ C(d, 2r) * (2 μ)^r` for `2r ≤ d` and `0 ≤ μ`.
2. **Direct Pure-`ℚ` Moment-Matching Inequality (`Section 2`):**
   - Replaces LP strong duality with the direct `ℚ`-expectation identity `E[p(X)] = E[p(Y)]`,
     proving `cgjwx_moment_matching_zero_bound` for ALL `s₀ ≥ 1` and `d : Nat` (handling `s₀ = 1`
     directly without dividing by `s₀ - 1`).
3. **`AC⁰ ∘ MOD₂` Circuits & Linear Subspace Codimension Trimming (`Section 3`):**
   - Defines `AffineParity n`, `ParityDNF n`, `ParityANDORDepth4 n`, and `AC0Mod2Circuit n`.
   - Proves exact solution-set cardinality `2^(m - k)` for `k` linearly independent `𝔽₂` affine
     constraints and constructs `ParityDNF.codimTrim w` (`Claim 2.3`), trimming each `AND` gate to
     `≤ w` linearly independent parities with at most `terms.length * 2^(m - w)` one-sided errors.
-/

namespace PNP.CGJWXAC0Mod2MomentMatchingCore

open scoped BigOperators
open Polynomial

/-! ## Section 1: Pure-`ℚ[X]` Chebyshev Polynomials (`chebT`, `chebU`) -/

/-- Simultaneous Chebyshev recurrence `(T_d, U_{d-1})` in `ℚ[X]` starting from `(1, 0)`. -/
noncomputable def chebPair : Nat → Polynomial ℚ × Polynomial ℚ
  | 0 => (1, 0)
  | d + 1 =>
      let p := chebPair d
      (X * p.1 + (X ^ 2 - 1) * p.2, p.1 + X * p.2)

/-- Chebyshev polynomial of the first kind `T_d ∈ ℚ[X]`. -/
noncomputable def chebT (d : Nat) : Polynomial ℚ :=
  (chebPair d).1

/-- Shifted Chebyshev polynomial of the second kind `U_{d-1} ∈ ℚ[X]` (with `U_{-1} = 0`). -/
noncomputable def chebU (d : Nat) : Polynomial ℚ :=
  (chebPair d).2

/-- Base case `T_0 = 1`. -/
@[simp] theorem chebT_zero : chebT 0 = 1 := rfl

/-- Base case `U_{-1} = 0`. -/
@[simp] theorem chebU_zero : chebU 0 = 0 := rfl

/-- Base case `T_1 = X`. -/
@[simp] theorem chebT_one : chebT 1 = X := by
  simp [chebT, chebPair]

/-- Base case `U_0 = 1`. -/
@[simp] theorem chebU_one : chebU 1 = 1 := by
  simp [chebU, chebPair]

/-- Unfolding recurrence `T_{d+1} = X * T_d + (X^2 - 1) * U_{d-1}`. -/
theorem chebT_succ (d : Nat) :
    chebT (d + 1) = X * chebT d + (X ^ 2 - 1) * chebU d := rfl

/-- Unfolding recurrence `U_d = T_d + X * U_{d-1}`. -/
theorem chebU_succ (d : Nat) :
    chebU (d + 1) = chebT d + X * chebU d := rfl

/-- Standard two-term Chebyshev recurrence `T_{d+2} = 2 * X * T_{d+1} - T_d`. -/
theorem chebT_recurrence (d : Nat) :
    chebT (d + 2) = 2 * X * chebT (d + 1) - chebT d := by
  simp only [chebT_succ, chebU_succ]
  ring

/-- Polynomial Pell identity `T_d^2 - (X^2 - 1) * U_{d-1}^2 = 1` in `ℚ[X]`. -/
theorem chebT_pell_identity (d : Nat) :
    chebT d ^ 2 - (X ^ 2 - 1) * chebU d ^ 2 = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [chebT_succ, chebU_succ]
      calc (X * chebT d + (X ^ 2 - 1) * chebU d) ^ 2 -
            (X ^ 2 - 1) * (chebT d + X * chebU d) ^ 2
          = chebT d ^ 2 - (X ^ 2 - 1) * chebU d ^ 2 := by ring
        _ = 1 := ih

/-- On `[-1, 1]`, `|T_d(w)| ≤ 1` directly from the polynomial Pell identity in `ℚ`. -/
theorem chebT_abs_le_one_on_Icc {d : Nat} {w : ℚ} (hw1 : -1 ≤ w) (hw2 : w ≤ 1) :
    |(chebT d).eval w| ≤ 1 := by
  have hpell := congrArg (Polynomial.eval w) (chebT_pell_identity d)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one] at hpell
  have hw_sq : w ^ 2 - 1 ≤ 0 := by nlinarith
  have hu_sq : 0 ≤ (chebU d).eval w ^ 2 := sq_nonneg _
  have hprod : (w ^ 2 - 1) * (chebU d).eval w ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hw_sq hu_sq
  have hsq : (chebT d).eval w ^ 2 ≤ 1 := by linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Joint degree bounds `deg(T_d) ≤ d` and `deg(U_{d-1}) + 1 ≤ d`. -/
theorem chebT_and_U_natDegree_le (d : Nat) :
    (chebT d).natDegree ≤ d ∧ (d = 0 ∨ (chebU d).natDegree ≤ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rcases ih with ⟨ht, hu⟩
      have hX : (X : Polynomial ℚ).natDegree ≤ 1 := natDegree_X_le
      have hX2_base : (X ^ 2 : Polynomial ℚ).natDegree ≤ 2 := by
        have hp := natDegree_pow_le (p := (X : Polynomial ℚ)) (n := 2)
        omega
      have hX2 : (X ^ 2 - 1 : Polynomial ℚ).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le hX2_base (by simp))
      have h_t1 : (X * chebT d).natDegree ≤ d + 1 :=
        (natDegree_mul_le).trans (by omega)
      have h_u1 : ((X ^ 2 - 1) * chebU d).natDegree ≤ d + 1 := by
        rcases hu with rfl | hu'
        · simp
        · by_cases hd0 : d = 0
          · subst hd0; simp
          · exact (natDegree_mul_le).trans (by omega)
      have h_xu : (X * chebU d).natDegree ≤ d := by
        rcases hu with rfl | hu'
        · simp
        · by_cases hd0 : d = 0
          · subst hd0; simp
          · exact (natDegree_mul_le).trans (by omega)
      refine ⟨?_, Or.inr ?_⟩
      · rw [chebT_succ]
        exact (natDegree_add_le _ _).trans (max_le h_t1 h_u1)
      · rw [chebU_succ]
        simp only [Nat.add_sub_cancel]
        exact (natDegree_add_le _ _).trans (max_le ht h_xu)

/-- Degree bound `deg(T_d) ≤ d`. -/
theorem chebT_natDegree_le (d : Nat) : (chebT d).natDegree ≤ d :=
  (chebT_and_U_natDegree_le d).1

private noncomputable def chebTerm (d r : Nat) : Polynomial ℚ :=
  Polynomial.C (Nat.choose d r : ℚ) * X ^ (d - r) * (X ^ 2 - 1) ^ (r / 2)

private noncomputable def chebTBin (d : Nat) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (d + 1), if r % 2 = 0 then chebTerm d r else 0

private noncomputable def chebUBin (d : Nat) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (d + 1), if r % 2 = 1 then chebTerm d r else 0

private theorem chebTerm_zero_idx (d : Nat) : chebTerm d 0 = X ^ d := by
  simp [chebTerm]

private theorem chebTerm_succ_x (d j : Nat) :
    Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d + 1 - (j + 1)) =
      X * (Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d - (j + 1))) := by
  by_cases hjd : d < j + 1
  · simp [Nat.choose_eq_zero_of_lt hjd]
  · have hexp : d + 1 - (j + 1) = (d - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    ring

private theorem chebTBin_succ (d : Nat) :
    chebTBin (d + 1) = X * chebTBin d + (X ^ 2 - 1) * chebUBin d := by
  unfold chebTBin chebUBin
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mod, ↓reduceIte, chebTerm_zero_idx]
  have hsplit : (∑ j ∈ Finset.range (d + 1),
      if (j + 1) % 2 = 0 then chebTerm (d + 1) (j + 1) else 0) =
      (∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 0 then
          X * (Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d - (j + 1))) *
            (X ^ 2 - 1) ^ ((j + 1) / 2)
        else 0) +
      (∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 0 then
          (X ^ 2 - 1) * Polynomial.C (Nat.choose d j : ℚ) * X ^ (d - j) *
            (X ^ 2 - 1) ^ (j / 2)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases heven : (j + 1) % 2 = 0
    · simp only [heven, ↓reduceIte, chebTerm, Nat.choose_succ_succ, Nat.succ_eq_add_one,
        Nat.cast_add, map_add]
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hpow_x : d + 1 - (j + 1) = d - j := by omega
      rw [add_mul, add_mul, chebTerm_succ_x d j, hpow_x, hdiv, pow_succ']
      ring
    · simp [heven]
  rw [hsplit]
  have h1 : X * (∑ r ∈ Finset.range (d + 1), if r % 2 = 0 then chebTerm d r else 0) =
      (∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 0 then
          X * (Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d - (j + 1))) *
            (X ^ 2 - 1) ^ ((j + 1) / 2)
        else 0) + X ^ (d + 1) := by
    rw [Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.zero_mod, ↓reduceIte, chebTerm_zero_idx]
    have hlast : (if (d + 1) % 2 = 0 then
        X * (Polynomial.C (Nat.choose d (d + 1) : ℚ) * X ^ (d - (d + 1))) *
          (X ^ 2 - 1) ^ ((d + 1) / 2) else 0) = 0 := by
      simp
    rw [hlast, add_zero]
    have hcongr : (∑ x ∈ Finset.range d, X * if (x + 1) % 2 = 0 then chebTerm d (x + 1) else 0) =
        ∑ j ∈ Finset.range d, if (j + 1) % 2 = 0 then
          X * (Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d - (j + 1))) *
            (X ^ 2 - 1) ^ ((j + 1) / 2) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [chebTerm, mul_assoc]
    rw [hcongr]
    ring
  have h2 : (X ^ 2 - 1) * (∑ r ∈ Finset.range (d + 1), if r % 2 = 1 then chebTerm d r else 0) =
      ∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 0 then
          (X ^ 2 - 1) * Polynomial.C (Nat.choose d j : ℚ) * X ^ (d - j) *
            (X ^ 2 - 1) ^ (j / 2)
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hodd : j % 2 = 1
    · have heven : (j + 1) % 2 = 0 := by omega
      simp [hodd, heven, chebTerm, mul_assoc]
    · have hne : (j + 1) % 2 ≠ 0 := by omega
      simp [hodd, hne]
  rw [h1, h2]
  ring

private theorem chebUBin_succ (d : Nat) :
    chebUBin (d + 1) = chebTBin d + X * chebUBin d := by
  unfold chebTBin chebUBin
  rw [Finset.sum_range_succ']
  have h0 : (if (0 : Nat) % 2 = 1 then chebTerm (d + 1) 0 else 0) = 0 := by simp
  rw [h0, add_zero]
  have hsplit : (∑ j ∈ Finset.range (d + 1),
      if (j + 1) % 2 = 1 then chebTerm (d + 1) (j + 1) else 0) =
      (∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 1 then
          X * (Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d - (j + 1))) *
            (X ^ 2 - 1) ^ ((j + 1) / 2)
        else 0) +
      (∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 1 then
          Polynomial.C (Nat.choose d j : ℚ) * X ^ (d - j) * (X ^ 2 - 1) ^ (j / 2)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hodd : (j + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte, chebTerm, Nat.choose_succ_succ, Nat.succ_eq_add_one,
        Nat.cast_add, map_add]
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      have hpow_x : d + 1 - (j + 1) = d - j := by omega
      rw [add_mul, add_mul, chebTerm_succ_x d j, hpow_x, hdiv]
      ring
    · simp [hodd]
  rw [hsplit]
  have h1 : (∑ j ∈ Finset.range (d + 1),
      if (j + 1) % 2 = 1 then
        Polynomial.C (Nat.choose d j : ℚ) * X ^ (d - j) * (X ^ 2 - 1) ^ (j / 2)
      else 0) = ∑ r ∈ Finset.range (d + 1), if r % 2 = 0 then chebTerm d r else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 = 1 := by omega
      simp [heven, hodd, chebTerm]
    · have hne : (j + 1) % 2 ≠ 1 := by omega
      simp [heven, hne]
  have h2 : X * (∑ r ∈ Finset.range (d + 1), if r % 2 = 1 then chebTerm d r else 0) =
      ∑ j ∈ Finset.range (d + 1),
        if (j + 1) % 2 = 1 then
          X * (Polynomial.C (Nat.choose d (j + 1) : ℚ) * X ^ (d - (j + 1))) *
            (X ^ 2 - 1) ^ ((j + 1) / 2)
        else 0 := by
    rw [Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ]
    have h0' : (if (0 : Nat) % 2 = 1 then chebTerm d 0 else 0) = 0 := by simp
    have hlast : (if (d + 1) % 2 = 1 then
        X * (Polynomial.C (Nat.choose d (d + 1) : ℚ) * X ^ (d - (d + 1))) *
          (X ^ 2 - 1) ^ ((d + 1) / 2) else 0) = 0 := by
      simp
    rw [h0', mul_zero, add_zero, hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [chebTerm, mul_assoc]
  rw [h1, h2, add_comm]

private theorem chebPair_eq_bin (d : Nat) : chebPair d = (chebTBin d, chebUBin d) := by
  induction d with
  | zero => simp [chebPair, chebTBin, chebUBin, chebTerm]
  | succ d ih =>
      simp only [chebPair, ih]
      exact Prod.ext (chebTBin_succ d).symm (chebUBin_succ d).symm

/-- Exact binomial expansion of `chebT d` in `ℚ[X]`. -/
theorem chebT_binomial_sum (d : Nat) :
    chebT d = ∑ r ∈ Finset.range (d + 1),
      if r % 2 = 0 then
        Polynomial.C (Nat.choose d r : ℚ) * X ^ (d - r) * (X ^ 2 - 1) ^ (r / 2)
      else 0 :=
  congrArg Prod.fst (chebPair_eq_bin d)

/-- Evaluation of `chebT d` at any `x ≥ 1` is at least `1`. -/
theorem chebT_eval_ge_one {d : Nat} {x : ℚ} (hx : 1 ≤ x) :
    1 ≤ (chebT d).eval x := by
  rw [chebT_binomial_sum, Polynomial.eval_finsetSum]
  have hmem : (0 : Nat) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
  have hnonneg : ∀ r ∈ Finset.range (d + 1),
      0 ≤ (if r % 2 = 0 then
        Polynomial.C (Nat.choose d r : ℚ) * X ^ (d - r) * (X ^ 2 - 1) ^ (r / 2) else 0).eval x := by
    intro r _
    split_ifs
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      have hx0 : 0 ≤ x := by linarith
      have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg hx2 _)
    · simp
  have hsingle := Finset.single_le_sum hnonneg hmem
  have h1x : 1 ≤ x ^ d := one_le_pow₀ hx
  have h0' : (1 : ℚ) ≤ (if (0 : Nat) % 2 = 0 then
      Polynomial.C (Nat.choose d 0 : ℚ) * X ^ (d - 0) * (X ^ 2 - 1) ^ (0 / 2) else 0).eval x := by
    simpa using h1x
  exact le_trans h0' hsingle

/-- Monotonicity of `chebT d` on `[1, ∞)`: `1 ≤ x ≤ y → T_d(x) ≤ T_d(y)`. -/
theorem chebT_eval_mono {d : Nat} {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (chebT d).eval x ≤ (chebT d).eval y := by
  rw [chebT_binomial_sum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : r % 2 = 0
  · simp only [hr, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    have hx0 : 0 ≤ x := by linarith
    have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hpow1 : x ^ (d - r) ≤ y ^ (d - r) := pow_le_pow_left₀ hx0 hxy _
    have hxy2 : x ^ 2 - 1 ≤ y ^ 2 - 1 := by nlinarith
    have hpow2 : (x ^ 2 - 1) ^ (r / 2) ≤ (y ^ 2 - 1) ^ (r / 2) :=
      pow_le_pow_left₀ hx2 hxy2 _
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hpow1 hpow2 (pow_nonneg hx2 _) (pow_nonneg (by linarith) _))
      (Nat.cast_nonneg _)
  · simp [hr]

/-- Pure-`ℚ` Chebyshev growth bound: for `2r ≤ d` and `0 ≤ μ`,
`T_d(1 + μ) ≥ C(d, 2r) * (2 μ)^r`. -/
theorem chebT_binomial_eval_ge {d r : Nat} (hr : 2 * r ≤ d) {mu : ℚ} (hmu : 0 ≤ mu) :
    (Nat.choose d (2 * r) : ℚ) * (2 * mu) ^ r ≤ (chebT d).eval (1 + mu) := by
  rw [chebT_binomial_sum, Polynomial.eval_finsetSum]
  have hmem : 2 * r ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ k ∈ Finset.range (d + 1),
      0 ≤ (if k % 2 = 0 then
        Polynomial.C (Nat.choose d k : ℚ) * X ^ (d - k) * (X ^ 2 - 1) ^ (k / 2) else 0).eval
          (1 + mu) := by
    intro k _
    split_ifs
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      have hx0 : 0 ≤ 1 + mu := by linarith
      have hx2 : 0 ≤ (1 + mu) ^ 2 - 1 := by nlinarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg hx2 _)
    · simp
  have hsingle := Finset.single_le_sum hnonneg hmem
  have heven : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp only [heven, ↓reduceIte, hdiv, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one] at hsingle
  have h1 : 1 ≤ (1 + mu) ^ (d - 2 * r) := one_le_pow₀ (by linarith)
  have h2 : (2 * mu) ^ r ≤ ((1 + mu) ^ 2 - 1) ^ r := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have hmain : (Nat.choose d (2 * r) : ℚ) * (2 * mu) ^ r ≤
      (Nat.choose d (2 * r) : ℚ) * (1 + mu) ^ (d - 2 * r) * ((1 + mu) ^ 2 - 1) ^ r := by
    have hmul : (2 * mu) ^ r ≤ (1 + mu) ^ (d - 2 * r) * ((1 + mu) ^ 2 - 1) ^ r := by
      calc (2 * mu) ^ r = 1 * (2 * mu) ^ r := (one_mul _).symm
        _ ≤ (1 + mu) ^ (d - 2 * r) * ((1 + mu) ^ 2 - 1) ^ r :=
            mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  exact le_trans hmain hsingle

/-! ## Section 2: Pure-`ℚ` Moment-Matching Zero-Mass Bound (`Lemma 12 / 2.8`) -/

private theorem poly_eval_eq_sum_range {p : Polynomial ℚ} {d : Nat} (hd : p.natDegree ≤ d)
    (x : ℚ) :
    p.eval x = ∑ j ∈ Finset.range (d + 1), p.coeff j * x ^ j := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

private theorem sum_Icc_one_eq_sum_range (d : Nat) (f : Nat → ℚ) :
    ∑ j ∈ Finset.Icc 1 d, f j = ∑ j ∈ Finset.range d, f (j + 1) := by
  apply Finset.sum_bij (fun j _ => j - 1)
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, hd⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (Finset.mem_Icc.mp hj₁).1
    have h2 := (Finset.mem_Icc.mp hj₂).1
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    have h1 := (Finset.mem_Icc.mp hj).1
    congr 1
    omega

private theorem sum_range_succ_eq_zero_add_Icc (s₀ : Nat) (f : Nat → ℚ) :
    ∑ i ∈ Finset.range (s₀ + 1), f i = f 0 + ∑ i ∈ Finset.Icc 1 s₀, f i := by
  rw [Finset.sum_range_succ', add_comm, sum_Icc_one_eq_sum_range]

/-- **CGJWX Lemma 2.8 / Lemma 12 (Pure-`ℚ` Moment-Matching Inequality):**
If probability distributions `μX, μY` on `{0, ..., s₀}` (`s₀ ≥ 1`) agree on moments `1 .. d` and
`μX(0) = ξ`, then `μY(0) ≤ ξ + (1 - ξ) * 2 / T_d(1 + 1 / s₀)`.
Handles `s₀ = 1` directly without dividing by `s₀ - 1`. -/
theorem cgjwx_moment_matching_zero_bound {s₀ d : Nat} (hs₀ : 1 ≤ s₀) (ξ : ℚ)
    (μX μY : Nat → ℚ)
    (hX_nn : ∀ i ≤ s₀, 0 ≤ μX i)
    (hX_sum : ∑ i ∈ Finset.range (s₀ + 1), μX i = 1)
    (hX0 : μX 0 = ξ)
    (hY_nn : ∀ i ≤ s₀, 0 ≤ μY i)
    (hY_sum : ∑ i ∈ Finset.range (s₀ + 1), μY i = 1)
    (hmom : ∀ j ∈ Finset.Icc 1 d,
      ∑ i ∈ Finset.range (s₀ + 1), μX i * (i : ℚ) ^ j =
      ∑ i ∈ Finset.range (s₀ + 1), μY i * (i : ℚ) ^ j) :
    μY 0 ≤ ξ + (1 - ξ) * 2 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) := by
  have hTpos : 0 < (chebT d).eval (1 + 1 / (s₀ : ℚ)) := by
    have hge := chebT_eval_ge_one (d := d) (x := 1 + 1 / (s₀ : ℚ)) (by
      have : 0 ≤ 1 / (s₀ : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg s₀)
      linarith)
    linarith
  have hxi_le : ξ ≤ 1 := by
    have hsplit := sum_range_succ_eq_zero_add_Icc s₀ μX
    have hpos : 0 ≤ ∑ i ∈ Finset.Icc 1 s₀, μX i :=
      Finset.sum_nonneg fun i hi => hX_nn i (Finset.mem_Icc.mp hi).2
    linarith
  by_cases hs1 : s₀ = 1
  · subst hs1
    by_cases hd0 : d = 0
    · subst hd0
      have hY0_le : μY 0 ≤ 1 := by
        have h1 : 0 ≤ μY 1 := hY_nn 1 (by omega)
        have hs : μY 0 + μY 1 = 1 := by
          simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hY_sum
        linarith
      simp only [chebT_zero, Polynomial.eval_one, Nat.cast_one, div_one]
      linarith
    · have hd1 : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hd0⟩
      have hm1 := hmom 1 hd1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, pow_one, mul_zero, mul_one] at hm1 hX_sum hY_sum
      have hY0_eq : μY 0 = ξ := by linarith
      have hnonneg : 0 ≤ (1 - ξ) * 2 / (chebT d).eval (1 + 1 / (1 : ℚ)) :=
        div_nonneg (mul_nonneg (by linarith) (by norm_num)) (by simpa using hTpos.le)
      linarith
  · have hs2 : 2 ≤ s₀ := by omega
    let s1 : ℚ := (s₀ : ℚ) - 1
    have hs1_pos : 0 < s1 := by
      dsimp [s1]
      have : (2 : ℚ) ≤ (s₀ : ℚ) := by exact_mod_cast hs2
      linarith
    let a : ℚ := (s₀ : ℚ) / s1
    have ha_ge : 1 + 1 / (s₀ : ℚ) ≤ a := by
      dsimp [a, s1]
      have hs0_pos : (0 : ℚ) < (s₀ : ℚ) := by exact_mod_cast (by omega : 0 < s₀)
      have hsum1 : 1 + 1 / (s₀ : ℚ) = ((s₀ : ℚ) + 1) / (s₀ : ℚ) := by
        field_simp [hs0_pos.ne']
      rw [hsum1, div_le_div_iff₀ hs0_pos hs1_pos]
      nlinarith
    have ha_gt1 : 1 ≤ a := by
      have : 0 ≤ 1 / (s₀ : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      linarith
    let Tval : ℚ := (chebT d).eval a
    have hTval_ge1 : 1 ≤ Tval := chebT_eval_ge_one ha_gt1
    have hTval_ge_T : (chebT d).eval (1 + 1 / (s₀ : ℚ)) ≤ Tval :=
      chebT_eval_mono (by
        have : 0 ≤ 1 / (s₀ : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
        linarith) ha_ge
    have hTp1_pos : 0 < Tval + 1 := by linarith
    let linArg : Polynomial ℚ := Polynomial.C (1 / s1) * (Polynomial.C (s₀ : ℚ) - X)
    let p : Polynomial ℚ :=
      Polynomial.C (1 / (Tval + 1)) * (Polynomial.C Tval - (chebT d).comp linArg)
    have hlin_deg : linArg.natDegree ≤ 1 := by
      have hsub : (Polynomial.C (s₀ : ℚ) - X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
      have hmul := natDegree_mul_le (p := Polynomial.C (1 / s1)) (q := Polynomial.C (s₀ : ℚ) - X)
      simp only [natDegree_C, zero_add] at hmul
      exact hmul.trans hsub
    have hp_deg : p.natDegree ≤ d := by
      have hmul := natDegree_mul_le (p := Polynomial.C (1 / (Tval + 1)))
        (q := Polynomial.C Tval - (chebT d).comp linArg)
      simp only [natDegree_C, zero_add] at hmul
      refine hmul.trans ((natDegree_sub_le _ _).trans (max_le (by simp) ?_))
      exact (natDegree_comp_le).trans (by
        simpa using Nat.mul_le_mul (chebT_natDegree_le d) hlin_deg)
    have hp_eval (x : ℚ) :
        p.eval x = (Tval - (chebT d).eval (((s₀ : ℚ) - x) / s1)) / (Tval + 1) := by
      have harg : (1 / s1) * ((s₀ : ℚ) - x) = ((s₀ : ℚ) - x) / s1 := by ring
      simp only [p, linArg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_X, harg]
      ring
    have hp0 : p.eval 0 = 0 := by
      rw [hp_eval 0]
      have harg : ((s₀ : ℚ) - 0) / s1 = a := by dsimp [a]; ring
      rw [harg]
      simp [Tval]
    have hc0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
    have hexp_eq :
        ∑ i ∈ Finset.range (s₀ + 1), μX i * p.eval (i : ℚ) =
        ∑ i ∈ Finset.range (s₀ + 1), μY i * p.eval (i : ℚ) := by
      have hrewrite (μ : Nat → ℚ) :
          ∑ i ∈ Finset.range (s₀ + 1), μ i * p.eval (i : ℚ) =
          ∑ j ∈ Finset.Icc 1 d, p.coeff j *
            (∑ i ∈ Finset.range (s₀ + 1), μ i * (i : ℚ) ^ j) := by
        have h1 : ∀ i ∈ Finset.range (s₀ + 1),
            μ i * p.eval (i : ℚ) =
            ∑ j ∈ Finset.Icc 1 d, p.coeff j * (μ i * (i : ℚ) ^ j) := by
          intro i _
          rw [poly_eval_eq_sum_range hp_deg (i : ℚ), Finset.sum_range_succ', hc0,
            zero_mul, add_zero, Finset.mul_sum, sum_Icc_one_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => by ring
        calc ∑ i ∈ Finset.range (s₀ + 1), μ i * p.eval (i : ℚ)
            = ∑ i ∈ Finset.range (s₀ + 1),
                ∑ j ∈ Finset.Icc 1 d, p.coeff j * (μ i * (i : ℚ) ^ j) :=
              Finset.sum_congr rfl h1
          _ = ∑ j ∈ Finset.Icc 1 d,
                ∑ i ∈ Finset.range (s₀ + 1), p.coeff j * (μ i * (i : ℚ) ^ j) :=
              Finset.sum_comm
          _ = ∑ j ∈ Finset.Icc 1 d, p.coeff j *
                (∑ i ∈ Finset.range (s₀ + 1), μ i * (i : ℚ) ^ j) := by
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      rw [hrewrite μX, hrewrite μY]
      refine Finset.sum_congr rfl fun j hj => by rw [hmom j hj]
    let z : ℚ := 1 - 2 / (chebT d).eval (1 + 1 / (s₀ : ℚ))
    have hp_bounds : ∀ i ∈ Finset.Icc 1 s₀, z ≤ p.eval (i : ℚ) ∧ p.eval (i : ℚ) ≤ 1 := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, his0⟩
      have hi1q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
      have hisq : (i : ℚ) ≤ (s₀ : ℚ) := by exact_mod_cast his0
      have hw1 : -1 ≤ ((s₀ : ℚ) - (i : ℚ)) / s1 := by
        have : 0 ≤ ((s₀ : ℚ) - (i : ℚ)) / s1 := div_nonneg (by linarith) hs1_pos.le
        linarith
      have hw2 : ((s₀ : ℚ) - (i : ℚ)) / s1 ≤ 1 := by
        rw [div_le_iff₀ hs1_pos]
        dsimp [s1]
        linarith
      have habs := chebT_abs_le_one_on_Icc (d := d) hw1 hw2
      rcases abs_le.mp habs with ⟨hlb, hub⟩
      rw [hp_eval (i : ℚ)]
      constructor
      · have hz1 : 1 - 2 / (Tval + 1) ≤ (Tval - (chebT d).eval (((s₀ : ℚ) - i) / s1)) /
            (Tval + 1) := by
          have hnum : Tval + 1 - 2 ≤ Tval - (chebT d).eval (((s₀ : ℚ) - i) / s1) := by linarith
          calc 1 - 2 / (Tval + 1)
              = (Tval + 1 - 2) / (Tval + 1) := by field_simp [hTp1_pos.ne']
            _ ≤ (Tval - (chebT d).eval (((s₀ : ℚ) - i) / s1)) / (Tval + 1) :=
                div_le_div_of_nonneg_right hnum hTp1_pos.le
        have hz2 : z ≤ 1 - 2 / (Tval + 1) := by
          dsimp [z]
          have hfrac : 2 / (Tval + 1) ≤ 2 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) :=
            div_le_div_of_nonneg_left (by norm_num) hTpos (by linarith)
          linarith
        exact le_trans hz2 hz1
      · rw [div_le_iff₀ hTp1_pos]
        linarith
    have hsum_split (μ : Nat → ℚ) :
        ∑ i ∈ Finset.range (s₀ + 1), μ i * p.eval (i : ℚ) =
        ∑ i ∈ Finset.Icc 1 s₀, μ i * p.eval (i : ℚ) := by
      rw [sum_range_succ_eq_zero_add_Icc s₀ (fun i => μ i * p.eval (i : ℚ))]
      simp [hp0]
    have hsum_tail (μ : Nat → ℚ) (hsum : ∑ i ∈ Finset.range (s₀ + 1), μ i = 1) :
        ∑ i ∈ Finset.Icc 1 s₀, μ i = 1 - μ 0 := by
      have hs := sum_range_succ_eq_zero_add_Icc s₀ μ
      linarith
    have hX_lb : (1 - ξ) * z ≤ ∑ i ∈ Finset.range (s₀ + 1), μX i * p.eval (i : ℚ) := by
      rw [hsum_split μX]
      calc (1 - ξ) * z = (∑ i ∈ Finset.Icc 1 s₀, μX i) * z := by
            rw [hsum_tail μX hX_sum, hX0]
        _ = ∑ i ∈ Finset.Icc 1 s₀, μX i * z := Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 s₀, μX i * p.eval (i : ℚ) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (hp_bounds i hi).1 (hX_nn i (Finset.mem_Icc.mp hi).2)
    have hY_ub : ∑ i ∈ Finset.range (s₀ + 1), μY i * p.eval (i : ℚ) ≤ 1 - μY 0 := by
      rw [hsum_split μY]
      calc ∑ i ∈ Finset.Icc 1 s₀, μY i * p.eval (i : ℚ)
          ≤ ∑ i ∈ Finset.Icc 1 s₀, μY i * 1 :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (hp_bounds i hi).2 (hY_nn i (Finset.mem_Icc.mp hi).2)
        _ = 1 - μY 0 := by simp [hsum_tail μY hY_sum]
    have hcomb : (1 - ξ) * z ≤ 1 - μY 0 := le_trans hX_lb (hexp_eq ▸ hY_ub)
    dsimp [z] at hcomb
    have hrew : 1 - (1 - ξ) * (1 - 2 / (chebT d).eval (1 + 1 / (s₀ : ℚ))) =
        ξ + (1 - ξ) * 2 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) := by ring
    linarith

private theorem sample_moment_rewrite {γ : Type*} {s₀ : Nat}
    (S : Finset γ) (f : γ → Nat) (hf : ∀ c ∈ S, f c ≤ s₀) (g : Nat → ℚ) :
    (∑ i ∈ Finset.range (s₀ + 1),
      (((S.filter (fun c => f c = i)).card : ℚ) / (S.card : ℚ)) * g i) =
    (∑ c ∈ S, g (f c)) / (S.card : ℚ) := by
  have hsum_card : ∑ i ∈ Finset.range (s₀ + 1),
      ((S.filter (fun c => f c = i)).card : ℚ) * g i = ∑ c ∈ S, g (f c) := by
    have hfiber : ∀ i ∈ Finset.range (s₀ + 1),
        ((S.filter (fun c => f c = i)).card : ℚ) * g i =
        ∑ _c ∈ S.filter (fun c => f c = i), g i := fun i _ => by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfiber]
    have hmaps : ∀ c ∈ S, f c ∈ Finset.range (s₀ + 1) :=
      fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (hf c hc))
    have hfw := Finset.sum_fiberwise_of_maps_to hmaps (fun c => g (f c))
    rw [← hfw]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c hc => ?_
    rw [(Finset.mem_filter.mp hc).2]
  calc ∑ i ∈ Finset.range (s₀ + 1),
        (((S.filter (fun c => f c = i)).card : ℚ) / (S.card : ℚ)) * g i
      = ∑ i ∈ Finset.range (s₀ + 1),
          (((S.filter (fun c => f c = i)).card : ℚ) * g i) * (S.card : ℚ)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
    _ = (∑ i ∈ Finset.range (s₀ + 1), ((S.filter (fun c => f c = i)).card : ℚ) * g i) *
          (S.card : ℚ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (∑ c ∈ S, g (f c)) / (S.card : ℚ) := by rw [hsum_card, ← div_eq_mul_inv]

/-- Empirical finite-sample wrapper for `cgjwx_moment_matching_zero_bound` over non-empty
`Finset`s `A, B` with `X : α → Nat` and `Y : β → Nat` bounded by `s₀ ≥ 1`. -/
theorem cgjwx_moment_matching_sample_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s₀ d : Nat} (hs₀ : 1 ≤ s₀) (A : Finset α) (B : Finset β)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (X : α → Nat) (Y : β → Nat)
    (hXb : ∀ a ∈ A, X a ≤ s₀) (hYb : ∀ b ∈ B, Y b ≤ s₀)
    (hmom : ∀ j ∈ Finset.Icc 1 d,
      (∑ a ∈ A, (X a : ℚ) ^ j) / (A.card : ℚ) =
      (∑ b ∈ B, (Y b : ℚ) ^ j) / (B.card : ℚ)) :
    let ξ : ℚ := ((A.filter (fun a => X a = 0)).card : ℚ) / (A.card : ℚ)
    ((B.filter (fun b => Y b = 0)).card : ℚ) / (B.card : ℚ) ≤
      ξ + (1 - ξ) * 2 / (chebT d).eval (1 + 1 / (s₀ : ℚ)) := by
  let μX : Nat → ℚ := fun i => ((A.filter (fun a => X a = i)).card : ℚ) / (A.card : ℚ)
  let μY : Nat → ℚ := fun i => ((B.filter (fun b => Y b = i)).card : ℚ) / (B.card : ℚ)
  have hApos : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℚ) < (B.card : ℚ) := by exact_mod_cast hB.card_pos
  have hXsum : ∑ i ∈ Finset.range (s₀ + 1), μX i = 1 := by
    have hp := sample_moment_rewrite A X hXb (fun _ => 1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hApos.ne'] at hp
    simpa [μX] using hp
  have hYsum : ∑ i ∈ Finset.range (s₀ + 1), μY i = 1 := by
    have hp := sample_moment_rewrite B Y hYb (fun _ => 1)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hBpos.ne'] at hp
    simpa [μY] using hp
  have hmom' : ∀ j ∈ Finset.Icc 1 d,
      ∑ i ∈ Finset.range (s₀ + 1), μX i * (i : ℚ) ^ j =
      ∑ i ∈ Finset.range (s₀ + 1), μY i * (i : ℚ) ^ j := by
    intro j hj
    dsimp only [μX, μY]
    rw [sample_moment_rewrite A X hXb (fun i => (i : ℚ) ^ j),
      sample_moment_rewrite B Y hYb (fun i => (i : ℚ) ^ j)]
    exact hmom j hj
  exact cgjwx_moment_matching_zero_bound hs₀ (μX 0) μX μY
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) hApos.le) hXsum rfl
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) hBpos.le) hYsum hmom'

/-! ## Section 3: `AC⁰ ∘ MOD₂` Circuits & Linear Subspace Codimension Trimming (`Claim 2.3`) -/

/-- Boolean-to-`ZMod 2` bit embedding (`false ↦ 0`, `true ↦ 1`). -/
def bitToZ2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- `bitToZ2` at `false` is `0`. -/
@[simp] theorem bitToZ2_false : bitToZ2 false = 0 := rfl

/-- `bitToZ2` at `true` is `1`. -/
@[simp] theorem bitToZ2_true : bitToZ2 true = 1 := rfl

/-- In `ZMod 2`, `bitToZ2 (!b) = 1 + bitToZ2 b`. -/
@[simp] theorem bitToZ2_not (b : Bool) : bitToZ2 (!b) = 1 + bitToZ2 b := by
  cases b <;> decide

/-- In `ZMod 2`, `bitToZ2 (xor a b) = bitToZ2 a + bitToZ2 b`. -/
@[simp] theorem bitToZ2_xor (a b : Bool) : bitToZ2 (xor a b) = bitToZ2 a + bitToZ2 b := by
  cases a <;> cases b <;> decide

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Convert a Boolean input cube vector `x : Fin n → Bool` into `Fin n → ZMod 2`. -/
def cubeToZ2 {n : Nat} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i => bitToZ2 (x i)

/-- Convert a `ZMod 2` vector `v : Fin n → ZMod 2` back into a Boolean input cube vector. -/
def z2ToCube {n : Nat} (v : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => decide (v i = 1)

/-- Round-trip `cubeToZ2 (z2ToCube v) = v` in `ZMod 2`. -/
@[simp] theorem cubeToZ2_z2ToCube {n : Nat} (v : Fin n → ZMod 2) :
    cubeToZ2 (z2ToCube v) = v := by
  ext i
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [cubeToZ2, z2ToCube, h]

/-- Round-trip `z2ToCube (cubeToZ2 x) = x` on `Fin n → Bool`. -/
@[simp] theorem z2ToCube_cubeToZ2 {n : Nat} (x : Fin n → Bool) :
    z2ToCube (cubeToZ2 x) = x := by
  ext i
  cases hx : x i <;> simp [cubeToZ2, z2ToCube, hx]

/-- `cubeToZ2` is a bijection `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def cubeZ2Equiv (n : Nat) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun := cubeToZ2
  invFun := z2ToCube
  left_inv := z2ToCube_cubeToZ2
  right_inv := cubeToZ2_z2ToCube

/-- An affine parity gate `constBit ⊕ ∑ i, coeffs i * x_i` over `𝔽₂^n`. -/
structure AffineParity (n : Nat) where
  -- Linear coefficient vector in `𝔽₂^n`.
  coeffs : Fin n → ZMod 2
  -- Constant negation bit (`false` for unnegated parity, `true` for negated parity).
  constBit : Bool
  deriving DecidableEq

/-- Evaluate an `AffineParity` over `ZMod 2` on a `ZMod 2` vector. -/
def AffineParity.evalVec {n : Nat} (p : AffineParity n) (v : Fin n → ZMod 2) : ZMod 2 :=
  bitToZ2 p.constBit + ∑ i : Fin n, p.coeffs i * v i

/-- Evaluate an `AffineParity` over `ZMod 2` on a Boolean cube input. -/
def AffineParity.evalZ2 {n : Nat} (p : AffineParity n) (x : Fin n → Bool) : ZMod 2 :=
  p.evalVec (cubeToZ2 x)

/-- Boolean output of an `AffineParity` gate (`true` iff `evalZ2 = 1`). -/
def AffineParity.eval {n : Nat} (p : AffineParity n) (x : Fin n → Bool) : Bool :=
  decide (p.evalZ2 x = 1)

/-- Negate an `AffineParity` by flipping its `constBit`. -/
def AffineParity.negate {n : Nat} (p : AffineParity n) : AffineParity n :=
  ⟨p.coeffs, !p.constBit⟩

/-- Negating an `AffineParity` flips its Boolean output. -/
@[simp] theorem AffineParity.eval_negate {n : Nat} (p : AffineParity n) (x : Fin n → Bool) :
    p.negate.eval x = !(p.eval x) := by
  have hev : p.negate.evalZ2 x = 1 + p.evalZ2 x := by
    simp only [AffineParity.negate, AffineParity.evalZ2, AffineParity.evalVec, bitToZ2_not]
    ring
  simp only [AffineParity.eval, hev]
  rcases zmod2_eq_zero_or_one (p.evalZ2 x) with h | h <;> simp [h]

/-- An `AffineParity` of a single input coordinate `x_j`. -/
def AffineParity.var {n : Nat} (j : Fin n) : AffineParity n :=
  ⟨Pi.single j 1, false⟩

/-- Evaluating `AffineParity.var j` returns `x j`. -/
@[simp] theorem AffineParity.eval_var {n : Nat} (j : Fin n) (x : Fin n → Bool) :
    (AffineParity.var j).eval x = x j := by
  simp only [AffineParity.eval, AffineParity.var, AffineParity.evalZ2, AffineParity.evalVec,
    bitToZ2_false, zero_add]
  have hsum : (∑ i : Fin n, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i * cubeToZ2 x i) =
      cubeToZ2 x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [hsum]
  cases hx : x j <;> simp [cubeToZ2, hx]

/-- `p.eval x = true` iff `p.evalZ2 x = 1`. -/
theorem AffineParity.eval_eq_true_iff {n : Nat} (p : AffineParity n) (x : Fin n → Bool) :
    p.eval x = true ↔ p.evalZ2 x = 1 := by
  simp [AffineParity.eval]

/-- Evaluate a conjunction (`AND`) of affine parities. -/
def evalParityTerm {n : Nat} (ps : List (AffineParity n)) (x : Fin n → Bool) : Bool :=
  ps.all (fun p => p.eval x)

/-- Depth-3 `ParityDNF` circuit (`OR` over `terms` of `AND`s of shared bottom `parities`). -/
structure ParityDNF (n : Nat) where
  -- Shared bottom layer of affine parity gates.
  parities : List (AffineParity n)
  -- Disjunction of conjunctions referencing indices into `parities`.
  terms : List (List (Fin parities.length))

/-- Gate count of a `ParityDNF` (`1` top `OR` gate + `AND` terms + bottom parity gates). -/
def ParityDNF.size {n : Nat} (C : ParityDNF n) : Nat :=
  1 + C.terms.length + C.parities.length

/-- Evaluate a single `AND` term of a `ParityDNF`. -/
def ParityDNF.evalTerm {n : Nat} (C : ParityDNF n) (t : List (Fin C.parities.length))
    (x : Fin n → Bool) : Bool :=
  t.all (fun j => (C.parities[j.val]).eval x)

/-- Evaluate a `ParityDNF` circuit on input `x`. -/
def ParityDNF.eval {n : Nat} (C : ParityDNF n) (x : Fin n → Bool) : Bool :=
  C.terms.any (fun t => C.evalTerm t x)

/-- Number of `AND` terms in `C` evaluating to `true` on input `x` (`N_ρ(x)`). -/
def ParityDNF.activeCount {n : Nat} (C : ParityDNF n) (x : Fin n → Bool) : Nat :=
  (C.terms.map (fun t => if C.evalTerm t x then 1 else 0)).sum

/-- `C.eval x = false` iff `C.activeCount x = 0`. -/
theorem ParityDNF.eval_eq_false_iff_activeCount_zero {n : Nat} (C : ParityDNF n)
    (x : Fin n → Bool) :
    C.eval x = false ↔ C.activeCount x = 0 := by
  unfold ParityDNF.eval ParityDNF.activeCount
  induction C.terms with
  | nil => simp
  | cons t ts ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff, List.map_cons, List.sum_cons]
      cases ht : C.evalTerm t x <;> simp [ih]

/-- `C.activeCount x` never exceeds `C.terms.length`. -/
theorem ParityDNF.activeCount_le_terms_length {n : Nat} (C : ParityDNF n)
    (x : Fin n → Bool) :
    C.activeCount x ≤ C.terms.length := by
  unfold ParityDNF.activeCount
  induction C.terms with
  | nil => simp
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      split_ifs <;> omega

/-- Depth-4 `AC⁰ ∘ MOD₂` circuit (`topIsAnd = true` means `AND` of `OR` of `AND` of parities;
`topIsAnd = false` means `OR` of `AND` of `OR` of parities). -/
structure ParityANDORDepth4 (n : Nat) where
  -- Top-gate polarity (`true` = `AND`, `false` = `OR`).
  topIsAnd : Bool
  -- Shared bottom layer of affine parity gates.
  parities : List (AffineParity n)
  -- Level-2 gates (`AND` when `topIsAnd = true`, `OR` when `topIsAnd = false`).
  level2Gates : List (List (Fin parities.length))
  -- Level-3 subcircuits (`OR` of level-2 gates when `topIsAnd = true`, `AND` otherwise).
  level3Gates : List (List (Fin level2Gates.length))

/-- Total gate count of a `ParityANDORDepth4` circuit (`1` top + level 3 + level 2 + parities). -/
def ParityANDORDepth4.size {n : Nat} (C : ParityANDORDepth4 n) : Nat :=
  1 + C.level3Gates.length + C.level2Gates.length + C.parities.length

/-- Evaluate a `ParityANDORDepth4` circuit on input `x`. -/
def ParityANDORDepth4.eval {n : Nat} (C : ParityANDORDepth4 n) (x : Fin n → Bool) : Bool :=
  if C.topIsAnd then
    C.level3Gates.all fun l3 =>
      l3.any fun g2 =>
        (C.level2Gates[g2.val]).all fun j => (C.parities[j.val]).eval x
  else
    C.level3Gates.any fun l3 =>
      l3.all fun g2 =>
        (C.level2Gates[g2.val]).any fun j => (C.parities[j.val]).eval x

/-- De Morgan complement of a `ParityANDORDepth4` circuit (flips `topIsAnd` and all parity bits). -/
def ParityANDORDepth4.negate {n : Nat} (C : ParityANDORDepth4 n) : ParityANDORDepth4 n where
  topIsAnd := !C.topIsAnd
  parities := C.parities.map AffineParity.negate
  level2Gates := C.level2Gates.map (List.map (Fin.cast (by simp)))
  level3Gates := C.level3Gates.map (List.map (Fin.cast (by simp)))

/-- Complementing a `ParityANDORDepth4` circuit preserves its exact size. -/
theorem ParityANDORDepth4.size_negate {n : Nat} (C : ParityANDORDepth4 n) :
    C.negate.size = C.size := by
  simp [ParityANDORDepth4.size, ParityANDORDepth4.negate]

private theorem not_list_any {α : Type*} (l : List α) (p : α → Bool) :
    (!l.any p) = l.all (fun a => !p a) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.any_cons, List.all_cons, Bool.not_or, ih]

private theorem not_list_all {α : Type*} (l : List α) (p : α → Bool) :
    (!l.all p) = l.any (fun a => !p a) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.all_cons, List.any_cons, Bool.not_and, ih]

/-- Complementing a `ParityANDORDepth4` circuit negates its Boolean evaluation. -/
theorem ParityANDORDepth4.eval_negate {n : Nat} (C : ParityANDORDepth4 n) (x : Fin n → Bool) :
    C.negate.eval x = !(C.eval x) := by
  unfold ParityANDORDepth4.eval ParityANDORDepth4.negate
  cases htop : C.topIsAnd
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, not_list_any]
    rw [List.all_map]
    congr 1
    exact _root_.funext fun l3 => by
      simp only [Function.comp_def, not_list_all, List.any_map]
      congr 1
      exact _root_.funext fun g2 => by
        simp only [Function.comp_def, List.getElem_map, Fin.val_cast, List.all_map, not_list_any]
        congr 1
        exact _root_.funext fun j => by
          simp [AffineParity.eval_negate]
  · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, not_list_all]
    rw [List.any_map]
    congr 1
    exact _root_.funext fun l3 => by
      simp only [Function.comp_def, not_list_any, List.all_map]
      congr 1
      exact _root_.funext fun g2 => by
        simp only [Function.comp_def, List.getElem_map, Fin.val_cast, List.any_map, not_list_all]
        congr 1
        exact _root_.funext fun j => by
          simp [AffineParity.eval_negate]

/-- Extract the deduplicated `i`-th level-3 subcircuit of a top-`AND` `ParityANDORDepth4` as a
`ParityDNF`. Deduplicating `level3Gates[i]` ensures `terms.length ≤ C.level2Gates.length`. -/
def ParityANDORDepth4.subcircuitDNF {n : Nat} (C : ParityANDORDepth4 n)
    (i : Fin C.level3Gates.length) : ParityDNF n where
  parities := C.parities
  terms := (C.level3Gates[i.val]).dedup.map fun g2 => C.level2Gates[g2.val]

/-- The extracted `subcircuitDNF i` evaluates identically to the `i`-th level-3 gate. -/
theorem ParityANDORDepth4.eval_subcircuitDNF {n : Nat} (C : ParityANDORDepth4 n)
    (i : Fin C.level3Gates.length) (x : Fin n → Bool) :
    (C.subcircuitDNF i).eval x =
      (C.level3Gates[i.val]).any fun g2 =>
        (C.level2Gates[g2.val]).all fun j => (C.parities[j.val]).eval x := by
  simp only [ParityANDORDepth4.subcircuitDNF, ParityDNF.eval, ParityDNF.evalTerm, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_def, List.mem_dedup]

/-- The extracted `subcircuitDNF i` satisfies `terms.length ≤ C.level2Gates.length` and
`terms.length + 1 ≤ C.size` and `parities.length + 1 ≤ C.size`. -/
theorem ParityANDORDepth4.subcircuitDNF_bounds {n : Nat} (C : ParityANDORDepth4 n)
    (i : Fin C.level3Gates.length) :
    (C.subcircuitDNF i).terms.length ≤ C.level2Gates.length ∧
    (C.subcircuitDNF i).terms.length + 1 ≤ C.size ∧
    (C.subcircuitDNF i).parities.length + 1 ≤ C.size := by
  have hnodup : (C.level3Gates[i.val]).dedup.Nodup := List.nodup_dedup _
  have hle : (C.level3Gates[i.val]).dedup.length ≤ C.level2Gates.length := by
    have hcard : (C.level3Gates[i.val]).dedup.length =
        (C.level3Gates[i.val]).dedup.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    rw [hcard]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have ht : (C.subcircuitDNF i).terms.length ≤ C.level2Gates.length := by
    simpa [ParityANDORDepth4.subcircuitDNF] using hle
  have hs : 1 ≤ C.level3Gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨ht, ?_, ?_⟩
  · simp [ParityANDORDepth4.size, ParityANDORDepth4.subcircuitDNF]
    omega
  · simp [ParityANDORDepth4.size, ParityANDORDepth4.subcircuitDNF]

/-- Arbitrarily deep leveled `AC⁰ ∘ MOD₂` DAG circuit on `n` input wires: level `0` consists of the
`n` input wires plus `parities.length` bottom affine parities, and levels `1 .. ac0Depth` consist
of `numGates` unbounded-fan-in `AND`/`OR` gates (`gateKind = true` for `AND`, `false` for `OR`). -/
structure AC0Mod2Circuit (n : Nat) where
  -- Number of `AND`/`OR` layers above level `0` (total `AC⁰ ∘ MOD₂` depth is `ac0Depth + 1`).
  ac0Depth : Nat
  -- Bottom layer of affine parity gates (level `0`, indexed `n .. n + parities.length - 1`).
  parities : List (AffineParity n)
  -- Number of `AND`/`OR` gates in levels `1 .. ac0Depth`.
  numGates : Nat
  -- Gate type (`true` = `AND`, `false` = `OR`).
  gateKind : Fin numGates → Bool
  -- Level of each `AND`/`OR` gate (`1 ≤ gateLevel i ≤ ac0Depth`).
  gateLevel : Fin numGates → Nat
  -- Proof that every gate level lies in `1 .. ac0Depth`.
  gateLevel_bounds : ∀ i : Fin numGates, 1 ≤ gateLevel i ∧ gateLevel i ≤ ac0Depth
  -- Incoming wire set of gate `i`, referencing strictly earlier nodes of strictly smaller level.
  gateInputs : (i : Fin numGates) → Finset (Fin (n + parities.length + i.val))
  -- Every wire feeding gate `i` lies at a strictly lower level than `gateLevel i`.
  gateInputs_level_lt : ∀ (i : Fin numGates) (u : Fin (n + parities.length + i.val)),
    u ∈ gateInputs i →
      (if h : u.val < n + parities.length then 0
       else gateLevel ⟨u.val - (n + parities.length), by omega⟩) < gateLevel i
  -- Output wire index (input wire, bottom parity, or `AND`/`OR` gate).
  output : Fin (n + parities.length + numGates)

/-- Circuit size `S = r + numGates` (total bottom parities plus `AND`/`OR` gates). -/
def AC0Mod2Circuit.size {n : Nat} (C : AC0Mod2Circuit n) : Nat :=
  C.parities.length + C.numGates

/-- Total circuit depth including the bottom `MOD₂` parity layer (`ac0Depth + 1`). -/
def AC0Mod2Circuit.totalDepth {n : Nat} (C : AC0Mod2Circuit n) : Nat :=
  C.ac0Depth + 1

/-- Level of an arbitrary node `u : Fin (n + C.parities.length + C.numGates)`. -/
def AC0Mod2Circuit.nodeLevel {n : Nat} (C : AC0Mod2Circuit n)
    (u : Fin (n + C.parities.length + C.numGates)) : Nat :=
  if h : u.val < n + C.parities.length then 0
  else C.gateLevel ⟨u.val - (n + C.parities.length), by omega⟩

/-- Evaluate node `u` of `C : AC0Mod2Circuit n` on Boolean input `x : Fin n → Bool`. -/
def AC0Mod2Circuit.evalNode {n : Nat} (C : AC0Mod2Circuit n) (x : Fin n → Bool)
    (u : Fin (n + C.parities.length + C.numGates)) : Bool :=
  if h1 : u.val < n then
    x ⟨u.val, h1⟩
  else if h2 : u.val < n + C.parities.length then
    (C.parities[u.val - n]'(by omega)).eval x
  else
    let i : Fin C.numGates := ⟨u.val - (n + C.parities.length), by omega⟩
    let ins := C.gateInputs i
    if C.gateKind i then
      decide (∀ v ∈ ins, C.evalNode x ⟨v.val, by omega⟩ = true)
    else
      decide (∃ v ∈ ins, C.evalNode x ⟨v.val, by omega⟩ = true)
termination_by u.val

/-- Evaluate the output wire of an `AC0Mod2Circuit n`. -/
def AC0Mod2Circuit.eval {n : Nat} (C : AC0Mod2Circuit n) (x : Fin n → Bool) : Bool :=
  C.evalNode x C.output

/-! ### Linear Algebra Over `𝔽₂` & `Claim 2.3` Codimension Trimming -/

section Z2LinearAlgebra

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Evaluation linear map `E x j = ∑ i, v j i * x i` over `ZMod 2`. -/
def z2EvalMap {m k : Nat} (v : Fin k → (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun x j := ∑ i : Fin m, v j i * x i
  map_add' x y := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- When `v : Fin k → (Fin m → ZMod 2)` is linearly independent, `z2EvalMap v` is surjective. -/
theorem z2EvalMap_surjective {m k : Nat} {v : Fin k → (Fin m → ZMod 2)}
    (hv : LinearIndependent (ZMod 2) v) :
    Function.Surjective (z2EvalMap v) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  let Q := (Fin k → ZMod 2) ⧸ LinearMap.range (z2EvalMap v)
  have hQ_nontriv : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
  let B := Module.finBasis (ZMod 2) Q
  have hdim_pos : 0 < Module.finrank (ZMod 2) Q := Module.finrank_pos
  let q0 : Fin (Module.finrank (ZMod 2) Q) := ⟨0, hdim_pos⟩
  let ψ : Q →ₗ[ZMod 2] ZMod 2 := B.coord q0
  let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ψ.comp (Submodule.mkQ (LinearMap.range (z2EvalMap v)))
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hq_surj := Submodule.mkQ_surjective (LinearMap.range (z2EvalMap v))
    obtain ⟨w, hw⟩ := hq_surj (B q0)
    have h1 : φ w = 1 := by simp [φ, hw, ψ]
    rw [h0, LinearMap.zero_apply] at h1
    simp at h1
  let u : Fin k → ZMod 2 := fun j => φ (Pi.single j 1)
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hφ_ne
    apply LinearMap.ext
    intro w
    have hw_decomp : w = ∑ j : Fin k, w j • (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) := by
      ext j'
      simp [Finset.sum_apply, Pi.single_apply]
    have hu0' : ∀ j : Fin k, φ (Pi.single j 1) = 0 := congrFun hu0
    conv_lhs => rw [hw_decomp]
    simp [map_sum, map_smul, hu0']
  have hzero_lin : ∑ j : Fin k, u j • v j = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hev : φ (z2EvalMap v (Pi.single i 1)) = 0 := by
      dsimp only [φ, LinearMap.comp_apply]
      have hmem : z2EvalMap v (Pi.single i 1) ∈ LinearMap.range (z2EvalMap v) :=
        LinearMap.mem_range_self _ _
      change ψ (Submodule.Quotient.mk (z2EvalMap v (Pi.single i 1))) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    have hdecomp : z2EvalMap v (Pi.single i 1) =
        ∑ j : Fin k, (v j i) • (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) := by
      ext j'
      simp [z2EvalMap, Pi.single_apply]
    rw [hdecomp, map_sum] at hev
    simpa [map_smul, u, mul_comm] using hev
  exact hu_ne (_root_.funext ((Fintype.linearIndependent_iff.mp hv) u hzero_lin))

/-- Exact solution-set cardinality for `k` linearly independent `𝔽₂` affine parity constraints on
`m` Boolean bits: `k ≤ m` and `#{x : Fin m → Bool | ∀ p ∈ ps, p.eval x = true} = 2 ^ (m - k)`. -/
theorem affineSatSet_card_of_linearIndependent {m : Nat} (ps : List (AffineParity m))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin ps.length => ps[i].coeffs)) :
    ps.length ≤ m ∧
      (Finset.univ.filter (fun x : Fin m → Bool => ∀ p ∈ ps, p.eval x = true)).card =
        2 ^ (m - ps.length) := by
  let v : Fin ps.length → (Fin m → ZMod 2) := fun i => ps[i].coeffs
  let c : Fin ps.length → ZMod 2 := fun i => 1 + bitToZ2 ps[i].constBit
  let E := z2EvalMap v
  have hsurj : Function.Surjective E := z2EvalMap_surjective hli
  have hrn := LinearMap.finrank_range_add_finrank_ker E
  have hrange : LinearMap.range E = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have htop_k : Module.finrank (ZMod 2) (Fin ps.length → ZMod 2) = ps.length := by
    rw [Module.finrank_pi_fintype]
    simp
  have htop_m : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hrange, finrank_top, htop_k, htop_m] at hrn
  have hkm : ps.length ≤ m := by omega
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker E) = m - ps.length := by omega
  refine ⟨hkm, ?_⟩
  obtain ⟨x0, hx0⟩ := hsurj c
  let _instKer : Fintype (LinearMap.ker E) := Fintype.ofFinite (LinearMap.ker E)
  have hcard_ker : Fintype.card (LinearMap.ker E) = 2 ^ (m - ps.length) := by
    let B := Module.finBasis (ZMod 2) (LinearMap.ker E)
    have hcard := Fintype.card_congr B.equivFun.toEquiv
    rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin, hker_dim]
  have hker_mem : ∀ x : Fin m → Bool, (∀ p ∈ ps, p.eval x = true) →
      cubeToZ2 x - x0 ∈ LinearMap.ker E := by
    intro x hx
    rw [LinearMap.mem_ker, map_sub, hx0, sub_eq_zero]
    ext j
    have hpj : ps[j.val] ∈ ps := List.getElem_mem j.isLt
    have heval := hx ps[j.val] hpj
    rw [AffineParity.eval_eq_true_iff] at heval
    dsimp [E, z2EvalMap, c, v]
    have hz2 : bitToZ2 ps[j.val].constBit + ∑ i : Fin m, ps[j.val].coeffs i * cubeToZ2 x i = 1 :=
      heval
    have hchar : (2 : ZMod 2) = 0 := by decide
    have h2 : bitToZ2 ps[j.val].constBit + bitToZ2 ps[j.val].constBit = 0 := by
      rw [← two_mul, hchar, zero_mul]
    calc ∑ i : Fin m, ps[j.val].coeffs i * cubeToZ2 x i
        = (bitToZ2 ps[j.val].constBit + bitToZ2 ps[j.val].constBit) +
            ∑ i : Fin m, ps[j.val].coeffs i * cubeToZ2 x i := by rw [h2, zero_add]
      _ = bitToZ2 ps[j.val].constBit +
            (bitToZ2 ps[j.val].constBit + ∑ i : Fin m, ps[j.val].coeffs i * cubeToZ2 x i) := by
          ring
      _ = bitToZ2 ps[j.val].constBit + 1 := by rw [hz2]
      _ = 1 + bitToZ2 ps[j.val].constBit := add_comm _ _
  have hbij : (Finset.univ.filter (fun x : Fin m → Bool => ∀ p ∈ ps, p.eval x = true)).card =
      (Finset.univ : Finset (LinearMap.ker E)).card := by
    apply Finset.card_bij
      (fun x hx => (⟨cubeToZ2 x - x0, hker_mem x (Finset.mem_filter.mp hx).2⟩ : LinearMap.ker E))
    · intro _ _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ hEq
      have hsub : cubeToZ2 x₁ - x0 = cubeToZ2 x₂ - x0 := congrArg Subtype.val hEq
      have hvec : cubeToZ2 x₁ = cubeToZ2 x₂ := sub_left_inj.mp hsub
      exact (cubeZ2Equiv m).injective hvec
    · intro k _
      refine ⟨z2ToCube (k.1 + x0), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro p hp
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hp
        rw [AffineParity.eval_eq_true_iff]
        dsimp [AffineParity.evalZ2, AffineParity.evalVec]
        rw [cubeToZ2_z2ToCube]
        have hk : E k.1 = 0 := LinearMap.mem_ker.mp k.2
        have hE : E (k.1 + x0) = c := by rw [map_add, hk, zero_add, hx0]
        have hEj := congrFun hE ⟨j, hj_lt⟩
        dsimp [E, z2EvalMap, v, c] at hEj
        simp only [Pi.add_apply]
        rw [hEj]
        have hchar : (2 : ZMod 2) = 0 := by decide
        have h2 : bitToZ2 ps[j].constBit + bitToZ2 ps[j].constBit = 0 := by
          rw [← two_mul, hchar, zero_mul]
        calc bitToZ2 ps[j].constBit + (1 + bitToZ2 ps[j].constBit)
            = (bitToZ2 ps[j].constBit + bitToZ2 ps[j].constBit) + 1 := by ring
          _ = 0 + 1 := by rw [h2]
          _ = 1 := zero_add 1
      · apply Subtype.ext
        simp
  rw [hbij, Finset.card_univ, hcard_ker]

end Z2LinearAlgebra

/-- Incrementally trim a list of `AffineParity m` constraints to an equivalent linearly independent
list (`some kept`), or `none` if the constraints are unsatisfiable. -/
noncomputable def trimParitiesAux {m : Nat} :
    List (AffineParity m) → List (AffineParity m) → Option (List (AffineParity m))
  | [], kept => some kept
  | p :: rest, kept => by
      classical
      exact if h : p.coeffs ∈ Submodule.span (ZMod 2)
          (Set.range (fun i : Fin kept.length => kept[i].coeffs)) then
        if ∃ x : Fin m → Bool, (∀ q ∈ kept, q.eval x = true) ∧ p.eval x = true then
          trimParitiesAux rest kept
        else
          none
      else
        trimParitiesAux rest (p :: kept)

private theorem linearIndependent_cons_of_not_mem_span {m : Nat}
    {v : Fin m → ZMod 2} {kept : List (AffineParity m)}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin kept.length => kept[i].coeffs))
    (hnot : v ∉ Submodule.span (ZMod 2)
      (Set.range (fun i : Fin kept.length => kept[i].coeffs))) :
    LinearIndependent (ZMod 2) (fun i : Fin (kept.length + 1) =>
      if h : i.val = 0 then v else kept[i.val - 1].coeffs) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg0 : g 0 = 0 := by
    by_contra hne
    have h1 : g 0 = 1 := by
      rcases zmod2_eq_zero_or_one (g 0) with h | h
      · exact False.elim (hne h)
      · exact h
    have hsum : v + ∑ i : Fin kept.length, g i.succ • kept[i.val].coeffs = 0 := by
      rw [← hg, Fin.sum_univ_succ]
      simp [h1]
    have hv_eq : v = ∑ i : Fin kept.length, (-g i.succ) • kept[i.val].coeffs := by
      have hneg := eq_neg_of_add_eq_zero_left hsum
      rw [hneg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => (neg_smul _ _).symm
    apply hnot
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  have hrest : ∑ i : Fin kept.length, g i.succ • kept[i.val].coeffs = 0 := by
    have := hg
    rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at this
    simpa using this
  have hli' := Fintype.linearIndependent_iff.mp hli (fun i => g i.succ) hrest
  intro i
  cases i using Fin.cases with
  | zero => exact hg0
  | succ j => exact hli' j

private theorem eval_const_on_sat_of_coeffs_mem_span {m : Nat}
    {p : AffineParity m} {kept : List (AffineParity m)}
    (hmem : p.coeffs ∈ Submodule.span (ZMod 2)
      (Set.range (fun i : Fin kept.length => kept[i].coeffs)))
    {x₁ x₂ : Fin m → Bool}
    (hx₁ : ∀ q ∈ kept, q.eval x₁ = true)
    (hx₂ : ∀ q ∈ kept, q.eval x₂ = true) :
    p.eval x₁ = p.eval x₂ := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hev (x : Fin m → Bool) (hx : ∀ q ∈ kept, q.eval x = true) :
      p.evalZ2 x = bitToZ2 p.constBit +
        ∑ j : Fin kept.length, c j * (1 + bitToZ2 kept[j.val].constBit) := by
    dsimp [AffineParity.evalZ2, AffineParity.evalVec]
    rw [← hc]
    congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul_assoc : (∑ i : Fin m, c j * kept[j.val].coeffs i * cubeToZ2 x i) =
        c j * ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    change (∑ i : Fin m, c j * kept[j.val].coeffs i * cubeToZ2 x i) =
      c j * (1 + bitToZ2 kept[j.val].constBit)
    rw [hmul_assoc]
    have hqj := (AffineParity.eval_eq_true_iff kept[j.val] x).mp
      (hx kept[j.val] (List.getElem_mem j.isLt))
    dsimp [AffineParity.evalZ2, AffineParity.evalVec] at hqj
    have h2 : bitToZ2 kept[j.val].constBit + bitToZ2 kept[j.val].constBit = 0 := by
      have hchar : (2 : ZMod 2) = 0 := by decide
      rw [← two_mul, hchar, zero_mul]
    have hsum_eq : ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i =
        1 + bitToZ2 kept[j.val].constBit := by
      calc ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i
          = (bitToZ2 kept[j.val].constBit + bitToZ2 kept[j.val].constBit) +
              ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i := by rw [h2, zero_add]
        _ = bitToZ2 kept[j.val].constBit +
              (bitToZ2 kept[j.val].constBit + ∑ i : Fin m, kept[j.val].coeffs i * cubeToZ2 x i) := by
            ring
        _ = bitToZ2 kept[j.val].constBit + 1 := by rw [hqj]
        _ = 1 + bitToZ2 kept[j.val].constBit := add_comm _ _
    rw [hsum_eq]
  simp only [AffineParity.eval, hev x₁ hx₁, hev x₂ hx₂]

private theorem trimParitiesAux_spec {m : Nat} (ps kept : List (AffineParity m))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin kept.length => kept[i].coeffs)) :
    match trimParitiesAux ps kept with
    | none => ∀ x : Fin m → Bool, ¬ ((∀ p ∈ ps, p.eval x = true) ∧ (∀ q ∈ kept, q.eval x = true))
    | some out =>
        LinearIndependent (ZMod 2) (fun i : Fin out.length => out[i].coeffs) ∧
        ∀ x : Fin m → Bool,
          ((∀ p ∈ ps, p.eval x = true) ∧ (∀ q ∈ kept, q.eval x = true)) ↔
            (∀ q ∈ out, q.eval x = true) := by
  induction ps generalizing kept with
  | nil =>
      simp only [trimParitiesAux]
      refine ⟨hli, fun x => ⟨fun h => h.2, fun h => ⟨fun _ hp => ?_, h⟩⟩⟩
      cases hp
  | cons p rest ih =>
      unfold trimParitiesAux
      by_cases hmem : p.coeffs ∈ Submodule.span (ZMod 2)
          (Set.range (fun i : Fin kept.length => kept[i].coeffs))
      · simp only [hmem, ↓reduceDIte]
        by_cases hex : ∃ x : Fin m → Bool, (∀ q ∈ kept, q.eval x = true) ∧ p.eval x = true
        · simp only [hex, ↓reduceIte]
          have hsub := ih kept hli
          rcases hres : trimParitiesAux rest kept with _ | out
          · simp only [hres] at hsub ⊢
            intro x ⟨hpr, hkept⟩
            exact hsub x ⟨fun r hr => hpr r (List.mem_cons_of_mem p hr), hkept⟩
          · simp only [hres] at hsub ⊢
            refine ⟨hsub.1, fun x => ?_⟩
            constructor
            · rintro ⟨hpr, hkept⟩
              exact (hsub.2 x).mp ⟨fun r hr => hpr r (List.mem_cons_of_mem p hr), hkept⟩
            · intro hout
              obtain ⟨hrest, hkept⟩ := (hsub.2 x).mpr hout
              obtain ⟨x0, hx0_k, hx0_p⟩ := hex
              have hp_eq := eval_const_on_sat_of_coeffs_mem_span hmem hkept hx0_k
              refine ⟨fun r hr => ?_, hkept⟩
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact hp_eq.trans hx0_p
              · exact hrest r hr'
        · simp only [hex, ↓reduceIte]
          intro x ⟨hpr, hkept⟩
          exact hex ⟨x, hkept, hpr p List.mem_cons_self⟩
      · simp only [hmem, ↓reduceDIte]
        have hli_cons : LinearIndependent (ZMod 2)
            (fun i : Fin (p :: kept).length => (p :: kept)[i].coeffs) := by
          have h := linearIndependent_cons_of_not_mem_span hli hmem
          have heq_fn : (fun i : Fin (kept.length + 1) =>
              if h0 : i.val = 0 then p.coeffs else kept[i.val - 1].coeffs) =
              (fun i : Fin (p :: kept).length => (p :: kept)[i].coeffs) := by
            ext i
            cases i using Fin.cases <;> rfl
          simpa only [heq_fn] using h
        have hsub := ih (p :: kept) hli_cons
        rcases hres : trimParitiesAux rest (p :: kept) with _ | out
        · simp only [hres] at hsub ⊢
          intro x ⟨hpr, hkept⟩
          apply hsub x
          refine ⟨fun r hr => hpr r (List.mem_cons_of_mem p hr), fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hpr _ List.mem_cons_self
          · exact hkept q hq'
        · simp only [hres] at hsub ⊢
          refine ⟨hsub.1, fun x => ?_⟩
          have hiff : ((∀ r ∈ rest, r.eval x = true) ∧ (∀ q ∈ p :: kept, q.eval x = true)) ↔
              ((∀ r ∈ p :: rest, r.eval x = true) ∧ (∀ q ∈ kept, q.eval x = true)) := by
            constructor
            · rintro ⟨hr, hpk⟩
              refine ⟨fun r hmr => ?_, fun q hmq => hpk q (List.mem_cons_of_mem p hmq)⟩
              rcases List.mem_cons.mp hmr with rfl | hmr'
              · exact hpk _ List.mem_cons_self
              · exact hr r hmr'
            · rintro ⟨hpr, hk⟩
              refine ⟨fun r hmr => hpr r (List.mem_cons_of_mem p hmr), fun q hmq => ?_⟩
              rcases List.mem_cons.mp hmq with rfl | hmq'
              · exact hpr _ List.mem_cons_self
              · exact hk q hmq'
          exact hiff.symm.trans (hsub.2 x)

/-- **CGJWX Claim 2.3 (Codimension Trimming of an `AND` of Parities):**
Reduces any list of `AffineParity m` constraints to `none` (unsatisfiable) or `some kept`
evaluating identically on `{0, 1}^m` with linearly independent coefficients (`kept.length ≤ m`) and
exact satisfying count `2 ^ (m - kept.length)`. -/
noncomputable def subspace_codim_trim {m : Nat} (ps : List (AffineParity m)) :
    Option (List (AffineParity m)) :=
  trimParitiesAux ps []

/-- Specification of `subspace_codim_trim`: exact equivalence, linear independence, and
exact coset cardinality `2^(m - kept.length)` in the satisfiable branch. -/
theorem subspace_codim_trim_spec {m : Nat} (ps : List (AffineParity m)) :
    match subspace_codim_trim ps with
    | none => ∀ x : Fin m → Bool, evalParityTerm ps x = false
    | some kept =>
        LinearIndependent (ZMod 2) (fun i : Fin kept.length => kept[i].coeffs) ∧
        kept.length ≤ m ∧
        (∀ x : Fin m → Bool, evalParityTerm ps x = evalParityTerm kept x) ∧
        (Finset.univ.filter (fun x : Fin m → Bool => evalParityTerm kept x = true)).card =
          2 ^ (m - kept.length) := by
  have hli0 : LinearIndependent (ZMod 2)
      (fun i : Fin ([] : List (AffineParity m)).length => ([] : List (AffineParity m))[i].coeffs) := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact Fin.elim0 i
  have h := trimParitiesAux_spec ps [] hli0
  unfold subspace_codim_trim
  rcases hres : trimParitiesAux ps [] with _ | kept
  · simp only [hres] at h ⊢
    intro x
    rw [Bool.eq_false_iff]
    intro hev
    apply h x
    refine ⟨?_, fun q hq => by cases hq⟩
    simpa [evalParityTerm, List.all_eq_true] using hev
  · simp only [hres] at h ⊢
    rcases h with ⟨hli, hequiv⟩
    have hsat := affineSatSet_card_of_linearIndependent kept hli
    refine ⟨hli, hsat.1, fun x => ?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [evalParityTerm, List.all_eq_true]
      have hx := hequiv x
      constructor
      · intro hp
        exact (hx.mp ⟨hp, fun q hq => by cases hq⟩)
      · intro hk
        exact (hx.mpr hk).1
    · simpa [evalParityTerm, List.all_eq_true] using hsat.2

private def findParityIdx {m : Nat} (ps : List (AffineParity m)) (p : AffineParity m) :
    Option (Fin ps.length) :=
  Fin.find? (fun j : Fin ps.length => ps[j.val] == p)

private theorem findParityIdx_some {m : Nat} (ps : List (AffineParity m)) (p : AffineParity m)
    (hp : ∃ j : Fin ps.length, ps[j.val] = p) :
    ∃ j : Fin ps.length, findParityIdx ps p = some j ∧ ps[j.val] = p := by
  classical
  cases h : findParityIdx ps p with
  | none =>
      exfalso
      obtain ⟨j, hj⟩ := hp
      have hnone := (Fin.find?_eq_none_iff.mp h) j
      simp [hj] at hnone
  | some j =>
      refine ⟨j, rfl, ?_⟩
      have hpred := Fin.find?_eq_some_iff.mp h
      simpa [beq_iff_eq] using hpred.1

private theorem findParityIdx_mem_eq {m : Nat} (ps : List (AffineParity m)) (p : AffineParity m)
    {j : Fin ps.length} (hj : findParityIdx ps p = some j) : ps[j.val] = p := by
  have hpred := Fin.find?_eq_some_iff.mp hj
  simpa [beq_iff_eq] using hpred.1

/-- Apply `subspace_codim_trim` and truncate to `≤ w` wires across every term of a `ParityDNF`.
Unsatisfiable terms are dropped; linear parities are preserved inside `C.parities`. -/
noncomputable def ParityDNF.codimTrim {m : Nat} (w : Nat) (C : ParityDNF m) : ParityDNF m where
  parities := C.parities
  terms := C.terms.filterMap fun t =>
    match subspace_codim_trim (t.map fun j => C.parities[j.val]) with
    | none => none
    | some kept => some ((kept.filterMap (findParityIdx C.parities)).take w)

private theorem trimParitiesAux_mem_or {m : Nat} (ps kept : List (AffineParity m))
    (hli : LinearIndependent (ZMod 2) (fun i : Fin kept.length => kept[i].coeffs)) :
    ∀ out, trimParitiesAux ps kept = some out → ∀ p ∈ out, p ∈ ps ∨ p ∈ kept := by
  induction ps generalizing kept with
  | nil =>
      intro out hout p hp
      simp only [trimParitiesAux, Option.some.injEq] at hout
      subst hout
      exact Or.inr hp
  | cons a rest ih =>
      intro out hout p hp
      unfold trimParitiesAux at hout
      split_ifs at hout with hmem hex
      · rcases ih kept hli out hout p hp with hr | hk
        · exact Or.inl (List.mem_cons_of_mem a hr)
        · exact Or.inr hk
      · have hli_cons : LinearIndependent (ZMod 2)
            (fun i : Fin (a :: kept).length => (a :: kept)[i].coeffs) := by
          have h := linearIndependent_cons_of_not_mem_span hli hmem
          have heq_fn : (fun i : Fin (kept.length + 1) =>
              if h0 : i.val = 0 then a.coeffs else kept[i.val - 1].coeffs) =
              (fun i : Fin (a :: kept).length => (a :: kept)[i].coeffs) := by
            ext i
            cases i using Fin.cases <;> rfl
          simpa only [heq_fn] using h
        rcases ih (a :: kept) hli_cons out hout p hp with hr | hak
        · exact Or.inl (List.mem_cons_of_mem a hr)
        · rcases List.mem_cons.mp hak with rfl | hk
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hk

private theorem subspace_codim_trim_subset {m : Nat} (ps : List (AffineParity m))
    (kept : List (AffineParity m)) (h : subspace_codim_trim ps = some kept) :
    ∀ p ∈ kept, p ∈ ps := by
  have hli0 : LinearIndependent (ZMod 2)
      (fun i : Fin ([] : List (AffineParity m)).length => ([] : List (AffineParity m))[i].coeffs) := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact Fin.elim0 i
  intro p hp
  rcases trimParitiesAux_mem_or ps [] hli0 kept h p hp with h1 | h2
  · exact h1
  · cases h2

private theorem filterMap_findParityIdx_map {m : Nat} (ps ks : List (AffineParity m))
    (hsub : ∀ p ∈ ks, p ∈ ps) :
    (ks.filterMap (findParityIdx ps)).map (fun j => ps[j.val]) = ks := by
  induction ks with
  | nil => simp
  | cons p rest ih =>
      have hp_mem : p ∈ ps := hsub p List.mem_cons_self
      rcases List.mem_iff_getElem.mp hp_mem with ⟨j0, hj0_lt, hj0⟩
      obtain ⟨j, hjf, hjp⟩ := findParityIdx_some ps p ⟨⟨j0, hj0_lt⟩, hj0⟩
      rw [List.filterMap_cons, hjf, List.map_cons, hjp]
      congr 1
      exact ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))

private noncomputable def codimBadTermBool {m : Nat} (C : ParityDNF m) (w : Nat)
    (t0 : List (Fin C.parities.length)) (x : Fin m → Bool) : Bool :=
  !C.evalTerm t0 x &&
    match subspace_codim_trim (t0.map fun j => C.parities[j.val]) with
    | none => false
    | some kept =>
        ((kept.filterMap (findParityIdx C.parities)).take w).all
          (fun j => (C.parities[j.val]).eval x)

/-- Specification of `ParityDNF.codimTrim w C`:
1. Preserves `parities` (`(C.codimTrim w).parities = C.parities`),
2. Never increases term count (`(C.codimTrim w).terms.length ≤ C.terms.length`),
3. Every remaining term has fan-in `≤ w`,
4. One-sided monotonicity (`C.eval x = true → (C.codimTrim w).eval x = true`),
5. Disagreement count on `{0, 1}^m` is at most `C.terms.length * 2^(m - w)`. -/
theorem ParityDNF.codimTrim_spec {m : Nat} (w : Nat) (C : ParityDNF m) :
    (C.codimTrim w).parities = C.parities ∧
    (C.codimTrim w).terms.length ≤ C.terms.length ∧
    (∀ t ∈ (C.codimTrim w).terms, t.length ≤ w) ∧
    (∀ x : Fin m → Bool, C.eval x = true → (C.codimTrim w).eval x = true) ∧
    (Finset.univ.filter (fun x : Fin m → Bool =>
      C.eval x ≠ (C.codimTrim w).eval x)).card ≤ C.terms.length * 2 ^ (m - w) := by
  have hmono : ∀ x : Fin m → Bool, C.eval x = true → (C.codimTrim w).eval x = true := by
    intro x hx
    dsimp only [ParityDNF.eval] at hx ⊢
    rw [List.any_eq_true] at hx ⊢
    rcases hx with ⟨t0, ht0_mem, ht0_eval⟩
    have hspec := subspace_codim_trim_spec (t0.map fun j => C.parities[j.val])
    cases htrim : subspace_codim_trim (t0.map fun j => C.parities[j.val]) with
    | none =>
        simp only [htrim] at hspec
        exfalso
        have hf := hspec x
        have ht' : evalParityTerm (t0.map fun j => C.parities[j.val]) x = true := by
          simpa [evalParityTerm, ParityDNF.evalTerm, List.all_map, Function.comp_def] using ht0_eval
        rw [ht'] at hf
        cases hf
    | some kept =>
        simp only [htrim] at hspec
        rcases hspec with ⟨_, _, heq, _⟩
        have hkept_true : evalParityTerm kept x = true := by
          rw [← heq]
          simpa [evalParityTerm, ParityDNF.evalTerm, List.all_map, Function.comp_def] using ht0_eval
        refine ⟨(kept.filterMap (findParityIdx C.parities)).take w, ?_, ?_⟩
        · dsimp [ParityDNF.codimTrim]
          exact List.mem_filterMap.mpr ⟨t0, ht0_mem, by simp [htrim]⟩
        · dsimp [ParityDNF.evalTerm, ParityDNF.codimTrim]
          rw [List.all_eq_true]
          intro j hj
          rcases List.mem_filterMap.mp (List.mem_of_mem_take hj) with ⟨p, hp_mem, hp_find⟩
          rw [findParityIdx_mem_eq C.parities p hp_find]
          exact (List.all_eq_true.mp hkept_true) p hp_mem
  refine ⟨rfl, ?_, ?_, hmono, ?_⟩
  · dsimp [ParityDNF.codimTrim]
    exact List.length_filterMap_le _ _
  · intro t ht
    dsimp [ParityDNF.codimTrim] at ht
    rcases List.mem_filterMap.mp ht with ⟨t0, _, ht0⟩
    cases htrim : subspace_codim_trim (t0.map fun j => C.parities[j.val]) with
    | none => simp [htrim] at ht0
    | some kept =>
        simp only [htrim] at ht0
        cases ht0
        exact List.length_take_le _ _
  · have hsub_disagree : Finset.univ.filter (fun x : Fin m → Bool =>
        C.eval x ≠ (C.codimTrim w).eval x) ⊆
        Finset.univ.filter (fun x : Fin m → Bool =>
          ∃ t0 ∈ C.terms, codimBadTermBool C w t0 x = true) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ x, ?_⟩
      have hc0 : C.eval x = false := by
        cases hc : C.eval x
        · rfl
        · exact False.elim (hx.2 (hc.trans (hmono x hc).symm))
      have hc1 : (C.codimTrim w).eval x = true := by
        cases h2 : (C.codimTrim w).eval x
        · exact False.elim (hx.2 (hc0.trans h2.symm))
        · rfl
      dsimp only [ParityDNF.eval, ParityDNF.codimTrim] at hc1
      rw [List.any_eq_true] at hc1
      rcases hc1 with ⟨t, ht_mem, ht_ev⟩
      rcases List.mem_filterMap.mp ht_mem with ⟨t0, ht0_mem, ht0_fm⟩
      refine ⟨t0, ht0_mem, ?_⟩
      dsimp only [codimBadTermBool]
      have hf0 : C.evalTerm t0 x = false := by
        cases h0 : C.evalTerm t0 x
        · rfl
        · have hce : C.eval x = true := List.any_eq_true.mpr ⟨t0, ht0_mem, h0⟩
          rw [hc0] at hce
          cases hce
      rw [hf0]
      simp only [Bool.not_false, Bool.true_and]
      cases htrim : subspace_codim_trim (t0.map fun j => C.parities[j.val]) with
      | none => simp [htrim] at ht0_fm
      | some kept =>
          simp only [htrim] at ht0_fm
          cases ht0_fm
          simpa [ParityDNF.evalTerm, ParityDNF.codimTrim] using ht_ev
    have hterm_bound : ∀ t0 ∈ C.terms,
        (Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true)).card ≤
          2 ^ (m - w) := by
      intro t0 _
      have hspec := subspace_codim_trim_spec (t0.map fun j => C.parities[j.val])
      cases htrim : subspace_codim_trim (t0.map fun j => C.parities[j.val]) with
      | none =>
          have hPnone : ∀ x, codimBadTermBool C w t0 x = true → False := fun x hx => by
            simp [codimBadTermBool, htrim] at hx
          have hemp : Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun x _ => hPnone x
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le _
      | some kept =>
          simp only [htrim] at hspec
          rcases hspec with ⟨hli, _, heq, _⟩
          let keptIdx := kept.filterMap (findParityIdx C.parities)
          have hkeptIdx_map : keptIdx.map (fun j => C.parities[j.val]) = kept := by
            have hsub := subspace_codim_trim_subset (t0.map fun j => C.parities[j.val]) kept htrim
            exact filterMap_findParityIdx_map C.parities kept fun p hp => by
              rcases List.mem_map.mp (hsub p hp) with ⟨j, _, rfl⟩
              exact List.getElem_mem j.isLt
          have hlen_ki : keptIdx.length = kept.length := by
            rw [← List.length_map (f := fun j : Fin C.parities.length => C.parities[j.val]),
              hkeptIdx_map]
          have hP_eq : ∀ x, codimBadTermBool C w t0 x = true ↔
              C.evalTerm t0 x = false ∧
              (keptIdx.take w).all (fun j => (C.parities[j.val]).eval x) = true := by
            intro x
            simp [codimBadTermBool, htrim, keptIdx, Bool.and_eq_true]
          by_cases hle : kept.length ≤ w
          · have htake_eq : keptIdx.take w = keptIdx := List.take_of_length_le (hlen_ki ▸ hle)
            have hempty : Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro x _ hxP
              rcases (hP_eq x).mp hxP with ⟨hf, ht⟩
              rw [htake_eq] at ht
              have hkt : evalParityTerm kept x = true := by
                rw [← hkeptIdx_map]
                simpa [evalParityTerm, List.all_map, Function.comp_def] using ht
              have h0t : evalParityTerm (t0.map fun j => C.parities[j.val]) x = true :=
                (heq x).trans hkt
              have hc : C.evalTerm t0 x = true := by
                simpa [evalParityTerm, ParityDNF.evalTerm, List.all_map, Function.comp_def] using h0t
              rw [hc] at hf
              cases hf
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
          · have hgt : w < kept.length := Nat.lt_of_not_le hle
            have htake_len : (keptIdx.take w).length = w :=
              List.length_take_of_le (hlen_ki ▸ hgt.le)
            let pref := kept.take w
            have hpref_map : (keptIdx.take w).map (fun j => C.parities[j.val]) = pref := by
              dsimp [pref]
              calc (List.take w keptIdx).map (fun j => C.parities[j.val])
                  = List.take w (keptIdx.map (fun j => C.parities[j.val])) :=
                    List.map_take
                _ = List.take w kept := by rw [hkeptIdx_map]
            have hpref_len : pref.length = w := by
              rw [← hpref_map, List.length_map, htake_len]
            have hpref_li : LinearIndependent (ZMod 2)
                (fun i : Fin pref.length => pref[i].coeffs) := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              let g' : Fin kept.length → ZMod 2 := fun i =>
                if h : i.val < pref.length then g ⟨i.val, h⟩ else 0
              have hg' : ∑ i : Fin kept.length, g' i • kept[i.val].coeffs = 0 := by
                have hle_p : pref.length ≤ kept.length := by omega
                have hfilt : ∑ i : Fin kept.length, g' i • kept[i.val].coeffs =
                    ∑ i ∈ Finset.univ.filter (fun i : Fin kept.length => i.val < pref.length),
                      g' i • kept[i.val].coeffs := by
                  symm
                  apply Finset.sum_subset (Finset.filter_subset _ _)
                  intro i _ hi
                  have hnot : ¬ i.val < pref.length := by
                    intro hlt; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
                  simp [g', hnot]
                have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin kept.length =>
                      i.val < pref.length), g' i • kept[i.val].coeffs) =
                    ∑ i : Fin pref.length, g i • pref[i.val].coeffs := by
                  apply Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                  · intro _ _; exact Finset.mem_univ _
                  · intro i₁ _ i₂ _ heq
                    exact Fin.ext (congrArg (Fin.val : Fin pref.length → Nat) heq)
                  · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
                  · intro i hi
                    have hi_w : i.val < w := hpref_len ▸ (Finset.mem_filter.mp hi).2
                    simp [g', hpref_len, hi_w, pref]
                rw [hfilt, hbij]
                simpa [Fin.getElem_fin] using hg
              have h0 := Fintype.linearIndependent_iff.mp hli g' hg'
              intro i
              have hi := h0 ⟨i.val, by omega⟩
              simpa [g', i.isLt] using hi
            have hsat := affineSatSet_card_of_linearIndependent pref hpref_li
            have hsub_pref :
                Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true) ⊆
                Finset.univ.filter (fun x : Fin m → Bool => ∀ p ∈ pref, p.eval x = true) := by
              intro x hx
              rw [Finset.mem_filter] at hx ⊢
              refine ⟨Finset.mem_univ x, ?_⟩
              have ht := ((hP_eq x).mp hx.2).2
              intro p hp
              rw [← hpref_map, List.mem_map] at hp
              rcases hp with ⟨j, hj, rfl⟩
              exact List.all_eq_true.mp ht j hj
            calc (Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true)).card
                ≤ (Finset.univ.filter (fun x : Fin m → Bool =>
                    ∀ p ∈ pref, p.eval x = true)).card := Finset.card_le_card hsub_pref
              _ = 2 ^ (m - pref.length) := hsat.2
              _ = 2 ^ (m - w) := by rw [hpref_len]
    have hlist : ∀ ts : List (List (Fin C.parities.length)),
        (∀ t0 ∈ ts, (Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true)).card ≤
          2 ^ (m - w)) →
        (Finset.univ.filter (fun x => ∃ t0 ∈ ts, codimBadTermBool C w t0 x = true)).card ≤
          ts.length * 2 ^ (m - w) := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t0 rest ih =>
          have hsub :
              Finset.univ.filter (fun x => ∃ t ∈ t0 :: rest, codimBadTermBool C w t x = true) ⊆
              Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true) ∪
                Finset.univ.filter (fun x => ∃ t ∈ rest, codimBadTermBool C w t x = true) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rcases hx.2 with ⟨t, ht, hpt⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpt⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ x, t, ht', hpt⟩)
          have hc1 := hts t0 List.mem_cons_self
          have hc2 := ih (fun t ht => hts t (List.mem_cons_of_mem t0 ht))
          have hun := Finset.card_union_le
            (Finset.univ.filter (fun x => codimBadTermBool C w t0 x = true))
            (Finset.univ.filter (fun x => ∃ t ∈ rest, codimBadTermBool C w t x = true))
          have hle := le_trans (Finset.card_le_card hsub) hun
          rw [List.length_cons, Nat.succ_mul]
          omega
    exact le_trans (Finset.card_le_card hsub_disagree) (hlist C.terms hterm_bound)

end PNP.CGJWXAC0Mod2MomentMatchingCore
