/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Rubei24InlineLowerRankCore
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Affine Matrix Spaces with Rank in `[s, r]` (`Theorem 11`), `Remark 18`, and Inline `Theorem 10`

This module formalizes Elena Rubei's main rectangular rank-range theorem (`Theorem 11`),
small-field boundary analysis (`Remark 18`), and the full inline `0`-BB symplectic congruence
and alternating lower-rank theorem (`Theorem 10`) from *Affine subspaces of matrices with rank
in a range* (*The Electronic Journal of Linear Algebra*, Vol. 40, 2024,
`doi:10.13001/ela.2024.8817`, `arXiv:2405.04694`):

1. **Universal Degree-1 and Degree-2 Border Determinant Lemmas (`Section 1`):**
   - Proves `border_linear_corner_eq_zero` and `border_linear_quadratic_eq_zero` over any field
     `K` with `|K| ≥ r + 2` (arbitrary characteristic), extracting the exact degree-1 and degree-2
     coefficients of `det(borderMat (t d) (t u) (t v) (C₀ + t A))` from `det_borderMat_eq`.
2. **Exact Rectangular Rank-Range Theorem (`Theorem 11`, `Section 2`):**
   - Proves `theorem11_upper_bound` (`S.dim ≤ r * max m n - s * (s + 1) / 2` for `RankGe S s`,
     `RankLe S r`, and `|K| ≥ r + 2`) and `theorem11_attaining_subspace` (exact attainment of
     `InAffRankRange S s r` with `S.dim = r * max m n - s * (s + 1) / 2`) over **every** field
     `K` with `|K| ≥ r + 2`, including characteristic `2` (removing the unnecessary `char ≠ 2`
     hypothesis of the published statement via the hyperbolic polarization `[[0, I_r], [I_r, 0]]`),
     together with a concrete `GF(4)` (`char = 2`, `|K| = 4`) verification and Flanders (`s = 0`)
     and constant-rank (`s = r`) corollaries.
3. **Small-Field Counterexamples and Guarded / Unconditional Bounds (`Remark 18`, `Section 3`):**
   - Formalizes Rubei's `ZMod 3` `3 × 3` constant-rank-`2` counterexample (`dim = 4 > 3`)
     showing `|K| ≥ r + 2` is sharp (`remark18_zmod3_counterexample`).
   - Proves `remark18_part1_lower_rank_bound` under the explicit `|K| ≥ r` guard required by
     inline `Theorem 9`, paired with `remark18_gf2_t3_poly_step_counterexample` showing the
     inline degree-`(t - 2)` polynomial-vanishing step fails over `ZMod 2` at `t = 3`.
   - Proves `remark18_part2_unconditional_bound` (`S.dim ≤ mn - (m - r) r`) unconditionally
     over **every** field `K` (including `char = 2`, fixing the published `W → U` typo).
4. **Symplectic Congruence, Universal Polynomial Adjugate Identity, and Inline `Theorem 10`
   (`Section 4`):**
   - Proves canonical symplectic congruence (`exists_congruent_stdAltBlock`), even rank of every
     alternating matrix (`IsAlternating.even_rank`), vanishing of odd-order alternating
     determinants over every commutative ring (`IsAlternating.det_odd_eq_zero`), and
     `IsAlternating.adjugate_even`.
   - Proves the universal polynomial adjugate identity `det_altBorderMat_adjugate_sq`
     (`det(C) * det([[J_2, [u, v]ᵀ], [-[u, v], C]]) = (det(C) + u ⬝ᵥ (C.adjugate *ᵥ v)) ^ 2`)
     for every alternating `2m × 2m` matrix `C` (singular or invertible, arbitrary char),
     together with a concrete singular-`C` verification witness, discharging inline `Theorem 10`
     (`dim_le_of_stdSymplectic_add_det_ne_zero` and `theorem10_alt_lower_rank_bound`).
-/

set_option autoImplicit false

namespace PNP.Rubei24AffineRankRangeTheorem

open scoped BigOperators Matrix
open PNP.LandsbergExactMatMulRankCore
open PNP.Rubei24InlineLowerRankCore

/-! ## Section 1: Universal Degree-1 and Degree-2 Border Determinant Lemmas -/

/-- Exact polynomial expansion of `det(borderMat 0 0 0 C₀ + X • borderMat d u v A)`:
`C d * X * det(C₀ + X A) - X^2 * (u ⬝ᵥ ((C₀ + X A).adjugate *ᵥ v))`. -/
theorem det_linearPolyMat_border_eq {R : Type*} [CommRing R] {r : Nat}
    (C₀ A : Matrix (Fin r) (Fin r) R) (d : R) (u v : Fin r → R) :
    (linearPolyMat (borderMat 0 0 0 C₀) (borderMat d u v A)).det =
      Polynomial.C d * Polynomial.X * (linearPolyMat C₀ A).det -
      Polynomial.X ^ 2 *
        (∑ i : Fin r, Polynomial.C (u i) *
          ∑ j : Fin r, (linearPolyMat C₀ A).adjugate i j * Polynomial.C (v j)) := by
  have hbm : linearPolyMat (borderMat 0 0 0 C₀) (borderMat d u v A) =
      borderMat (Polynomial.C d * Polynomial.X)
        (fun j => Polynomial.C (u j) * Polynomial.X)
        (fun i => Polynomial.C (v i) * Polynomial.X)
        (linearPolyMat C₀ A) := by
    ext i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp [linearPolyMat, borderMat]
      · intro j'; simp [linearPolyMat, borderMat]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · simp [linearPolyMat, borderMat]
      · intro j'; simp [linearPolyMat, borderMat]
  rw [hbm, det_borderMat_eq]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Degree-1 Vanishing Lemma (`border_linear_corner_eq_zero`):**
If `C₀.det ≠ 0`, `|K| ≥ r + 2`, and `borderMat 0 0 0 C₀ + t • borderMat d u v A` is singular for
every `t : K`, then `d = 0` (arbitrary characteristic). -/
theorem border_linear_corner_eq_zero {K : Type*} [Field K] {r : Nat}
    (hK : HasAtLeastCard K (r + 2))
    {C₀ A : Matrix (Fin r) (Fin r) K} (hC₀ : C₀.det ≠ 0)
    {d : K} {u v : Fin r → K}
    (hvan : ∀ t : K, (borderMat 0 0 0 C₀ + t • borderMat d u v A).det = 0) :
    d = 0 := by
  let P : Polynomial K := (linearPolyMat (borderMat 0 0 0 C₀) (borderMat d u v A)).det
  have hdeg : P.natDegree < r + 2 := by
    have h1 := natDegree_det_le_of_entry_le_one
      (linearPolyMat (borderMat 0 0 0 C₀) (borderMat d u v A))
      (natDegree_linearPolyMat_le_one _ _)
    dsimp only [P]; omega
  have heval : ∀ t : K, P.eval t = 0 := fun t => by
    rw [eval_det_linearPolyMat]; exact hvan t
  have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero_of_hasAtLeastCard hK hdeg heval
  have hc1 : P.coeff 1 = d * C₀.det := by
    change (linearPolyMat (borderMat 0 0 0 C₀) (borderMat d u v A)).det.coeff 1 = _
    rw [det_linearPolyMat_border_eq, Polynomial.coeff_sub]
    have h1 : (Polynomial.C d * Polynomial.X * (linearPolyMat C₀ A).det).coeff 1 =
        d * (linearPolyMat C₀ A).det.coeff 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have h0 : (linearPolyMat C₀ A).det.coeff 0 = C₀.det := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_det_linearPolyMat, zero_smul, add_zero]
    have h2 : (Polynomial.X ^ 2 *
        (∑ i : Fin r, Polynomial.C (u i) *
          ∑ j : Fin r, (linearPolyMat C₀ A).adjugate i j * Polynomial.C (v j))).coeff 1 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp
    rw [h1, h0, h2, sub_zero]
  rw [hP0, Polynomial.coeff_zero] at hc1
  exact (mul_eq_zero.mp hc1.symm).resolve_right hC₀

/-- **Degree-2 Vanishing Lemma (`border_linear_quadratic_eq_zero`):**
If `|K| ≥ r + 2` and `borderMat 0 0 0 C₀ + t • borderMat 0 u v A` is singular for every `t : K`,
then `u ⬝ᵥ (C₀.adjugate *ᵥ v) = 0` (arbitrary characteristic). -/
theorem border_linear_quadratic_eq_zero {K : Type*} [Field K] {r : Nat}
    (hK : HasAtLeastCard K (r + 2))
    {C₀ A : Matrix (Fin r) (Fin r) K} {u v : Fin r → K}
    (hvan : ∀ t : K, (borderMat 0 0 0 C₀ + t • borderMat 0 u v A).det = 0) :
    u ⬝ᵥ (C₀.adjugate.mulVec v) = 0 := by
  let P : Polynomial K := (linearPolyMat (borderMat 0 0 0 C₀) (borderMat 0 u v A)).det
  have hdeg : P.natDegree < r + 2 := by
    have h1 := natDegree_det_le_of_entry_le_one
      (linearPolyMat (borderMat 0 0 0 C₀) (borderMat 0 u v A))
      (natDegree_linearPolyMat_le_one _ _)
    dsimp only [P]; omega
  have heval : ∀ t : K, P.eval t = 0 := fun t => by
    rw [eval_det_linearPolyMat]; exact hvan t
  have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero_of_hasAtLeastCard hK hdeg heval
  let Q : Polynomial K :=
    ∑ i : Fin r, Polynomial.C (u i) *
      ∑ j : Fin r, (linearPolyMat C₀ A).adjugate i j * Polynomial.C (v j)
  have hc2 : P.coeff 2 = -(Q.coeff 0) := by
    change (linearPolyMat (borderMat 0 0 0 C₀) (borderMat 0 u v A)).det.coeff 2 = _
    rw [det_linearPolyMat_border_eq]
    simp only [map_zero, zero_mul, zero_sub, Polynomial.coeff_neg]
    congr 1
    simpa [Q] using Polynomial.coeff_X_pow_mul Q 2 0
  have hQ0 : Q.coeff 0 = u ⬝ᵥ (C₀.adjugate.mulVec v) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hadj : (Polynomial.evalRingHom (0 : K)).mapMatrix (linearPolyMat C₀ A).adjugate =
        C₀.adjugate := by
      rw [RingHom.map_adjugate, map_eval_linearPolyMat, zero_smul, add_zero]
    exact congrFun (congrFun hadj i) j
  rw [hP0, Polynomial.coeff_zero, hQ0] at hc2
  exact neg_eq_zero.mp hc2.symm

/-- Hyperbolic swap matrix `[[0, I_r], [I_r, 0]]` on `Fin (2 * r)`, invertible over EVERY
commutative ring `R` (including characteristic `2`). -/
def hyperbolicSwapMat (R : Type*) [CommRing R] (r : Nat) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) R :=
  Matrix.of fun i j =>
    if (i.val < r ∧ j.val = i.val + r) ∨ (r ≤ i.val ∧ j.val + r = i.val) then 1 else 0

/-- `hyperbolicSwapMat R r` is an involution (`H * H = 1`), hence `det ≠ 0` in EVERY
characteristic (including `char = 2`). -/
theorem hyperbolicSwapMat_mul_self (R : Type*) [CommRing R] (r : Nat) :
    hyperbolicSwapMat R r * hyperbolicSwapMat R r = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  let mate : Fin (2 * r) :=
    if h : i.val < r then ⟨i.val + r, by omega⟩ else ⟨i.val - r, by omega⟩
  rw [Finset.sum_eq_single mate]
  · by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < r
      · have hm : mate.val = i.val + r := by simp [mate, hi]
        have h1 : (i.val < r ∧ mate.val = i.val + r) ∨ (r ≤ i.val ∧ mate.val + r = i.val) :=
          Or.inl ⟨hi, hm⟩
        have h2 : (mate.val < r ∧ i.val = mate.val + r) ∨ (r ≤ mate.val ∧ i.val + r = mate.val) :=
          Or.inr ⟨by omega, by omega⟩
        simp only [hyperbolicSwapMat, Matrix.of_apply, Matrix.one_apply_eq]
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn), one_mul]
      · have hm : mate.val = i.val - r := by simp [mate, hi]
        have h1 : (i.val < r ∧ mate.val = i.val + r) ∨ (r ≤ i.val ∧ mate.val + r = i.val) :=
          Or.inr ⟨by omega, by omega⟩
        have h2 : (mate.val < r ∧ i.val = mate.val + r) ∨ (r ≤ mate.val ∧ i.val + r = mate.val) :=
          Or.inl ⟨by omega, by omega⟩
        simp only [hyperbolicSwapMat, Matrix.of_apply, Matrix.one_apply_eq]
        rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn => absurd h2 hn), one_mul]
    · rw [Matrix.one_apply_ne hij]
      have h2 : ¬ ((mate.val < r ∧ j.val = mate.val + r) ∨
          (r ≤ mate.val ∧ j.val + r = mate.val)) := by
        intro hc
        apply hij; apply Fin.ext
        by_cases hi : i.val < r
        · have hm : mate.val = i.val + r := by simp [mate, hi]
          omega
        · have hm : mate.val = i.val - r := by simp [mate, hi]
          omega
      simp [hyperbolicSwapMat, h2]
  · intro l _ hl
    have h1 : ¬ ((i.val < r ∧ l.val = i.val + r) ∨ (r ≤ i.val ∧ l.val + r = i.val)) := by
      intro hc
      apply hl; apply Fin.ext
      by_cases hi : i.val < r
      · have hm : mate.val = i.val + r := by simp [mate, hi]
        omega
      · have hm : mate.val = i.val - r := by simp [mate, hi]
        omega
    simp [hyperbolicSwapMat, h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `det(hyperbolicSwapMat K r) ≠ 0` over every field `K` (including `char = 2`). -/
theorem det_hyperbolicSwapMat_ne_zero (K : Type*) [Field K] (r : Nat) :
    (hyperbolicSwapMat K r).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (hyperbolicSwapMat_mul_self K r)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- If `W ≤ K^r × K^r` satisfies `u ⬝ᵥ v = 0` for every `(u, v) ∈ W`, then `finrank K W ≤ r`
in **every** characteristic (including `char = 2`), via hyperbolic polarization. -/
theorem finrank_le_of_dotProduct_isotropic {K : Type*} [Field K] {r : Nat}
    (W : Submodule K ((Fin r → K) × (Fin r → K)))
    (hiso : ∀ p ∈ W, p.1 ⬝ᵥ p.2 = 0) :
    Module.finrank K W ≤ r := by
  let e : ((Fin r → K) × (Fin r → K)) ≃ₗ[K] (Fin (2 * r) → K) :=
    { toFun := fun p k =>
        if hk : k.val < r then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - r, by omega⟩
      map_add' := fun p q => by ext k; by_cases hk : k.val < r <;> simp [hk]
      map_smul' := fun c p => by ext k; by_cases hk : k.val < r <;> simp [hk]
      invFun := fun x =>
        (fun i => x ⟨i.val, by omega⟩, fun i => x ⟨i.val + r, by omega⟩)
      left_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (i.val + r < r) := by omega
          have hsub : i.val + r - r = i.val := by omega
          simp [hnot, hsub]
      right_inv := fun x => by
        ext k
        by_cases hk : k.val < r
        · simp [hk]
        · have hadd : k.val - r + r = k.val := by omega
          simp only [hk, ↓reduceDIte]
          congr 1; exact Fin.ext hadd }
  rw [← LinearEquiv.finrank_map_eq e W]
  apply finrank_le_of_hyperbolic_isotropic (det_hyperbolicSwapMat_ne_zero K r)
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  have hpol : p.1 ⬝ᵥ q.2 + q.1 ⬝ᵥ p.2 = 0 := by
    have hsum := hiso (p + q) (W.add_mem hp hq)
    have hp0 := hiso p hp
    have hq0 := hiso q hq
    simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add] at hsum
    rw [hp0, hq0] at hsum
    simpa [add_comm] using hsum
  -- Compute `(e p) ⬝ᵥ ((hyperbolicSwapMat K r) *ᵥ (e q)) = p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1`.
  have hdot : (e p) ⬝ᵥ ((hyperbolicSwapMat K r).mulVec (e q)) = p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 := by
    have hmv : ∀ k : Fin (2 * r),
        ((hyperbolicSwapMat K r).mulVec (e q)) k =
          if hk : k.val < r then q.2 ⟨k.val, hk⟩ else q.1 ⟨k.val - r, by omega⟩ := by
      intro k
      simp only [Matrix.mulVec, dotProduct]
      by_cases hk : k.val < r
      · let mate : Fin (2 * r) := ⟨k.val + r, by omega⟩
        rw [Finset.sum_eq_single mate]
        · have hmv_eq : mate.val = k.val + r := rfl
          have hnot : ¬ (k.val + r < r) := by omega
          simp only [hyperbolicSwapMat, Matrix.of_apply, e, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, hk, hmv_eq, hnot, ↓reduceDIte, and_self, true_or, ↓reduceIte, one_mul]
          exact congrArg q.2 (Fin.ext (Nat.add_sub_cancel k.val r))
        · intro l _ hl
          have hcond : ¬ ((k.val < r ∧ l.val = k.val + r) ∨ (r ≤ k.val ∧ l.val + r = k.val)) := by
            intro hc; apply hl; apply Fin.ext; dsimp [mate]; omega
          simp [hyperbolicSwapMat, hcond]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let mate : Fin (2 * r) := ⟨k.val - r, by omega⟩
        rw [Finset.sum_eq_single mate]
        · have hle : r ≤ k.val := by omega
          have hadd : mate.val + r = k.val := by dsimp [mate]; omega
          have hlt : mate.val < r := by dsimp [mate]; omega
          simp only [hyperbolicSwapMat, Matrix.of_apply, e, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, hk, hlt, hle, hadd, ↓reduceDIte, and_self, or_true, ↓reduceIte, one_mul]
          rfl
        · intro l _ hl
          have hcond : ¬ ((k.val < r ∧ l.val = k.val + r) ∨ (r ≤ k.val ∧ l.val + r = k.val)) := by
            intro hc; apply hl; apply Fin.ext; dsimp [mate]; omega
          simp [hyperbolicSwapMat, hcond]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp only [dotProduct]
    let eSplit : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
      { toFun := fun s => match s with
          | Sum.inl i => ⟨i.val, by omega⟩
          | Sum.inr i => ⟨i.val + r, by omega⟩
        invFun := fun k => if hk : k.val < r then Sum.inl ⟨k.val, hk⟩
          else Sum.inr ⟨k.val - r, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl i => simp [i.isLt]
          | inr i =>
              have hnot : ¬ (i.val + r < r) := by omega
              simp [hnot]
        right_inv := fun k => by
          by_cases hk : k.val < r
          · simp [hk]
          · ext; simp [hk]; omega }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmv]
      simp [eSplit, e, i.isLt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hmv]
      have hnot : ¬ (i.val + r < r) := by omega
      have hsub : i.val + r - r = i.val := by omega
      simp [eSplit, e, hnot, hsub]
  change (e p) ⬝ᵥ ((hyperbolicSwapMat K r).mulVec (e q)) = 0
  rw [hdot, dotProduct_comm p.2 q.1]
  exact hpol

/-! ## Section 2: `Theorem 11` (Exact Rectangular Affine Rank-Range Dimension, Arbitrary Char) -/

/-- **Upper Bound of `Theorem 11` (`m ≤ n`, Arbitrary Characteristic):**
If `S : AffMatSubspace K m n` (`m ≤ n`, `s ≤ r ≤ m`) satisfies `RankGe S s`, `RankLe S r`,
and `|K| ≥ r + 2`, then `S.dim ≤ r * n - s * (s + 1) / 2` (valid in `char(K) = 2` too!). -/
theorem theorem11_upper_bound_le {K : Type*} [Field K] {m n s r : Nat}
    (hmn : m ≤ n) (_hsr : s ≤ r) (hrm : r ≤ m) (hK : HasAtLeastCard K (r + 2))
    {S : AffMatSubspace K m n} (hge : RankGe S s) (hle : RankLe S r) :
    S.dim ≤ r * n - s * (s + 1) / 2 := by
  classical
  -- First reduce to `HasMaxRank S r'` with `r' ≤ r`; note `r' * n ≤ r * n`!
  obtain ⟨r', hmax⟩ := exists_hasMaxRank S
  obtain ⟨hle', G, hG_mem, hG_rank⟩ := hmax
  have hr'r : r' ≤ r := hG_rank ▸ hle G hG_mem
  have hr'm : r' ≤ m := hr'r.trans hrm
  have hr'n : r' ≤ n := hr'm.trans hmn
  have hKr' : HasAtLeastCard K (r' + 2) := hasAtLeastCard_mono hK (by omega)
  -- Normalize `G` to `stdRankBlock K m n r'`.
  obtain ⟨P, Q, hP, hQ, hPGQ⟩ := exists_equiv_stdRankBlock G
  rw [hG_rank] at hPGQ
  let S1 : AffMatSubspace K m n := (S.rebase G).mapLR hP hQ
  have hdim1 : S1.dim = S.dim := (S.rebase G).dim_mapLR hP hQ
  have hbase1 : S1.base = stdRankBlock K m n r' := hPGQ
  have hge1 : RankGe S1 s := by
    apply AffMatSubspace.rankGe_mapLR hP hQ
    intro M hM; exact hge M ((S.mem_rebase_iff hG_mem M).mp hM)
  have hle1 : RankLe S1 r' := by
    apply AffMatSubspace.rankLe_mapLR hP hQ
    intro M hM; exact hle' M ((S.mem_rebase_iff hG_mem M).mp hM)
  -- Step 1: `V ⊆ P`, i.e., every `X ∈ S1.dir` vanishes on `(i ≥ r', j ≥ r')`.
  have hV_sub_P : ∀ X ∈ S1.dir, ∀ (i : Fin m) (j : Fin n),
      r' ≤ i.val → r' ≤ j.val → X i j = 0 := by
    intro X hX i j hi hj
    let rowIdx : Fin (r' + 1) → Fin m := fun k =>
      Fin.cases i (fun k' => ⟨k'.val, lt_of_lt_of_le k'.isLt hr'm⟩) k
    let colIdx : Fin (r' + 1) → Fin n := fun k =>
      Fin.cases j (fun k' => ⟨k'.val, lt_of_lt_of_le k'.isLt hr'n⟩) k
    let A : Matrix (Fin r') (Fin r') K := Matrix.of fun a b =>
      X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr'n⟩
    let u : Fin r' → K := fun b => X i ⟨b.val, lt_of_lt_of_le b.isLt hr'n⟩
    let v : Fin r' → K := fun a => X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ j
    apply border_linear_corner_eq_zero hKr' (C₀ := (1 : Matrix (Fin r') (Fin r') K))
      (A := A) (u := u) (v := v) (by simp)
    intro t
    have hmem : S1.mem (S1.base + t • X) := S1.add_mem (S1.dir.smul_mem t hX)
    have hrank_le : (S1.base + t • X).rank ≤ r' := hle1 _ hmem
    have hsub : (S1.base + t • X).submatrix rowIdx colIdx =
        borderMat 0 0 0 1 + t • borderMat (X i j) u v A := by
      ext a b
      rw [hbase1]
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ b
        · have hnot : ¬ (i.val = j.val ∧ i.val < r') := fun h => by omega
          simp [rowIdx, colIdx, borderMat, stdRankBlock, hnot]
        · intro b'
          have hnot : ¬ (i.val = b'.val ∧ i.val < r') := fun h => by omega
          simp [rowIdx, colIdx, borderMat, stdRankBlock, hnot, u]
      · intro a'
        refine Fin.cases ?_ ?_ b
        · have hne : a'.val ≠ j.val := by omega
          simp [rowIdx, colIdx, borderMat, stdRankBlock, hne, v]
        · intro b'
          by_cases hab : a' = b'
          · subst hab; simp [rowIdx, colIdx, borderMat, stdRankBlock, a'.isLt, A]
          · have hne : a'.val ≠ b'.val := fun h => hab (Fin.ext h)
            simp [rowIdx, colIdx, borderMat, stdRankBlock, hne, Matrix.one_apply_ne hab, A]
    rw [← hsub]
    by_contra hdet
    have hge_r1 := rank_ge_of_invertible_submatrix rowIdx colIdx hdet
    omega
  -- Step 2: For every `X ∈ S1.dir` and every `i ∈ [r', m)`, `j ∈ [r', m)`, `X_row_i ⬝ᵥ X_col_j = 0`.
  have hV_iso : ∀ X ∈ S1.dir, ∀ (i : Fin (m - r')) (j : Fin (m - r')),
      (fun a : Fin r' => X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨r' + j.val, by omega⟩) ⬝ᵥ
      (fun a : Fin r' => X ⟨r' + i.val, by omega⟩ ⟨a.val, lt_of_lt_of_le a.isLt hr'n⟩) = 0 := by
    intro X hX i j
    let rowIdx : Fin (r' + 1) → Fin m := fun k =>
      Fin.cases ⟨r' + i.val, by omega⟩ (fun k' => ⟨k'.val, lt_of_lt_of_le k'.isLt hr'm⟩) k
    let colIdx : Fin (r' + 1) → Fin n := fun k =>
      Fin.cases ⟨r' + j.val, by omega⟩ (fun k' => ⟨k'.val, lt_of_lt_of_le k'.isLt hr'n⟩) k
    let A : Matrix (Fin r') (Fin r') K := Matrix.of fun a b =>
      X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr'n⟩
    let u : Fin r' → K := fun b =>
      X ⟨r' + i.val, by omega⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr'n⟩
    let v : Fin r' → K := fun a =>
      X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨r' + j.val, by omega⟩
    have hcorner : X ⟨r' + i.val, by omega⟩ ⟨r' + j.val, by omega⟩ = 0 :=
      hV_sub_P X hX ⟨r' + i.val, by omega⟩ ⟨r' + j.val, by omega⟩
        (Nat.le_add_right r' i.val) (Nat.le_add_right r' j.val)
    have hq := border_linear_quadratic_eq_zero hKr' (C₀ := (1 : Matrix (Fin r') (Fin r') K))
      (A := A) (u := u) (v := v) (fun t => by
        have hmem : S1.mem (S1.base + t • X) := S1.add_mem (S1.dir.smul_mem t hX)
        have hrank_le : (S1.base + t • X).rank ≤ r' := hle1 _ hmem
        have hsub : (S1.base + t • X).submatrix rowIdx colIdx =
            borderMat 0 0 0 1 + t • borderMat 0 u v A := by
          ext a b
          rw [hbase1]
          refine Fin.cases ?_ ?_ a
          · refine Fin.cases ?_ ?_ b
            · simp [rowIdx, colIdx, borderMat, stdRankBlock, hcorner]
            · intro b'
              simp [rowIdx, colIdx, borderMat, stdRankBlock, u]
          · intro a'
            refine Fin.cases ?_ ?_ b
            · have hne : a'.val ≠ r' + j.val := by omega
              simp [rowIdx, colIdx, borderMat, stdRankBlock, hne, v]
            · intro b'
              by_cases hab : a' = b'
              · subst hab; simp [rowIdx, colIdx, borderMat, stdRankBlock, a'.isLt, A]
              · have hne : a'.val ≠ b'.val := fun h => hab (Fin.ext h)
                simp [rowIdx, colIdx, borderMat, stdRankBlock, hne, Matrix.one_apply_ne hab, A]
        rw [← hsub]
        by_contra hdet
        have hge_r1 := rank_ge_of_invertible_submatrix rowIdx colIdx hdet
        omega)
    rw [Matrix.adjugate_one, Matrix.one_mulVec, dotProduct_comm] at hq
    exact hq
  -- Step 3: Project `S1.dir` onto the off-block coordinates `π(X) = (B, C, X_tail)`.
  let π : Matrix (Fin m) (Fin n) K →ₗ[K]
      ((Fin (m - r') → (Fin r' → K) × (Fin r' → K)) × (Fin (n - m) → (Fin r' → K))) :=
    { toFun := fun X =>
        (fun k =>
            (fun a => X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨r' + k.val, by omega⟩,
             fun a => X ⟨r' + k.val, by omega⟩ ⟨a.val, lt_of_lt_of_le a.isLt hr'n⟩),
         fun l a => X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨m + l.val, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Bound `dim (S1.dir.map π) ≤ (m - r') * r' + (n - m) * r' = (n - r') * r'`.
  let V1 : Submodule K (Fin (m - r') → (Fin r' → K) × (Fin r' → K)) :=
    (S1.dir.map π).map (LinearMap.fst K _ _)
  let V2 : Submodule K (Fin (n - m) → (Fin r' → K)) :=
    (S1.dir.map π).map (LinearMap.snd K _ _)
  have hV1_le : Module.finrank K V1 ≤ (m - r') * r' := by
    calc Module.finrank K V1
        ≤ ∑ k : Fin (m - r'), Module.finrank K (V1.map (LinearMap.proj k)) :=
          finrank_le_sum_proj V1
      _ ≤ ∑ _k : Fin (m - r'), r' := by
          refine Finset.sum_le_sum fun k _ => ?_
          apply finrank_le_of_dotProduct_isotropic
          rintro _ ⟨_, ⟨_, ⟨X, hX, rfl⟩, rfl⟩, rfl⟩
          exact hV_iso X hX k k
      _ = (m - r') * r' := by simp
  have hV2_le : Module.finrank K V2 ≤ (n - m) * r' := by
    have h1 := Submodule.finrank_le V2
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at h1
    exact h1
  have hπ_le : Module.finrank K (S1.dir.map π) ≤ (n - r') * r' := by
    let p1 := LinearMap.fst K (Fin (m - r') → (Fin r' → K) × (Fin r' → K))
      (Fin (n - m) → (Fin r' → K))
    let p2 := LinearMap.snd K (Fin (m - r') → (Fin r' → K) × (Fin r' → K))
      (Fin (n - m) → (Fin r' → K))
    let Kπ : Submodule K _ := (S1.dir.map π) ⊓ LinearMap.ker p1
    have hnr : Module.finrank K V1 + Module.finrank K Kπ = Module.finrank K (S1.dir.map π) := by
      have h := LinearMap.finrank_range_add_finrank_ker (p1.comp (S1.dir.map π).subtype)
      have hr : LinearMap.range (p1.comp (S1.dir.map π).subtype) = V1 := by
        ext x; simp [V1, p1, LinearMap.mem_range, Submodule.mem_map]
      have hk : Module.finrank K (LinearMap.ker (p1.comp (S1.dir.map π).subtype)) =
          Module.finrank K Kπ := by
        let ek : LinearMap.ker (p1.comp (S1.dir.map π).subtype) ≃ₗ[K] Kπ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq ek
      rw [hr, hk] at h
      exact h
    have hKπ_inj : Function.Injective (p2.comp Kπ.subtype) := by
      intro ⟨⟨a1, b1⟩, _, h1⟩ ⟨⟨a2, b2⟩, _, h2⟩ hEq
      have ha1 : a1 = 0 := h1
      have ha2 : a2 = 0 := h2
      apply Subtype.ext
      exact Prod.ext (ha1.trans ha2.symm) hEq
    have hKπ_le : Module.finrank K Kπ ≤ Module.finrank K V2 := by
      have h := LinearMap.finrank_range_add_finrank_ker (p2.comp Kπ.subtype)
      rw [LinearMap.ker_eq_bot.mpr hKπ_inj, finrank_bot, add_zero] at h
      have hsub : LinearMap.range (p2.comp Kπ.subtype) ≤ V2 := by
        rintro _ ⟨⟨x, hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [← h]
      exact Submodule.finrank_mono hsub
    have hadd : (m - r') * r' + (n - m) * r' = (n - r') * r' := by
      rw [← Nat.add_mul]
      congr 1; omega
    omega
  -- Step 4: Bound `ker(π|_{S1.dir}) = S1.dir ∩ W_tl` via inline `Theorem 9`!
  let W_ker : Submodule K (Matrix (Fin m) (Fin n) K) := S1.dir ⊓ LinearMap.ker π
  have hnr_S1 : Module.finrank K (S1.dir.map π) + Module.finrank K W_ker = S1.dim := by
    have h := LinearMap.finrank_range_add_finrank_ker (π.comp S1.dir.subtype)
    have hr : LinearMap.range (π.comp S1.dir.subtype) = S1.dir.map π := by
      ext x; simp [LinearMap.mem_range, Submodule.mem_map]
    have hk : Module.finrank K (LinearMap.ker (π.comp S1.dir.subtype)) = Module.finrank K W_ker := by
      let ek : LinearMap.ker (π.comp S1.dir.subtype) ≃ₗ[K] W_ker :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq ek
    rw [hr, hk] at h
    exact h
  let ι := topLeftEmbed K (m := m) (n := n) (t := r')
  have hι_inj : Function.Injective ι := topLeftEmbed_injective hr'm hr'n
  let U : Submodule K (Matrix (Fin r') (Fin r') K) := W_ker.comap ι
  have hWker_eq : W_ker = U.map ι := by
    ext X
    constructor
    · intro ⟨hXdir, hXker⟩
      let A : Matrix (Fin r') (Fin r') K := Matrix.of fun a b =>
        X ⟨a.val, lt_of_lt_of_le a.isLt hr'm⟩ ⟨b.val, lt_of_lt_of_le b.isLt hr'n⟩
      have hιA : ι A = X := by
        ext i j
        by_cases hi : i.val < r'
        · by_cases hj : j.val < r'
          · simp [ι, topLeftEmbed, A, hi, hj]
          · simp only [ι, topLeftEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
              hi, hj, ↓reduceDIte]
            by_cases hjm : j.val < m
            · have h2 : X ⟨i.val, lt_of_lt_of_le hi hr'm⟩ ⟨r' + (j.val - r'), by omega⟩ = 0 :=
                congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst hXker)
                  ⟨j.val - r', by omega⟩)) ⟨i.val, hi⟩
              have hEqi : (⟨i.val, lt_of_lt_of_le hi hr'm⟩ : Fin m) = i := Fin.ext rfl
              have hEqj : (⟨r' + (j.val - r'), by omega⟩ : Fin n) = j :=
                Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj))
              rw [hEqi, hEqj] at h2
              exact h2.symm
            · have h2 : X ⟨i.val, lt_of_lt_of_le hi hr'm⟩ ⟨m + (j.val - m), by omega⟩ = 0 :=
                congrFun (congrFun (congrArg Prod.snd hXker) ⟨j.val - m, by omega⟩) ⟨i.val, hi⟩
              have hEqi : (⟨i.val, lt_of_lt_of_le hi hr'm⟩ : Fin m) = i := Fin.ext rfl
              have hEqj : (⟨m + (j.val - m), by omega⟩ : Fin n) = j :=
                Fin.ext (Nat.add_sub_of_le (le_of_not_gt hjm))
              rw [hEqi, hEqj] at h2
              exact h2.symm
        · simp only [ι, topLeftEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
            hi, ↓reduceDIte]
          by_cases hj : j.val < r'
          · have h2 : X ⟨r' + (i.val - r'), by omega⟩ ⟨j.val, lt_of_lt_of_le hj hr'n⟩ = 0 :=
              congrFun (congrArg Prod.snd (congrFun (congrArg Prod.fst hXker)
                ⟨i.val - r', by omega⟩)) ⟨j.val, hj⟩
            have hEqi : (⟨r' + (i.val - r'), by omega⟩ : Fin m) = i :=
              Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
            have hEqj : (⟨j.val, lt_of_lt_of_le hj hr'n⟩ : Fin n) = j := Fin.ext rfl
            rw [hEqi, hEqj] at h2
            exact h2.symm
          · exact (hV_sub_P X hXdir i j (by omega) (by omega)).symm
      refine ⟨A, ?_, hιA⟩
      change ι A ∈ W_ker
      rw [hιA]
      exact ⟨hXdir, hXker⟩
    · rintro ⟨A, hA, rfl⟩; exact hA
  have hWker_dim : Module.finrank K W_ker = Module.finrank K U := by
    rw [hWker_eq]; exact finrank_map_of_injective ι hι_inj U
  let SU : AffMatSubspace K r' r' := ⟨1, U⟩
  have hSU_ge : RankGe SU s := by
    intro M hM
    let A := M - 1
    have hA : A ∈ U := hM
    have hmem : S1.mem (S1.base + ι A) := S1.add_mem hA.1
    have hEq : S1.base + ι A = ι M := by
      ext i j
      rw [hbase1]
      by_cases hi : i.val < r' <;> by_cases hj : j.val < r'
      · by_cases hij : i.val = j.val
        · have hfeq : (⟨i.val, hi⟩ : Fin r') = ⟨j.val, hj⟩ := Fin.ext hij
          simp only [Matrix.add_apply, stdRankBlock, Matrix.of_apply, ι, topLeftEmbed,
            LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte, hij, and_self, ↓reduceIte,
            A, Matrix.sub_apply]
          rw [hfeq, Matrix.one_apply_eq]; ring
        · have hfne : (⟨i.val, hi⟩ : Fin r') ≠ ⟨j.val, hj⟩ := fun h => hij (congrArg Fin.val h)
          simp only [Matrix.add_apply, stdRankBlock, Matrix.of_apply, ι, topLeftEmbed,
            LinearMap.coe_mk, AddHom.coe_mk, hi, hj, ↓reduceDIte, hij, false_and, ↓reduceIte,
            A, Matrix.sub_apply, Matrix.one_apply_ne hfne]
          ring
      · have hne : i.val ≠ j.val := fun h => hj (h ▸ hi)
        simp [stdRankBlock, ι, topLeftEmbed, hi, hj, hne]
      · simp [stdRankBlock, ι, topLeftEmbed, hi]
      · simp [stdRankBlock, ι, topLeftEmbed, hi]
    have hge_ι := hge1 _ hmem
    rw [hEq] at hge_ι
    exact hge_ι.trans (rank_topLeftEmbed_le M)
  have hSU_le : RankLe SU r' := fun M _ => Matrix.rank_le_width M
  have hU_dim : Module.finrank K U ≤ r' * r' - s * (s + 1) / 2 :=
    theorem9_of_rank_range hSU_ge hSU_le (hasAtLeastCard_mono hKr' (by omega))
  -- Combine `dim(S1) = dim(π(S1)) + dim(W_ker) ≤ (n - r') * r' + (r'^2 - C(s+1, 2)) = r' * n - C(s+1, 2)`.
  have hsr' : s ≤ r' := hG_rank ▸ hge G hG_mem
  have htri_le : s * (s + 1) / 2 ≤ r' * r' := by
    have h1 : s * (s + 1) / 2 ≤ r' * (r' + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hsr' (Nat.add_le_add_right hsr' 1))
    have h2 : r' * (r' + 1) ≤ 2 * (r' * r') := by
      cases r' with
      | zero => simp
      | succ q => nlinarith
    omega
  have hmul_add : (n - r') * r' + r' * r' = r' * n := by
    have h1 : (n - r') * r' + r' * r' = (n - r' + r') * r' := (Nat.add_mul _ _ _).symm
    rw [h1, Nat.sub_add_cancel hr'n, mul_comm]
  have hr'n_le : r' * n ≤ r * n := Nat.mul_le_mul_right n hr'r
  omega

/-- **Upper Bound of `Theorem 11` (General `(m, n)`, Arbitrary Characteristic):**
For every field `K` with `|K| ≥ r + 2` (including `char(K) = 2`), `s ≤ r ≤ min m n`, and any
`S : AffMatSubspace K m n` with `RankGe S s` and `RankLe S r`:
`S.dim ≤ r * max m n - s * (s + 1) / 2`. -/
theorem theorem11_upper_bound {K : Type*} [Field K] {m n s r : Nat}
    (hsr : s ≤ r) (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 2))
    {S : AffMatSubspace K m n} (hge : RankGe S s) (hle : RankLe S r) :
    S.dim ≤ r * max m n - s * (s + 1) / 2 := by
  by_cases hmn : m ≤ n
  · rw [max_eq_right hmn]
    exact theorem11_upper_bound_le hmn hsr hrm hK hge hle
  · have hnm : n ≤ m := le_of_not_ge hmn
    rw [max_eq_left hnm, ← S.dim_transpose]
    refine theorem11_upper_bound_le hnm hsr hrn hK ?_ ?_
    · intro M hM
      rw [← Matrix.rank_transpose]
      exact hge Mᵀ ((S.mem_transpose_iff M).mp hM)
    · intro M hM
      rw [← Matrix.rank_transpose]
      exact hle Mᵀ ((S.mem_transpose_iff M).mp hM)

/-- **Sharp Attaining Construction for `Theorem 11` (`m ≤ n`, Every Field `K`):**
For any field `K` and `s ≤ r ≤ m ≤ n`, constructs an explicit affine subspace `S` with
`InAffRankRange S s r` and `S.dim = r * n - s * (s + 1) / 2`. -/
theorem theorem11_attaining_subspace_le (K : Type*) [Field K] {m n s r : Nat}
    (hmn : m ≤ n) (hsr : s ≤ r) (hrm : r ≤ m) :
    ∃ S : AffMatSubspace K m n,
      InAffRankRange S s r ∧ S.dim = r * n - s * (s + 1) / 2 := by
  classical
  let dirSub : Submodule K (Matrix (Fin m) (Fin n) K) :=
    { carrier := { C | (∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, C i j = 0) ∧
        (∀ i : Fin m, i.val < s → ∀ j : Fin n, j.val ≤ i.val → C i j = 0) }
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := fun hA hB => ⟨fun i hi j => by simp [hA.1 i hi j, hB.1 i hi j],
        fun i hi j hj => by simp [hA.2 i hi j hj, hB.2 i hi j hj]⟩
      smul_mem' := fun c _ hA => ⟨fun i hi j => by simp [hA.1 i hi j],
        fun i hi j hj => by simp [hA.2 i hi j hj]⟩ }
  let S : AffMatSubspace K m n := ⟨stdRankBlock K m n s, dirSub⟩
  have hsn : s ≤ n := (hsr.trans hrm).trans hmn
  have hrn : r ≤ n := hrm.trans hmn
  refine ⟨S, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · -- Lower rank bound `≥ s`: top-left `s × s` block is unit upper-triangular!
    intro M hM
    let X := M - stdRankBlock K m n s
    have hX : X ∈ dirSub := hM
    have hEq : M = stdRankBlock K m n s + X := by simp [X]
    rw [hEq]
    apply rank_ge_of_invertible_submatrix
      (fun i : Fin s => ⟨i.val, lt_of_lt_of_le i.isLt (hsr.trans hrm)⟩)
      (fun j : Fin s => ⟨j.val, lt_of_lt_of_le j.isLt hsn⟩)
    let subM := (stdRankBlock K m n s + X).submatrix
      (fun i : Fin s => ⟨i.val, lt_of_lt_of_le i.isLt (hsr.trans hrm)⟩)
      (fun j : Fin s => ⟨j.val, lt_of_lt_of_le j.isLt hsn⟩)
    have hut : subM.IsUpperTriangular := by
      intro i j hij
      have hne : i.val ≠ j.val := ne_of_gt hij
      have hX0 : X ⟨i.val, lt_of_lt_of_le i.isLt (hsr.trans hrm)⟩
          ⟨j.val, lt_of_lt_of_le j.isLt hsn⟩ = 0 :=
        hX.2 _ i.isLt _ (le_of_lt hij)
      simp [subM, stdRankBlock, hne, hX0]
    rw [Matrix.det_of_isUpperTriangular hut]
    have hprod : ∏ i : Fin s, subM i i = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hX0 : X ⟨i.val, lt_of_lt_of_le i.isLt (hsr.trans hrm)⟩
          ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩ = 0 :=
        hX.2 _ i.isLt _ le_rfl
      simp [subM, stdRankBlock, i.isLt, hX0]
    rw [hprod]
    exact one_ne_zero
  · -- Attain `minRank = s` at `stdRankBlock K m n s`.
    exact ⟨stdRankBlock K m n s, S.base_mem, rank_stdRankBlock (hsr.trans hrm) hsn⟩
  · -- Upper rank bound `≤ r`: rows `≥ r` are identically zero!
    intro M hM
    let X := M - stdRankBlock K m n s
    have hX : X ∈ dirSub := hM
    have hEq : M = stdRankBlock K m n s + X := by simp [X]
    let f : Fin r → (Fin m → K) := fun k =>
      Pi.single (⟨k.val, lt_of_lt_of_le k.isLt hrm⟩ : Fin m) (1 : K)
    let T : Submodule K (Fin m → K) := Submodule.span K (Set.range f)
    have hle_T : LinearMap.range M.mulVecLin ≤ T := by
      rintro y ⟨x, rfl⟩
      have hsum : M.mulVec x =
          ∑ k : Fin r, (M.mulVec x ⟨k.val, lt_of_lt_of_le k.isLt hrm⟩) • f k := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
        by_cases hi : i.val < r
        · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin r)]
          · simp
          · intro k _ hk
            have hne : (⟨k.val, lt_of_lt_of_le k.isLt hrm⟩ : Fin m) ≠ i := by
              intro h; apply hk; exact Fin.ext (by simpa using congrArg Fin.val h)
            simp [Pi.single_eq_of_ne' hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · rw [hEq]
            simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            have h1 : stdRankBlock K m n s i j = 0 := by
              have hnot : ¬ (i.val = j.val ∧ i.val < s) := fun h => by omega
              simp [stdRankBlock, hnot]
            have h2 : X i j = 0 := hX.1 i (by omega) j
            simp [h1, h2]
          · intro k _
            have hne : (⟨k.val, lt_of_lt_of_le k.isLt hrm⟩ : Fin m) ≠ i := by
              intro h; exact hi (h ▸ k.isLt)
            simp [Pi.single_eq_of_ne' hne]
      rw [Matrix.mulVecLin_apply, hsum]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    calc M.rank ≤ Module.finrank K T := Submodule.finrank_mono hle_T
      _ ≤ Fintype.card (Fin r) := finrank_span_range_le_card f
      _ = r := Fintype.card_fin r
  · -- Attain `maxRank = r` at `stdRankBlock K m n r ∈ S`.
    refine ⟨stdRankBlock K m n r, ?_, rank_stdRankBlock hrm hrn⟩
    refine ⟨fun i hi j => ?_, fun i hi j hj => ?_⟩
    · have h1 : ¬ (i.val = j.val ∧ i.val < r) := fun h => by omega
      have h2 : ¬ (i.val = j.val ∧ i.val < s) := fun h => by omega
      simp [S, stdRankBlock, h1, h2]
    · by_cases hij : i.val = j.val
      · have hir : i.val < r := lt_of_lt_of_le hi hsr
        have hjr : j.val < r := hij ▸ hir
        have hjs : j.val < s := hij ▸ hi
        simp [S, stdRankBlock, hij, hjr, hjs]
      · simp [S, stdRankBlock, hij]
  · -- Exact dimension via bijection with the free coordinate set `Free`.
    let Free : Finset (Fin m × Fin n) :=
      Finset.univ.filter fun p => p.1.val < r ∧ (p.1.val < s → p.1.val < p.2.val)
    let Idx := { p : Fin m × Fin n // p ∈ Free }
    let e : dirSub ≃ₗ[K] (Idx → K) :=
      { toFun := fun C p => C.1 p.1.1 p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨Matrix.of fun i j => if h : (i, j) ∈ Free then f ⟨(i, j), h⟩ else 0,
           ⟨fun i hi j => by
              have hnot : (i, j) ∉ Free := by simp [Free]; omega
              simp [hnot],
            fun i hi j hj => by
              have hnot : (i, j) ∉ Free := by
                simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and]
                rintro ⟨_, hlt⟩
                have := hlt hi; omega
              simp [hnot]⟩⟩
        left_inv := fun ⟨C, hC⟩ => by
          apply Subtype.ext; ext i j
          by_cases h : (i, j) ∈ Free
          · simp [h]
          · simp only [h, ↓reduceDIte, Matrix.of_apply]
            by_cases hir : i.val < r
            · have his : i.val < s ∧ j.val ≤ i.val := by
                simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at h
                push Not at h
                obtain ⟨his, hle⟩ := h hir
                exact ⟨his, hle⟩
              exact (hC.2 i his.1 j his.2).symm
            · exact (hC.1 i (by omega) j).symm
        right_inv := fun f => by
          funext ⟨⟨i, j⟩, h⟩; simp [h] }
    change Module.finrank K dirSub = _
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]
    -- Count `Free = TopR \ TriS`.
    let TopR : Finset (Fin m × Fin n) := Finset.univ.filter fun p => p.1.val < r
    let TriS : Finset (Fin m × Fin n) := Finset.univ.filter fun p => p.1.val < s ∧ p.2.val ≤ p.1.val
    have hFree_eq : Free = TopR \ TriS := by
      ext ⟨i, j⟩
      simp only [Free, TopR, TriS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨hir, hlt⟩
        refine ⟨hir, ?_⟩
        rintro ⟨his, hle⟩; have := hlt his; omega
      · rintro ⟨hir, hnot⟩
        refine ⟨hir, fun his => ?_⟩
        by_contra hle; exact hnot ⟨his, by omega⟩
    have hsub : TriS ⊆ TopR := by
      intro ⟨i, j⟩ h
      simp only [TriS, TopR, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      omega
    have hTopR_card : TopR.card = r * n := by
      let g : Fin r × Fin n → Fin m × Fin n := fun p =>
        (⟨p.1.val, lt_of_lt_of_le p.1.isLt hrm⟩, p.2)
      have hc : (Finset.univ : Finset (Fin r × Fin n)).card = TopR.card := by
        refine Finset.card_nbij g ?_ ?_ ?_
        · intro p _; simp [g, TopR, p.1.isLt]
        · intro a _ b _ h
          have h1 : a.1.val = b.1.val := congrArg (fun x : Fin m × Fin n => x.1.val) h
          have h2 : a.2 = b.2 := congrArg (fun x : Fin m × Fin n => x.2) h
          exact Prod.ext (Fin.ext h1) h2
        · intro ⟨i, j⟩ h
          have hi : i.val < r := (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
          exact ⟨(⟨i.val, hi⟩, j), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      rw [← hc]; simp
    have hTriS_card : TriS.card = s * (s + 1) / 2 := by
      have hbi : TriS = (Finset.univ : Finset (Fin s)).biUnion (fun i =>
          (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image fun j =>
            (⟨i.val, lt_of_lt_of_le i.isLt (hsr.trans hrm)⟩, j)) := by
        ext ⟨i, j⟩
        simp only [TriS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · rintro ⟨his, hle⟩
          exact ⟨⟨i.val, his⟩, j, hle, rfl⟩
        · rintro ⟨i', j', hle, hEq⟩
          have h1 : i'.val = i.val := congrArg (fun x : Fin m × Fin n => x.1.val) hEq
          have h2 : j' = j := congrArg Prod.snd hEq
          subst h2; exact ⟨h1 ▸ i'.isLt, h1 ▸ hle⟩
      rw [hbi, Finset.card_biUnion]
      · have hsum : ∑ i : Fin s, ((Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image
            fun j => ((⟨i.val, lt_of_lt_of_le i.isLt (hsr.trans hrm)⟩ : Fin m), j)).card =
            ∑ i : Fin s, (i.val + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          have him : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image Fin.val =
              Finset.range (i.val + 1) := by
            ext k
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro hk
              have hi_lt : i.val < s := i.isLt
              exact ⟨⟨k, by omega⟩, Nat.le_of_lt_succ hk, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
        rw [hsum]
        have hrange : ∑ i : Fin s, (i.val + 1) = ∑ k ∈ Finset.range s, (k + 1) :=
          Fin.sum_univ_eq_sum_range (fun k => k + 1) s
        rw [hrange, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
        have he1 : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
        have he2 : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
          Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_pred_self (s + 1)).two_dvd)
        have hmul : s * (s - 1) + 2 * s = s * (s + 1) := by
          cases s with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; ring
        omega
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
        apply hne; apply Fin.ext
        exact (congrArg (fun x : Fin m × Fin n => x.1.val) hEq).symm
    have hcard_eq : (Finset.univ.filter fun x : Fin m × Fin n => x ∈ Free).card = Free.card := by
      congr 1; ext x; simp
    rw [hcard_eq, hFree_eq, Finset.card_sdiff_of_subset hsub, hTopR_card, hTriS_card]

/-- **Sharp Attaining Construction for `Theorem 11` (General `(m, n)`):**
For every field `K` and `s ≤ r ≤ min m n`, there exists `S ∈ 𝒜^K(m × n; s, r)` of exact
dimension `r * max m n - s * (s + 1) / 2`. -/
theorem theorem11_attaining_subspace (K : Type*) [Field K] {m n s r : Nat}
    (hsr : s ≤ r) (hrm : r ≤ m) (hrn : r ≤ n) :
    ∃ S : AffMatSubspace K m n,
      InAffRankRange S s r ∧ S.dim = r * max m n - s * (s + 1) / 2 := by
  by_cases hmn : m ≤ n
  · rw [max_eq_right hmn]
    exact theorem11_attaining_subspace_le K hmn hsr hrm
  · have hnm : n ≤ m := le_of_not_ge hmn
    rw [max_eq_left hnm]
    obtain ⟨S, hrange, hdim⟩ := theorem11_attaining_subspace_le K hnm hsr hrn
    exact ⟨S.transpose, S.inAffRankRange_transpose hrange, by rw [S.dim_transpose, hdim]⟩

/-- **Rubei's `Theorem 11` (`a^K(m × n; s, r) = r max(m, n) - C(s+1, 2)`, Arbitrary Char):**
Unifies both sharp upper bound and attaining construction over ANY field `K` with `|K| ≥ r + 2`
(including characteristic `2`). -/
theorem theorem11_exact_affRankRange (K : Type*) [Field K] {m n s r : Nat}
    (hsr : s ≤ r) (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 2)) :
    (∀ S : AffMatSubspace K m n, RankGe S s → RankLe S r →
        S.dim ≤ r * max m n - s * (s + 1) / 2) ∧
    (∃ S : AffMatSubspace K m n,
        InAffRankRange S s r ∧ S.dim = r * max m n - s * (s + 1) / 2) :=
  ⟨fun _ hge hle => theorem11_upper_bound hsr hrm hrn hK hge hle,
   theorem11_attaining_subspace K hsr hrm hrn⟩

/-- Flanders / de Seguins Pazzis upper-rank specialization (`s = 0` of `Theorem 11`):
for `|K| ≥ r + 2` (arbitrary char), every affine subspace with `RankLe S r` has
`S.dim ≤ r * max m n`. -/
theorem theorem11_flanders_upper_rank {K : Type*} [Field K] {m n r : Nat}
    (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 2))
    {S : AffMatSubspace K m n} (hle : RankLe S r) :
    S.dim ≤ r * max m n := by
  simpa using theorem11_upper_bound (Nat.zero_le r) hrm hrn hK (fun _ _ => Nat.zero_le _) hle

/-- Constant-rank specialization (`s = r` of `Theorem 11`, generalizing Rubei's `Theorem 7` from
`ℝ` to arbitrary fields `|K| ≥ r + 2` including `char = 2`):
`a^K(m × n; r) = r * max m n - r * (r + 1) / 2`. -/
theorem theorem11_const_rank_exact (K : Type*) [Field K] {m n r : Nat}
    (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 2)) :
    (∀ S : AffMatSubspace K m n, (∀ M, S.mem M → M.rank = r) →
        S.dim ≤ r * max m n - r * (r + 1) / 2) ∧
    (∃ S : AffMatSubspace K m n,
        (∀ M, S.mem M → M.rank = r) ∧ S.dim = r * max m n - r * (r + 1) / 2) := by
  refine ⟨fun S hconst => theorem11_upper_bound le_rfl hrm hrn hK
      (fun M hM => (hconst M hM).ge) (fun M hM => (hconst M hM).le), ?_⟩
  obtain ⟨S, ⟨⟨hge, _⟩, ⟨hle, _⟩⟩, hdim⟩ := theorem11_attaining_subspace K le_rfl hrm hrn
  exact ⟨S, fun M hM => le_antisymm (hle M hM) (hge M hM), hdim⟩

/-- Concrete four-element characteristic-`2` field `GF(4) = 𝔽₂[ω]/(ω² + ω + 1)`, verifying
directly that `Theorem 11` applies in `char(K) = 2` at `|K| = 4 = r + 2` (`r = 2`). -/
inductive GF4 : Type
  | zero : GF4
  | one : GF4
  | omega : GF4
  | omega2 : GF4
  deriving DecidableEq

/-- Addition table on `GF4` (XOR in characteristic `2`). -/
def GF4.add : GF4 → GF4 → GF4
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .zero
  | .omega, .omega => .zero
  | .omega2, .omega2 => .zero
  | .one, .omega => .omega2
  | .omega, .one => .omega2
  | .one, .omega2 => .omega
  | .omega2, .one => .omega
  | .omega, .omega2 => .one
  | .omega2, .omega => .one

/-- Multiplication table on `GF4` (`ω² = ω + 1`, `ω³ = 1`). -/
def GF4.mul : GF4 → GF4 → GF4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .omega, .omega => .omega2
  | .omega, .omega2 => .one
  | .omega2, .omega => .one
  | .omega2, .omega2 => .omega

/-- Multiplicative inverse on `GF4`. -/
def GF4.inv : GF4 → GF4
  | .zero => .zero
  | .one => .one
  | .omega => .omega2
  | .omega2 => .omega

/-- `Fintype` instance on `GF4` of cardinality `4`. -/
instance : Fintype GF4 where
  elems := {.zero, .one, .omega, .omega2}
  complete x := by cases x <;> decide

/-- `Zero` instance on `GF4`. -/
instance : Zero GF4 := ⟨.zero⟩

/-- `One` instance on `GF4`. -/
instance : One GF4 := ⟨.one⟩

/-- `Add` instance on `GF4`. -/
instance : Add GF4 := ⟨GF4.add⟩

/-- `Neg` instance on `GF4`. -/
instance : Neg GF4 := ⟨id⟩

/-- `Mul` instance on `GF4`. -/
instance : Mul GF4 := ⟨GF4.mul⟩

/-- `Inv` instance on `GF4`. -/
instance : Inv GF4 := ⟨GF4.inv⟩

/-- `Field` instance on `GF4` (characteristic `2`, cardinality `4`). -/
instance : Field GF4 where
  add := GF4.add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := GF4.zero
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := id
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul := GF4.mul
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := GF4.one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  inv := GF4.inv
  exists_pair_ne := ⟨.zero, .one, by decide⟩
  mul_inv_cancel a ha := by
    cases a
    · exact absurd rfl ha
    · rfl
    · rfl
    · rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Concrete characteristic-`2` verification of `Theorem 11` over `GF(4)` (`(2 : GF4) = 0`,
`|GF4| = 4 = r + 2` for `r = 2`): `a^{GF4}(m × n; s, 2) = 2 * max m n - C(s + 1, 2)`. -/
theorem theorem11_gf4_char2_exact {m n s : Nat} (hs : s ≤ 2) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (2 : GF4) = 0 ∧
    (∀ S : AffMatSubspace GF4 m n, RankGe S s → RankLe S 2 →
        S.dim ≤ 2 * max m n - s * (s + 1) / 2) ∧
    (∃ S : AffMatSubspace GF4 m n,
        InAffRankRange S s 2 ∧ S.dim = 2 * max m n - s * (s + 1) / 2) := by
  have hchar : (2 : GF4) = 0 := by rw [← one_add_one_eq_two]; rfl
  have hcard : HasAtLeastCard GF4 4 := hasAtLeastCard_of_fintype (by decide)
  exact ⟨hchar, theorem11_exact_affRankRange GF4 hs hm hn hcard⟩

/-! ## Section 3: `Remark 18` (`ZMod 3` Counterexample, `|K| ≥ r` Guard, and Unconditional Bound) -/

/-- **Rubei's `Remark 18` Sharpness Counterexample (`|K| = r + 1` over `ZMod 3`):**
For `K = ZMod 3`, `m = n = 3`, `s = r = 2` (`|K| = 3 = r + 1 < r + 2`), the `4`-dimensional
affine subspace `S = { [[a, b, c], [0, a + 1, d], [0, 0, a + 2]] }` has constant rank `2`
(`InAffRankRange S 2 2`), strictly exceeding `Theorem 11`'s bound `2 * 3 - 3 = 3`. -/
theorem remark18_zmod3_counterexample :
    ∃ S : AffMatSubspace (ZMod 3) 3 3,
      InAffRankRange S 2 2 ∧ S.dim = 4 ∧ 2 * max 3 3 - 2 * (2 + 1) / 2 < S.dim := by
  classical
  let baseM : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    !![0, 0, 0; 0, 1, 0; 0, 0, 2]
  let f : (Fin 4 → ZMod 3) →ₗ[ZMod 3] Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    { toFun := fun v => !![v 0, v 1, v 2; 0, v 0, v 3; 0, 0, v 0]
      map_add' := fun u v => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c v => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  have hfinj : Function.Injective f := by
    intro u v h
    ext k
    fin_cases k
    · exact congrFun (congrFun h 0) 0
    · exact congrFun (congrFun h 0) 1
    · exact congrFun (congrFun h 0) 2
    · exact congrFun (congrFun h 1) 2
  let S : AffMatSubspace (ZMod 3) 3 3 := ⟨baseM, LinearMap.range f⟩
  have hconst2 : ∀ M, S.mem M → M.rank = 2 := by
    intro M hM
    obtain ⟨v, hv⟩ := hM
    have hMeq : M = !![v 0, v 1, v 2; 0, v 0 + 1, v 3; 0, 0, v 0 + 2] := by
      have h1 : M = baseM + f v := by
        have hsub : f v = M - baseM := hv
        rw [hsub]; abel
      rw [h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [baseM, f, add_comm]
    rw [hMeq]
    let N : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
      !![v 0, v 1, v 2; 0, v 0 + 1, v 3; 0, 0, v 0 + 2]
    have h00 : N 0 0 = v 0 := rfl
    have h10 : N 1 0 = 0 := rfl
    have h11 : N 1 1 = v 0 + 1 := rfl
    have h20 : N 2 0 = 0 := rfl
    have h21 : N 2 1 = 0 := rfl
    have h22 : N 2 2 = v 0 + 2 := rfl
    have hdet0 : N.det = 0 := by
      rw [Matrix.det_fin_three, h00, h10, h11, h20, h21, h22]
      have hfac0 : ∀ a : ZMod 3, a * (a + 1) * (a + 2) = 0 := by decide
      have hfac := hfac0 (v 0)
      linear_combination hfac
    have hle2 : N.rank ≤ 2 := by
      by_contra hgt
      have h3 : N.rank = 3 := le_antisymm (Matrix.rank_le_width N) (by omega)
      have hker : LinearMap.ker N.mulVecLin = ⊥ := by
        have hnr := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hnr
        have hrange : Module.finrank (ZMod 3) (LinearMap.range N.mulVecLin) = 3 := h3
        exact Submodule.finrank_eq_zero.mp (by omega)
      obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hmem : w ∈ LinearMap.ker N.mulVecLin := hw0
      rw [hker, Submodule.mem_bot] at hmem
      exact hw_ne hmem
    have hge2 : 2 ≤ N.rank := by
      -- Case split on `v 0 ∈ {0, 1, 2}`: delete the single zero diagonal row/column!
      have ha : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases ha (v 0) with h0 | h1 | h2
      · apply rank_ge_of_invertible_submatrix ![1, 2] ![1, 2]
        rw [Matrix.det_fin_two]
        change N 1 1 * N 2 2 - N 1 2 * N 2 1 ≠ 0
        rw [h11, h22, h21, h0]
        simp only [mul_zero, sub_zero]
        decide
      · apply rank_ge_of_invertible_submatrix ![0, 1] ![0, 1]
        rw [Matrix.det_fin_two]
        change N 0 0 * N 1 1 - N 0 1 * N 1 0 ≠ 0
        rw [h00, h11, h10, h1]
        simp only [mul_zero, sub_zero]
        decide
      · apply rank_ge_of_invertible_submatrix ![0, 2] ![0, 2]
        rw [Matrix.det_fin_two]
        change N 0 0 * N 2 2 - N 0 2 * N 2 0 ≠ 0
        rw [h00, h22, h20, h2]
        simp only [mul_zero, sub_zero]
        decide
    exact le_antisymm hle2 hge2
  have hdim4 : S.dim = 4 := by
    have hnr := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.ker_eq_bot.mpr hfinj, finrank_bot, add_zero, Module.finrank_pi,
      Fintype.card_fin] at hnr
    exact hnr
  refine ⟨S, ⟨⟨fun M hM => (hconst2 M hM).ge, ⟨baseM, S.base_mem, hconst2 baseM S.base_mem⟩⟩,
    ⟨fun M hM => (hconst2 M hM).le, ⟨baseM, S.base_mem, hconst2 baseM S.base_mem⟩⟩⟩,
    hdim4, by omega⟩

/-- **`Remark 18(1)` Under the Explicit `|K| ≥ r` Guard:**
For any field `K` with `|K| ≥ r` and any `S : AffMatSubspace K m n` satisfying `RankGe S s`
and `RankLe S r`, `S.dim ≤ m * n - s * (s + 1) / 2`. -/
theorem remark18_part1_lower_rank_bound {K : Type*} [Field K] {m n s r : Nat}
    (hK : HasAtLeastCard K r) {S : AffMatSubspace K m n}
    (hge : RankGe S s) (hle : RankLe S r) :
    S.dim ≤ m * n - s * (s + 1) / 2 :=
  theorem9_of_rank_range hge hle hK

/-- **Why Inline `Theorem 9` / `Remark 18(1)` Requires `|K| ≥ r` (`GF(2)`, `t = 3` Witness):**
Over `ZMod 2` (`|K| = 2 < t = 3`), the degree-`(t - 2) = 1` adjugate polynomial
`p(s) = rX ⬝ᵥ ((1 + s • DY).adjugate *ᵥ cY) = 1 + s` vanishes on ALL of `ZMod 2 \ {0}`
(`s = 1`), yet `p(0) = rX ⬝ᵥ cY = 1 ≠ 0`. -/
theorem remark18_gf2_t3_poly_step_counterexample :
    ∃ (DY : Matrix (Fin 2) (Fin 2) (ZMod 2)) (rX cY : Fin 2 → ZMod 2),
      (∀ s : ZMod 2, s ≠ 0 → rX ⬝ᵥ ((1 + s • DY).adjugate.mulVec cY) = 0) ∧
      rX ⬝ᵥ cY ≠ 0 := by
  refine ⟨!![1, 0; 0, 0], ![0, 1], ![0, 1], ?_, ?_⟩
  · intro s hs
    have hs1 : s = 1 := by
      fin_cases s
      · exact absurd rfl hs
      · rfl
    subst hs1
    rw [one_smul]
    decide
  · decide

/-- **`Remark 18(2)` Unconditional Bound (Every Field `K`, Including `char = 2`):**
For EVERY field `K` (no cardinality or characteristic assumption), `m ≤ n`, `r ≤ m`, and every
affine subspace `S : AffMatSubspace K m n` with `HasMaxRank S r` (fixing the published
`W → U` complement typo), `S.dim ≤ m * n - (m - r) * r`. -/
theorem remark18_part2_unconditional_bound {K : Type*} [Field K] {m n r : Nat}
    (hmn : m ≤ n) (hrm : r ≤ m) {S : AffMatSubspace K m n} (hmax : HasMaxRank S r) :
    S.dim ≤ m * n - (m - r) * r := by
  classical
  obtain ⟨hle, G, hG_mem, hG_rank⟩ := hmax
  have hrn : r ≤ n := hrm.trans hmn
  obtain ⟨P, Q, hP, hQ, hPGQ⟩ := exists_equiv_stdRankBlock G
  rw [hG_rank] at hPGQ
  let S1 : AffMatSubspace K m n := (S.rebase G).mapLR hP hQ
  have hdim1 : S1.dim = S.dim := (S.rebase G).dim_mapLR hP hQ
  have hbase1 : S1.base = stdRankBlock K m n r := hPGQ
  have hle1 : RankLe S1 r := by
    apply AffMatSubspace.rankLe_mapLR hP hQ
    intro M hM; exact hle M ((S.mem_rebase_iff hG_mem M).mp hM)
  -- Define `U = { C | (i < r ∧ j < r → C i j = 0) ∧ (r ≤ i ∧ r ≤ j → C i j = 0) }`.
  let U : Submodule K (Matrix (Fin m) (Fin n) K) :=
    { carrier := { C | (∀ i : Fin m, i.val < r → ∀ j : Fin n, j.val < r → C i j = 0) ∧
        (∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, r ≤ j.val → C i j = 0) }
      zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := fun hA hB => ⟨fun i hi j hj => by simp [hA.1 i hi j hj, hB.1 i hi j hj],
        fun i hi j hj => by simp [hA.2 i hi j hj, hB.2 i hi j hj]⟩
      smul_mem' := fun c _ hA => ⟨fun i hi j hj => by simp [hA.1 i hi j hj],
        fun i hi j hj => by simp [hA.2 i hi j hj]⟩ }
  -- `U ≃ₗ[K] (Fin (m - r) → K^r × K^r) × (Fin (n - m) → K^r)` has `dim U = r(m - r) + r(n - r)`.
  let πU : Matrix (Fin m) (Fin n) K →ₗ[K]
      ((Fin (m - r) → (Fin r → K) × (Fin r → K)) × (Fin (n - m) → (Fin r → K))) :=
    { toFun := fun X =>
        (fun k =>
            (fun a => X ⟨a.val, lt_of_lt_of_le a.isLt hrm⟩ ⟨r + k.val, by omega⟩,
             fun a => X ⟨r + k.val, by omega⟩ ⟨a.val, lt_of_lt_of_le a.isLt hrn⟩),
         fun l a => X ⟨a.val, lt_of_lt_of_le a.isLt hrm⟩ ⟨m + l.val, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hU_dim : Module.finrank K U = (m - r) * r + (n - r) * r := by
    let eU : U ≃ₗ[K]
        ((Fin (m - r) → (Fin r → K) × (Fin r → K)) × (Fin (n - m) → (Fin r → K))) :=
      { toFun := fun X => πU X.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p =>
          ⟨Matrix.of fun i j =>
            if hi : i.val < r then
              if hj : j.val < r then 0
              else if hjm : j.val < m then (p.1 ⟨j.val - r, by omega⟩).1 ⟨i.val, hi⟩
              else p.2 ⟨j.val - m, by omega⟩ ⟨i.val, hi⟩
            else
              if hj : j.val < r then (p.1 ⟨i.val - r, by omega⟩).2 ⟨j.val, hj⟩
              else 0,
           ⟨fun i hi j hj => by simp [hi, hj], fun i hi j hj => by
              have hni : ¬ (i.val < r) := by omega
              have hnj : ¬ (j.val < r) := by omega
              simp [hni, hnj]⟩⟩
        left_inv := fun ⟨X, hX⟩ => by
          apply Subtype.ext; ext i j
          by_cases hi : i.val < r
          · by_cases hj : j.val < r
            · simp [hi, hj, hX.1 i hi j hj]
            · by_cases hjm : j.val < m
              · have hEqi : (⟨i.val, lt_of_lt_of_le hi hrm⟩ : Fin m) = i := Fin.ext rfl
                have hEqj : (⟨r + (j.val - r), by omega⟩ : Fin n) = j :=
                  Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj))
                change (if hi : i.val < r then
                  if hj : j.val < r then 0
                  else if hjm : j.val < m then
                    X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨r + (j.val - r), by omega⟩
                  else X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨m + (j.val - m), by omega⟩
                else if hj : j.val < r then
                  X ⟨r + (i.val - r), by omega⟩ ⟨j.val, lt_of_lt_of_le hj hrn⟩
                else 0) = X i j
                simp only [hi, hj, hjm, ↓reduceDIte]
                rw [hEqi, hEqj]
              · have hEqi : (⟨i.val, lt_of_lt_of_le hi hrm⟩ : Fin m) = i := Fin.ext rfl
                have hEqj : (⟨m + (j.val - m), by omega⟩ : Fin n) = j :=
                  Fin.ext (Nat.add_sub_of_le (le_of_not_gt hjm))
                change (if hi : i.val < r then
                  if hj : j.val < r then 0
                  else if hjm : j.val < m then
                    X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨r + (j.val - r), by omega⟩
                  else X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨m + (j.val - m), by omega⟩
                else if hj : j.val < r then
                  X ⟨r + (i.val - r), by omega⟩ ⟨j.val, lt_of_lt_of_le hj hrn⟩
                else 0) = X i j
                simp only [hi, hj, hjm, ↓reduceDIte]
                rw [hEqi, hEqj]
          · by_cases hj : j.val < r
            · have hEqi : (⟨r + (i.val - r), by omega⟩ : Fin m) = i :=
                Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
              have hEqj : (⟨j.val, lt_of_lt_of_le hj hrn⟩ : Fin n) = j := Fin.ext rfl
              change (if hi : i.val < r then
                if hj : j.val < r then 0
                else if hjm : j.val < m then
                  X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨r + (j.val - r), by omega⟩
                else X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨m + (j.val - m), by omega⟩
              else if hj : j.val < r then
                X ⟨r + (i.val - r), by omega⟩ ⟨j.val, lt_of_lt_of_le hj hrn⟩
              else 0) = X i j
              simp only [hi, hj, ↓reduceDIte]
              rw [hEqi, hEqj]
            · simp [hi, hj, hX.2 i (by omega) j (by omega)]
        right_inv := fun ⟨p1, p2⟩ => by
          ext k a
          · have hnot : ¬ (r + k.val < r) := by omega
            have hltm : r + k.val < m := by omega
            have hEqk : (⟨r + k.val - r, by omega⟩ : Fin (m - r)) = k :=
              Fin.ext (Nat.add_sub_cancel_left r k.val)
            have hEqa : (⟨a.val, a.isLt⟩ : Fin r) = a := Fin.ext rfl
            change (if hi : a.val < r then
              if hj : r + k.val < r then 0
              else if hjm : r + k.val < m then (p1 ⟨r + k.val - r, by omega⟩).1 ⟨a.val, hi⟩
              else p2 ⟨r + k.val - m, by omega⟩ ⟨a.val, hi⟩
            else if hj : r + k.val < r then (p1 ⟨a.val - r, by omega⟩).2 ⟨r + k.val, hj⟩
            else 0) = (p1 k).1 a
            simp only [a.isLt, hnot, hltm, ↓reduceDIte]
            rw [hEqk, hEqa]
          · have hnot : ¬ (r + k.val < r) := by omega
            have hEqk : (⟨r + k.val - r, by omega⟩ : Fin (m - r)) = k :=
              Fin.ext (Nat.add_sub_cancel_left r k.val)
            have hEqa : (⟨a.val, a.isLt⟩ : Fin r) = a := Fin.ext rfl
            change (if hi : r + k.val < r then
              if hj : a.val < r then 0
              else if hjm : a.val < m then (p1 ⟨a.val - r, by omega⟩).1 ⟨r + k.val, hi⟩
              else p2 ⟨a.val - m, by omega⟩ ⟨r + k.val, hi⟩
            else if hj : a.val < r then (p1 ⟨r + k.val - r, by omega⟩).2 ⟨a.val, hj⟩
            else 0) = (p1 k).2 a
            simp only [a.isLt, hnot, ↓reduceDIte]
            rw [hEqk, hEqa]
          · have hnot : ¬ (m + k.val < r) := by omega
            have hnotm : ¬ (m + k.val < m) := by omega
            have hEqk : (⟨m + k.val - m, by omega⟩ : Fin (n - m)) = k :=
              Fin.ext (Nat.add_sub_cancel_left m k.val)
            have hEqa : (⟨a.val, a.isLt⟩ : Fin r) = a := Fin.ext rfl
            change (if hi : a.val < r then
              if hj : m + k.val < r then 0
              else if hjm : m + k.val < m then (p1 ⟨m + k.val - r, by omega⟩).1 ⟨a.val, hi⟩
              else p2 ⟨m + k.val - m, by omega⟩ ⟨a.val, hi⟩
            else if hj : m + k.val < r then (p1 ⟨a.val - r, by omega⟩).2 ⟨m + k.val, hj⟩
            else 0) = p2 k a
            simp only [a.isLt, hnot, hnotm, ↓reduceDIte]
            rw [hEqk, hEqa] }
    rw [LinearEquiv.finrank_eq eU, Module.finrank_prod]
    simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hcalc : (m - r) * (r + r) + (n - m) * r = (m - r) * r + (n - r) * r := by
      have h1 : (m - r) + (n - m) = n - r := by omega
      calc (m - r) * (r + r) + (n - m) * r
          = (m - r) * r + ((m - r) + (n - m)) * r := by ring
        _ = (m - r) * r + (n - r) * r := by rw [h1]
    exact hcalc
  -- For every `X ∈ S1.dir ⊓ U`, NO polynomial argument needed: `det [0, uᵀ; v, I_r] = -u ⬝ᵥ v = 0`!
  have hVU_iso : ∀ X ∈ S1.dir ⊓ U, ∀ (k : Fin (m - r)),
      (fun a : Fin r => X ⟨a.val, lt_of_lt_of_le a.isLt hrm⟩ ⟨r + k.val, by omega⟩) ⬝ᵥ
      (fun a : Fin r => X ⟨r + k.val, by omega⟩ ⟨a.val, lt_of_lt_of_le a.isLt hrn⟩) = 0 := by
    intro X ⟨hXdir, hXU⟩ k
    let rowIdx : Fin (r + 1) → Fin m := fun t =>
      Fin.cases ⟨r + k.val, by omega⟩ (fun t' => ⟨t'.val, lt_of_lt_of_le t'.isLt hrm⟩) t
    let colIdx : Fin (r + 1) → Fin n := fun t =>
      Fin.cases ⟨r + k.val, by omega⟩ (fun t' => ⟨t'.val, lt_of_lt_of_le t'.isLt hrn⟩) t
    let u : Fin r → K := fun b => X ⟨r + k.val, by omega⟩ ⟨b.val, lt_of_lt_of_le b.isLt hrn⟩
    let v : Fin r → K := fun a => X ⟨a.val, lt_of_lt_of_le a.isLt hrm⟩ ⟨r + k.val, by omega⟩
    have hsub : (S1.base + X).submatrix rowIdx colIdx = borderMat 0 u v 1 := by
      ext a b
      rw [hbase1]
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ b
        · have hX0 : X ⟨r + k.val, by omega⟩ ⟨r + k.val, by omega⟩ = 0 :=
            hXU.2 _ (Nat.le_add_right r k.val) _ (Nat.le_add_right r k.val)
          simp [rowIdx, colIdx, borderMat, stdRankBlock, hX0]
        · intro b'
          simp [rowIdx, colIdx, borderMat, stdRankBlock, u]
      · intro a'
        refine Fin.cases ?_ ?_ b
        · have hne : a'.val ≠ r + k.val := by omega
          simp [rowIdx, colIdx, borderMat, stdRankBlock, hne, v]
        · intro b'
          have hX0 : X ⟨a'.val, lt_of_lt_of_le a'.isLt hrm⟩
              ⟨b'.val, lt_of_lt_of_le b'.isLt hrn⟩ = 0 := hXU.1 _ a'.isLt _ b'.isLt
          by_cases hab : a' = b'
          · subst hab; simp [rowIdx, colIdx, borderMat, stdRankBlock, a'.isLt, hX0]
          · have hne : a'.val ≠ b'.val := fun h => hab (Fin.ext h)
            simp [rowIdx, colIdx, borderMat, stdRankBlock, hne, Matrix.one_apply_ne hab, hX0]
    have hdet0 : ((S1.base + X).submatrix rowIdx colIdx).det = 0 := by
      by_contra hne
      have hge := rank_ge_of_invertible_submatrix rowIdx colIdx hne
      have hle' := hle1 _ (S1.add_mem hXdir)
      omega
    rw [hsub, det_borderMat_eq, zero_mul, zero_sub, Matrix.adjugate_one, Matrix.one_mulVec,
      neg_eq_zero, dotProduct_comm] at hdet0
    exact hdet0
  -- Bound `dim(S1.dir ⊓ U) ≤ (n - r) * r` via `πU` (injective on `U`!).
  have hπU_inj : Function.Injective (πU.comp (S1.dir ⊓ U).subtype) := by
    intro ⟨X, _, hXU⟩ ⟨Y, _, hYU⟩ hEq
    apply Subtype.ext; ext i j
    change X i j = Y i j
    by_cases hi : i.val < r
    · by_cases hj : j.val < r
      · rw [hXU.1 i hi j hj, hYU.1 i hi j hj]
      · by_cases hjm : j.val < m
        · have h2 : X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨r + (j.val - r), by omega⟩ =
              Y ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨r + (j.val - r), by omega⟩ :=
            congrFun (congrArg Prod.fst (congrFun (congrArg Prod.fst hEq)
              ⟨j.val - r, by omega⟩)) ⟨i.val, hi⟩
          have hEqi : (⟨i.val, lt_of_lt_of_le hi hrm⟩ : Fin m) = i := Fin.ext rfl
          have hEqj : (⟨r + (j.val - r), by omega⟩ : Fin n) = j :=
            Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj))
          rw [hEqi, hEqj] at h2
          exact h2
        · have h2 : X ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨m + (j.val - m), by omega⟩ =
              Y ⟨i.val, lt_of_lt_of_le hi hrm⟩ ⟨m + (j.val - m), by omega⟩ :=
            congrFun (congrFun (congrArg Prod.snd hEq) ⟨j.val - m, by omega⟩) ⟨i.val, hi⟩
          have hEqi : (⟨i.val, lt_of_lt_of_le hi hrm⟩ : Fin m) = i := Fin.ext rfl
          have hEqj : (⟨m + (j.val - m), by omega⟩ : Fin n) = j :=
            Fin.ext (Nat.add_sub_of_le (le_of_not_gt hjm))
          rw [hEqi, hEqj] at h2
          exact h2
    · by_cases hj : j.val < r
      · have h2 : X ⟨r + (i.val - r), by omega⟩ ⟨j.val, lt_of_lt_of_le hj hrn⟩ =
            Y ⟨r + (i.val - r), by omega⟩ ⟨j.val, lt_of_lt_of_le hj hrn⟩ :=
          congrFun (congrArg Prod.snd (congrFun (congrArg Prod.fst hEq)
            ⟨i.val - r, by omega⟩)) ⟨j.val, hj⟩
        have hEqi : (⟨r + (i.val - r), by omega⟩ : Fin m) = i :=
          Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
        have hEqj : (⟨j.val, lt_of_lt_of_le hj hrn⟩ : Fin n) = j := Fin.ext rfl
        rw [hEqi, hEqj] at h2
        exact h2
      · rw [hXU.2 i (by omega) j (by omega), hYU.2 i (by omega) j (by omega)]
  have hVU_dim_le : Module.finrank K (↥(S1.dir ⊓ U)) ≤ (n - r) * r := by
    let W := (S1.dir ⊓ U).map πU
    have hW_eq : Module.finrank K (↥(S1.dir ⊓ U)) = Module.finrank K W := by
      have h := LinearMap.finrank_range_add_finrank_ker (πU.comp (S1.dir ⊓ U).subtype)
      have hr : LinearMap.range (πU.comp (S1.dir ⊓ U).subtype) = W := by
        ext x; simp [W, LinearMap.mem_range, Submodule.mem_map]
      rw [hr, LinearMap.ker_eq_bot.mpr hπU_inj, finrank_bot, add_zero] at h
      exact h.symm
    rw [hW_eq]
    let p1 := LinearMap.fst K (Fin (m - r) → (Fin r → K) × (Fin r → K)) (Fin (n - m) → (Fin r → K))
    let p2 := LinearMap.snd K (Fin (m - r) → (Fin r → K) × (Fin r → K)) (Fin (n - m) → (Fin r → K))
    let W1 := W.map p1
    let W2 := W.map p2
    have hW1_le : Module.finrank K W1 ≤ (m - r) * r := by
      calc Module.finrank K W1
          ≤ ∑ k : Fin (m - r), Module.finrank K (W1.map (LinearMap.proj k)) :=
            finrank_le_sum_proj W1
        _ ≤ ∑ _k : Fin (m - r), r := by
            refine Finset.sum_le_sum fun k _ => ?_
            apply finrank_le_of_dotProduct_isotropic
            rintro _ ⟨_, ⟨_, ⟨X, hX, rfl⟩, rfl⟩, rfl⟩
            exact hVU_iso X hX k
        _ = (m - r) * r := by simp
    have hW2_le : Module.finrank K W2 ≤ (n - m) * r := by
      have h1 := Submodule.finrank_le W2
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Fintype.card_fin, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one] at h1
      exact h1
    let KW : Submodule K _ := W ⊓ LinearMap.ker p1
    have hnr : Module.finrank K W1 + Module.finrank K KW = Module.finrank K W := by
      have h := LinearMap.finrank_range_add_finrank_ker (p1.comp W.subtype)
      have hr : LinearMap.range (p1.comp W.subtype) = W1 := by
        ext x; simp [W1, p1, LinearMap.mem_range, Submodule.mem_map]
      have hk : Module.finrank K (LinearMap.ker (p1.comp W.subtype)) = Module.finrank K KW := by
        let ek : LinearMap.ker (p1.comp W.subtype) ≃ₗ[K] KW :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq ek
      rw [hr, hk] at h; exact h
    have hKW_inj : Function.Injective (p2.comp KW.subtype) := by
      intro ⟨⟨a1, b1⟩, _, h1⟩ ⟨⟨a2, b2⟩, _, h2⟩ hEq
      have ha1 : a1 = 0 := h1
      have ha2 : a2 = 0 := h2
      apply Subtype.ext; exact Prod.ext (ha1.trans ha2.symm) hEq
    have hKW_le : Module.finrank K KW ≤ Module.finrank K W2 := by
      have h := LinearMap.finrank_range_add_finrank_ker (p2.comp KW.subtype)
      rw [LinearMap.ker_eq_bot.mpr hKW_inj, finrank_bot, add_zero] at h
      have hsub : LinearMap.range (p2.comp KW.subtype) ≤ W2 := by
        rintro _ ⟨⟨x, hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [← h]; exact Submodule.finrank_mono hsub
    have hadd : (m - r) * r + (n - m) * r = (n - r) * r := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  -- Grassmann: `dim S1 + dim U = dim (S1 ⊔ U) + dim (S1 ⊓ U) ≤ m * n + (n - r) * r`.
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S1.dir U
  have hsup_le : Module.finrank K (↥(S1.dir ⊔ U)) ≤ m * n := by
    have h1 := Submodule.finrank_le (S1.dir ⊔ U)
    simpa [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] using h1
  have hdim_S1 : S1.dim ≤ m * n - (m - r) * r := by
    change Module.finrank K S1.dir ≤ _
    omega
  omega

/-! ## Section 4: Symplectic Congruence, Universal Adjugate Identity, and Inline `Theorem 10` -/

/-- **Canonical Symplectic Congruence Form (`exists_congruent_stdAltBlock`):**
Over ANY field `K` (including `char(K) = 2`), every alternating `n × n` matrix `M` is congruent
(`Hᵀ * M * H = stdAltBlock K n k`) to a standard symplectic block matrix, with `M.rank = 2 * k`. -/
theorem exists_congruent_stdAltBlock {K : Type*} [Field K] :
    ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) K), IsAlternating M →
      ∃ (k : Nat) (H : Matrix (Fin n) (Fin n) K),
        2 * k ≤ n ∧ H.det ≠ 0 ∧ Hᵀ * M * H = stdAltBlock K n k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro M hM
      classical
      by_cases hzero : M = 0
      · refine ⟨0, 1, Nat.zero_le n, by simp, ?_⟩
        ext i j; simp [hzero, stdAltBlock]
      · have hex : ∃ p : Fin n × Fin n, M p.1 p.2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hzero; ext i j; exact hall (i, j)
        obtain ⟨⟨i₀, j₀⟩, hij⟩ := hex
        have hne_ij : i₀ ≠ j₀ := fun h => hij (h ▸ hM.1 i₀)
        have hn2 : 2 ≤ n := by
          have h1 : ({i₀, j₀} : Finset (Fin n)).card ≤ Fintype.card (Fin n) :=
            Finset.card_le_univ _
          rw [Finset.card_pair hne_ij, Fintype.card_fin] at h1
          exact h1
        let v₁ : Fin n → K := Pi.single i₀ 1
        let v₂ : Fin n → K := (M i₀ j₀)⁻¹ • Pi.single j₀ 1
        have hB12 : v₁ ⬝ᵥ (M.mulVec v₂) = 1 := by
          have hmv : M.mulVec v₂ = (M i₀ j₀)⁻¹ • M.col j₀ := by
            ext r
            simp only [Matrix.mulVec, dotProduct, v₂, Pi.smul_apply, smul_eq_mul,
              Matrix.col_apply]
            rw [Finset.sum_eq_single j₀]
            · simp [mul_comm]
            · intro c _ hc; simp [Pi.single_eq_of_ne hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have hdot : v₁ ⬝ᵥ M.col j₀ = M i₀ j₀ := by
            simp only [dotProduct, v₁]
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro c _ hc; simp [Pi.single_eq_of_ne hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hdot, inv_mul_cancel₀ hij]
        have hB21 : v₂ ⬝ᵥ (M.mulVec v₁) = -1 := by
          rw [hM.dotProduct_mulVec_comm v₂ v₁, hB12]
        let φ : (Fin n → K) →ₗ[K] (Fin 2 → K) :=
          { toFun := fun x idx => if idx = 0 then v₁ ⬝ᵥ (M.mulVec x) else v₂ ⬝ᵥ (M.mulVec x)
            map_add' := fun x y => by ext idx; fin_cases idx <;> simp [Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun c x => by ext idx; fin_cases idx <;> simp [Matrix.mulVec_smul, dotProduct_smul] }
        let Uperp : Submodule K (Fin n → K) := LinearMap.ker φ
        have hφ_surj : LinearMap.range φ = ⊤ := by
          rw [Submodule.eq_top_iff']
          intro y
          refine ⟨(-(y 1)) • v₁ + (y 0) • v₂, ?_⟩
          ext idx
          fin_cases idx
          · simp [φ, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_neg, dotProduct_smul, hM.dotProduct_mulVec_self v₁, hB12]
          · simp [φ, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_neg, dotProduct_smul, hM.dotProduct_mulVec_self v₂, hB21]
        have hUperp_dim : Module.finrank K Uperp = n - 2 := by
          have hnr := LinearMap.finrank_range_add_finrank_ker φ
          rw [hφ_surj, finrank_top, Module.finrank_pi, Module.finrank_pi,
            Fintype.card_fin, Fintype.card_fin] at hnr
          change Module.finrank K (LinearMap.ker φ) = n - 2
          omega
        let bU : Module.Basis (Fin (n - 2)) K Uperp :=
          (Module.finBasis K Uperp).reindex (Fintype.equivFinOfCardEq (by simp [hUperp_dim]))
        let M' : Matrix (Fin (n - 2)) (Fin (n - 2)) K :=
          Matrix.of fun a b => (bU a : Fin n → K) ⬝ᵥ (M.mulVec (bU b : Fin n → K))
        have hM'_alt : IsAlternating M' :=
          ⟨fun a => hM.dotProduct_mulVec_self (bU a : Fin n → K),
           fun a b => hM.dotProduct_mulVec_comm (bU a : Fin n → K) (bU b : Fin n → K)⟩
        obtain ⟨k', H', hk'le, hH'det, hH'eq⟩ := ih (n - 2) (by omega) M' hM'_alt
        let uVec : Fin (n - 2) → (Fin n → K) := fun b =>
          ∑ a : Fin (n - 2), H' a b • (bU a : Fin n → K)
        have huVec_mem : ∀ b, uVec b ∈ Uperp := fun b =>
          Submodule.sum_mem _ fun a _ => Uperp.smul_mem _ (bU a).2
        let cols : Fin n → (Fin n → K) := fun j =>
          if h0 : j.val = 0 then v₁
          else if h1 : j.val = 1 then v₂
          else uVec ⟨j.val - 2, by omega⟩
        have hcols_li : LinearIndependent K cols := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let c0 : K := c ⟨0, by omega⟩
          let c1 : K := c ⟨1, by omega⟩
          let cU : Fin (n - 2) → K := fun b => c ⟨b.val + 2, by omega⟩
          have hsplit : ∑ j : Fin n, c j • cols j =
              c0 • v₁ + c1 • v₂ + ∑ b : Fin (n - 2), cU b • uVec b := by
            rw [← Equiv.sum_comp (splitFinEquiv 2 n hn2), Fintype.sum_sum_type, Fin.sum_univ_two]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine congrArg₂ (· + ·) ?_ ?_ <;> simp [splitFinEquiv, cols, c0, c1]
            · refine Finset.sum_congr rfl fun b _ => ?_
              have hne0 : 2 + b.val ≠ 0 := by omega
              have hne1 : 2 + b.val ≠ 1 := by omega
              have hadd : (⟨2 + b.val, by omega⟩ : Fin n) = ⟨b.val + 2, by omega⟩ :=
                Fin.ext (Nat.add_comm 2 b.val)
              have hsub : (⟨2 + b.val - 2, by omega⟩ : Fin (n - 2)) = b :=
                Fin.ext (Nat.add_sub_cancel_left 2 b.val)
              change c ⟨2 + b.val, by omega⟩ •
                (if h0 : 2 + b.val = 0 then v₁
                 else if h1 : 2 + b.val = 1 then v₂
                 else uVec ⟨2 + b.val - 2, by omega⟩) =
                c ⟨b.val + 2, by omega⟩ • uVec b
              simp only [hne0, hne1, ↓reduceDIte, hadd, hsub]
          rw [hsplit] at hc
          have hsumU : (∑ b : Fin (n - 2), cU b • uVec b) ∈ Uperp :=
            Submodule.sum_mem _ fun b _ => Uperp.smul_mem _ (huVec_mem b)
          have hpair1 : v₁ ⬝ᵥ (M.mulVec (∑ b : Fin (n - 2), cU b • uVec b)) = 0 := by
            have h0 := congrFun (LinearMap.mem_ker.mp hsumU) 0
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h0
            exact h0
          have hpair2 : v₂ ⬝ᵥ (M.mulVec (∑ b : Fin (n - 2), cU b • uVec b)) = 0 := by
            have h1 := congrFun (LinearMap.mem_ker.mp hsumU) 1
            have hne : (1 : Fin 2) ≠ 0 := by decide
            simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hne, ↓reduceIte, Pi.zero_apply] at h1
            exact h1
          have hc1 : c1 = 0 := by
            have h := congrArg (fun x => v₁ ⬝ᵥ (M.mulVec x)) hc
            simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
              hM.dotProduct_mulVec_self v₁, hB12, hpair1] at h
            exact h
          have hc0 : c0 = 0 := by
            have h := congrArg (fun x => v₂ ⬝ᵥ (M.mulVec x)) hc
            simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
              hM.dotProduct_mulVec_self v₂, hB21, hpair2] at h
            exact h
          rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add] at hc
          have hrew : ∑ b : Fin (n - 2), cU b • uVec b =
              ∑ a : Fin (n - 2), ((H'.mulVec cU) a) • (bU a : Fin n → K) := by
            simp only [uVec, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_smul]
            congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]
          rw [hrew] at hc
          have h1 : ∑ a : Fin (n - 2), ((H'.mulVec cU) a) • bU a = 0 := by
            apply Subtype.ext; simpa [Submodule.coe_sum, Submodule.coe_smul] using hc
          have hHcU : H'.mulVec cU = 0 :=
            funext (Fintype.linearIndependent_iff.mp bU.linearIndependent _ h1)
          have hcU0 : cU = 0 := by
            have hunit := isUnit_iff_ne_zero.mpr hH'det
            have h2 := congrArg (fun v => H'⁻¹.mulVec v) hHcU
            simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H' hunit] using h2
          intro j
          by_cases h0 : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext h0; simpa [this, c0] using hc0
          · by_cases h1 : j.val = 1
            · have : j = ⟨1, by omega⟩ := Fin.ext h1; simpa [this, c1] using hc1
            · have hjv : (j.val - 2) + 2 = j.val := by omega
              have hEq : (⟨(j.val - 2) + 2, by omega⟩ : Fin n) = j := Fin.ext hjv
              have hval := congrFun hcU0 ⟨j.val - 2, by omega⟩
              simpa [cU, hEq] using hval
        let H : Matrix (Fin n) (Fin n) K := (Matrix.of cols)ᵀ
        have hH_det : H.det ≠ 0 := by
          rw [Matrix.det_transpose]
          exact det_ne_zero_of_linearIndependent_rows hcols_li
        refine ⟨k' + 1, H, by omega, hH_det, ?_⟩
        ext i j
        have hentry : (Hᵀ * M * H) i j = (cols i) ⬝ᵥ (M.mulVec (cols j)) := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [dotProduct, Matrix.mulVec, H, Matrix.transpose_apply, Matrix.of_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Matrix.mul_apply]
        rw [hentry]
        have h1lt : 1 < 2 * (k' + 1) := by omega
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · simp [cols, hi0, hj0, hM.dotProduct_mulVec_self v₁, stdAltBlock]
        · by_cases hj1 : j.val = 1
          · simp [cols, hi0, hj1, hB12, stdAltBlock, h1lt]
          · have hpair : v₁ ⬝ᵥ (M.mulVec (uVec ⟨j.val - 2, by omega⟩)) = 0 := by
              have h0 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨j.val - 2, by omega⟩)) 0
              dsimp only [φ] at h0
              simpa using h0
            have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
            have hblk : stdAltBlock K n (k' + 1) i j = 0 := by
              simp only [stdAltBlock, Matrix.of_apply]
              exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
            rw [hblk]
            simp only [cols, hi0, hj0, hj1, ↓reduceDIte, hpair]
        · by_cases hi1 : i.val = 1
          · simp [cols, hi1, hj0, hB21, stdAltBlock, h1lt]
          · have hpair : v₁ ⬝ᵥ (M.mulVec (uVec ⟨i.val - 2, by omega⟩)) = 0 := by
              have h0 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨i.val - 2, by omega⟩)) 0
              dsimp only [φ] at h0
              simpa using h0
            have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
            have hblk : stdAltBlock K n (k' + 1) i j = 0 := by
              simp only [stdAltBlock, Matrix.of_apply]
              exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
            rw [hblk]
            simp only [cols, hi0, hi1, hj0, ↓reduceDIte, hM.dotProduct_mulVec_comm _ v₁, hpair,
              neg_zero]
        · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
          · simp [cols, hi1, hj1, hM.dotProduct_mulVec_self v₂, stdAltBlock]
          · have hpair : v₂ ⬝ᵥ (M.mulVec (uVec ⟨j.val - 2, by omega⟩)) = 0 := by
              have h1 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨j.val - 2, by omega⟩)) 1
              dsimp only [φ] at h1
              have hne : (1 : Fin 2) ≠ 0 := by decide
              simpa [hne] using h1
            have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
            have hblk : stdAltBlock K n (k' + 1) i j = 0 := by
              simp only [stdAltBlock, Matrix.of_apply]
              exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
            rw [hblk]
            simp only [cols, hi0, hj0, hj1, ↓reduceDIte]
            simp only [hi1, ↓reduceDIte]
            exact hpair
          · have hpair : v₂ ⬝ᵥ (M.mulVec (uVec ⟨i.val - 2, by omega⟩)) = 0 := by
              have h1 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨i.val - 2, by omega⟩)) 1
              dsimp only [φ] at h1
              have hne : (1 : Fin 2) ≠ 0 := by decide
              simpa [hne] using h1
            have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
            have hblk : stdAltBlock K n (k' + 1) i j = 0 := by
              simp only [stdAltBlock, Matrix.of_apply]
              exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
            rw [hblk]
            simp only [cols, hi0, hi1, hj0, ↓reduceDIte]
            simp only [hj1, ↓reduceDIte]
            rw [hM.dotProduct_mulVec_comm _ v₂, hpair, neg_zero]
          · let i' : Fin (n - 2) := ⟨i.val - 2, by omega⟩
            let j' : Fin (n - 2) := ⟨j.val - 2, by omega⟩
            have hcalc : (uVec i') ⬝ᵥ (M.mulVec (uVec j')) = (H'ᵀ * M' * H') i' j' := by
              simp only [uVec, Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct,
                smul_dotProduct, dotProduct_sum, dotProduct_smul, smul_eq_mul]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm, Matrix.mul_assoc, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [M', Matrix.of_apply]; ring
            simp only [cols, hi0, hi1, hj0, hj1, ↓reduceDIte]
            rw [hcalc, hH'eq]
            have h1 : i'.val < 2 * k' ∧ j'.val < 2 * k' ∧ i'.val / 2 = j'.val / 2 ↔
                i.val < 2 * (k' + 1) ∧ j.val < 2 * (k' + 1) ∧ i.val / 2 = j.val / 2 := by
              simp only [i', j']; omega
            have h2 : i'.val % 2 = i.val % 2 := by simp only [i']; omega
            have h3 : j'.val % 2 = j.val % 2 := by simp only [j']; omega
            simp only [stdAltBlock, Matrix.of_apply, h1, h2, h3]

/-- Every alternating matrix over any field `K` (including `char(K) = 2`) has even rank. -/
theorem IsAlternating.even_rank {K : Type*} [Field K] {n : Nat}
    {M : Matrix (Fin n) (Fin n) K} (hM : IsAlternating M) : Even M.rank := by
  obtain ⟨k, H, hk, hH, hEq⟩ := exists_congruent_stdAltBlock n M hM
  have hHT : Hᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hr : M.rank = 2 * k := by
    rw [← rank_mul_right_of_det_ne_zero M hH, ← rank_mul_left_of_det_ne_zero hHT,
      ← Matrix.mul_assoc, hEq, rank_stdAltBlock hk]
  exact ⟨k, by omega⟩

/-- **Odd-Order Alternating Determinant Vanishes (`IsAlternating.det_odd_eq_zero`):**
Over ANY commutative ring `R` (including characteristic `2`), every `(2m + 1) × (2m + 1)`
alternating matrix has determinant `0`. -/
theorem IsAlternating.det_odd_eq_zero {R : Type*} [CommRing R] {m : Nat}
    {B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R} (hB : IsAlternating B) :
    B.det = 0 := by
  classical
  rw [Matrix.det_apply]
  let f : Equiv.Perm (Fin (2 * m + 1)) → R := fun σ =>
    Equiv.Perm.sign σ • ∏ i : Fin (2 * m + 1), B (σ i) i
  have hinv_zero : ∀ σ : Equiv.Perm (Fin (2 * m + 1)), σ = σ⁻¹ → f σ = 0 := by
    intro σ hσ
    have hfix : ∃ i : Fin (2 * m + 1), σ i = i := by
      by_contra hnofix
      push Not at hnofix
      let A := Finset.univ.filter fun i : Fin (2 * m + 1) => i < σ i
      let C := Finset.univ.filter fun i : Fin (2 * m + 1) => σ i < i
      have hcard_eq : A.card = C.card := by
        refine Finset.card_nbij (fun i => σ i) ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          have h2 : σ (σ i) = i :=
            (congrFun (congrArg DFunLike.coe hσ) (σ i)).trans (σ.symm_apply_apply i)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm ▸ h1⟩)
        · intro a _ b _ h; exact σ.injective h
        · intro j hj
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          have h2 : σ (σ j) = j :=
            (congrFun (congrArg DFunLike.coe hσ) (σ j)).trans (σ.symm_apply_apply j)
          exact ⟨σ j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm ▸ h1⟩),
            h2⟩
      have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun i h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : A ∪ C = Finset.univ := by
        ext i
        simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_gt_of_ne (hnofix i).symm
      have htot : (A ∪ C).card = 2 * m + 1 := by rw [hunion]; simp
      rw [Finset.card_union_of_disjoint hdisj, hcard_eq] at htot
      omega
    obtain ⟨i, hi⟩ := hfix
    simp only [f]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hB.1 i]), smul_zero]
  have hneg : ∀ σ : Equiv.Perm (Fin (2 * m + 1)), f σ⁻¹ = -f σ := by
    intro σ
    simp only [f, map_inv, Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ i : Fin (2 * m + 1), B (σ⁻¹ i) i =
        -(∏ i : Fin (2 * m + 1), B (σ i) i) := by
      have h1 : ∏ i : Fin (2 * m + 1), B (σ⁻¹ i) i = ∏ i : Fin (2 * m + 1), B i (σ i) := by
        rw [← Equiv.prod_comp σ]
        refine Finset.prod_congr rfl fun i _ => by simp
      rw [h1]
      have h2 : ∏ i : Fin (2 * m + 1), B i (σ i) =
          ∏ i : Fin (2 * m + 1), (-B (σ i) i) :=
        Finset.prod_congr rfl fun i _ => hB.2 i (σ i)
      rw [h2, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      simp [pow_succ]
    rw [hprod, mul_neg]
    congr 1
    have hs : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs]
  let _ : LinearOrder (Equiv.Perm (Fin (2 * m + 1))) :=
    LinearOrder.lift' (Fintype.equivFin (Equiv.Perm (Fin (2 * m + 1))))
      (Fintype.equivFin _).injective
  let L := Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m + 1)) => σ < σ⁻¹
  let G := Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m + 1)) => σ⁻¹ < σ
  let E := Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m + 1)) => σ = σ⁻¹
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin (2 * m + 1)))) = L ∪ (G ∪ E) := by
    ext σ
    simp only [L, G, E, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy σ σ⁻¹ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint L (G ∪ E) := Finset.disjoint_left.mpr fun σ h1 h2 => by
    have hlt := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hg | he
    · exact lt_asymm hlt (Finset.mem_filter.mp hg).2
    · exact ne_of_lt hlt (Finset.mem_filter.mp he).2
  have hd2 : Disjoint G E := Finset.disjoint_left.mpr fun σ h1 h2 =>
    ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  change ∑ σ : Equiv.Perm (Fin (2 * m + 1)), f σ = 0
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hE : ∑ σ ∈ E, f σ = 0 :=
    Finset.sum_eq_zero fun σ hσ => hinv_zero σ (Finset.mem_filter.mp hσ).2
  have hG : ∑ σ ∈ G, f σ = -(∑ σ ∈ L, f σ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij Inv.inv ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, inv_inv]
      exact hσ
    · intro a _ b _ h; exact inv_injective h
    · intro τ hτ
      refine ⟨τ⁻¹, ?_, inv_inv τ⟩
      simp only [Finset.mem_coe, L, G, Finset.mem_filter, Finset.mem_univ, true_and,
        inv_inv] at hτ ⊢
      exact hτ
    · intro σ _; exact (neg_eq_iff_eq_neg.mpr (hneg σ)).symm
  rw [hE, add_zero, hG, add_neg_cancel]

/-- The adjugate of an even-order alternating matrix is alternating over every commutative ring `R`
(including characteristic `2`). -/
theorem IsAlternating.adjugate_even {R : Type*} [CommRing R] {m : Nat}
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hC : IsAlternating C) :
    IsAlternating C.adjugate := by
  cases m with
  | zero =>
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ k =>
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · rw [Matrix.adjugate_apply]
        let e : Fin (2 * k + 1 + 1) ≃ Fin (2 * (k + 1)) :=
          { toFun := fun t => Fin.cases i (fun t' => i.succAbove t') t
            invFun := fun r =>
              if hr : r = i then 0
              else if hlt : r.val < i.val then ⟨r.val + 1, by omega⟩
              else ⟨r.val, by omega⟩
            left_inv := fun t => by
              refine Fin.cases ?_ ?_ t
              · simp
              · intro t'
                have hne : i.succAbove t' ≠ i := Fin.succAbove_ne i t'
                by_cases hlt : t'.castSucc < i
                · have hval : (i.succAbove t').val = t'.val := by
                    rw [Fin.succAbove_of_castSucc_lt i t' hlt]; rfl
                  have hltv : t'.val < i.val := hlt
                  ext; simp only [Fin.cases_succ, hne, ↓reduceDIte, hval, hltv]; rfl
                · have hle : i ≤ t'.castSucc := le_of_not_gt hlt
                  have hval : (i.succAbove t').val = t'.val + 1 := by
                    rw [Fin.succAbove_of_le_castSucc i t' hle]; rfl
                  have hnotlt : ¬ (t'.val + 1 < i.val) := by
                    change i.val ≤ t'.val at hle; omega
                  ext; simp only [Fin.cases_succ, hne, ↓reduceDIte, hval, hnotlt]; rfl
            right_inv := fun r => by
              by_cases hr : r = i
              · simp [hr]
              · by_cases hlt : r.val < i.val
                · have hlt' : (⟨r.val, by omega⟩ : Fin (2 * k + 1)).castSucc < i := hlt
                  have heq : (⟨r.val + 1, by omega⟩ : Fin (2 * k + 1 + 1)) =
                      Fin.succ ⟨r.val, by omega⟩ := rfl
                  simp only [hr, hlt, ↓reduceDIte, heq, Fin.cases_succ]
                  rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
                  rfl
                · have hle' : i ≤ (⟨r.val - 1, by omega⟩ : Fin (2 * k + 1)).castSucc := by
                    change i.val ≤ r.val - 1
                    have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
                    omega
                  have heq : (⟨r.val, by omega⟩ : Fin (2 * k + 1 + 1)) =
                      Fin.succ ⟨r.val - 1, by omega⟩ := by ext; simp; omega
                  simp only [hr, ↓reduceDIte, hlt, heq, Fin.cases_succ]
                  rw [Fin.succAbove_of_le_castSucc _ _ hle']
                  ext; simp; omega }
        rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h0 : (-1 : R) ^ (0 : Fin (2 * k + 1 + 1)).val *
            (C.updateRow i (Pi.single i 1)).submatrix e e 0 0 *
            (((C.updateRow i (Pi.single i 1)).submatrix e e).submatrix Fin.succ
              (0 : Fin (2 * k + 1 + 1)).succAbove).det =
            (C.submatrix i.succAbove i.succAbove).det := by
          have hsub : ((C.updateRow i (Pi.single i 1)).submatrix e e).submatrix Fin.succ
              (0 : Fin (2 * k + 1 + 1)).succAbove = C.submatrix i.succAbove i.succAbove := by
            ext a b
            have hne : i.succAbove a ≠ i := Fin.succAbove_ne i a
            simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Fin.cases_succ,
              Fin.succAbove_zero, Matrix.updateRow_ne hne]
          rw [hsub]; simp [e]
        have hrest : ∑ j' : Fin (2 * k + 1),
            (-1 : R) ^ j'.succ.val *
              (C.updateRow i (Pi.single i 1)).submatrix e e 0 j'.succ *
              (((C.updateRow i (Pi.single i 1)).submatrix e e).submatrix Fin.succ
                j'.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          have hne : i.succAbove j' ≠ i := Fin.succAbove_ne i j'
          simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ,
            Matrix.updateRow_self, Pi.single_eq_of_ne hne, mul_zero, zero_mul]
        rw [h0, hrest, add_zero]
        have hsub_alt : IsAlternating (C.submatrix i.succAbove i.succAbove) :=
          ⟨fun a => hC.1 (i.succAbove a), fun a b => hC.2 (i.succAbove a) (i.succAbove b)⟩
        exact IsAlternating.det_odd_eq_zero hsub_alt
      · have hCT : Cᵀ = -C := by ext a b; exact hC.2 b a
        have hadj_neg : (-C).adjugate = -C.adjugate := by
          ext a b
          rw [Matrix.adjugate_apply, Matrix.neg_apply, Matrix.adjugate_apply,
            Matrix.det_apply, Matrix.det_apply, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp only [Units.smul_def, zsmul_eq_mul, ← mul_neg]
          congr 1
          let t₀ : Fin (2 * (k + 1)) := σ⁻¹ b
          have hσt : σ t₀ = b := Equiv.apply_symm_apply σ b
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
            hσt, Matrix.updateRow_self, Matrix.updateRow_self]
          have hprod : ∏ t ∈ Finset.univ.erase t₀, ((-C).updateRow b (Pi.single a 1) (σ t) t) =
              -(∏ t ∈ Finset.univ.erase t₀, (C.updateRow b (Pi.single a 1) (σ t) t)) := by
            have h1 : ∏ t ∈ Finset.univ.erase t₀, ((-C).updateRow b (Pi.single a 1) (σ t) t) =
                ∏ t ∈ Finset.univ.erase t₀, -(C.updateRow b (Pi.single a 1) (σ t) t) := by
              refine Finset.prod_congr rfl fun t ht => ?_
              have hne : σ t ≠ b := by
                intro heq
                exact (Finset.mem_erase.mp ht).1 (σ.injective (heq.trans hσt.symm))
              simp [Matrix.updateRow_ne hne]
            rw [h1, Finset.prod_neg]
            have hcard : (Finset.univ.erase t₀).card = 2 * k + 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_fin]; omega
            rw [hcard, pow_succ]; simp
          rw [hprod, mul_neg]
        have hT : C.adjugateᵀ = -C.adjugate := by
          rw [Matrix.adjugate_transpose, hCT, hadj_neg]
        simpa using congrFun (congrFun hT j) i

/-- Block-alternating matrix `[[J_2, [u, v]ᵀ], [-[u, v], C]]` of size `(2 + 2m) × (2 + 2m)`. -/
def altBorderMat {R : Type*} [CommRing R] {m : Nat}
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (u v : Fin (2 * m) → R) :
    Matrix (Fin 2 ⊕ Fin (2 * m)) (Fin 2 ⊕ Fin (2 * m)) R :=
  let B : Matrix (Fin 2) (Fin (2 * m)) R := Matrix.of fun i j => if i = 0 then u j else v j
  Matrix.fromBlocks (stdSymplectic R 1) B (-Bᵀ) C

/-- **Universal Polynomial Adjugate Identity for Alternating Borders (`det_altBorderMat_adjugate_sq`):**
For EVERY field `K` (including `char(K) = 2`), every alternating `2m × 2m` matrix `C` (singular
or invertible!), and all `u, v : Fin (2 * m) → K`:
`C.det * (altBorderMat C u v).det = (C.det + u ⬝ᵥ (C.adjugate *ᵥ v)) ^ 2`. -/
theorem det_altBorderMat_adjugate_sq {K : Type*} [Field K] {m : Nat}
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hC : IsAlternating C)
    (u v : Fin (2 * m) → K) :
    C.det * (altBorderMat C u v).det = (C.det + u ⬝ᵥ (C.adjugate.mulVec v)) ^ 2 := by
  let Cpoly : Matrix (Fin (2 * m)) (Fin (2 * m)) (Polynomial K) :=
    linearPolyMat C (stdSymplectic K m)
  let upoly : Fin (2 * m) → Polynomial K := fun i => Polynomial.C (u i)
  let vpoly : Fin (2 * m) → Polynomial K := fun i => Polynomial.C (v i)
  have hCpoly_alt : IsAlternating Cpoly := by
    have hJ := isAlternating_stdSymplectic K m
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simp [Cpoly, linearPolyMat, hC.1 i, hJ.1 i]
    · simp [Cpoly, linearPolyMat, hC.2 i j, hJ.2 i j]; ring
  have hring :
      Cpoly.det * (Cpoly.det * (altBorderMat Cpoly upoly vpoly).det) =
      Cpoly.det * (Cpoly.det + upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) ^ 2 := by
    let B : Matrix (Fin 2) (Fin (2 * m)) (Polynomial K) :=
      Matrix.of fun i j => if i = 0 then upoly j else vpoly j
    let L : Matrix (Fin 2 ⊕ Fin (2 * m)) (Fin 2 ⊕ Fin (2 * m)) (Polynomial K) :=
      Matrix.fromBlocks (Cpoly.det • (1 : Matrix (Fin 2) (Fin 2) (Polynomial K)))
        (-B * Cpoly.adjugate) 0 1
    have hprod : L * altBorderMat Cpoly upoly vpoly =
        Matrix.fromBlocks (Cpoly.det • stdSymplectic (Polynomial K) 1 + B * Cpoly.adjugate * Bᵀ)
          0 (-Bᵀ) Cpoly := by
      have hab : altBorderMat Cpoly upoly vpoly =
          Matrix.fromBlocks (stdSymplectic (Polynomial K) 1) B (-Bᵀ) Cpoly := rfl
      rw [hab]
      dsimp only [L]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      · simp [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul]
      · simp
      · simp
    have hdetL : L.det = Cpoly.det ^ 2 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_smul,
        Matrix.det_one, mul_one, Fintype.card_fin]
    have hA_det : (Cpoly.det • stdSymplectic (Polynomial K) 1 + B * Cpoly.adjugate * Bᵀ).det =
        (Cpoly.det + upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) ^ 2 := by
      have hadj_alt : IsAlternating Cpoly.adjugate := IsAlternating.adjugate_even hCpoly_alt
      have hB_entry : ∀ a b : Fin 2,
          (B * Cpoly.adjugate * Bᵀ) a b = (B a) ⬝ᵥ (Cpoly.adjugate.mulVec (B b)) := by
        intro a b
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [Matrix.mul_apply]
      have h00 : (B * Cpoly.adjugate * Bᵀ) 0 0 = 0 := by
        rw [hB_entry]; exact hadj_alt.dotProduct_mulVec_self (B 0)
      have h11 : (B * Cpoly.adjugate * Bᵀ) 1 1 = 0 := by
        rw [hB_entry]; exact hadj_alt.dotProduct_mulVec_self (B 1)
      have hB0 : B 0 = upoly := by ext j; simp [B]
      have hB1 : B 1 = vpoly := by ext j; simp [B]
      have h01 : (B * Cpoly.adjugate * Bᵀ) 0 1 = upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly) := by
        rw [hB_entry, hB0, hB1]
      have h10 : (B * Cpoly.adjugate * Bᵀ) 1 0 = -(upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) := by
        rw [hB_entry, hB0, hB1, hadj_alt.dotProduct_mulVec_comm vpoly upoly]
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h00, h11, h01, h10]
      have hJ00 : stdSymplectic (Polynomial K) 1 0 0 = 0 := by simp [stdSymplectic]
      have hJ11 : stdSymplectic (Polynomial K) 1 1 1 = 0 := by simp [stdSymplectic]
      have hJ01 : stdSymplectic (Polynomial K) 1 0 1 = 1 := by simp [stdSymplectic]
      have hJ10 : stdSymplectic (Polynomial K) 1 1 0 = -1 := by simp [stdSymplectic]
      rw [hJ00, hJ11, hJ01, hJ10]
      ring
    have hdet := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hdetL, Matrix.det_fromBlocks_zero₁₂, hA_det] at hdet
    calc Cpoly.det * (Cpoly.det * (altBorderMat Cpoly upoly vpoly).det)
        = Cpoly.det ^ 2 * (altBorderMat Cpoly upoly vpoly).det := by ring
      _ = (Cpoly.det + upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) ^ 2 * Cpoly.det := hdet
      _ = Cpoly.det * (Cpoly.det + upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) ^ 2 := by ring
  have hCpoly_det_ne : Cpoly.det ≠ 0 := by
    intro hdet0
    have hcoeff : Cpoly.det.coeff (2 * m) = (stdSymplectic K m).det := by
      rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
      congr 1
      have hdeg_le : ∀ i : Fin (2 * m), (Cpoly (σ i) i).natDegree ≤ 1 := fun i =>
        natDegree_linearPolyMat_le_one C (stdSymplectic K m) (σ i) i
      have hprod_coeff : ∀ (S : Finset (Fin (2 * m))),
          (∏ i ∈ S, Cpoly (σ i) i).coeff S.card = ∏ i ∈ S, (Cpoly (σ i) i).coeff 1 := by
        intro S
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
            have hdeg_s : (∏ i ∈ s, Cpoly (σ i) i).natDegree ≤ s.card := by
              refine (Polynomial.natDegree_prod_le _ _).trans ?_
              calc ∑ i ∈ s, (Cpoly (σ i) i).natDegree ≤ ∑ _i ∈ s, 1 :=
                    Finset.sum_le_sum fun i _ => hdeg_le i
                _ = s.card := by simp
            have hcoeff_mul : ((Cpoly (σ a) a) * (∏ i ∈ s, Cpoly (σ i) i)).coeff (s.card + 1) =
                (Cpoly (σ a) a).coeff 1 * (∏ i ∈ s, Cpoly (σ i) i).coeff s.card := by
              rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
              · intro ⟨p, q⟩ hpq hne
                have hpq_sum : p + q = s.card + 1 := Finset.mem_antidiagonal.mp hpq
                by_cases hp : 1 < p
                · have h0 : (Cpoly (σ a) a).coeff p = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le a) hp)
                  rw [h0, zero_mul]
                · have hp_ne : p ≠ 1 := fun h1 => hne (Prod.ext h1 (by omega))
                  have hq : s.card < q := by omega
                  have h0 : (∏ i ∈ s, Cpoly (σ i) i).coeff q = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_s hq)
                  rw [h0, mul_zero]
              · intro hnot
                exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
            rw [hcoeff_mul, ih]
      have h1 := hprod_coeff Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [h1]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Cpoly, linearPolyMat]
    rw [hdet0, Polynomial.coeff_zero, det_stdSymplectic] at hcoeff
    exact zero_ne_one hcoeff
  have hpoly_eq : Cpoly.det * (altBorderMat Cpoly upoly vpoly).det =
      (Cpoly.det + upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) ^ 2 :=
    mul_left_cancel₀ hCpoly_det_ne hring
  have heval := congrArg (Polynomial.evalRingHom (0 : K)) hpoly_eq
  have hC0 : (Polynomial.evalRingHom (0 : K)).mapMatrix Cpoly = C := by
    simpa [Cpoly] using map_eval_linearPolyMat C (stdSymplectic K m) 0
  have hB0 : (Polynomial.evalRingHom (0 : K)).mapMatrix (altBorderMat Cpoly upoly vpoly) =
      altBorderMat C u v := by
    ext i j
    cases i with
    | inl i =>
        cases j with
        | inl j => fin_cases i <;> fin_cases j <;> simp [altBorderMat, stdSymplectic]
        | inr j => fin_cases i <;> simp [altBorderMat, upoly, vpoly]
    | inr i =>
        cases j with
        | inl j => fin_cases j <;> simp [altBorderMat, upoly, vpoly]
        | inr j =>
            have h := congrFun (congrFun hC0 i) j
            simpa [altBorderMat] using h
  have hadj0 : (Polynomial.evalRingHom (0 : K)).mapMatrix Cpoly.adjugate = C.adjugate := by
    rw [RingHom.map_adjugate, hC0]
  have hdot0 : Polynomial.evalRingHom (0 : K) (upoly ⬝ᵥ (Cpoly.adjugate.mulVec vpoly)) =
      u ⬝ᵥ (C.adjugate.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, upoly, vpoly,
      Polynomial.coe_evalRingHom, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact congrFun (congrFun hadj0 i) j
  simp only [map_mul, map_pow, map_add, RingHom.map_det, hC0, hB0, hdot0] at heval
  exact heval

/-- Concrete verification of `det_altBorderMat_adjugate_sq` over `ℚ` when `C` is **singular**
(`C = 0`, where `C⁻¹` is undefined!) AND at `C = J_2 + 2 J_2 = 3 J_2` (`det(M) = 1089` while the
naive dropped-`a^T C⁻¹ b` factor gives `4096 / 9 ≠ 1089`). -/
theorem altBorderMat_adjugate_sq_witness :
    let C0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ := 0
    let C1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ := !![0, 3; -3, 0]
    let u : Fin (2 * 1) → ℚ := ![1, 0]
    let v : Fin (2 * 1) → ℚ := ![0, -30]
    C0.det = 0 ∧
    C0.det * (altBorderMat C0 u v).det = (C0.det + u ⬝ᵥ (C0.adjugate.mulVec v)) ^ 2 ∧
    (altBorderMat C1 u v).det = 1089 ∧
    C1.det * (altBorderMat C1 u v).det = (C1.det + u ⬝ᵥ (C1.adjugate.mulVec v)) ^ 2 := by
  dsimp only
  have hC0 : IsAlternating (0 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ) :=
    ⟨fun _ => rfl, fun _ _ => by simp⟩
  have hC1 : IsAlternating (!![0, 3; -3, 0] : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ) :=
    ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩
  refine ⟨by simp, det_altBorderMat_adjugate_sq hC0 _ _, ?_, det_altBorderMat_adjugate_sq hC1 _ _⟩
  have hid := det_altBorderMat_adjugate_sq (m := 1) hC1 ![1, 0] ![0, -30]
  have hdetC1 : (!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℚ).det = 9 := by
    rw [Matrix.det_fin_two]; norm_num
  have hdot : (![1, 0] : Fin 2 → ℚ) ⬝ᵥ
      ((!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℚ).adjugate.mulVec ![0, -30]) = 90 := by
    have hadj : (!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℚ).adjugate = !![0, -3; 3, 0] := by
      have hmul := Matrix.mul_adjugate (!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      rw [hdetC1] at hmul
      ext i j
      have hinv : (!![0, -3; 3, 0] : Matrix (Fin 2) (Fin 2) ℚ) *
          (!![0, 3; -3, 0] : Matrix (Fin 2) (Fin 2) ℚ) =
          (9 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      have h2 := congrArg (fun M => (!![0, -3; 3, 0] : Matrix (Fin 2) (Fin 2) ℚ) * M) hmul
      rw [← Matrix.mul_assoc, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one] at h2
      have h3 := congrFun (congrFun h2 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h3
      exact mul_left_cancel₀ (by norm_num : (9 : ℚ) ≠ 0) h3
    rw [hadj]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  rw [hdetC1, hdot] at hid
  linarith

/-- **Symplectic Basis Extension (`exists_symplectic_with_first_two`):**
Given `v, w : Fin (2 * k) → K` with `v ⬝ᵥ (J_{2k} *ᵥ w) = 1` (`k ≥ 1`), there exists a
symplectic matrix `H` (`Hᵀ * J_{2k} * H = J_{2k}`) whose first two columns are `v` and `w`. -/
theorem exists_symplectic_with_first_two {K : Type*} [Field K] {k : Nat} (hk : 1 ≤ k)
    (v w : Fin (2 * k) → K) (hvw : v ⬝ᵥ ((stdSymplectic K k).mulVec w) = 1) :
    ∃ H : Matrix (Fin (2 * k)) (Fin (2 * k)) K,
      H.det ≠ 0 ∧ Hᵀ * stdSymplectic K k * H = stdSymplectic K k ∧
      H.col ⟨0, by omega⟩ = v ∧ H.col ⟨1, by omega⟩ = w := by
  classical
  let J := stdSymplectic K k
  have hJ : IsAlternating J := isAlternating_stdSymplectic K k
  have hvwJ : v ⬝ᵥ (J.mulVec w) = 1 := hvw
  have hwv : w ⬝ᵥ (J.mulVec v) = -1 := by rw [hJ.dotProduct_mulVec_comm w v, hvwJ]
  let φ : (Fin (2 * k) → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun x idx => if idx = 0 then v ⬝ᵥ (J.mulVec x) else w ⬝ᵥ (J.mulVec x)
      map_add' := fun x y => by ext idx; fin_cases idx <;> simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c x => by ext idx; fin_cases idx <;> simp [Matrix.mulVec_smul, dotProduct_smul] }
  let Uperp : Submodule K (Fin (2 * k) → K) := LinearMap.ker φ
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨(-(y 1)) • v + (y 0) • w, ?_⟩
    ext idx
    fin_cases idx
    · simp [φ, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_neg, dotProduct_smul, hJ.dotProduct_mulVec_self v, hvwJ]
    · simp [φ, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_neg, dotProduct_smul, hJ.dotProduct_mulVec_self w, hwv]
  have hUperp_dim : Module.finrank K Uperp = 2 * (k - 1) := by
    have hnr := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hnr
    change Module.finrank K (LinearMap.ker φ) = 2 * (k - 1)
    omega
  let bU : Module.Basis (Fin (2 * (k - 1))) K Uperp :=
    (Module.finBasis K Uperp).reindex (Fintype.equivFinOfCardEq (by simp [hUperp_dim]))
  let M' : Matrix (Fin (2 * (k - 1))) (Fin (2 * (k - 1))) K :=
    Matrix.of fun a b => (bU a : Fin (2 * k) → K) ⬝ᵥ (J.mulVec (bU b : Fin (2 * k) → K))
  have hM'_alt : IsAlternating M' :=
    ⟨fun a => hJ.dotProduct_mulVec_self (bU a : Fin (2 * k) → K),
     fun a b => hJ.dotProduct_mulVec_comm (bU a : Fin (2 * k) → K) (bU b : Fin (2 * k) → K)⟩
  obtain ⟨k', H', hk'le, hH'det, hH'eq⟩ := exists_congruent_stdAltBlock (2 * (k - 1)) M' hM'_alt
  let uVec : Fin (2 * (k - 1)) → (Fin (2 * k) → K) := fun b =>
    ∑ a : Fin (2 * (k - 1)), H' a b • (bU a : Fin (2 * k) → K)
  have huVec_mem : ∀ b, uVec b ∈ Uperp := fun b =>
    Submodule.sum_mem _ fun a _ => Uperp.smul_mem _ (bU a).2
  let cols : Fin (2 * k) → (Fin (2 * k) → K) := fun j =>
    if h0 : j.val = 0 then v
    else if h1 : j.val = 1 then w
    else uVec ⟨j.val - 2, by omega⟩
  have hcols_li : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c0 : K := c ⟨0, by omega⟩
    let c1 : K := c ⟨1, by omega⟩
    let cU : Fin (2 * (k - 1)) → K := fun b => c ⟨b.val + 2, by omega⟩
    have hsplit : ∑ j : Fin (2 * k), c j • cols j =
        c0 • v + c1 • w + ∑ b : Fin (2 * (k - 1)), cU b • uVec b := by
      let e : Fin 2 ⊕ Fin (2 * (k - 1)) ≃ Fin (2 * k) :=
        { toFun := fun s => match s with
            | Sum.inl i => ⟨i.val, by omega⟩
            | Sum.inr b => ⟨b.val + 2, by omega⟩
          invFun := fun j => if hj : j.val < 2 then Sum.inl ⟨j.val, hj⟩
            else Sum.inr ⟨j.val - 2, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl i => simp [i.isLt]
            | inr b =>
                have hnot : ¬ (b.val + 2 < 2) := by omega
                dsimp only
                simp only [hnot, ↓reduceDIte]
                congr 1
          right_inv := fun j => by
            by_cases hj : j.val < 2
            · simp [hj]
            · ext; simp [hj]; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_two]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine congrArg₂ (· + ·) ?_ ?_ <;> simp [e, cols, c0, c1]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hne0 : b.val + 2 ≠ 0 := by omega
        have hne1 : b.val + 2 ≠ 1 := by omega
        change c ⟨b.val + 2, by omega⟩ •
          (if h0 : b.val + 2 = 0 then v
           else if h1 : b.val + 2 = 1 then w
           else uVec ⟨b.val + 2 - 2, by omega⟩) =
          c ⟨b.val + 2, by omega⟩ • uVec b
        simp only [hne0, hne1, ↓reduceDIte]
        rfl
    rw [hsplit] at hc
    have hsumU : (∑ b : Fin (2 * (k - 1)), cU b • uVec b) ∈ Uperp :=
      Submodule.sum_mem _ fun b _ => Uperp.smul_mem _ (huVec_mem b)
    have hp1 : v ⬝ᵥ (J.mulVec (∑ b : Fin (2 * (k - 1)), cU b • uVec b)) = 0 := by
      have h0 := congrFun (LinearMap.mem_ker.mp hsumU) 0
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply] at h0
      exact h0
    have hp2 : w ⬝ᵥ (J.mulVec (∑ b : Fin (2 * (k - 1)), cU b • uVec b)) = 0 := by
      have h1 := congrFun (LinearMap.mem_ker.mp hsumU) 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hne, ↓reduceIte, Pi.zero_apply] at h1
      exact h1
    have hc1 : c1 = 0 := by
      have h := congrArg (fun x => v ⬝ᵥ (J.mulVec x)) hc
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        hJ.dotProduct_mulVec_self v, hvwJ, hp1] at h
      exact h
    have hc0 : c0 = 0 := by
      have h := congrArg (fun x => w ⬝ᵥ (J.mulVec x)) hc
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        hJ.dotProduct_mulVec_self w, hwv, hp2] at h
      exact h
    rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add] at hc
    have hrew : ∑ b : Fin (2 * (k - 1)), cU b • uVec b =
        ∑ a : Fin (2 * (k - 1)), ((H'.mulVec cU) a) • (bU a : Fin (2 * k) → K) := by
      simp only [uVec, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_smul]
      congr 1; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hrew] at hc
    have h1 : ∑ a : Fin (2 * (k - 1)), ((H'.mulVec cU) a) • bU a = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum, Submodule.coe_smul] using hc
    have hHcU : H'.mulVec cU = 0 :=
      funext (Fintype.linearIndependent_iff.mp bU.linearIndependent _ h1)
    have hcU0 : cU = 0 := by
      have hunit := isUnit_iff_ne_zero.mpr hH'det
      have h2 := congrArg (fun x => H'⁻¹.mulVec x) hHcU
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H' hunit] using h2
    intro j
    by_cases h0 : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext h0; simpa [this, c0] using hc0
    · by_cases h1 : j.val = 1
      · have : j = ⟨1, by omega⟩ := Fin.ext h1; simpa [this, c1] using hc1
      · have hjv : (j.val - 2) + 2 = j.val := by omega
        have hEq : (⟨(j.val - 2) + 2, by omega⟩ : Fin (2 * k)) = j := Fin.ext hjv
        have hval := congrFun hcU0 ⟨j.val - 2, by omega⟩
        simpa [cU, hEq] using hval
  let H : Matrix (Fin (2 * k)) (Fin (2 * k)) K := (Matrix.of cols)ᵀ
  have hH_det : H.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_ne_zero_of_linearIndependent_rows hcols_li
  have hcong : Hᵀ * J * H = stdAltBlock K (2 * k) (k' + 1) := by
    ext i j
    have hentry : (Hᵀ * J * H) i j = (cols i) ⬝ᵥ (J.mulVec (cols j)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [dotProduct, Matrix.mulVec, H, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Matrix.mul_apply]
    rw [hentry]
    have h1lt : 1 < 2 * (k' + 1) := by omega
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · simp [cols, hi0, hj0, hJ.dotProduct_mulVec_self v, stdAltBlock]
    · by_cases hj1 : j.val = 1
      · simp [cols, hi0, hj1, hvwJ, stdAltBlock, h1lt]
      · have hp : v ⬝ᵥ (J.mulVec (uVec ⟨j.val - 2, by omega⟩)) = 0 := by
          have h0 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨j.val - 2, by omega⟩)) 0
          dsimp only [φ] at h0; simpa using h0
        have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
        have hblk : stdAltBlock K (2 * k) (k' + 1) i j = 0 := by
          simp only [stdAltBlock, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
        rw [hblk]; simp only [cols, hi0, hj0, hj1, ↓reduceDIte, hp]
    · by_cases hi1 : i.val = 1
      · simp [cols, hi1, hj0, hwv, stdAltBlock, h1lt]
      · have hp : v ⬝ᵥ (J.mulVec (uVec ⟨i.val - 2, by omega⟩)) = 0 := by
          have h0 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨i.val - 2, by omega⟩)) 0
          dsimp only [φ] at h0; simpa using h0
        have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
        have hblk : stdAltBlock K (2 * k) (k' + 1) i j = 0 := by
          simp only [stdAltBlock, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
        rw [hblk]; simp only [cols, hi0, hi1, hj0, ↓reduceDIte, hJ.dotProduct_mulVec_comm _ v,
          hp, neg_zero]
    · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
      · simp [cols, hi1, hj1, hJ.dotProduct_mulVec_self w, stdAltBlock]
      · have hp : w ⬝ᵥ (J.mulVec (uVec ⟨j.val - 2, by omega⟩)) = 0 := by
          have h1 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨j.val - 2, by omega⟩)) 1
          dsimp only [φ] at h1
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simpa [hne] using h1
        have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
        have hblk : stdAltBlock K (2 * k) (k' + 1) i j = 0 := by
          simp only [stdAltBlock, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
        rw [hblk]
        simp only [cols, hi0, hj0, hj1, ↓reduceDIte]
        simp only [hi1, ↓reduceDIte]
        exact hp
      · have hp : w ⬝ᵥ (J.mulVec (uVec ⟨i.val - 2, by omega⟩)) = 0 := by
          have h1 := congrFun (LinearMap.mem_ker.mp (huVec_mem ⟨i.val - 2, by omega⟩)) 1
          dsimp only [φ] at h1
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simpa [hne] using h1
        have hdiv : ¬ (i.val / 2 = j.val / 2) := by omega
        have hblk : stdAltBlock K (2 * k) (k' + 1) i j = 0 := by
          simp only [stdAltBlock, Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun h => absurd h.2.2 hdiv
        rw [hblk]
        simp only [cols, hi0, hi1, hj0, ↓reduceDIte]
        simp only [hj1, ↓reduceDIte]
        rw [hJ.dotProduct_mulVec_comm _ w, hp, neg_zero]
      · let i' : Fin (2 * (k - 1)) := ⟨i.val - 2, by omega⟩
        let j' : Fin (2 * (k - 1)) := ⟨j.val - 2, by omega⟩
        have hcalc : (uVec i') ⬝ᵥ (J.mulVec (uVec j')) = (H'ᵀ * M' * H') i' j' := by
          simp only [uVec, Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct,
            smul_dotProduct, dotProduct_sum, dotProduct_smul, smul_eq_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm, Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [M', Matrix.of_apply]; ring
        simp only [cols, hi0, hi1, hj0, hj1, ↓reduceDIte]
        rw [hcalc, hH'eq]
        have h1 : i'.val < 2 * k' ∧ j'.val < 2 * k' ∧ i'.val / 2 = j'.val / 2 ↔
            i.val < 2 * (k' + 1) ∧ j.val < 2 * (k' + 1) ∧ i.val / 2 = j.val / 2 := by
          simp only [i', j']; omega
        have h2 : i'.val % 2 = i.val % 2 := by simp only [i']; omega
        have h3 : j'.val % 2 = j.val % 2 := by simp only [j']; omega
        simp only [stdAltBlock, Matrix.of_apply, h1, h2, h3]
  have hk'_eq : k' + 1 = k := by
    have hHT : Hᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hrank_lhs : (Hᵀ * J * H).rank = 2 * k := by
      rw [rank_mul_right_of_det_ne_zero _ hH_det, rank_mul_left_of_det_ne_zero hHT]
      have h1 : J = stdAltBlock K (2 * k) k := by
        ext i j; simp [J, stdSymplectic, stdAltBlock]
      rw [h1, rank_stdAltBlock le_rfl]
    have hrank_rhs : (stdAltBlock K (2 * k) (k' + 1)).rank = 2 * (k' + 1) :=
      rank_stdAltBlock (by omega)
    rw [hcong, hrank_rhs] at hrank_lhs
    omega
  refine ⟨H, hH_det, ?_, ?_, ?_⟩
  · rw [hcong, hk'_eq]
    ext i j; simp [stdAltBlock, stdSymplectic]
  · ext r; simp [H, cols]
  · ext r; simp [H, cols]

/-- **Invertible Core of Inline `Theorem 10` (`dim_le_of_stdSymplectic_add_det_ne_zero`):**
If `U ≤ altSubmodule K (2 * k)` satisfies `∀ X ∈ U, (J_{2k} + X).det ≠ 0` and
`|K| ≥ 2 * k - 1`, then `finrank K U ≤ k * (k - 1)` (valid in every characteristic,
including `char(K) = 2`, via `det_altBorderMat_adjugate_sq`). -/
theorem dim_le_of_stdSymplectic_add_det_ne_zero {K : Type*} [Field K] :
    ∀ (k : Nat), HasAtLeastCard K (2 * k - 1) →
      ∀ (U : Submodule K (Matrix (Fin (2 * k)) (Fin (2 * k)) K)),
        U ≤ altSubmodule K (2 * k) →
        (∀ X ∈ U, (stdSymplectic K k + X).det ≠ 0) →
        Module.finrank K U ≤ k * (k - 1)
  | 0, _, U, _, _ => by
      have h0 : Module.finrank K (Matrix (Fin (2 * 0)) (Fin (2 * 0)) K) = 0 := by
        simp [Module.finrank_matrix]
      have hle := Submodule.finrank_le U
      omega
  | 1, _, U, hUalt, hU => by
      have hbot : U = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro X hX
        have hXa : IsAlternating X := hUalt hX
        by_contra hne
        have h01 : X 0 1 ≠ 0 := by
          intro h0
          apply hne
          ext i j
          fin_cases i <;> fin_cases j
          · exact hXa.1 0
          · exact h0
          · change X 1 0 = 0
            rw [hXa.2 1 0, h0, neg_zero]
          · exact hXa.1 1
        have hmem : (-(X 0 1)⁻¹) • X ∈ U := U.smul_mem _ hX
        have hdet := hU _ hmem
        have h0 : (stdSymplectic K 1 + (-(X 0 1)⁻¹) • X).det = 0 := by
          rw [Matrix.det_fin_two]
          simp [stdSymplectic, hXa.1 0, hXa.1 1, hXa.2 1 0, inv_mul_cancel₀ h01]
        exact hdet h0
      rw [hbot, finrank_bot]
  | m + 2, hK, U, hUalt, hU => by
      classical
      let k := m + 2
      let J := stdSymplectic K k
      -- Step 1: Symplectic congruence killing `(0, 1)` on all of `U`.
      let v : Fin (2 * k) → K := Pi.single ⟨0, by omega⟩ 1
      let evalV : Matrix (Fin (2 * k)) (Fin (2 * k)) K →ₗ[K] (Fin (2 * k) → K) :=
        { toFun := fun X => X.mulVec v
          map_add' := fun A B => Matrix.add_mulVec A B v
          map_smul' := fun c A => Matrix.smul_mulVec c A v }
      have hJv_not : -(J.mulVec v) ∉ U.map evalV := by
        rintro ⟨X, hX, hEq⟩
        have hdet := hU X hX
        have hmul0 : (J + X).mulVec v = 0 := by
          rw [Matrix.add_mulVec]
          have : X.mulVec v = -(J.mulVec v) := hEq
          rw [this, add_neg_cancel]
        have hvne : v ≠ 0 := by
          intro h; have := congrFun h ⟨0, by omega⟩; simp [v] at this
        exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hmul0⟩)
      obtain ⟨w, hdw, hworth⟩ := exists_dotProduct_eq_one_and_orth (U.map evalV) hJv_not
      have hvw : v ⬝ᵥ (J.mulVec w) = 1 := by
        have hJ := isAlternating_stdSymplectic K k
        have hT : Jᵀ = -J := by ext a b; exact hJ.2 b a
        calc v ⬝ᵥ (J.mulVec w) = (Jᵀ.mulVec v) ⬝ᵥ w := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = (-(J.mulVec v)) ⬝ᵥ w := by rw [hT, Matrix.neg_mulVec]
          _ = w ⬝ᵥ (-(J.mulVec v)) := dotProduct_comm _ _
          _ = 1 := hdw
      obtain ⟨H, hHdet, hHsymp, hH0, hH1⟩ := exists_symplectic_with_first_two (by omega) v w hvw
      have hHTdet : Hᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      let eCong := mulLeftRightEquiv hHTdet hHdet
      let U' : Submodule K (Matrix (Fin (2 * k)) (Fin (2 * k)) K) := U.map eCong.toLinearMap
      have hdimU' : Module.finrank K U' = Module.finrank K U :=
        LinearEquiv.finrank_map_eq eCong U
      have hU'alt : U' ≤ altSubmodule K (2 * k) := by
        rintro _ ⟨X, hX, rfl⟩; exact (hUalt hX).congruence H
      have hU'det : ∀ X ∈ U', (J + X).det ≠ 0 := by
        rintro _ ⟨X, hX, rfl⟩
        change (J + Hᵀ * X * H).det ≠ 0
        have hEq : J + Hᵀ * X * H = Hᵀ * (J + X) * H := by
          rw [Matrix.mul_add, Matrix.add_mul, hHsymp]
        rw [hEq, Matrix.det_mul, Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero hHTdet (hU X hX)) hHdet
      have hU'01 : ∀ X ∈ U', X ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
        rintro _ ⟨X, hX, rfl⟩
        change (Hᵀ * X * H) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0
        have hXa : IsAlternating X := hUalt hX
        have hval : (Hᵀ * X * H) ⟨0, by omega⟩ ⟨1, by omega⟩ = v ⬝ᵥ (X.mulVec w) := by
          rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : Hᵀ ⟨0, by omega⟩ r = v r := by
            simpa [Matrix.col_apply] using congrFun hH0 r
          rw [hr]
          congr 1
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hc : H c ⟨1, by omega⟩ = w c := by
            simpa [Matrix.col_apply] using congrFun hH1 c
          rw [hc]
        rw [hval, hXa.dotProduct_mulVec_comm v w,
          hworth (X.mulVec v) ⟨X, hX, rfl⟩, neg_zero]
      -- Step 2: Ambient block decomposition on `U'`.
      let eBlk := fin2SumEvenEquiv (m + 1)
      let aAmb : Matrix (Fin (2 * k)) (Fin (2 * k)) K →ₗ[K] (Fin (2 * (m + 1)) → K) :=
        { toFun := fun X j => X ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let bAmb : Matrix (Fin (2 * k)) (Fin (2 * k)) K →ₗ[K] (Fin (2 * (m + 1)) → K) :=
        { toFun := fun X j => X ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let blkAmb : Matrix (Fin (2 * k)) (Fin (2 * k)) K →ₗ[K]
          Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
        { toFun := fun X i j => X ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let U1 : Submodule K (Matrix (Fin (2 * k)) (Fin (2 * k)) K) := U' ⊓ LinearMap.ker aAmb
      let W0 : Submodule K (Matrix (Fin (2 * k)) (Fin (2 * k)) K) := U1 ⊓ LinearMap.ker blkAmb
      have hnr1 : Module.finrank K (U'.map aAmb) + Module.finrank K U1 = Module.finrank K U' := by
        have h := LinearMap.finrank_range_add_finrank_ker (aAmb.comp U'.subtype)
        have hr : LinearMap.range (aAmb.comp U'.subtype) = U'.map aAmb := by
          ext x; simp [LinearMap.mem_range, Submodule.mem_map]
        have hk : Module.finrank K (LinearMap.ker (aAmb.comp U'.subtype)) = Module.finrank K U1 := by
          let ek : LinearMap.ker (aAmb.comp U'.subtype) ≃ₗ[K] U1 :=
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact LinearEquiv.finrank_eq ek
        rw [hr, hk] at h; exact h
      have hnr2 : Module.finrank K (U1.map blkAmb) + Module.finrank K W0 = Module.finrank K U1 := by
        have h := LinearMap.finrank_range_add_finrank_ker (blkAmb.comp U1.subtype)
        have hr : LinearMap.range (blkAmb.comp U1.subtype) = U1.map blkAmb := by
          ext x; simp [LinearMap.mem_range, Submodule.mem_map]
        have hk : Module.finrank K (LinearMap.ker (blkAmb.comp U1.subtype)) = Module.finrank K W0 := by
          let ek : LinearMap.ker (blkAmb.comp U1.subtype) ≃ₗ[K] W0 :=
            { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact LinearEquiv.finrank_eq ek
        rw [hr, hk] at h; exact h
      have hsub_altBorder : ∀ (X : Matrix (Fin (2 * k)) (Fin (2 * k)) K),
          X ∈ U' →
          (J + X).submatrix eBlk eBlk =
            altBorderMat (stdSymplectic K (m + 1) + blkAmb X) (aAmb X) (bAmb X) := by
        intro X hX
        have hXa : IsAlternating X := hU'alt hX
        have h01 := hU'01 X hX
        ext r c
        cases r with
        | inl r =>
            cases c with
            | inl c =>
                fin_cases r <;> fin_cases c
                · have h00 : X ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := hXa.1 ⟨0, by omega⟩
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₁₁, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                    stdSymplectic, Matrix.of_apply]
                  change (if 0 / 2 = 0 / 2 then if 0 % 2 = 0 ∧ 0 % 2 = 1 then 1
                    else if 0 % 2 = 1 ∧ 0 % 2 = 0 then -1 else 0 else 0) +
                    X ⟨0, by omega⟩ ⟨0, by omega⟩ = _
                  rw [h00]; simp
                · simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₁₁, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                    stdSymplectic, Matrix.of_apply]
                  change (if 0 / 2 = 1 / 2 then if 0 % 2 = 0 ∧ 1 % 2 = 1 then 1
                    else if 0 % 2 = 1 ∧ 1 % 2 = 0 then -1 else 0 else 0) +
                    X ⟨0, by omega⟩ ⟨1, by omega⟩ = _
                  rw [h01]; simp
                · have h10 : X ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
                    rw [hXa.2 ⟨1, by omega⟩ ⟨0, by omega⟩, h01, neg_zero]
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₁₁, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                    stdSymplectic, Matrix.of_apply]
                  change (if 1 / 2 = 0 / 2 then if 1 % 2 = 0 ∧ 0 % 2 = 1 then 1
                    else if 1 % 2 = 1 ∧ 0 % 2 = 0 then -1 else 0 else 0) +
                    X ⟨1, by omega⟩ ⟨0, by omega⟩ = _
                  rw [h10]; simp
                · have h11 : X ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := hXa.1 ⟨1, by omega⟩
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₁₁, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                    stdSymplectic, Matrix.of_apply]
                  change (if 1 / 2 = 1 / 2 then if 1 % 2 = 0 ∧ 1 % 2 = 1 then 1
                    else if 1 % 2 = 1 ∧ 1 % 2 = 0 then -1 else 0 else 0) +
                    X ⟨1, by omega⟩ ⟨1, by omega⟩ = _
                  rw [h11]; simp
            | inr c =>
                fin_cases r
                · have hdiv : ¬ (0 / 2 = (c.val + 2) / 2) := by omega
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₁₂, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                    stdSymplectic, Matrix.of_apply, aAmb, LinearMap.coe_mk]
                  change (if 0 / 2 = (c.val + 2) / 2 then _ else 0) +
                    X ⟨0, by omega⟩ ⟨c.val + 2, by omega⟩ =
                    if (0 : Fin 2) = 0 then X ⟨0, by omega⟩ ⟨c.val + 2, by omega⟩ else _
                  simp only [hdiv, ↓reduceIte, zero_add]
                · have hdiv : ¬ (1 / 2 = (c.val + 2) / 2) := by omega
                  have hne : (1 : Fin 2) ≠ 0 := by decide
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₁₂, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                    stdSymplectic, Matrix.of_apply, bAmb, LinearMap.coe_mk]
                  change (if 1 / 2 = (c.val + 2) / 2 then _ else 0) +
                    X ⟨1, by omega⟩ ⟨c.val + 2, by omega⟩ =
                    if (1 : Fin 2) = 0 then _ else X ⟨1, by omega⟩ ⟨c.val + 2, by omega⟩
                  simp only [hdiv, hne, ↓reduceIte, zero_add]
        | inr r =>
            cases c with
            | inl c =>
                fin_cases c
                · have hdiv : ¬ ((r.val + 2) / 2 = 0 / 2) := by omega
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply,
                    eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J, stdSymplectic, Matrix.of_apply,
                    aAmb, LinearMap.coe_mk]
                  change (if (r.val + 2) / 2 = 0 / 2 then _ else 0) +
                    X ⟨r.val + 2, by omega⟩ ⟨0, by omega⟩ =
                    -(if (0 : Fin 2) = 0 then X ⟨0, by omega⟩ ⟨r.val + 2, by omega⟩ else _)
                  simp only [hdiv, ↓reduceIte, zero_add]
                  exact hXa.2 ⟨r.val + 2, by omega⟩ ⟨0, by omega⟩
                · have hdiv : ¬ ((r.val + 2) / 2 = 1 / 2) := by omega
                  have hne : (1 : Fin 2) ≠ 0 := by decide
                  simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                    Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply,
                    eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J, stdSymplectic, Matrix.of_apply,
                    bAmb, LinearMap.coe_mk]
                  change (if (r.val + 2) / 2 = 1 / 2 then _ else 0) +
                    X ⟨r.val + 2, by omega⟩ ⟨1, by omega⟩ =
                    -(if (1 : Fin 2) = 0 then _ else X ⟨1, by omega⟩ ⟨r.val + 2, by omega⟩)
                  simp only [hdiv, hne, ↓reduceIte, zero_add]
                  exact hXa.2 ⟨r.val + 2, by omega⟩ ⟨1, by omega⟩
            | inr c =>
                have h1 : (r.val + 2) / 2 = (c.val + 2) / 2 ↔ r.val / 2 = c.val / 2 := by omega
                have h2 : (r.val + 2) % 2 = r.val % 2 := by omega
                have h3 : (c.val + 2) % 2 = c.val % 2 := by omega
                simp only [Matrix.submatrix_apply, Matrix.add_apply, altBorderMat,
                  Matrix.fromBlocks_apply₂₂, eBlk, fin2SumEvenEquiv, Equiv.coe_fn_mk, J,
                  stdSymplectic, Matrix.of_apply, blkAmb, LinearMap.coe_mk]
                change (if (r.val + 2) / 2 = (c.val + 2) / 2 then
                  if (r.val + 2) % 2 = 0 ∧ (c.val + 2) % 2 = 1 then 1
                  else if (r.val + 2) % 2 = 1 ∧ (c.val + 2) % 2 = 0 then -1 else 0 else 0) +
                  X ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩ = _
                simp only [h1, h2, h3]; rfl
      -- Step 3: Apply IH to `U1.map blkAmb`.
      have hD_alt : U1.map blkAmb ≤ altSubmodule K (2 * (m + 1)) := by
        rintro _ ⟨X, ⟨hX, _⟩, rfl⟩
        have hXa := hU'alt hX
        exact ⟨fun i => hXa.1 ⟨i.val + 2, by omega⟩,
               fun i j => hXa.2 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩⟩
      have hD_det : ∀ D ∈ U1.map blkAmb, (stdSymplectic K (m + 1) + D).det ≠ 0 := by
        rintro _ ⟨X, ⟨hX, hX1⟩, rfl⟩
        have hdetX := hU'det X hX
        have hdet_zero_a : ∀ (C' : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
            (v' : Fin (2 * (m + 1)) → K), (altBorderMat C' 0 v').det = C'.det := by
          intro C' v'
          let B' : Matrix (Fin 2) (Fin (2 * (m + 1))) K :=
            Matrix.of fun i j => if i = 0 then 0 else v' j
          let E : Matrix (Fin 2 ⊕ Fin (2 * (m + 1))) (Fin 2 ⊕ Fin (2 * (m + 1))) K :=
            Matrix.fromBlocks 1 0 (-B'ᵀ * stdSymplectic K 1) 1
          have hEdet : E.det = 1 := by simp [E]
          have hEprod : E * altBorderMat C' 0 v' =
              Matrix.fromBlocks (stdSymplectic K 1) B' 0 C' := by
            have hab : altBorderMat C' 0 v' = Matrix.fromBlocks (stdSymplectic K 1) B' (-B'ᵀ) C' :=
              rfl
            rw [hab]
            dsimp only [E]
            rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
            refine ⟨by simp, by simp, ?_, ?_⟩
            · have hJsq : stdSymplectic K 1 * stdSymplectic K 1 = -1 := by
                have h1 := stdSymplectic_mul_neg_self K 1
                rw [Matrix.mul_neg] at h1
                exact neg_eq_iff_eq_neg.mp h1
              rw [Matrix.mul_assoc, hJsq, Matrix.mul_neg, Matrix.mul_one, neg_neg, Matrix.one_mul,
                add_neg_cancel]
            · have hBJB : B'ᵀ * stdSymplectic K 1 * B' = 0 := by
                ext r c
                rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
                simp [B', stdSymplectic, Matrix.mul_apply, Fin.sum_univ_two]
              rw [Matrix.neg_mul, Matrix.neg_mul, hBJB, neg_zero, Matrix.one_mul, zero_add]
          have h1 := congrArg Matrix.det hEprod
          rw [Matrix.det_mul, hEdet, one_mul, Matrix.det_fromBlocks_zero₂₁,
            det_stdSymplectic, one_mul] at h1
          exact h1
        have hdet_eq : (J + X).det = (stdSymplectic K (m + 1) + blkAmb X).det := by
          rw [← Matrix.det_submatrix_equiv_self eBlk, hsub_altBorder X hX]
          have ha0 : aAmb X = 0 := hX1
          rw [ha0, hdet_zero_a]
        rw [← hdet_eq]
        exact hdetX
      have hK_pred : HasAtLeastCard K (2 * (m + 1) - 1) := hasAtLeastCard_mono hK (by omega)
      have hD_dim : Module.finrank K (U1.map blkAmb) ≤ (m + 1) * m := by
        simpa using dim_le_of_stdSymplectic_add_det_ne_zero (m + 1) hK_pred
          (U1.map blkAmb) hD_alt hD_det
      -- Step 4: `W0` injects into `K^{2(m+1)}` via `bAmb`, and `a(Y) ⬝ᵥ (J_{2m+2} *ᵥ b(X)) = 0`.
      have hbW0_inj : Function.Injective (bAmb.comp W0.subtype) := by
        intro ⟨X, ⟨hX, hX1⟩, hX0⟩ ⟨Y, ⟨hY, hY1⟩, hY0⟩ hEq
        have hXa := hU'alt hX
        have hYa := hU'alt hY
        apply Subtype.ext; change X = Y; ext i j
        have he : i = eBlk (eBlk.symm i) ∧ j = eBlk (eBlk.symm j) :=
          ⟨(eBlk.apply_symm_apply i).symm, (eBlk.apply_symm_apply j).symm⟩
        rw [he.1, he.2]
        cases eBlk.symm i with
        | inl ri =>
            cases eBlk.symm j with
            | inl cj =>
                fin_cases ri <;> fin_cases cj
                · change X ⟨0, by omega⟩ ⟨0, by omega⟩ = Y ⟨0, by omega⟩ ⟨0, by omega⟩
                  rw [hXa.1 ⟨0, by omega⟩, hYa.1 ⟨0, by omega⟩]
                · change X ⟨0, by omega⟩ ⟨1, by omega⟩ = Y ⟨0, by omega⟩ ⟨1, by omega⟩
                  rw [hU'01 X hX, hU'01 Y hY]
                · change X ⟨1, by omega⟩ ⟨0, by omega⟩ = Y ⟨1, by omega⟩ ⟨0, by omega⟩
                  rw [hXa.2 ⟨1, by omega⟩ ⟨0, by omega⟩, hYa.2 ⟨1, by omega⟩ ⟨0, by omega⟩,
                    hU'01 X hX, hU'01 Y hY]
                · change X ⟨1, by omega⟩ ⟨1, by omega⟩ = Y ⟨1, by omega⟩ ⟨1, by omega⟩
                  rw [hXa.1 ⟨1, by omega⟩, hYa.1 ⟨1, by omega⟩]
            | inr cj =>
                fin_cases ri
                · change X ⟨0, by omega⟩ ⟨cj.val + 2, by omega⟩ =
                    Y ⟨0, by omega⟩ ⟨cj.val + 2, by omega⟩
                  have h1 : X ⟨0, by omega⟩ ⟨cj.val + 2, by omega⟩ = 0 := congrFun hX1 cj
                  have h2 : Y ⟨0, by omega⟩ ⟨cj.val + 2, by omega⟩ = 0 := congrFun hY1 cj
                  rw [h1, h2]
                · change X ⟨1, by omega⟩ ⟨cj.val + 2, by omega⟩ =
                    Y ⟨1, by omega⟩ ⟨cj.val + 2, by omega⟩
                  exact congrFun hEq cj
        | inr ri =>
            cases eBlk.symm j with
            | inl cj =>
                fin_cases cj
                · change X ⟨ri.val + 2, by omega⟩ ⟨0, by omega⟩ =
                    Y ⟨ri.val + 2, by omega⟩ ⟨0, by omega⟩
                  have h1 : X ⟨0, by omega⟩ ⟨ri.val + 2, by omega⟩ = 0 := congrFun hX1 ri
                  have h2 : Y ⟨0, by omega⟩ ⟨ri.val + 2, by omega⟩ = 0 := congrFun hY1 ri
                  rw [hXa.2 ⟨ri.val + 2, by omega⟩ ⟨0, by omega⟩,
                    hYa.2 ⟨ri.val + 2, by omega⟩ ⟨0, by omega⟩, h1, h2]
                · change X ⟨ri.val + 2, by omega⟩ ⟨1, by omega⟩ =
                    Y ⟨ri.val + 2, by omega⟩ ⟨1, by omega⟩
                  rw [hXa.2 ⟨ri.val + 2, by omega⟩ ⟨1, by omega⟩,
                    hYa.2 ⟨ri.val + 2, by omega⟩ ⟨1, by omega⟩]
                  exact congrArg Neg.neg (congrFun hEq ri)
            | inr cj =>
                have h1 : X ⟨ri.val + 2, by omega⟩ ⟨cj.val + 2, by omega⟩ = 0 :=
                  congrFun (congrFun hX0 ri) cj
                have h2 : Y ⟨ri.val + 2, by omega⟩ ⟨cj.val + 2, by omega⟩ = 0 :=
                  congrFun (congrFun hY0 ri) cj
                simp [eBlk, fin2SumEvenEquiv, h1, h2]
      have horth : ∀ x ∈ U'.map aAmb,
          ∀ y ∈ (W0.map bAmb).map (stdSymplectic K (m + 1)).mulVecLin, x ⬝ᵥ y = 0 := by
        rintro _ ⟨Y, hY, rfl⟩ _ ⟨_, ⟨X, ⟨⟨hX, hX1⟩, hX0⟩, rfl⟩, rfl⟩
        let DY := blkAmb Y
        let aY := aAmb Y
        let bY := bAmb Y
        let bX := bAmb X
        let Cpoly : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) (Polynomial K) :=
          linearPolyMat (stdSymplectic K (m + 1)) DY
        let p : Polynomial K :=
          ∑ i : Fin (2 * (m + 1)), Polynomial.C (aY i) *
            (∑ j : Fin (2 * (m + 1)), Cpoly.adjugate i j * Polynomial.C (bX j))
        have hp_deg : p.natDegree ≤ 2 * m + 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun i _ => ?_⟩
          simp only [Function.comp_apply]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun j _ => ?_⟩
          simp only [Function.comp_apply]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, add_zero]
          have hle := natDegree_adjugate_le_of_entry_le_one Cpoly
            (natDegree_linearPolyMat_le_one (stdSymplectic K (m + 1)) DY) i j
          omega
        have hp_eval : ∀ s : K,
            p.eval s = aY ⬝ᵥ ((stdSymplectic K (m + 1) + s • DY).adjugate.mulVec bX) := by
          intro s
          simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hadj : (Polynomial.evalRingHom s).mapMatrix Cpoly.adjugate =
              (stdSymplectic K (m + 1) + s • DY).adjugate := by
            rw [RingHom.map_adjugate, map_eval_linearPolyMat]
          exact congrFun (congrFun hadj i) j
        have hp_vanish : ∀ s : K, s ≠ 0 → p.eval s = 0 := by
          intro s hs0
          let Cs : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
            stdSymplectic K (m + 1) + s • DY
          have hCs_alt : IsAlternating Cs :=
            (altSubmodule K (2 * (m + 1))).add_mem (isAlternating_stdSymplectic K (m + 1))
              ((altSubmodule K (2 * (m + 1))).smul_mem s
                ⟨fun i => (hU'alt hY).1 ⟨i.val + 2, by omega⟩,
                 fun i j => (hU'alt hY).2 ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩⟩)
          let α : K := Cs.det + s * s * (aY ⬝ᵥ (Cs.adjugate.mulVec bY))
          have hsq : ∀ t' : K, Cs.det * (J + (s • Y + t' • X)).det =
              (α + s * t' * p.eval s) ^ 2 := by
            intro t'
            have hmem : s • Y + t' • X ∈ U' :=
              U'.add_mem (U'.smul_mem s hY) (U'.smul_mem t' hX)
            have hdet_eq : (J + (s • Y + t' • X)).det =
                (altBorderMat Cs (s • aY) (s • bY + t' • bX)).det := by
              rw [← Matrix.det_submatrix_equiv_self eBlk, hsub_altBorder (s • Y + t' • X) hmem]
              have hblk : blkAmb (s • Y + t' • X) = s • DY := by
                rw [map_add, map_smul, map_smul]
                have hX0' : blkAmb X = 0 := hX0
                rw [hX0', smul_zero, add_zero]
              have ha : aAmb (s • Y + t' • X) = s • aY := by
                rw [map_add, map_smul, map_smul]
                have hX1' : aAmb X = 0 := hX1
                rw [hX1', smul_zero, add_zero]
              have hb : bAmb (s • Y + t' • X) = s • bY + t' • bX := by
                rw [map_add, map_smul, map_smul]
              rw [hblk, ha, hb]
            rw [hdet_eq, det_altBorderMat_adjugate_sq hCs_alt, hp_eval s]
            congr 1
            simp only [α, Cs, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
              dotProduct_add, dotProduct_smul, smul_eq_mul]
            ring
          by_cases hd0 : Cs.det = 0
          · have h0 : (α + s * 0 * p.eval s) ^ 2 = 0 := by rw [← hsq 0, hd0, zero_mul]
            have hα0 : α = 0 := by simpa using sq_eq_zero_iff.mp h0
            have h1 : (α + s * 1 * p.eval s) ^ 2 = 0 := by rw [← hsq 1, hd0, zero_mul]
            have hsp0 : s * p.eval s = 0 := by simpa [hα0] using sq_eq_zero_iff.mp h1
            exact (mul_eq_zero.mp hsp0).resolve_left hs0
          · by_contra hpne
            let t' : K := -(α * (s * p.eval s)⁻¹)
            have hmem : s • Y + t' • X ∈ U' :=
              U'.add_mem (U'.smul_mem s hY) (U'.smul_mem t' hX)
            have hdet_ne : (J + (s • Y + t' • X)).det ≠ 0 := hU'det _ hmem
            have hlin0 : α + s * t' * p.eval s = 0 := by
              have hsp : s * p.eval s ≠ 0 := mul_ne_zero hs0 hpne
              dsimp only [t']
              calc α + s * -(α * (s * p.eval s)⁻¹) * p.eval s
                  = α - α * ((s * p.eval s) * (s * p.eval s)⁻¹) := by ring
                _ = α - α * 1 := by rw [mul_inv_cancel₀ hsp]
                _ = 0 := by ring
            have hprod0 : Cs.det * (J + (s • Y + t' • X)).det = 0 := by
              rw [hsq t', hlin0, zero_pow (by decide)]
            exact (mul_ne_zero hd0 hdet_ne) hprod0
        have hp_zero : p = 0 :=
          poly_eq_zero_of_eval_ne_zero_eq_zero hK (by omega) hp_vanish
        have h0 := hp_eval 0
        rw [hp_zero, Polynomial.eval_zero, zero_smul, add_zero, adjugate_stdSymplectic,
          Matrix.neg_mulVec, dotProduct_neg] at h0
        exact neg_eq_zero.mp h0.symm
      have horth_dim := finrank_add_finrank_le_of_dotProduct_eq_zero
        (U'.map aAmb)
        ((W0.map bAmb).map (stdSymplectic K (m + 1)).mulVecLin)
        horth
      have hJ_inj : Function.Injective (stdSymplectic K (m + 1)).mulVecLin := by
        intro x₁ x₂ hx
        have hunit : IsUnit (stdSymplectic K (m + 1)).det := by
          rw [det_stdSymplectic]; exact isUnit_one
        have h1 := congrArg (fun z => (stdSymplectic K (m + 1))⁻¹.mulVec z) hx
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hunit] using h1
      have hJb_dim : Module.finrank K
          ((W0.map bAmb).map (stdSymplectic K (m + 1)).mulVecLin) = Module.finrank K W0 := by
        rw [finrank_map_of_injective _ hJ_inj]
        have h := LinearMap.finrank_range_add_finrank_ker (bAmb.comp W0.subtype)
        have hr : LinearMap.range (bAmb.comp W0.subtype) = W0.map bAmb := by
          ext x; simp [LinearMap.mem_range, Submodule.mem_map]
        rw [hr, LinearMap.ker_eq_bot.mpr hbW0_inj, finrank_bot, add_zero] at h
        exact h
      have hU'_sum : Module.finrank K U' =
          Module.finrank K (U'.map aAmb) +
          Module.finrank K (U1.map blkAmb) +
          Module.finrank K W0 := by omega
      have hcalc : 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1) := by ring
      have hgoal : (m + 2) * (m + 2 - 1) = (m + 2) * (m + 1) := rfl
      rw [hgoal]
      omega

/-- **Inline `0`-BB `Theorem 10` (`theorem10_alt_lower_rank_bound`):**
Let `s, n ∈ ℕ` with `s` even, `s ≤ n`, and `|K| ≥ n - 1` if `n` is even and `|K| ≥ n - 2` if `n`
is odd. Every affine subspace `S` of alternating `n × n` matrices with `RankGe S s` satisfies
`S.dim ≤ n * (n - 1) / 2 - s * s / 4` (valid in every characteristic, including `char = 2`). -/
theorem theorem10_alt_lower_rank_bound {K : Type*} [Field K] {n s : Nat}
    (hs_even : Even s) (hsn : s ≤ n)
    (hK : HasAtLeastCard K (if Even n then n - 1 else n - 2))
    {S : AffMatSubspace K n n}
    (hSalt : ∀ M, S.mem M → IsAlternating M)
    (hge : RankGe S s) :
    S.dim ≤ n * (n - 1) / 2 - s * s / 4 := by
  classical
  obtain ⟨t, hmin⟩ := exists_hasMinRank S
  obtain ⟨hge_t, M₀, hM₀_mem, hM₀_rank⟩ := hmin
  have hM₀_alt : IsAlternating M₀ := hSalt M₀ hM₀_mem
  obtain ⟨k, H, hk_le, hH_det, hH_eq⟩ := exists_congruent_stdAltBlock n M₀ hM₀_alt
  have hHT_det : Hᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have ht_eq : t = 2 * k := by
    rw [← hM₀_rank, ← rank_mul_right_of_det_ne_zero M₀ hH_det,
      ← rank_mul_left_of_det_ne_zero hHT_det, ← Matrix.mul_assoc, hH_eq, rank_stdAltBlock hk_le]
  have hst : s ≤ 2 * k := ht_eq ▸ hM₀_rank ▸ hge M₀ hM₀_mem
  have hK_k : HasAtLeastCard K (2 * k - 1) := by
    apply hasAtLeastCard_mono hK
    split_ifs with hn
    · omega
    · obtain ⟨q, hq⟩ : Odd n := Nat.not_even_iff_odd.mp hn
      omega
  let S1 : AffMatSubspace K n n := (S.rebase M₀).mapLR hHT_det hH_det
  have hdim1 : S1.dim = S.dim := (S.rebase M₀).dim_mapLR hHT_det hH_det
  have hbase1 : S1.base = stdAltBlock K n k := hH_eq
  have hS1_dir_alt : S1.dir ≤ altSubmodule K n := by
    rintro _ ⟨X, hX, rfl⟩
    have hX_alt : IsAlternating X := by
      have h1 : IsAlternating (M₀ + X) :=
        hSalt (M₀ + X) ((S.mem_rebase_iff hM₀_mem (M₀ + X)).mp (by simpa [AffMatSubspace.mem,
          AffMatSubspace.rebase] using hX))
      have h2 : X = (M₀ + X) - M₀ := by abel
      rw [h2]
      exact (altSubmodule K n).sub_mem h1 hM₀_alt
    exact hX_alt.congruence H
  have hge1 : RankGe S1 (2 * k) := by
    rw [← ht_eq]
    apply AffMatSubspace.rankGe_mapLR hHT_det hH_det
    intro M hM
    exact hge_t M ((S.mem_rebase_iff hM₀_mem M).mp hM)
  let ι := topLeftEmbed K (m := n) (n := n) (t := 2 * k)
  have hι_inj : Function.Injective ι := topLeftEmbed_injective hk_le hk_le
  let W_tl : Submodule K (Matrix (Fin n) (Fin n) K) := (altSubmodule K (2 * k)).map ι
  have hW_alt : W_tl ≤ altSubmodule K n := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · by_cases hi : i.val < 2 * k <;> simp [ι, topLeftEmbed, hi, hA.1]
    · by_cases hi : i.val < 2 * k <;> by_cases hj : j.val < 2 * k
      · simp only [ι, topLeftEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hi, hj,
          ↓reduceDIte]
        exact hA.2 _ _
      · simp [ι, topLeftEmbed, hi, hj]
      · simp [ι, topLeftEmbed, hi, hj]
      · simp [ι, topLeftEmbed, hi, hj]
  have hW_dim : Module.finrank K W_tl = (2 * k) * (2 * k - 1) / 2 := by
    rw [finrank_map_of_injective ι hι_inj, finrank_altSubmodule]
  let U : Submodule K (Matrix (Fin (2 * k)) (Fin (2 * k)) K) :=
    (S1.dir.comap ι) ⊓ altSubmodule K (2 * k)
  have hU_det : ∀ A ∈ U, (stdSymplectic K k + A).det ≠ 0 := by
    intro A hA
    have hmem : S1.mem (S1.base + ι A) := S1.add_mem hA.1
    have hrank_ge : 2 * k ≤ (S1.base + ι A).rank := hge1 _ hmem
    have hEq : S1.base + ι A = ι (stdSymplectic K k + A) := by
      ext i j
      rw [hbase1]
      by_cases hi : i.val < 2 * k <;> by_cases hj : j.val < 2 * k <;>
        simp [stdAltBlock, stdSymplectic, ι, topLeftEmbed, hi, hj]
    rw [hEq] at hrank_ge
    have hrank_le : (ι (stdSymplectic K k + A)).rank ≤ (stdSymplectic K k + A).rank :=
      rank_topLeftEmbed_le _
    have hfull : (stdSymplectic K k + A).rank = 2 * k :=
      le_antisymm (Matrix.rank_le_width _) (hrank_ge.trans hrank_le)
    have hker : LinearMap.ker (stdSymplectic K k + A).mulVecLin = ⊥ := by
      have hnr := LinearMap.finrank_range_add_finrank_ker (stdSymplectic K k + A).mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hnr
      have hrange : Module.finrank K (LinearMap.range (stdSymplectic K k + A).mulVecLin) = 2 * k :=
        hfull
      exact Submodule.finrank_eq_zero.mp (by omega)
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_mem : v ∈ LinearMap.ker (stdSymplectic K k + A).mulVecLin := hv0
    rw [hker, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  have hU_dim : Module.finrank K U ≤ k * (k - 1) :=
    dim_le_of_stdSymplectic_add_det_ne_zero k hK_k U inf_le_right hU_det
  have hinf_eq : S1.dir ⊓ W_tl = U.map ι := by
    ext X
    constructor
    · rintro ⟨hX1, ⟨A, hAalt, rfl⟩⟩; exact ⟨A, ⟨hX1, hAalt⟩, rfl⟩
    · rintro ⟨A, ⟨hA1, hAalt⟩, rfl⟩; exact ⟨hA1, ⟨A, hAalt, rfl⟩⟩
  have hinf_dim : Module.finrank K (↥(S1.dir ⊓ W_tl)) = Module.finrank K U := by
    rw [hinf_eq]; exact finrank_map_of_injective ι hι_inj U
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S1.dir W_tl
  have hsup_le : Module.finrank K (↥(S1.dir ⊔ W_tl)) ≤ n * (n - 1) / 2 := by
    have hle : S1.dir ⊔ W_tl ≤ altSubmodule K n := sup_le hS1_dir_alt hW_alt
    calc Module.finrank K (↥(S1.dir ⊔ W_tl))
        ≤ Module.finrank K (altSubmodule K n) := Submodule.finrank_mono hle
      _ = n * (n - 1) / 2 := finrank_altSubmodule K n
  have hk_arith : k * (k - 1) + k * k = (2 * k) * (2 * k - 1) / 2 := by
    cases k with
    | zero => simp
    | succ q =>
        have hsub : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
        have h1 : (2 * (q + 1)) * (2 * (q + 1) - 1) = 2 * ((q + 1) * (2 * q + 1)) := by
          rw [hsub]; ring
        rw [h1, Nat.mul_div_cancel_left _ (by decide)]
        have hsub2 : q + 1 - 1 = q := Nat.add_sub_cancel q 1
        rw [hsub2]; ring
  obtain ⟨l, rfl⟩ := hs_even
  have hl_le : l ≤ k := by omega
  have hsq : (l + l) * (l + l) / 4 = l * l := by
    have h1 : (l + l) * (l + l) = 4 * (l * l) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  have hll_le : l * l ≤ k * k := Nat.mul_le_mul hl_le hl_le
  have hdim_S1 : S1.dim ≤ n * (n - 1) / 2 - (l + l) * (l + l) / 4 := by
    change Module.finrank K S1.dir ≤ _
    omega
  omega

end PNP.Rubei24AffineRankRangeTheorem
