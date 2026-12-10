/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow-Matrix Calculus and the `ZMod d` XOR Lemma (`TZ '24`, Sections 2–3)

This module develops the unified complex/real `2 × 2` flow-matrix calculus and finite-group Fourier
preliminaries from Amnon Ta-Shma and Ron Zadicario, *The Expander Hitting Property When the Sets Are
Arbitrarily Unbalanced* (*APPROX/RANDOM 2024*, LIPIcs Vol. 317, Art. 31, pp. 31:1–31:22,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2024.31`; full version ECCC `TR24-118`,
https://eccc.weizmann.ac.il/report/2024/118/).

## Main Contents

1. **Finite Complex `ℓ₂` Space, Operator Norm, and Rank-One Identity (Section 2):**
   - Defines `cInner`, `cNormSq`, `cNorm`, `opNorm`, `rankOne`, and real-to-complex embedding
     `ofRealMat` on finite vertex sets `V`.
   - Proves Cauchy–Schwarz (`norm_cInner_le`), operator-norm subadditivity and submultiplicativity,
     adjoint invariance `opNorm Mᴴ = opNorm M`, the exact rank-one identity
     `opNorm (rankOne x y) = cNorm x * cNorm y`, and norm preservation for real matrices
     (`opNorm_ofRealMat_le`), unifying real and complex flow calculations under one `ℂ` API.
2. **Parallel/Orthogonal Projections and the `2 × 2` Flow Matrix (Section 3, Def. 3.1, Ex. 3.1, Claim 3.1):**
   - Defines `oneVec`, `projZero = J`, `projOne = I - J`, and `flowMat T i j = opNorm (Π_i T Π_j)`.
   - Proves `Example 3.1` (`flowMat_expander_le`), the division-free spectral residual decomposition
     `opNorm (G - (1 - lam) • projZero) ≤ lam`, and `Claim 3.1` (`flowMat_mul_le`).
3. **Non-Negative `2 × 2` Matrix Powers and Finite Telescoping (Lemmas 3.1–3.3):**
   - Proves the exact finite geometric-series telescoping identity
     `(1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 - x ^ m` (`finite_geom_telescope_le_one`), which
     holds unconditionally at `x = 1` without `0 / 0` division.
   - Proves `Lemma 3.1` (`tz24_lemma_3_1`), `Lemma 3.2` (`tz24_lemma_3_2`), and `Lemma 3.3`
     (`tz24_lemma_3_3`).
4. **Product-Projection Difference and Flow Progress (Lemmas 3.4–3.7, Def. 3.3, Cor. 3.1):**
   - Proves `Lemma 3.4` (`tz24_lemma_3_4`) and `Lemma 3.5` (`tz24_lemma_3_5`) uniformly over `ℂ`.
   - Proves `Lemma 3.6` (`tz24_lemma_3_6_lower`, `tz24_lemma_3_6_upper`), recursive flow sequence
     `flowSeq` (`Definition 3.3`), `Lemma 3.7` (`tz24_lemma_3_7`), and `Corollary 3.1`
     (`tz24_corollary_3_1`).
5. **Total Variation Distance and `ZMod d` XOR Lemma (Section 2, Lemma 2.1):**
   - Defines `tvDist`, `omegaD`, `zmodChar`, proves character orthogonality and Parseval over
     `ZMod d`, and establishes the information-theoretic XOR Lemma (`tz24_lemma_2_1_xor`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.TZ24FlowMatrixCalculusCore

open scoped BigOperators Matrix ComplexConjugate
open Finset

/-! ## Section 1: Finite Complex `ℓ₂` Space, Operator Norm, and Rank-One Matrices -/

section ComplexL2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard Hermitian inner product `⟨x, y⟩ = ∑ v, conj (x v) * y v` on `V → ℂ`. -/
noncomputable def cInner (x y : V → ℂ) : ℂ :=
  ∑ v : V, star (x v) * y v

/-- Squared Euclidean norm `‖x‖₂² = ∑ v, ‖x v‖²` on `V → ℂ`. -/
noncomputable def cNormSq (x : V → ℂ) : ℝ :=
  ∑ v : V, ‖x v‖ ^ 2

/-- Euclidean `ℓ₂` norm `‖x‖₂ = √(∑ v, ‖x v‖²)` on `V → ℂ`. -/
noncomputable def cNorm (x : V → ℂ) : ℝ :=
  Real.sqrt (cNormSq x)

/-- Squared norms are nonnegative. -/
theorem cNormSq_nonneg (x : V → ℂ) : 0 ≤ cNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Euclidean norms are nonnegative. -/
theorem cNorm_nonneg (x : V → ℂ) : 0 ≤ cNorm x :=
  Real.sqrt_nonneg _

/-- Squaring `cNorm` recovers `cNormSq`. -/
theorem cNorm_sq (x : V → ℂ) : cNorm x ^ 2 = cNormSq x :=
  Real.sq_sqrt (cNormSq_nonneg x)

/-- `cNormSq 0 = 0`. -/
theorem cNormSq_zero : cNormSq (0 : V → ℂ) = 0 := by
  simp [cNormSq]

/-- `cNorm 0 = 0`. -/
theorem cNorm_zero : cNorm (0 : V → ℂ) = 0 := by
  simp [cNorm, cNormSq_zero]

/-- `cNormSq x = 0` iff `x = 0`. -/
theorem cNormSq_eq_zero_iff (x : V → ℂ) : cNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext v
    have hv : ‖x v‖ ^ 2 = 0 := by
      have hle : ‖x v‖ ^ 2 ≤ cNormSq x :=
        Finset.single_le_sum (fun u _ => sq_nonneg ‖x u‖) (Finset.mem_univ v)
      linarith [sq_nonneg ‖x v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · rintro rfl
    exact cNormSq_zero

/-- `cNorm x = 0` iff `x = 0`. -/
theorem cNorm_eq_zero_iff (x : V → ℂ) : cNorm x = 0 ↔ x = 0 := by
  rw [cNorm, Real.sqrt_eq_zero (cNormSq_nonneg x), cNormSq_eq_zero_iff]

/-- Scaling a vector scales `cNormSq` by `‖c‖²`. -/
theorem cNormSq_smul (c : ℂ) (x : V → ℂ) : cNormSq (c • x) = ‖c‖ ^ 2 * cNormSq x := by
  unfold cNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Scaling a vector scales `cNorm` by `‖c‖`. -/
theorem cNorm_smul (c : ℂ) (x : V → ℂ) : cNorm (c • x) = ‖c‖ * cNorm x := by
  unfold cNorm
  rw [cNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- Self inner product equals `(cNormSq x : ℂ)`. -/
theorem cInner_self (x : V → ℂ) : cInner x x = (cNormSq x : ℂ) := by
  unfold cInner cNormSq
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- Hermitian conjugate symmetry of `cInner`. -/
theorem cInner_conj_symm (x y : V → ℂ) : star (cInner x y) = cInner y x := by
  unfold cInner
  rw [star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_comm]

/-- Right additivity of `cInner`. -/
theorem cInner_add_right (x y z : V → ℂ) : cInner x (y + z) = cInner x y + cInner x z := by
  unfold cInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by simp [mul_add]

/-- Left additivity of `cInner`. -/
theorem cInner_add_left (x y z : V → ℂ) : cInner (x + y) z = cInner x z + cInner y z := by
  unfold cInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by simp [add_mul]

/-- Right subtraction in `cInner`. -/
theorem cInner_sub_right (x y z : V → ℂ) : cInner x (y - z) = cInner x y - cInner x z := by
  unfold cInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by simp [mul_sub]

/-- Right scalar linearity of `cInner`. -/
theorem cInner_smul_right (x y : V → ℂ) (c : ℂ) : cInner x (c • y) = c * cInner x y := by
  unfold cInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Left conjugate-linearity of `cInner`. -/
theorem cInner_smul_left (x y : V → ℂ) (c : ℂ) : cInner (c • x) y = star c * cInner x y := by
  unfold cInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul, star_mul]; ring

/-- Matrix adjoint property: `⟨x, M y⟩ = ⟨Mᴴ x, y⟩`. -/
theorem cInner_mulVec (M : Matrix V V ℂ) (x y : V → ℂ) :
    cInner x (M *ᵥ y) = cInner (Mᴴ *ᵥ x) y := by
  unfold cInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  simp_rw [Finset.mul_sum, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [star_mul, star_star]
  ring

/-- **Cauchy–Schwarz inequality** on `V → ℂ`: `‖⟨x, y⟩‖ ≤ ‖x‖₂ · ‖y‖₂`. -/
theorem norm_cInner_le (x y : V → ℂ) : ‖cInner x y‖ ≤ cNorm x * cNorm y := by
  have h1 : ‖cInner x y‖ ≤ ∑ v : V, ‖x v‖ * ‖y v‖ := by
    calc ‖∑ v : V, star (x v) * y v‖
        ≤ ∑ v : V, ‖star (x v) * y v‖ := norm_sum_le _ _
      _ = ∑ v : V, ‖x v‖ * ‖y v‖ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [norm_mul, norm_star]
  have h2 : (∑ v : V, ‖x v‖ * ‖y v‖) ^ 2 ≤ cNormSq x * cNormSq y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => ‖x v‖) (fun v => ‖y v‖)
  have h3 : ∑ v : V, ‖x v‖ * ‖y v‖ ≤ cNorm x * cNorm y := by
    rw [cNorm, cNorm, ← Real.sqrt_mul (cNormSq_nonneg x)]
    exact Real.le_sqrt_of_sq_le h2
  exact h1.trans h3

/-- Expansion of `cNormSq (x + y)` in terms of `cInner`. -/
theorem cNormSq_add (x y : V → ℂ) :
    cNormSq (x + y) = cNormSq x + 2 * (cInner x y).re + cNormSq y := by
  have h : (cNormSq (x + y) : ℂ) = cInner (x + y) (x + y) := (cInner_self _).symm
  rw [cInner_add_left, cInner_add_right, cInner_add_right, cInner_self, cInner_self,
    ← cInner_conj_symm x y] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  linarith

/-- Pythagoras for orthogonal vectors in `V → ℂ`. -/
theorem cNormSq_add_of_orth (x y : V → ℂ) (h : cInner x y = 0) :
    cNormSq (x + y) = cNormSq x + cNormSq y := by
  rw [cNormSq_add, h, Complex.zero_re]
  ring

/-- **Minkowski's inequality** on `V → ℂ`: `‖x + y‖₂ ≤ ‖x‖₂ + ‖y‖₂`. -/
theorem cNorm_add_le (x y : V → ℂ) : cNorm (x + y) ≤ cNorm x + cNorm y := by
  have hre : (cInner x y).re ≤ cNorm x * cNorm y :=
    (Complex.re_le_norm _).trans (norm_cInner_le x y)
  have hsq : cNormSq (x + y) ≤ (cNorm x + cNorm y) ^ 2 := by
    rw [cNormSq_add, ← cNorm_sq x, ← cNorm_sq y]
    nlinarith
  unfold cNorm
  calc Real.sqrt (cNormSq (x + y)) ≤ Real.sqrt ((cNorm x + cNorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = cNorm x + cNorm y := Real.sqrt_sq (add_nonneg (cNorm_nonneg x) (cNorm_nonneg y))

/-- Negation preserves `cNorm`. -/
theorem cNorm_neg (x : V → ℂ) : cNorm (-x) = cNorm x := by
  have : -x = (-1 : ℂ) • x := by funext v; simp
  rw [this, cNorm_smul]
  simp

/-- Reverse triangle inequality for `cNorm`. -/
theorem cNorm_sub_ge (x y : V → ℂ) : cNorm x - cNorm y ≤ cNorm (x - y) := by
  have h := cNorm_add_le (x - y) y
  have heq : (x - y) + y = x := sub_add_cancel x y
  rw [heq] at h
  linarith

/-- Frobenius squared norm upper bound for matrix-vector multiplication. -/
theorem cNormSq_mulVec_le_frob (M : Matrix V V ℂ) (x : V → ℂ) :
    cNormSq (M *ᵥ x) ≤ (∑ u : V, ∑ v : V, ‖M u v‖ ^ 2) * cNormSq x := by
  unfold cNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  have h1 : ‖(M *ᵥ x) u‖ ≤ ∑ v : V, ‖M u v‖ * ‖x v‖ := by
    calc ‖∑ v : V, M u v * x v‖
        ≤ ∑ v : V, ‖M u v * x v‖ := norm_sum_le _ _
      _ = ∑ v : V, ‖M u v‖ * ‖x v‖ := Finset.sum_congr rfl fun v _ => norm_mul _ _
  have h2 : ‖(M *ᵥ x) u‖ ^ 2 ≤ (∑ v : V, ‖M u v‖ * ‖x v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (∑ v : V, ‖M u v‖ * ‖x v‖) ^ 2 ≤ (∑ v : V, ‖M u v‖ ^ 2) * ∑ v : V, ‖x v‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => ‖M u v‖) (fun v => ‖x v‖)
  exact h2.trans h3

/-- The spectral (`ℓ₂ → ℓ₂`) operator norm of a complex matrix `M : Matrix V V ℂ`. -/
noncomputable def opNorm (M : Matrix V V ℂ) : ℝ :=
  sSup { r : ℝ | ∃ x : V → ℂ, cNorm x ≤ 1 ∧ r = cNorm (M *ᵥ x) }

/-- The set defining `opNorm M` is always nonempty (witnessed by `x = 0`). -/
theorem opNorm_set_nonempty (M : Matrix V V ℂ) :
    { r : ℝ | ∃ x : V → ℂ, cNorm x ≤ 1 ∧ r = cNorm (M *ᵥ x) }.Nonempty :=
  ⟨0, 0, by simp [cNorm_zero], by simp [cNorm_zero]⟩

/-- The set defining `opNorm M` is always bounded above by the Frobenius norm. -/
theorem opNorm_set_bddAbove (M : Matrix V V ℂ) :
    BddAbove { r : ℝ | ∃ x : V → ℂ, cNorm x ≤ 1 ∧ r = cNorm (M *ᵥ x) } := by
  refine ⟨Real.sqrt (∑ u : V, ∑ v : V, ‖M u v‖ ^ 2), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  unfold cNorm
  apply Real.sqrt_le_sqrt
  have hsq : cNormSq x ≤ 1 := by
    rw [← cNorm_sq x]
    nlinarith [cNorm_nonneg x]
  calc cNormSq (M *ᵥ x) ≤ (∑ u : V, ∑ v : V, ‖M u v‖ ^ 2) * cNormSq x :=
        cNormSq_mulVec_le_frob M x
    _ ≤ (∑ u : V, ∑ v : V, ‖M u v‖ ^ 2) * 1 := by
        gcongr
    _ = ∑ u : V, ∑ v : V, ‖M u v‖ ^ 2 := mul_one _

/-- Operator norms are nonnegative. -/
theorem opNorm_nonneg (M : Matrix V V ℂ) : 0 ≤ opNorm M :=
  le_csSup (opNorm_set_bddAbove M) ⟨0, by simp [cNorm_zero], by simp [cNorm_zero]⟩

/-- For any unit-ball vector `cNorm x ≤ 1`, `cNorm (M *ᵥ x) ≤ opNorm M`. -/
theorem cNorm_mulVec_le_opNorm_of_le_one (M : Matrix V V ℂ) {x : V → ℂ} (hx : cNorm x ≤ 1) :
    cNorm (M *ᵥ x) ≤ opNorm M :=
  le_csSup (opNorm_set_bddAbove M) ⟨x, hx, rfl⟩

/-- Operator-norm bound for arbitrary vectors: `‖M x‖₂ ≤ ‖M‖ · ‖x‖₂`. -/
theorem cNorm_mulVec_le (M : Matrix V V ℂ) (x : V → ℂ) :
    cNorm (M *ᵥ x) ≤ opNorm M * cNorm x := by
  by_cases hx : cNorm x = 0
  · have hx0 : x = 0 := (cNorm_eq_zero_iff x).mp hx
    subst hx0
    simp [cNorm_zero]
  · have hpos : 0 < cNorm x := lt_of_le_of_ne (cNorm_nonneg x) (Ne.symm hx)
    set c : ℂ := (((cNorm x)⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = (cNorm x)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hunit : cNorm (c • x) ≤ 1 := by
      rw [cNorm_smul, hc_norm, inv_mul_cancel₀ hx]
    have hle := cNorm_mulVec_le_opNorm_of_le_one M hunit
    rw [Matrix.mulVec_smul, cNorm_smul, hc_norm] at hle
    have := mul_le_mul_of_nonneg_right hle hpos.le
    rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hx] at this

/-- Characterization of `opNorm M ≤ c`: iff `‖M x‖₂ ≤ c ‖x‖₂` for all `x`. -/
theorem opNorm_le_iff (M : Matrix V V ℂ) {c : ℝ} (hc : 0 ≤ c) :
    opNorm M ≤ c ↔ ∀ x : V → ℂ, cNorm (M *ᵥ x) ≤ c * cNorm x := by
  constructor
  · intro h x
    exact (cNorm_mulVec_le M x).trans (mul_le_mul_of_nonneg_right h (cNorm_nonneg x))
  · intro h
    refine csSup_le (opNorm_set_nonempty M) ?_
    rintro r ⟨x, hx, rfl⟩
    calc cNorm (M *ᵥ x) ≤ c * cNorm x := h x
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hx hc
      _ = c := mul_one c

/-- Operator norm of `0` is `0`. -/
theorem opNorm_zero : opNorm (0 : Matrix V V ℂ) = 0 := by
  apply le_antisymm _ (opNorm_nonneg _)
  rw [opNorm_le_iff _ le_rfl]
  intro x
  simp [cNorm_zero]

/-- Operator norm of `1` is at most `1`. -/
theorem opNorm_one_le : opNorm (1 : Matrix V V ℂ) ≤ 1 := by
  rw [opNorm_le_iff _ zero_le_one]
  intro x
  simp

/-- Triangle inequality for `opNorm`. -/
theorem opNorm_add_le (L M : Matrix V V ℂ) : opNorm (L + M) ≤ opNorm L + opNorm M := by
  rw [opNorm_le_iff _ (add_nonneg (opNorm_nonneg L) (opNorm_nonneg M))]
  intro x
  rw [Matrix.add_mulVec]
  calc cNorm (L *ᵥ x + M *ᵥ x) ≤ cNorm (L *ᵥ x) + cNorm (M *ᵥ x) := cNorm_add_le _ _
    _ ≤ opNorm L * cNorm x + opNorm M * cNorm x :=
        add_le_add (cNorm_mulVec_le L x) (cNorm_mulVec_le M x)
    _ = (opNorm L + opNorm M) * cNorm x := by ring

/-- Reverse triangle inequality for `opNorm`. -/
theorem opNorm_sub_ge (L M : Matrix V V ℂ) : opNorm L - opNorm M ≤ opNorm (L - M) := by
  have h := opNorm_add_le (L - M) M
  rw [sub_add_cancel] at h
  linarith

/-- Submultiplicativity of `opNorm`. -/
theorem opNorm_mul_le (L M : Matrix V V ℂ) : opNorm (L * M) ≤ opNorm L * opNorm M := by
  rw [opNorm_le_iff _ (mul_nonneg (opNorm_nonneg L) (opNorm_nonneg M))]
  intro x
  rw [← Matrix.mulVec_mulVec]
  calc cNorm (L *ᵥ (M *ᵥ x)) ≤ opNorm L * cNorm (M *ᵥ x) := cNorm_mulVec_le L _
    _ ≤ opNorm L * (opNorm M * cNorm x) :=
        mul_le_mul_of_nonneg_left (cNorm_mulVec_le M x) (opNorm_nonneg L)
    _ = (opNorm L * opNorm M) * cNorm x := by ring

/-- Submultiplicativity for powers: `opNorm (M ^ k) ≤ opNorm M ^ k` for `k ≥ 1` (and for `k = 0`
when `Nonempty V`). -/
theorem opNorm_pow_le_succ (M : Matrix V V ℂ) :
    ∀ k : ℕ, opNorm (M ^ (k + 1)) ≤ opNorm M ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact (opNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_pow_le_succ M k) (opNorm_nonneg M))

/-- Scalar multiplication commutes with matrix-vector product: `(c • M) *ᵥ x = c • (M *ᵥ x)`. -/
theorem smul_mulVec_eq (c : ℂ) (M : Matrix V V ℂ) (x : V → ℂ) :
    (c • M) *ᵥ x = c • (M *ᵥ x) := by
  funext u
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Scalar multiplication scales `opNorm` by `‖c‖`. -/
theorem opNorm_smul (c : ℂ) (M : Matrix V V ℂ) : opNorm (c • M) = ‖c‖ * opNorm M := by
  apply le_antisymm
  · rw [opNorm_le_iff _ (mul_nonneg (norm_nonneg c) (opNorm_nonneg M))]
    intro x
    rw [smul_mulVec_eq, cNorm_smul]
    calc ‖c‖ * cNorm (M *ᵥ x) ≤ ‖c‖ * (opNorm M * cNorm x) :=
          mul_le_mul_of_nonneg_left (cNorm_mulVec_le M x) (norm_nonneg c)
      _ = (‖c‖ * opNorm M) * cNorm x := by ring
  · by_cases hc : c = 0
    · subst hc; simp [opNorm_zero]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hinv : opNorm M ≤ ‖c‖⁻¹ * opNorm (c • M) := by
        rw [opNorm_le_iff _ (mul_nonneg (inv_nonneg.mpr hpos.le) (opNorm_nonneg _))]
        intro x
        have hx := cNorm_mulVec_le (c • M) x
        rw [smul_mulVec_eq, cNorm_smul] at hx
        have hmul := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
        linarith
      have := mul_le_mul_of_nonneg_left hinv hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

/-- Bilinear bound for `opNorm`: `‖⟨y, M x⟩‖ ≤ ‖M‖ · ‖y‖₂ · ‖x‖₂`. -/
theorem norm_cInner_mulVec_le (M : Matrix V V ℂ) (x y : V → ℂ) :
    ‖cInner y (M *ᵥ x)‖ ≤ opNorm M * cNorm y * cNorm x := by
  calc ‖cInner y (M *ᵥ x)‖ ≤ cNorm y * cNorm (M *ᵥ x) := norm_cInner_le y _
    _ ≤ cNorm y * (opNorm M * cNorm x) :=
        mul_le_mul_of_nonneg_left (cNorm_mulVec_le M x) (cNorm_nonneg y)
    _ = opNorm M * cNorm y * cNorm x := by ring

/-- Bilinear characterization of `opNorm M ≤ c`. -/
theorem opNorm_le_of_bilinear (M : Matrix V V ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : V → ℂ, ‖cInner y (M *ᵥ x)‖ ≤ c * cNorm y * cNorm x) : opNorm M ≤ c := by
  rw [opNorm_le_iff M hc]
  intro x
  have h1 := h x (M *ᵥ x)
  rw [cInner_self, Complex.norm_real, Real.norm_of_nonneg (cNormSq_nonneg _), ← cNorm_sq] at h1
  by_cases h0 : cNorm (M *ᵥ x) = 0
  · rw [h0]; exact mul_nonneg hc (cNorm_nonneg x)
  · have hpos : 0 < cNorm (M *ᵥ x) := lt_of_le_of_ne (cNorm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Adjoint invariance of the spectral operator norm: `‖Mᴴ‖ = ‖M‖`. -/
theorem opNorm_conjTranspose (M : Matrix V V ℂ) : opNorm Mᴴ = opNorm M := by
  have hle : ∀ A : Matrix V V ℂ, opNorm Aᴴ ≤ opNorm A := fun A => by
    apply opNorm_le_of_bilinear Aᴴ (opNorm_nonneg A)
    intro x y
    rw [cInner_mulVec, Matrix.conjTranspose_conjTranspose, ← norm_star, cInner_conj_symm]
    calc ‖cInner x (A *ᵥ y)‖ ≤ opNorm A * cNorm x * cNorm y := norm_cInner_mulVec_le A y x
      _ = opNorm A * cNorm y * cNorm x := by ring
  exact le_antisymm (hle M) (by simpa using hle Mᴴ)

/-- Operator norm bound for a diagonal matrix: if every entry satisfies `‖d v‖ ≤ c` (`c ≥ 0`),
then `opNorm (diagonal d) ≤ c`. -/
theorem opNorm_diagonal_le (d : V → ℂ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ v, ‖d v‖ ≤ c) :
    opNorm (Matrix.diagonal d) ≤ c := by
  rw [opNorm_le_iff _ hc]
  intro x
  have hsq : cNormSq (Matrix.diagonal d *ᵥ x) ≤ (c * cNorm x) ^ 2 := by
    rw [mul_pow, cNorm_sq]
    unfold cNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd v) 2) (sq_nonneg _)
  unfold cNorm
  calc Real.sqrt (cNormSq (Matrix.diagonal d *ᵥ x))
      ≤ Real.sqrt ((c * cNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = c * cNorm x := Real.sqrt_sq (mul_nonneg hc (cNorm_nonneg x))

/-- The rank-one outer product `x y^*` as a matrix `(x y^*)_{u,v} = x u * conj (y v)`. -/
def rankOne (x y : V → ℂ) : Matrix V V ℂ :=
  fun u v => x u * star (y v)

/-- Action of a rank-one matrix on a vector: `(x y^*) z = ⟨y, z⟩ · x`. -/
theorem rankOne_mulVec (x y z : V → ℂ) : rankOne x y *ᵥ z = cInner y z • x := by
  funext u
  simp only [rankOne, Matrix.mulVec, dotProduct, cInner, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Left multiplication of a rank-one matrix by an operator: `M (x y^*) = (M x) y^*`. -/
theorem mul_rankOne (M : Matrix V V ℂ) (x y : V → ℂ) :
    M * rankOne x y = rankOne (M *ᵥ x) y := by
  ext u v
  simp only [Matrix.mul_apply, rankOne, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => by ring

/-- Right multiplication of a rank-one matrix by an operator: `(x y^*) M = x (Mᴴ y)^*`. -/
theorem rankOne_mul (x y : V → ℂ) (M : Matrix V V ℂ) :
    rankOne x y * M = rankOne x (Mᴴ *ᵥ y) := by
  ext u v
  simp only [Matrix.mul_apply, rankOne, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => by simp only [star_mul, star_star]; ring

/-- Sandwiching an operator between rank-one matrices:
`(a b^*) T (c d^*) = ⟨b, T c⟩ · (a d^*)`. -/
theorem rankOne_mul_mul_rankOne (a b c d : V → ℂ) (T : Matrix V V ℂ) :
    rankOne a b * T * rankOne c d = cInner b (T *ᵥ c) • rankOne a d := by
  rw [Matrix.mul_assoc, mul_rankOne]
  ext u v
  simp only [Matrix.mul_apply, rankOne, Matrix.smul_apply, smul_eq_mul, cInner]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => by ring

/-- **Rank-one operator norm identity (`TZ '24`, Section 2):** `‖x y^*‖ = ‖x‖₂ · ‖y‖₂`. -/
theorem opNorm_rankOne (x y : V → ℂ) : opNorm (rankOne x y) = cNorm x * cNorm y := by
  apply le_antisymm
  · rw [opNorm_le_iff _ (mul_nonneg (cNorm_nonneg x) (cNorm_nonneg y))]
    intro z
    rw [rankOne_mulVec, cNorm_smul]
    calc ‖cInner y z‖ * cNorm x ≤ (cNorm y * cNorm z) * cNorm x :=
          mul_le_mul_of_nonneg_right (norm_cInner_le y z) (cNorm_nonneg x)
      _ = (cNorm x * cNorm y) * cNorm z := by ring
  · by_cases hy : cNorm y = 0
    · rw [hy, mul_zero]; exact opNorm_nonneg _
    · have hpos : 0 < cNorm y := lt_of_le_of_ne (cNorm_nonneg y) (Ne.symm hy)
      set z : V → ℂ := ((cNorm y)⁻¹ : ℝ) • y
      have hz_norm : cNorm z = 1 := by
        have : z = (((cNorm y)⁻¹ : ℝ) : ℂ) • y := by funext v; simp [z]
        rw [this, cNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hy]
      have hle := cNorm_mulVec_le_opNorm_of_le_one (rankOne x y) hz_norm.le
      rw [rankOne_mulVec, cNorm_smul] at hle
      have hinner : cInner y z = (cNorm y : ℂ) := by
        have : z = (((cNorm y)⁻¹ : ℝ) : ℂ) • y := by funext v; simp [z]
        rw [this, cInner_smul_right, cInner_self, ← cNorm_sq y]
        push_cast
        field_simp [hy]
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_comm] at hle
      exact hle

/-- Real-to-complex matrix embedding `M ↦ M.map Complex.ofReal`. -/
def ofRealMat (M : Matrix V V ℝ) : Matrix V V ℂ :=
  M.map Complex.ofReal

/-- Matrix multiplication commutes with `ofRealMat`. -/
theorem ofRealMat_mul (L M : Matrix V V ℝ) :
    ofRealMat (L * M) = ofRealMat L * ofRealMat M := by
  ext u v
  simp [ofRealMat, Matrix.mul_apply]

/-- Conjugate transpose of an embedded real matrix is the embedded transpose. -/
theorem ofRealMat_conjTranspose (M : Matrix V V ℝ) :
    (ofRealMat M)ᴴ = ofRealMat Mᵀ := by
  ext u v
  simp [ofRealMat]

/-- Action of `ofRealMat M` splits cleanly into real and imaginary parts. -/
theorem ofRealMat_mulVec_re_im (M : Matrix V V ℝ) (z : V → ℂ) (u : V) :
    ((ofRealMat M *ᵥ z) u).re = (M *ᵥ (fun v => (z v).re)) u ∧
    ((ofRealMat M *ᵥ z) u).im = (M *ᵥ (fun v => (z v).im)) u := by
  simp [ofRealMat, Matrix.mulVec, dotProduct]

/-- **Unified complex/real operator-norm bridge:** any real `L₂` bound on `M : Matrix V V ℝ`
transfers verbatim to `opNorm (ofRealMat M)` over `ℂ`. -/
theorem opNorm_ofRealMat_le (M : Matrix V V ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : V → ℝ, ∑ u : V, (M *ᵥ x) u ^ 2 ≤ c ^ 2 * ∑ u : V, x u ^ 2) :
    opNorm (ofRealMat M) ≤ c := by
  rw [opNorm_le_iff _ hc]
  intro z
  have hsq : cNormSq (ofRealMat M *ᵥ z) ≤ (c * cNorm z) ^ 2 := by
    have hsplit : ∀ w : V → ℂ, cNormSq w = ∑ u : V, (w u).re ^ 2 + ∑ u : V, (w u).im ^ 2 := by
      intro w
      unfold cNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsplit (ofRealMat M *ᵥ z), mul_pow, cNorm_sq, hsplit z]
    have hre : ∑ u : V, ((ofRealMat M *ᵥ z) u).re ^ 2 =
        ∑ u : V, (M *ᵥ (fun v => (z v).re)) u ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [(ofRealMat_mulVec_re_im M z u).1]
    have him : ∑ u : V, ((ofRealMat M *ᵥ z) u).im ^ 2 =
        ∑ u : V, (M *ᵥ (fun v => (z v).im)) u ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [(ofRealMat_mulVec_re_im M z u).2]
    rw [hre, him, mul_add]
    exact add_le_add (h _) (h _)
  unfold cNorm
  calc Real.sqrt (cNormSq (ofRealMat M *ᵥ z)) ≤ Real.sqrt ((c * cNorm z) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = c * cNorm z := Real.sqrt_sq (mul_nonneg hc (cNorm_nonneg z))

end ComplexL2

/-! ## Section 2: Parallel/Orthogonal Projections and the `2 × 2` Flow Matrix -/

section FlowMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized all-ones vector `1_V = (1 / √|V|, …, 1 / √|V|) ∈ ℂ^V`. -/
noncomputable def oneVec (V : Type*) [Fintype V] : V → ℂ :=
  fun _ => ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)

/-- The normalized all-ones vector has unit `ℓ₂` norm on any nonempty finite type. -/
theorem cNormSq_oneVec [Nonempty V] : cNormSq (oneVec V) = 1 := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  unfold cNormSq oneVec
  simp only [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (Fintype.card V : ℝ))]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, inv_pow, Real.sq_sqrt hpos.le,
    mul_inv_cancel₀ hpos.ne']

/-- `cNorm (oneVec V) = 1` on any nonempty finite type. -/
theorem cNorm_oneVec [Nonempty V] : cNorm (oneVec V) = 1 := by
  rw [cNorm, cNormSq_oneVec, Real.sqrt_one]

/-- Parallel projection `Π₀ = J = 1_V 1_V^*` onto `Span{1_V}`. -/
noncomputable def projZero (V : Type*) [Fintype V] : Matrix V V ℂ :=
  rankOne (oneVec V) (oneVec V)

/-- Orthogonal projection `Π₁ = I - J` onto `Span{1_V}^⊥`. -/
noncomputable def projOne (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℂ :=
  1 - projZero V

/-- Indexed subspace projection `Π_0 = projZero V`, `Π_1 = projOne V`. -/
noncomputable def projSub (V : Type*) [Fintype V] [DecidableEq V] (b : Fin 2) : Matrix V V ℂ :=
  if b = 0 then projZero V else projOne V

/-- Every entry of `projZero V` equals `1 / |V|`. -/
theorem projZero_apply [Nonempty V] (u v : V) :
    projZero V u v = ((1 / (Fintype.card V : ℝ) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  simp only [projZero, rankOne, oneVec, Complex.star_def, Complex.conj_ofReal]
  norm_cast
  rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]

/-- `Π₀ + Π₁ = I`. -/
theorem projZero_add_projOne : projZero V + projOne V = 1 :=
  add_sub_cancel _ _

/-- `Π₀ᴴ = Π₀`. -/
theorem projZero_conjTranspose : (projZero V)ᴴ = projZero V := by
  ext u v
  simp [projZero, rankOne, oneVec]

/-- `Π₁ᴴ = Π₁`. -/
theorem projOne_conjTranspose : (projOne V)ᴴ = projOne V := by
  simp [projOne, projZero_conjTranspose]

/-- `Π₀ *ᵥ 1_V = 1_V`. -/
theorem projZero_mulVec_oneVec [Nonempty V] : projZero V *ᵥ oneVec V = oneVec V := by
  rw [projZero, rankOne_mulVec, cInner_self, cNormSq_oneVec]
  simp

/-- `Π₁ *ᵥ 1_V = 0`. -/
theorem projOne_mulVec_oneVec [Nonempty V] : projOne V *ᵥ oneVec V = 0 := by
  rw [projOne, Matrix.sub_mulVec, Matrix.one_mulVec, projZero_mulVec_oneVec, sub_self]

/-- `Π₀ Π₀ = Π₀`. -/
theorem projZero_mul_projZero [Nonempty V] : projZero V * projZero V = projZero V := by
  show projZero V * rankOne (oneVec V) (oneVec V) = projZero V
  rw [mul_rankOne, projZero_mulVec_oneVec]
  rfl

/-- `Π₀ Π₁ = 0`. -/
theorem projZero_mul_projOne [Nonempty V] : projZero V * projOne V = 0 := by
  rw [projOne, mul_sub, mul_one, projZero_mul_projZero, sub_self]

/-- `Π₁ Π₀ = 0`. -/
theorem projOne_mul_projZero [Nonempty V] : projOne V * projZero V = 0 := by
  rw [projOne, sub_mul, one_mul, projZero_mul_projZero, sub_self]

/-- `Π₁ Π₁ = Π₁`. -/
theorem projOne_mul_projOne [Nonempty V] : projOne V * projOne V = projOne V := by
  rw [projOne, sub_mul, one_mul, mul_sub, mul_one, projZero_mul_projZero, sub_self, sub_zero]

/-- `projSub V b` is idempotent for `b ∈ {0, 1}`. -/
theorem projSub_mul_self [Nonempty V] (b : Fin 2) : projSub V b * projSub V b = projSub V b := by
  fin_cases b
  · simpa [projSub] using projZero_mul_projZero (V := V)
  · simpa [projSub] using projOne_mul_projOne (V := V)

/-- `Π₀ x` and `Π₁ y` are orthogonal for all `x, y`. -/
theorem cInner_projZero_projOne [Nonempty V] (x y : V → ℂ) :
    cInner (projZero V *ᵥ x) (projOne V *ᵥ y) = 0 := by
  rw [cInner_mulVec, projOne_conjTranspose, Matrix.mulVec_mulVec, projOne_mul_projZero]
  simp [cInner]

/-- `Π₁ x` is orthogonal to `1_V`. -/
theorem cInner_oneVec_projOne [Nonempty V] (x : V → ℂ) :
    cInner (oneVec V) (projOne V *ᵥ x) = 0 := by
  rw [← projZero_mulVec_oneVec (V := V)]
  exact cInner_projZero_projOne (oneVec V) x

/-- Pythagoras decomposition `‖x‖₂² = ‖Π₀ x‖₂² + ‖Π₁ x‖₂²`. -/
theorem pythagoras_proj [Nonempty V] (x : V → ℂ) :
    cNormSq x = cNormSq (projZero V *ᵥ x) + cNormSq (projOne V *ᵥ x) := by
  have hx : x = projZero V *ᵥ x + projOne V *ᵥ x := by
    rw [← Matrix.add_mulVec, projZero_add_projOne, Matrix.one_mulVec]
  conv_lhs => rw [hx]
  exact cNormSq_add_of_orth _ _ (cInner_projZero_projOne x x)

/-- `opNorm (projZero V) = 1`. -/
theorem opNorm_projZero [Nonempty V] : opNorm (projZero V) = 1 := by
  rw [projZero, opNorm_rankOne, cNorm_oneVec, mul_one]

/-- `opNorm (projOne V) ≤ 1`. -/
theorem opNorm_projOne_le [Nonempty V] : opNorm (projOne V) ≤ 1 := by
  rw [opNorm_le_iff _ zero_le_one]
  intro x
  rw [one_mul]
  unfold cNorm
  apply Real.sqrt_le_sqrt
  linarith [pythagoras_proj x, cNormSq_nonneg (projZero V *ᵥ x)]

/-- `Π₀ T Π₀` is the scalar multiple `⟨1_V, T 1_V⟩ · Π₀`. -/
theorem projZero_mul_mul_projZero (T : Matrix V V ℂ) :
    projZero V * T * projZero V = cInner (oneVec V) (T *ᵥ oneVec V) • projZero V :=
  rankOne_mul_mul_rankOne _ _ _ _ T

/-- Exact formula `‖Π₀ T Π₀‖ = ‖⟨1_V, T 1_V⟩‖`. -/
theorem opNorm_projZero_mul_projZero [Nonempty V] (T : Matrix V V ℂ) :
    opNorm (projZero V * T * projZero V) = ‖cInner (oneVec V) (T *ᵥ oneVec V)‖ := by
  rw [projZero_mul_mul_projZero, opNorm_smul, opNorm_projZero, mul_one]

/-- Exact formula `‖Π₁ T Π₀‖ = ‖Π₁ (T 1_V)‖₂`. -/
theorem opNorm_projOne_mul_projZero [Nonempty V] (T : Matrix V V ℂ) :
    opNorm (projOne V * T * projZero V) = cNorm (projOne V *ᵥ (T *ᵥ oneVec V)) := by
  rw [projZero, Matrix.mul_assoc, mul_rankOne, mul_rankOne, opNorm_rankOne, cNorm_oneVec, mul_one]

/-- Exact formula `‖Π₀ T Π₁‖ = ‖Π₁ (Tᴴ 1_V)‖₂`. -/
theorem opNorm_projZero_mul_projOne [Nonempty V] (T : Matrix V V ℂ) :
    opNorm (projZero V * T * projOne V) = cNorm (projOne V *ᵥ (Tᴴ *ᵥ oneVec V)) := by
  rw [← opNorm_conjTranspose]
  have h : (projZero V * T * projOne V)ᴴ = projOne V * Tᴴ * projZero V := by
    simp [Matrix.conjTranspose_mul, projZero_conjTranspose, projOne_conjTranspose, Matrix.mul_assoc]
  rw [h, opNorm_projOne_mul_projZero]

/-- **The `2 × 2` flow matrix (`TZ '24`, Definition 3.1):**
`(flowMat T) i j = ‖Π_i T Π_j‖` for `i, j ∈ Fin 2`. -/
noncomputable def flowMat (T : Matrix V V ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => opNorm (projSub V i * T * projSub V j)

/-- Entry-wise nonnegativity predicate for `2 × 2` real matrices. -/
def NonnegMat (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j : Fin 2, 0 ≤ A i j

/-- Entry-wise inequality `A ≤_{e.w.} B` for `2 × 2` real matrices. -/
def EntryLe (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j : Fin 2, A i j ≤ B i j

/-- Every entry of `flowMat T` is nonnegative. -/
theorem flowMat_nonneg (T : Matrix V V ℂ) : NonnegMat (flowMat T) :=
  fun _ _ => opNorm_nonneg _

/-- `(flowMat T) 0 0 = ‖⟨1_V, T 1_V⟩‖`. -/
theorem flowMat_zero_zero [Nonempty V] (T : Matrix V V ℂ) :
    flowMat T 0 0 = ‖cInner (oneVec V) (T *ᵥ oneVec V)‖ := by
  simpa [flowMat, projSub] using opNorm_projZero_mul_projZero T

/-- `(flowMat T) 1 0 = ‖Π₁ (T 1_V)‖₂`. -/
theorem flowMat_one_zero [Nonempty V] (T : Matrix V V ℂ) :
    flowMat T 1 0 = cNorm (projOne V *ᵥ (T *ᵥ oneVec V)) := by
  simpa [flowMat, projSub] using opNorm_projOne_mul_projZero T

/-- `(flowMat T) 0 1 = ‖Π₁ (Tᴴ 1_V)‖₂`. -/
theorem flowMat_zero_one [Nonempty V] (T : Matrix V V ℂ) :
    flowMat T 0 1 = cNorm (projOne V *ᵥ (Tᴴ *ᵥ oneVec V)) := by
  simpa [flowMat, projSub] using opNorm_projZero_mul_projOne T

/-- Reflexivity of `EntryLe`. -/
theorem EntryLe.refl (A : Matrix (Fin 2) (Fin 2) ℝ) : EntryLe A A :=
  fun _ _ => le_rfl

/-- Transitivity of `EntryLe`. -/
theorem EntryLe.trans {A B C : Matrix (Fin 2) (Fin 2) ℝ} (h1 : EntryLe A B) (h2 : EntryLe B C) :
    EntryLe A C :=
  fun i j => (h1 i j).trans (h2 i j)

/-- Product of two nonnegative `2 × 2` matrices is nonnegative. -/
theorem NonnegMat.mul {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : NonnegMat A) (hB : NonnegMat B) :
    NonnegMat (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- Identity `2 × 2` matrix is nonnegative. -/
theorem nonnegMat_one : NonnegMat (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun i j => by
  fin_cases i <;> fin_cases j <;> simp

/-- Power of a nonnegative `2 × 2` matrix is nonnegative. -/
theorem NonnegMat.pow {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : NonnegMat A) :
    ∀ k : ℕ, NonnegMat (A ^ k)
  | 0 => nonnegMat_one
  | k + 1 => by rw [pow_succ]; exact (hA.pow k).mul hA

/-- Monotonicity of `2 × 2` matrix multiplication under `EntryLe` for nonnegative matrices. -/
theorem EntryLe.mul {A A' B B' : Matrix (Fin 2) (Fin 2) ℝ}
    (hA0 : NonnegMat A) (hB0 : NonnegMat B) (hA : EntryLe A A') (hB : EntryLe B B') :
    EntryLe (A * B) (A' * B') := fun i j => by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul (hA i k) (hB k j) (hB0 k j) ((hA0 i k).trans (hA i k))

/-- Monotonicity of `2 × 2` matrix powers under `EntryLe`. -/
theorem EntryLe.pow {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA0 : NonnegMat A) (hAB : EntryLe A B) :
    ∀ k : ℕ, EntryLe (A ^ k) (B ^ k)
  | 0 => EntryLe.refl 1
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact EntryLe.mul (hA0.pow k) hA0 (hAB.pow hA0 k) hAB

/-- **Submultiplicativity of the flow matrix (`TZ '24`, Claim 3.1 / Beck):**
`flowMat (L * M) ≤_{e.w.} flowMat L * flowMat M`. -/
theorem flowMat_mul_le [Nonempty V] (L M : Matrix V V ℂ) :
    EntryLe (flowMat (L * M)) (flowMat L * flowMat M) := fun i j => by
  have hdecomp : projSub V i * (L * M) * projSub V j =
      (projSub V i * L * projSub V 0) * (projSub V 0 * M * projSub V j) +
      (projSub V i * L * projSub V 1) * (projSub V 1 * M * projSub V j) := by
    have h0 : projSub V 0 * projSub V 0 = projSub V 0 := projSub_mul_self 0
    have h1 : projSub V 1 * projSub V 1 = projSub V 1 := projSub_mul_self 1
    have hsum : projSub V 0 + projSub V 1 = 1 := by
      simpa [projSub] using projZero_add_projOne (V := V)
    calc projSub V i * (L * M) * projSub V j
        = projSub V i * L * (projSub V 0 + projSub V 1) * M * projSub V j := by
            rw [hsum, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = projSub V i * L * (projSub V 0 * projSub V 0) * M * projSub V j +
          projSub V i * L * (projSub V 1 * projSub V 1) * M * projSub V j := by
            rw [h0, h1, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      _ = (projSub V i * L * projSub V 0) * (projSub V 0 * M * projSub V j) +
          (projSub V i * L * projSub V 1) * (projSub V 1 * M * projSub V j) := by
            simp only [Matrix.mul_assoc]
  rw [flowMat, hdecomp, Matrix.mul_apply, Fin.sum_univ_two]
  calc opNorm ((projSub V i * L * projSub V 0) * (projSub V 0 * M * projSub V j) +
        (projSub V i * L * projSub V 1) * (projSub V 1 * M * projSub V j))
      ≤ opNorm ((projSub V i * L * projSub V 0) * (projSub V 0 * M * projSub V j)) +
        opNorm ((projSub V i * L * projSub V 1) * (projSub V 1 * M * projSub V j)) :=
          opNorm_add_le _ _
    _ ≤ flowMat L i 0 * flowMat M 0 j + flowMat L i 1 * flowMat M 1 j :=
          add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)

/-- Abstract complex undirected `lam`-spectral expander matrix: Hermitian, fixes `1_V`, and
contracts `1_V^⊥` by `lam ≥ 0`. -/
structure IsSpectralMatC (G : Matrix V V ℂ) (lam : ℝ) : Prop where
  -- Spectral bound is nonnegative.
  nonneg : 0 ≤ lam
  -- Transition matrix is Hermitian (`Gᴴ = G`).
  herm : Gᴴ = G
  -- Normalized all-ones vector is stationary (`G 1_V = 1_V`).
  fix_one : G *ᵥ oneVec V = oneVec V
  -- Orthogonal complement contracts by `lam`.
  contract : ∀ x : V → ℂ, cInner (oneVec V) x = 0 → cNorm (G *ᵥ x) ≤ lam * cNorm x

/-- For a spectral expander matrix `G`, `Π₀ G = Π₀` and `G Π₀ = Π₀`. -/
theorem IsSpectralMatC.mul_projZero {G : Matrix V V ℂ} {lam : ℝ} (hG : IsSpectralMatC G lam) :
    G * projZero V = projZero V ∧ projZero V * G = projZero V := by
  have h1 : G * projZero V = projZero V := by
    rw [projZero, mul_rankOne, hG.fix_one]
  have h2 : projZero V * G = projZero V := by
    rw [projZero, rankOne_mul, hG.herm, hG.fix_one]
  exact ⟨h1, h2⟩

/-- For a spectral expander matrix `G`, `Π₀ G Π₁ = 0` and `Π₁ G Π₀ = 0`. -/
theorem IsSpectralMatC.off_diag_zero [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) :
    projZero V * G * projOne V = 0 ∧ projOne V * G * projZero V = 0 := by
  have ⟨h1, h2⟩ := hG.mul_projZero
  constructor
  · rw [h2, projZero_mul_projOne]
  · rw [Matrix.mul_assoc, h1, projOne_mul_projZero]

/-- `Π₁ G Π₁ = G - Π₀` for a spectral expander matrix `G`. -/
theorem IsSpectralMatC.projOne_mul_projOne [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) :
    projOne V * G * projOne V = G - projZero V := by
  have ⟨h1, h2⟩ := hG.mul_projZero
  rw [projOne, sub_mul, one_mul, h2, mul_sub, mul_one, sub_mul, h1, projZero_mul_projZero,
    sub_self, sub_zero]

/-- `opNorm (G - Π₀) ≤ lam` for a `lam`-spectral expander matrix `G`. -/
theorem IsSpectralMatC.opNorm_sub_projZero_le [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) :
    opNorm (G - projZero V) ≤ lam := by
  rw [opNorm_le_iff _ hG.nonneg]
  intro x
  have hcomm : G - projZero V = G * projOne V := by
    rw [projOne, mul_sub, mul_one, hG.mul_projZero.1]
  have hEq : (G - projZero V) *ᵥ x = G *ᵥ (projOne V *ᵥ x) := by
    rw [hcomm, ← Matrix.mulVec_mulVec]
  rw [hEq]
  calc cNorm (G *ᵥ (projOne V *ᵥ x)) ≤ lam * cNorm (projOne V *ᵥ x) :=
        hG.contract _ (cInner_oneVec_projOne x)
    _ ≤ lam * (1 * cNorm x) := by
        gcongr
        · exact hG.nonneg
        · exact (cNorm_mulVec_le (projOne V) x).trans
            (mul_le_mul_of_nonneg_right opNorm_projOne_le (cNorm_nonneg x))
    _ = lam * cNorm x := by ring

/-- **Example 3.1 (`TZ '24`, p. 11):** the flow matrix of a `lam`-spectral expander satisfies
`flowMat G 0 0 = 1`, `flowMat G 0 1 = 0`, `flowMat G 1 0 = 0`, `flowMat G 1 1 ≤ lam`,
and hence `flowMat G ≤_{e.w.} !![1, 0; 0, lam]`. -/
theorem flowMat_expander_entries [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) :
    flowMat G 0 0 = 1 ∧ flowMat G 0 1 = 0 ∧ flowMat G 1 0 = 0 ∧ flowMat G 1 1 ≤ lam := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flowMat_zero_zero, hG.fix_one, cInner_self, cNormSq_oneVec]
    simp
  · simp [flowMat, projSub, hG.off_diag_zero.1, opNorm_zero]
  · simp [flowMat, projSub, hG.off_diag_zero.2, opNorm_zero]
  · simp only [flowMat, projSub, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
    rw [hG.projOne_mul_projOne]
    exact hG.opNorm_sub_projZero_le

/-- Entry-wise matrix form of `Example 3.1`: `flowMat G ≤_{e.w.} !![1, 0; 0, lam]`. -/
theorem flowMat_expander_le [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) :
    EntryLe (flowMat G) !![1, 0; 0, lam] := by
  have ⟨h00, h01, h10, h11⟩ := flowMat_expander_entries hG
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- **Division-free expander error decomposition (`TZ '24`, Section 2, p. 10):**
For any `lam`-spectral expander `G`, writing `R = G - (1 - lam) • Π₀`, we have
`opNorm R ≤ lam` unconditionally (including at `lam = 0`, without dividing by `lam`). -/
theorem IsSpectralMatC.opNorm_residual_le [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) :
    opNorm (G - ((1 - lam : ℝ) : ℂ) • projZero V) ≤ lam := by
  rw [opNorm_le_iff _ hG.nonneg]
  intro x
  set R : Matrix V V ℂ := G - ((1 - lam : ℝ) : ℂ) • projZero V
  have hR_split : R *ᵥ x = (lam : ℂ) • (projZero V *ᵥ x) + (G - projZero V) *ᵥ x := by
    have : R = (lam : ℂ) • projZero V + (G - projZero V) := by
      ext u v
      simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [this, Matrix.add_mulVec, smul_mulVec_eq]
  have horth : cInner ((lam : ℂ) • (projZero V *ᵥ x)) ((G - projZero V) *ᵥ x) = 0 := by
    rw [cInner_smul_left, ← hG.projOne_mul_projOne, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      cInner_projZero_projOne, mul_zero]
  have hsq : cNormSq (R *ᵥ x) ≤ (lam * cNorm x) ^ 2 := by
    rw [hR_split, cNormSq_add_of_orth _ _ horth, cNormSq_smul, Complex.norm_real,
      Real.norm_of_nonneg hG.nonneg]
    have hperp : cNorm ((G - projZero V) *ᵥ x) ≤ lam * cNorm (projOne V *ᵥ x) := by
      have hmat : (G - projZero V) * projOne V = G - projZero V := by
        rw [sub_mul, projZero_mul_projOne, sub_zero, projOne, mul_sub, mul_one, hG.mul_projZero.1]
      have heq : (G - projZero V) *ᵥ x = (G - projZero V) *ᵥ (projOne V *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, hmat]
      rw [heq]
      exact (cNorm_mulVec_le (G - projZero V) _).trans
        (mul_le_mul_of_nonneg_right hG.opNorm_sub_projZero_le (cNorm_nonneg _))
    have hperpsq : cNormSq ((G - projZero V) *ᵥ x) ≤ lam ^ 2 * cNormSq (projOne V *ᵥ x) := by
      rw [← cNorm_sq, ← cNorm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (cNorm_nonneg _) hperp 2
    rw [mul_pow, cNorm_sq, pythagoras_proj x, mul_add]
    linarith
  unfold cNorm
  calc Real.sqrt (cNormSq (R *ᵥ x)) ≤ Real.sqrt ((lam * cNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = lam * cNorm x := Real.sqrt_sq (mul_nonneg hG.nonneg (cNorm_nonneg x))

/-- Operator norm of a `lam`-spectral expander with `lam ≤ 1` is at most `1`. -/
theorem IsSpectralMatC.opNorm_le_one [Nonempty V] {G : Matrix V V ℂ} {lam : ℝ}
    (hG : IsSpectralMatC G lam) (hlam1 : lam ≤ 1) : opNorm G ≤ 1 := by
  have h1 : G = ((1 - lam : ℝ) : ℂ) • projZero V + (G - ((1 - lam : ℝ) : ℂ) • projZero V) := by
    abel
  rw [h1]
  calc opNorm (((1 - lam : ℝ) : ℂ) • projZero V + (G - ((1 - lam : ℝ) : ℂ) • projZero V))
      ≤ opNorm (((1 - lam : ℝ) : ℂ) • projZero V) +
        opNorm (G - ((1 - lam : ℝ) : ℂ) • projZero V) := opNorm_add_le _ _
    _ ≤ (1 - lam) * 1 + lam := by
        rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - lam),
          opNorm_projZero]
        linarith [hG.opNorm_residual_le]
    _ = 1 := by ring

end FlowMatrix

/-! ## Section 3: Non-Negative `2 × 2` Matrix Powers & Finite Telescoping (Lemmas 3.1–3.3) -/

section Mat2Powers

/-- **Finite geometric-series telescoping identity:**
`(1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 - x ^ m`, avoiding `0 / 0` division at `x = 1`. -/
theorem finite_geom_telescope (x : ℝ) :
    ∀ m : ℕ, (1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 - x ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, finite_geom_telescope x m, pow_succ]
      ring

/-- **Finite telescoping upper bound:** for `0 ≤ x` and any `m : ℕ`,
`(1 - x) * ∑ k ∈ Finset.range m, x ^ k ≤ 1` (holding identically at `x = 1`). -/
theorem finite_geom_telescope_le_one {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range m, x ^ k ≤ 1 := by
  rw [finite_geom_telescope]
  linarith [pow_nonneg hx0 m]

/-- Exact difference-of-powers factorization:
`x ^ m - y ^ m = (x - y) * ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k)`. -/
theorem pow_sub_pow_eq_sum (x y : ℝ) :
    ∀ m : ℕ, x ^ m - y ^ m = (x - y) * ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ k ∈ Finset.range m, y ^ k * x ^ (m - k) =
          x * ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hexp : m - k = (m - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hshift, mul_add]
      have ih := pow_sub_pow_eq_sum x y m
      have h1 : (x - y) * (x * ∑ k ∈ Finset.range m, y ^ k * x ^ (m - 1 - k)) =
          x * (x ^ m - y ^ m) := by
        rw [ih]; ring
      rw [h1, pow_succ, pow_succ]
      ring

/-- Exact top-right recurrence for powers of a `2 × 2` matrix:
`(A ^ (n + 1)) 0 1 = ∑ j ∈ Finset.range (n + 1), (A ^ j) 0 0 * A 0 1 * (A 1 1) ^ (n - j)`. -/
theorem mat2_pow_zero_one_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ n : ℕ, (A ^ (n + 1)) 0 1 =
      ∑ j ∈ Finset.range (n + 1), (A ^ j) 0 0 * A 0 1 * (A 1 1) ^ (n - j)
  | 0 => by simp
  | n + 1 => by
      have hmul : (A ^ (n + 2)) 0 1 = (A ^ (n + 1)) 0 0 * A 0 1 + (A ^ (n + 1)) 0 1 * A 1 1 := by
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, mat2_pow_zero_one_eq A n]
      symm
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : n + 1 - j = (n - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring

/-- Exact top-left recurrence for powers of a `2 × 2` matrix (`TZ '24`, Lemma 3.1 proof). -/
theorem mat2_pow_zero_zero_succ (A : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (A ^ (n + 2)) 0 0 = (A ^ (n + 1)) 0 0 * A 0 0 +
      ∑ j ∈ Finset.range (n + 1), (A ^ j) 0 0 * (A 0 1 * A 1 0) * (A 1 1) ^ (n - j) := by
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, mat2_pow_zero_one_eq A n, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Monotonicity of `(A ^ k) 0 0` when `A ≥ 0` and `A 0 0 ≥ 1`. -/
theorem mat2_pow_zero_zero_mono {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegMat A) (ha : 1 ≤ A 0 0) :
    ∀ {j k : ℕ}, j ≤ k → (A ^ j) 0 0 ≤ (A ^ k) 0 0 := by
  intro j k hjk
  induction k with
  | zero =>
      have : j = 0 := Nat.le_zero.mp hjk
      subst this; exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · have h1 := ih (Nat.lt_succ_iff.mp hlt)
        have hstep : (A ^ k) 0 0 ≤ (A ^ (k + 1)) 0 0 := by
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
          have h00 : 0 ≤ (A ^ k) 0 0 := hA.pow k 0 0
          have h01 : 0 ≤ (A ^ k) 0 1 := hA.pow k 0 1
          have h10 : 0 ≤ A 1 0 := hA 1 0
          nlinarith
        exact h1.trans hstep

/-- **Lemma 3.1 (`TZ '24`, p. 12 / Beck):** for a nonnegative `2 × 2` matrix `A` with
`A 0 0 ≥ 1` and `A 1 1 < 1`,
`(A ^ (m + 1)) 0 0 ≤ A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) ^ m`. -/
theorem tz24_lemma_3_1 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegMat A) (ha : 1 ≤ A 0 0) (hd : A 1 1 < 1) :
    ∀ m : ℕ, (A ^ (m + 1)) 0 0 ≤
      A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) ^ m
  | 0 => by simp
  | m + 1 => by
      have hd0 : 0 ≤ A 1 1 := hA 1 1
      have h1d : 0 < 1 - A 1 1 := by linarith
      have hbc : 0 ≤ A 0 1 * A 1 0 := mul_nonneg (hA 0 1) (hA 1 0)
      have hgeom : ∑ j ∈ Finset.range (m + 1), (A 1 1) ^ (m - j) ≤ 1 / (1 - A 1 1) := by
        have hrev : ∑ j ∈ Finset.range (m + 1), (A 1 1) ^ (m - j) =
            ∑ k ∈ Finset.range (m + 1), (A 1 1) ^ k := by
          rw [← Finset.sum_range_reflect (fun k => (A 1 1) ^ k) (m + 1)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have : m + 1 - 1 - j = m - j := by omega
          rw [this]
        rw [hrev, le_div_iff₀ h1d, mul_comm]
        exact finite_geom_telescope_le_one hd0 (m + 1)
      have hstep : (A ^ (m + 2)) 0 0 ≤
          (A ^ (m + 1)) 0 0 * (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) := by
        rw [mat2_pow_zero_zero_succ]
        have hsum_le : ∑ j ∈ Finset.range (m + 1),
              (A ^ j) 0 0 * (A 0 1 * A 1 0) * (A 1 1) ^ (m - j) ≤
            (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0) *
              ∑ j ∈ Finset.range (m + 1), (A 1 1) ^ (m - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
          have hmono := mat2_pow_zero_zero_mono hA ha hjm
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmono hbc) (pow_nonneg hd0 _)
        have h1 : (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0) *
              ∑ j ∈ Finset.range (m + 1), (A 1 1) ^ (m - j) ≤
            (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0 / (1 - A 1 1)) := by
          have hpos0 : 0 ≤ (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0) :=
            mul_nonneg (hA.pow (m + 1) 0 0) hbc
          calc (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0) *
                ∑ j ∈ Finset.range (m + 1), (A 1 1) ^ (m - j)
              ≤ (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0) * (1 / (1 - A 1 1)) :=
                mul_le_mul_of_nonneg_left hgeom hpos0
            _ = (A ^ (m + 1)) 0 0 * (A 0 1 * A 1 0 / (1 - A 1 1)) := by ring
        linarith
      have hfac0 : 0 ≤ A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1) := by
        have := div_nonneg hbc h1d.le; linarith
      calc (A ^ (m + 2)) 0 0
          ≤ (A ^ (m + 1)) 0 0 * (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) := hstep
        _ ≤ (A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) ^ m) *
              (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) :=
            mul_le_mul_of_nonneg_right (tz24_lemma_3_1 hA ha hd m) hfac0
        _ = A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (1 - A 1 1)) ^ (m + 1) := by
            rw [pow_succ]; ring

/-- **Lemma 3.2 (`TZ '24`, p. 12):** for a nonnegative `2 × 2` matrix `A` with `A 1 1 < A 0 0`,
`(A ^ (m + 1)) 0 0 ≤ A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (A 0 0 - A 1 1)) ^ m`. -/
theorem tz24_lemma_3_2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegMat A) (hda : A 1 1 < A 0 0) (m : ℕ) :
    (A ^ (m + 1)) 0 0 ≤
      A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (A 0 0 - A 1 1)) ^ m := by
  have ha_pos : 0 < A 0 0 := lt_of_le_of_lt (hA 1 1) hda
  have had : 0 < A 0 0 - A 1 1 := sub_pos.mpr hda
  set B : Matrix (Fin 2) (Fin 2) ℝ := (A 0 0)⁻¹ • A
  have hB : NonnegMat B := fun i j => mul_nonneg (inv_nonneg.mpr ha_pos.le) (hA i j)
  have hB00 : B 0 0 = 1 := by simp [B, inv_mul_cancel₀ ha_pos.ne']
  have hB11 : B 1 1 < 1 := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact (div_lt_one ha_pos).mpr hda
  have hA_eq : A = A 0 0 • B := by
    ext i j
    simp [B, mul_inv_cancel_left₀ ha_pos.ne']
  have hpow : (A ^ (m + 1)) 0 0 = A 0 0 ^ (m + 1) * (B ^ (m + 1)) 0 0 := by
    conv_lhs => rw [hA_eq, smul_pow]
    simp
  have h1 := tz24_lemma_3_1 hB (le_of_eq hB00.symm) hB11 m
  rw [hB00, one_mul] at h1
  have hsimp : A 0 0 * (1 + B 0 1 * B 1 0 / (1 - B 1 1)) =
      A 0 0 + A 0 1 * A 1 0 / (A 0 0 - A 1 1) := by
    simp only [B, Matrix.smul_apply, smul_eq_mul]
    field_simp [ha_pos.ne', had.ne']
  calc (A ^ (m + 1)) 0 0 = A 0 0 ^ (m + 1) * (B ^ (m + 1)) 0 0 := hpow
    _ ≤ A 0 0 ^ (m + 1) * (1 + B 0 1 * B 1 0 / (1 - B 1 1)) ^ m :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg ha_pos.le _)
    _ = A 0 0 * (A 0 0 * (1 + B 0 1 * B 1 0 / (1 - B 1 1))) ^ m := by
        rw [mul_pow, pow_succ']; ring
    _ = A 0 0 * (A 0 0 + A 0 1 * A 1 0 / (A 0 0 - A 1 1)) ^ m := by
        rw [hsimp]

/-- **Lemma 3.3 (`TZ '24`, p. 12):** for a nonnegative `2 × 2` matrix `A` with `A 1 1 < A 0 0`
and any `m ≥ 1` (i.e. `t = m + 1 ≥ 2`),
`(A ^ (m + 1)) 0 0 - (A 0 0) ^ (m + 1) ≤ (a b c / (a - d)) * ∑ k ∈ range m, a^k * (a + bc/(a-d))^(m-1-k)`. -/
theorem tz24_lemma_3_3 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : NonnegMat A) (hda : A 1 1 < A 0 0) (m : ℕ) :
    (A ^ (m + 1)) 0 0 - (A 0 0) ^ (m + 1) ≤
      (A 0 0 * A 0 1 * A 1 0 / (A 0 0 - A 1 1)) *
        ∑ k ∈ Finset.range m,
          (A 0 0) ^ k * (A 0 0 + A 0 1 * A 1 0 / (A 0 0 - A 1 1)) ^ (m - 1 - k) := by
  have h1 := tz24_lemma_3_2 hA hda m
  set a := A 0 0
  set δ := A 0 1 * A 1 0 / (A 0 0 - A 1 1)
  have h2 : a * (a + δ) ^ m - a ^ (m + 1) =
      a * ((a + δ) ^ m - a ^ m) := by rw [pow_succ']; ring
  rw [pow_sub_pow_eq_sum (a + δ) a m] at h2
  have h3 : a * ((a + δ - a) * ∑ k ∈ Finset.range m, a ^ k * (a + δ) ^ (m - 1 - k)) =
      (a * A 0 1 * A 1 0 / (A 0 0 - A 1 1)) *
        ∑ k ∈ Finset.range m, a ^ k * (a + δ) ^ (m - 1 - k) := by
    simp only [δ]
    ring
  linarith

end Mat2Powers

/-! ## Section 4: Product-Projection Difference & Flow Progress Calculus (Lemmas 3.4–3.7, Cor. 3.1) -/

section FlowProgress

variable {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]

/-- Right-to-left ordered matrix product `M (t - 1) * ... * M 1 * M 0`, matching `TZ '24`'s
convention `∏_{i=1}^t M_i = M_t · M_{t-1} · ... · M_1`. -/
def revMatProd : (t : ℕ) → (Fin t → Matrix α α R) → Matrix α α R
  | 0, _ => 1
  | t + 1, M => M (Fin.last t) * revMatProd t (fun i => M i.castSucc)

/-- Right-to-left product of a constant matrix sequence equals its power. -/
theorem revMatProd_const (A : Matrix α α R) :
    ∀ t : ℕ, revMatProd t (fun _ => A) = A ^ t
  | 0 => rfl
  | t + 1 => by rw [revMatProd, revMatProd_const A t, pow_succ']

/-- Right-to-left ordered product of the first `k` terms of a sequence `M : ℕ → Matrix α α R`:
`revMatProdNat M k = M (k - 1) * ... * M 0`. -/
def revMatProdNat (M : ℕ → Matrix α α R) : ℕ → Matrix α α R
  | 0 => 1
  | k + 1 => M k * revMatProdNat M k

/-- Agreement of `revMatProd` and `revMatProdNat`. -/
theorem revMatProd_eq_nat (M : ℕ → Matrix α α R) :
    ∀ t : ℕ, revMatProd t (fun i : Fin t => M i.1) = revMatProdNat M t
  | 0 => rfl
  | t + 1 => by
      simp only [revMatProd, revMatProdNat, Fin.val_last, Fin.val_castSucc]
      rw [revMatProd_eq_nat M t]

end FlowProgress

section FlowProgressTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Iterated `Claim 3.1`: `flowMat (revMatProd t M) ≤_{e.w.} revMatProd t (flowMat ∘ M)`. -/
theorem flowMat_revMatProd_le [Nonempty V] :
    ∀ (t : ℕ) (M : Fin t → Matrix V V ℂ),
      EntryLe (flowMat (revMatProd t M)) (revMatProd t (fun i => flowMat (M i)))
  | 0, _ => by
      intro i j
      simp only [revMatProd, flowMat]
      fin_cases i <;> fin_cases j
      · simp [projSub, projZero_mul_projZero, opNorm_projZero]
      · simp [projSub, projZero_mul_projOne, opNorm_zero]
      · simp [projSub, projOne_mul_projZero, opNorm_zero]
      · simp [projSub, projOne_mul_projOne, opNorm_projOne_le]
  | t + 1, M => by
      simp only [revMatProd]
      exact (flowMat_mul_le _ _).trans
        (EntryLe.mul (flowMat_nonneg _) (flowMat_nonneg _) (EntryLe.refl _)
          (flowMat_revMatProd_le t (fun i => M i.castSucc)))

/-- Auxiliary projection form of `Lemma 3.4`:
`opNorm (Π₀ (revMatProd t M - revMatProd t (Π₀ M)) Π₀) ≤ (revMatProd t (flowMat ∘ M)) 0 0 - ∏ i, flowMat (M i) 0 0`. -/
theorem tz24_lemma_3_4_opNorm [Nonempty V] :
    ∀ (t : ℕ) (M : Fin t → Matrix V V ℂ),
      opNorm (projZero V * (revMatProd t M - revMatProd t (fun i => projZero V * M i)) * projZero V) ≤
        revMatProd t (fun i => flowMat (M i)) 0 0 - ∏ i : Fin t, flowMat (M i) 0 0
  | 0, _ => by simp [revMatProd, opNorm_zero]
  | t + 1, M => by
      set Mt := M (Fin.last t)
      set Pt := revMatProd t (fun i => M i.castSucc)
      set Qt := revMatProd t (fun i => projZero V * M i.castSucc)
      set Ft := revMatProd t (fun i => flowMat (M i.castSucc))
      set dt := ∏ i : Fin t, flowMat (M i.castSucc) 0 0
      have hQ_proj : projZero V * (projZero V * Mt * Qt) * projZero V =
          (projZero V * Mt * projZero V) * (projZero V * Qt * projZero V) := by
        cases t with
        | zero =>
            simp only [Qt, revMatProd, Matrix.mul_one, ← Matrix.mul_assoc, projZero_mul_projZero]
            rw [Matrix.mul_assoc (projZero V * Mt), projZero_mul_projZero]
        | succ s =>
            have hQt : projZero V * Qt = Qt := by
              simp only [Qt, revMatProd, ← Matrix.mul_assoc, projZero_mul_projZero]
            calc projZero V * (projZero V * Mt * Qt) * projZero V
                = (projZero V * projZero V) * Mt * Qt * projZero V := by
                    simp only [Matrix.mul_assoc]
              _ = projZero V * Mt * (projZero V * Qt) * projZero V := by
                    rw [projZero_mul_projZero, hQt]
              _ = projZero V * Mt * ((projZero V * projZero V) * Qt) * projZero V := by
                    rw [projZero_mul_projZero]
              _ = (projZero V * Mt * projZero V) * (projZero V * Qt * projZero V) := by
                    simp only [Matrix.mul_assoc]
      have hP_split : projZero V * (Mt * Pt) * projZero V =
          (projZero V * Mt * projZero V) * (projZero V * Pt * projZero V) +
          (projZero V * Mt * projOne V) * (projOne V * Pt * projZero V) := by
        calc projZero V * (Mt * Pt) * projZero V
            = projZero V * Mt * (projZero V + projOne V) * Pt * projZero V := by
                rw [projZero_add_projOne, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = projZero V * Mt * (projZero V * projZero V) * Pt * projZero V +
              projZero V * Mt * (projOne V * projOne V) * Pt * projZero V := by
                rw [projZero_mul_projZero, projOne_mul_projOne, Matrix.mul_add, Matrix.add_mul,
                  Matrix.add_mul]
          _ = (projZero V * Mt * projZero V) * (projZero V * Pt * projZero V) +
              (projZero V * Mt * projOne V) * (projOne V * Pt * projZero V) := by
                simp only [Matrix.mul_assoc]
      have hdiff : projZero V * (Mt * Pt - projZero V * Mt * Qt) * projZero V =
          (projZero V * Mt * projZero V) * (projZero V * (Pt - Qt) * projZero V) +
          (projZero V * Mt * projOne V) * (projOne V * Pt * projZero V) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hP_split, hQ_proj, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_sub]
        abel
      have hih := tz24_lemma_3_4_opNorm t (fun i => M i.castSucc)
      have hflow10 : opNorm (projOne V * Pt * projZero V) ≤ Ft 1 0 := by
        simpa [flowMat, projSub] using flowMat_revMatProd_le t (fun i => M i.castSucc) 1 0
      have h00 : opNorm (projZero V * Mt * projZero V) = flowMat Mt 0 0 := by
        simp [flowMat, projSub]
      have h01 : opNorm (projZero V * Mt * projOne V) = flowMat Mt 0 1 := by
        simp [flowMat, projSub]
      have hprod : ∏ i : Fin (t + 1), flowMat (M i) 0 0 = flowMat Mt 0 0 * dt := by
        rw [Fin.prod_univ_castSucc, mul_comm]
      have hF : (flowMat Mt * Ft) 0 0 = flowMat Mt 0 0 * Ft 0 0 + flowMat Mt 0 1 * Ft 1 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
      change opNorm (projZero V * (Mt * Pt - projZero V * Mt * Qt) * projZero V) ≤
        (flowMat Mt * Ft) 0 0 - ∏ i : Fin (t + 1), flowMat (M i) 0 0
      rw [hdiff, hprod, hF]
      calc opNorm ((projZero V * Mt * projZero V) * (projZero V * (Pt - Qt) * projZero V) +
              (projZero V * Mt * projOne V) * (projOne V * Pt * projZero V))
          ≤ opNorm ((projZero V * Mt * projZero V) * (projZero V * (Pt - Qt) * projZero V)) +
            opNorm ((projZero V * Mt * projOne V) * (projOne V * Pt * projZero V)) :=
              opNorm_add_le _ _
        _ ≤ opNorm (projZero V * Mt * projZero V) * opNorm (projZero V * (Pt - Qt) * projZero V) +
            opNorm (projZero V * Mt * projOne V) * opNorm (projOne V * Pt * projZero V) :=
              add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
        _ ≤ flowMat Mt 0 0 * (Ft 0 0 - dt) + flowMat Mt 0 1 * Ft 1 0 := by
              rw [h00, h01]
              exact add_le_add
                (mul_le_mul_of_nonneg_left hih (flowMat_nonneg Mt 0 0))
                (mul_le_mul_of_nonneg_left hflow10 (flowMat_nonneg Mt 0 1))
        _ = flowMat Mt 0 0 * Ft 0 0 + flowMat Mt 0 1 * Ft 1 0 - flowMat Mt 0 0 * dt := by ring

/-- **Lemma 3.4 (`TZ '24`, p. 13, unified over `ℂ`):**
`‖⟨1_V, (∏ M_i) 1_V⟩ - ⟨1_V, (∏ Π₀ M_i) 1_V⟩‖ ≤ (∏ flowMat M_i)[0,0] - ∏ (flowMat M_i)[0,0]`. -/
theorem tz24_lemma_3_4 [Nonempty V] (t : ℕ) (M : Fin t → Matrix V V ℂ) :
    ‖cInner (oneVec V) (revMatProd t M *ᵥ oneVec V) -
      cInner (oneVec V) (revMatProd t (fun i => projZero V * M i) *ᵥ oneVec V)‖ ≤
      revMatProd t (fun i => flowMat (M i)) 0 0 - ∏ i : Fin t, flowMat (M i) 0 0 := by
  have h := tz24_lemma_3_4_opNorm t M
  rw [opNorm_projZero_mul_projZero, Matrix.sub_mulVec, cInner_sub_right] at h
  exact h

/-- Entry-wise nonnegativity and product lower bound for `revMatProd` of nonnegative `2 × 2`
matrices. -/
theorem nonnegMat_revMatProd :
    ∀ (t : ℕ) (A : Fin t → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, NonnegMat (A i)) →
      NonnegMat (revMatProd t A) ∧ ∏ i : Fin t, A i 0 0 ≤ revMatProd t A 0 0
  | 0, _, _ => ⟨nonnegMat_one, by simp [revMatProd]⟩
  | t + 1, A, hA => by
      have ⟨hnn, hle⟩ := nonnegMat_revMatProd t (fun i => A i.castSucc) (fun i => hA i.castSucc)
      refine ⟨(hA (Fin.last t)).mul hnn, ?_⟩
      rw [Fin.prod_univ_castSucc, mul_comm]
      simp only [revMatProd, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : A (Fin.last t) 0 0 * ∏ i : Fin t, A i.castSucc 0 0 ≤
          A (Fin.last t) 0 0 * revMatProd t (fun i => A i.castSucc) 0 0 :=
        mul_le_mul_of_nonneg_left hle (hA (Fin.last t) 0 0)
      have h2 : 0 ≤ A (Fin.last t) 0 1 * revMatProd t (fun i => A i.castSucc) 1 0 :=
        mul_nonneg (hA (Fin.last t) 0 1) (hnn 1 0)
      linarith

/-- Entry-wise upper bound for `revMatProd` against a dominating matrix `A`. -/
theorem revMatProd_entryLe_pow :
    ∀ (t : ℕ) (As : Fin t → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, NonnegMat (As i)) → (∀ i, EntryLe (As i) A) →
      EntryLe (revMatProd t As) (A ^ t)
  | 0, _, _, _, _ => EntryLe.refl 1
  | t + 1, As, A, hnn, hle => by
      simp only [revMatProd, pow_succ']
      exact EntryLe.mul (hnn (Fin.last t))
        (nonnegMat_revMatProd t (fun i => As i.castSucc) (fun i => hnn i.castSucc)).1
        (hle (Fin.last t))
        (revMatProd_entryLe_pow t (fun i => As i.castSucc) A
          (fun i => hnn i.castSucc) (fun i => hle i.castSucc))

/-- **Lemma 3.5 (`TZ '24`, p. 14):** for nonnegative `2 × 2` matrices `A_i ≤_{e.w.} A`,
`(∏ A_i)[0,0] - ∏ (A_i[0,0]) ≤ (A ^ t)[0,0] - (A[0,0]) ^ t`. -/
theorem tz24_lemma_3_5 :
    ∀ (t : ℕ) (As : Fin t → Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, NonnegMat (As i)) → (∀ i, EntryLe (As i) A) →
      revMatProd t As 0 0 - ∏ i : Fin t, As i 0 0 ≤ (A ^ t) 0 0 - (A 0 0) ^ t
  | 0, _, _, _, _ => by simp [revMatProd]
  | t + 1, As, A, hnn, hle => by
      set P := revMatProd t (fun i => As i.castSucc)
      set d := ∏ i : Fin t, As i.castSucc 0 0
      have hih := tz24_lemma_3_5 t (fun i => As i.castSucc) A
        (fun i => hnn i.castSucc) (fun i => hle i.castSucc)
      have ⟨hPnn, hd_le⟩ := nonnegMat_revMatProd t (fun i => As i.castSucc)
        (fun i => hnn i.castSucc)
      have hP10 : P 1 0 ≤ (A ^ t) 1 0 :=
        revMatProd_entryLe_pow t (fun i => As i.castSucc) A
          (fun i => hnn i.castSucc) (fun i => hle i.castSucc) 1 0
      have hAt00 : As (Fin.last t) 0 0 ≤ A 0 0 := hle (Fin.last t) 0 0
      have hAt01 : As (Fin.last t) 0 1 ≤ A 0 1 := hle (Fin.last t) 0 1
      have hA00 : 0 ≤ A 0 0 := (hnn (Fin.last t) 0 0).trans hAt00
      have hA01 : 0 ≤ A 0 1 := (hnn (Fin.last t) 0 1).trans hAt01
      rw [Fin.prod_univ_castSucc, mul_comm, pow_succ']
      simp only [revMatProd, Matrix.mul_apply, Fin.sum_univ_two]
      have hterm1 : As (Fin.last t) 0 0 * (P 0 0 - d) ≤ A 0 0 * ((A ^ t) 0 0 - A 0 0 ^ t) :=
        mul_le_mul hAt00 hih (sub_nonneg.mpr hd_le) hA00
      have hterm2 : As (Fin.last t) 0 1 * P 1 0 ≤ A 0 1 * (A ^ t) 1 0 :=
        mul_le_mul hAt01 hP10 (hPnn 1 0) hA01
      dsimp only [P, d] at hterm1 hterm2
      rw [pow_succ']
      linarith

/-- **Lemma 3.6, Eq. (3.1) (`TZ '24`, Flow Progress lower bound):**
`flowMat (L * M) 0 0 ≥ flowMat L 0 0 * flowMat M 0 0 - flowMat L 0 1 * flowMat M 1 0`. -/
theorem tz24_lemma_3_6_lower [Nonempty V] (L M : Matrix V V ℂ) :
    flowMat L 0 0 * flowMat M 0 0 - flowMat L 0 1 * flowMat M 1 0 ≤ flowMat (L * M) 0 0 := by
  have hdecomp : projZero V * (L * M) * projZero V =
      (projZero V * L * projZero V) * (projZero V * M * projZero V) +
      (projZero V * L * projOne V) * (projOne V * M * projZero V) := by
    calc projZero V * (L * M) * projZero V
        = projZero V * L * (projZero V + projOne V) * M * projZero V := by
            rw [projZero_add_projOne, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = projZero V * L * (projZero V * projZero V) * M * projZero V +
          projZero V * L * (projOne V * projOne V) * M * projZero V := by
            rw [projZero_mul_projZero, projOne_mul_projOne, Matrix.mul_add, Matrix.add_mul,
              Matrix.add_mul]
      _ = (projZero V * L * projZero V) * (projZero V * M * projZero V) +
          (projZero V * L * projOne V) * (projOne V * M * projZero V) := by
            simp only [Matrix.mul_assoc]
  have h1d : opNorm ((projZero V * L * projZero V) * (projZero V * M * projZero V)) =
      flowMat L 0 0 * flowMat M 0 0 := by
    rw [projZero_mul_mul_projZero L, projZero_mul_mul_projZero M, smul_mul_smul_comm,
      projZero_mul_projZero, opNorm_smul, opNorm_projZero, mul_one, norm_mul,
      flowMat_zero_zero, flowMat_zero_zero]
  have htri : opNorm ((projZero V * L * projZero V) * (projZero V * M * projZero V)) ≤
      opNorm (projZero V * (L * M) * projZero V) +
      opNorm ((projZero V * L * projOne V) * (projOne V * M * projZero V)) := by
    have hsub : (projZero V * L * projZero V) * (projZero V * M * projZero V) =
        projZero V * (L * M) * projZero V +
        (-((projZero V * L * projOne V) * (projOne V * M * projZero V))) := by
      rw [hdecomp]; abel
    have hneg : opNorm (-((projZero V * L * projOne V) * (projOne V * M * projZero V))) =
        opNorm ((projZero V * L * projOne V) * (projOne V * M * projZero V)) := by
      have : -((projZero V * L * projOne V) * (projOne V * M * projZero V)) =
          (-1 : ℂ) • ((projZero V * L * projOne V) * (projOne V * M * projZero V)) := by simp
      rw [this, opNorm_smul]; simp
    calc opNorm ((projZero V * L * projZero V) * (projZero V * M * projZero V))
        ≤ opNorm (projZero V * (L * M) * projZero V) +
          opNorm (-((projZero V * L * projOne V) * (projOne V * M * projZero V))) := by
            conv_lhs => rw [hsub]
            exact opNorm_add_le _ _
      _ = opNorm (projZero V * (L * M) * projZero V) +
          opNorm ((projZero V * L * projOne V) * (projOne V * M * projZero V)) := by rw [hneg]
  have h01 : opNorm ((projZero V * L * projOne V) * (projOne V * M * projZero V)) ≤
      flowMat L 0 1 * flowMat M 1 0 := by
    simpa [flowMat, projSub] using
      opNorm_mul_le (projZero V * L * projOne V) (projOne V * M * projZero V)
  have h00 : opNorm (projZero V * (L * M) * projZero V) = flowMat (L * M) 0 0 := by
    simp [flowMat, projSub]
  linarith

/-- **Lemma 3.6, Eq. (3.2) (`TZ '24`, Flow Progress upper bound):**
`flowMat (L * M) 1 0 ≤ flowMat L 1 0 * flowMat M 0 0 + flowMat L 1 1 * flowMat M 1 0`. -/
theorem tz24_lemma_3_6_upper [Nonempty V] (L M : Matrix V V ℂ) :
    flowMat (L * M) 1 0 ≤ flowMat L 1 0 * flowMat M 0 0 + flowMat L 1 1 * flowMat M 1 0 := by
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using flowMat_mul_le L M 1 0

/-- **Flow sequence (`TZ '24`, Definition 3.3):** for a sequence of operators `T : ℕ → Matrix V V ℂ`,
`flowSeq T 0 = flowMat (T 0) 0 0 / flowMat (T 0) 1 0`, and
`flowSeq T (k + 1) = (T_{k+1}[0,0] c_k - T_{k+1}[0,1]) / (T_{k+1}[1,0] c_k + T_{k+1}[1,1])`. -/
noncomputable def flowSeq (T : ℕ → Matrix V V ℂ) : ℕ → ℝ
  | 0 => flowMat (T 0) 0 0 / flowMat (T 0) 1 0
  | k + 1 =>
    (flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1) /
      (flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1)

/-- Positivity of `flowSeq T (k + 1)` implies positivity of both numerator and denominator. -/
theorem flowSeq_succ_num_den_pos {T : ℕ → Matrix V V ℂ} {k : ℕ}
    (hck : 0 < flowSeq T k) (hck1 : 0 < flowSeq T (k + 1)) :
    0 < flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1 ∧
    0 < flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1 := by
  have hden_nn : 0 ≤ flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1 :=
    add_nonneg (mul_nonneg (flowMat_nonneg _ 1 0) hck.le) (flowMat_nonneg _ 1 1)
  have hden_ne : flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1 ≠ 0 := by
    intro h0
    simp only [flowSeq, h0, div_zero] at hck1
    exact lt_irrefl 0 hck1
  have hden_pos : 0 < flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1 :=
    lt_of_le_of_ne hden_nn (Ne.symm hden_ne)
  have hnum_pos : 0 < flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1 := by
    rw [flowSeq, lt_div_iff₀ hden_pos, zero_mul] at hck1
    exact hck1
  exact ⟨hnum_pos, hden_pos⟩

/-- **Lemma 3.7 (`TZ '24`, p. 15):** whenever the flow sequence `c_0, …, c_k` is strictly positive,
`flowMat (revMatProdNat T (k + 1)) 0 0 ≥ flowSeq T k * flowMat (revMatProdNat T (k + 1)) 1 0`. -/
theorem tz24_lemma_3_7 [Nonempty V] (T : ℕ → Matrix V V ℂ) :
    ∀ k : ℕ, (∀ j ≤ k, 0 < flowSeq T j) →
      flowSeq T k * flowMat (revMatProdNat T (k + 1)) 1 0 ≤
        flowMat (revMatProdNat T (k + 1)) 0 0
  | 0, hpos => by
      have hc0 : 0 < flowSeq T 0 := hpos 0 le_rfl
      have hy0_ne : flowMat (T 0) 1 0 ≠ 0 := by
        intro h0
        simp only [flowSeq, h0, div_zero] at hc0
        exact lt_irrefl 0 hc0
      simp only [revMatProdNat, Matrix.mul_one, flowSeq]
      rw [div_mul_cancel₀ _ hy0_ne]
  | k + 1, hpos => by
      have hck : 0 < flowSeq T k := hpos k (Nat.le_succ k)
      have hck1 : 0 < flowSeq T (k + 1) := hpos (k + 1) le_rfl
      have hih := tz24_lemma_3_7 T k (fun j hj => hpos j (hj.trans (Nat.le_succ k)))
      have ⟨_, hden_pos⟩ := flowSeq_succ_num_den_pos hck hck1
      set Xk := flowMat (revMatProdNat T (k + 1)) 0 0
      set Yk := flowMat (revMatProdNat T (k + 1)) 1 0
      have hYk_le : Yk ≤ Xk / flowSeq T k := (le_div_iff₀ hck).mpr (by linarith)
      have hlow := tz24_lemma_3_6_lower (T (k + 1)) (revMatProdNat T (k + 1))
      have hup := tz24_lemma_3_6_upper (T (k + 1)) (revMatProdNat T (k + 1))
      have hX_step : ((flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1) /
          flowSeq T k) * Xk ≤ flowMat (revMatProdNat T (k + 2)) 0 0 := by
        have h1 : flowMat (T (k + 1)) 0 1 * Yk ≤
            flowMat (T (k + 1)) 0 1 * (Xk / flowSeq T k) :=
          mul_le_mul_of_nonneg_left hYk_le (flowMat_nonneg _ 0 1)
        have h2 : flowMat (T (k + 1)) 0 0 * Xk - flowMat (T (k + 1)) 0 1 * (Xk / flowSeq T k) =
            ((flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1) /
              flowSeq T k) * Xk := by
          field_simp [hck.ne']
        change ((flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1) /
          flowSeq T k) * Xk ≤ flowMat (T (k + 1) * revMatProdNat T (k + 1)) 0 0
        linarith
      have hY_step : flowMat (revMatProdNat T (k + 2)) 1 0 ≤
          ((flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1) /
            flowSeq T k) * Xk := by
        have h1 : flowMat (T (k + 1)) 1 1 * Yk ≤
            flowMat (T (k + 1)) 1 1 * (Xk / flowSeq T k) :=
          mul_le_mul_of_nonneg_left hYk_le (flowMat_nonneg _ 1 1)
        have h2 : flowMat (T (k + 1)) 1 0 * Xk + flowMat (T (k + 1)) 1 1 * (Xk / flowSeq T k) =
            ((flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1) /
              flowSeq T k) * Xk := by
          field_simp [hck.ne']
        change flowMat (T (k + 1) * revMatProdNat T (k + 1)) 1 0 ≤
          ((flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1) /
            flowSeq T k) * Xk
        linarith
      have hmul := mul_le_mul_of_nonneg_left hY_step hck1.le
      have hcancel : flowSeq T (k + 1) *
          (((flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1) /
            flowSeq T k) * Xk) =
          ((flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1) /
            flowSeq T k) * Xk := by
        simp only [flowSeq]
        set num : ℝ := flowMat (T (k + 1)) 0 0 * flowSeq T k - flowMat (T (k + 1)) 0 1
        set den : ℝ := flowMat (T (k + 1)) 1 0 * flowSeq T k + flowMat (T (k + 1)) 1 1
        have hden' : den ≠ 0 := hden_pos.ne'
        have hck' : flowSeq T k ≠ 0 := hck.ne'
        field_simp [hden', hck']
      rw [hcancel] at hmul
      exact hmul.trans hX_step

/-- **Corollary 3.1 (`TZ '24`, p. 16):** whenever `flowSeq T j > 0` for all `j ≤ n`,
`flowMat (revMatProdNat T (n + 1)) 0 0 ≥ flowMat (T 0) 0 0 * ∏ i ∈ range n, (T_{i+1}[0,0] - T_{i+1}[0,1] / c_i)`. -/
theorem tz24_corollary_3_1 [Nonempty V] (T : ℕ → Matrix V V ℂ) :
    ∀ n : ℕ, (∀ j ≤ n, 0 < flowSeq T j) →
      flowMat (T 0) 0 0 *
        ∏ i ∈ Finset.range n,
          (flowMat (T (i + 1)) 0 0 - flowMat (T (i + 1)) 0 1 / flowSeq T i) ≤
        flowMat (revMatProdNat T (n + 1)) 0 0
  | 0, _ => by simp [revMatProdNat]
  | n + 1, hpos => by
      have hcn : 0 < flowSeq T n := hpos n (Nat.le_succ n)
      have hcn1 : 0 < flowSeq T (n + 1) := hpos (n + 1) le_rfl
      have ⟨hnum_pos, _⟩ := flowSeq_succ_num_den_pos hcn hcn1
      have hfac_pos : 0 < flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n := by
        have hEq : flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n =
            (flowMat (T (n + 1)) 0 0 * flowSeq T n - flowMat (T (n + 1)) 0 1) / flowSeq T n := by
          field_simp [hcn.ne']
        rw [hEq]
        exact div_pos hnum_pos hcn
      have hih := tz24_corollary_3_1 T n (fun j hj => hpos j (hj.trans (Nat.le_succ n)))
      have hratio := tz24_lemma_3_7 T n (fun j hj => hpos j (hj.trans (Nat.le_succ n)))
      have hYn_le : flowMat (revMatProdNat T (n + 1)) 1 0 ≤
          flowMat (revMatProdNat T (n + 1)) 0 0 / flowSeq T n :=
        (le_div_iff₀ hcn).mpr (by linarith)
      have hlow := tz24_lemma_3_6_lower (T (n + 1)) (revMatProdNat T (n + 1))
      have hstep : (flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n) *
          flowMat (revMatProdNat T (n + 1)) 0 0 ≤ flowMat (revMatProdNat T (n + 2)) 0 0 := by
        have h1 : flowMat (T (n + 1)) 0 1 * flowMat (revMatProdNat T (n + 1)) 1 0 ≤
            flowMat (T (n + 1)) 0 1 * (flowMat (revMatProdNat T (n + 1)) 0 0 / flowSeq T n) :=
          mul_le_mul_of_nonneg_left hYn_le (flowMat_nonneg _ 0 1)
        have h2 : (flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n) *
            flowMat (revMatProdNat T (n + 1)) 0 0 =
            flowMat (T (n + 1)) 0 0 * flowMat (revMatProdNat T (n + 1)) 0 0 -
            flowMat (T (n + 1)) 0 1 * (flowMat (revMatProdNat T (n + 1)) 0 0 / flowSeq T n) := by
          ring
        change (flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n) *
          flowMat (revMatProdNat T (n + 1)) 0 0 ≤ flowMat (T (n + 1) * revMatProdNat T (n + 1)) 0 0
        linarith
      rw [Finset.prod_range_succ]
      calc flowMat (T 0) 0 0 *
            ((∏ i ∈ Finset.range n,
                (flowMat (T (i + 1)) 0 0 - flowMat (T (i + 1)) 0 1 / flowSeq T i)) *
              (flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n))
          = (flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n) *
            (flowMat (T 0) 0 0 * ∏ i ∈ Finset.range n,
              (flowMat (T (i + 1)) 0 0 - flowMat (T (i + 1)) 0 1 / flowSeq T i)) := by ring
        _ ≤ (flowMat (T (n + 1)) 0 0 - flowMat (T (n + 1)) 0 1 / flowSeq T n) *
            flowMat (revMatProdNat T (n + 1)) 0 0 :=
              mul_le_mul_of_nonneg_left hih hfac_pos.le
        _ ≤ flowMat (revMatProdNat T (n + 2)) 0 0 := hstep

end FlowProgressTheorems

/-! ## Section 5: Total Variation Distance & `ZMod d` XOR Lemma (Section 2, Lemma 2.1) -/

section ZModXOR

/-- Total variation distance `d_TV(p₁, p₂) = (1 / 2) * ∑ s, |p₁ s - p₂ s|` between two
real-valued functions (in particular probability distributions) on a finite type. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (p₁ p₂ : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : Ω, |p₁ s - p₂ s|

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {Ω : Type*} [Fintype Ω] (p₁ p₂ : Ω → ℝ) : 0 ≤ tvDist p₁ p₂ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation distance is symmetric. -/
theorem tvDist_comm {Ω : Type*} [Fintype Ω] (p₁ p₂ : Ω → ℝ) : tvDist p₁ p₂ = tvDist p₂ p₁ := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun s _ => abs_sub_comm (p₁ s) (p₂ s)

/-- Total variation distance of a distribution to itself is `0`. -/
theorem tvDist_self {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : tvDist p p = 0 := by
  simp [tvDist]

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)`. -/
noncomputable def omegaD (d : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (d : ℝ) : ℝ) * Complex.I)

/-- Every power of `omegaD d` lies on the unit circle. -/
theorem norm_omegaD (d : ℕ) : ‖omegaD d‖ = 1 := by
  unfold omegaD
  exact Complex.norm_exp_ofReal_mul_I _

/-- `(omegaD d) ^ d = 1` for every `d ≥ 1`. -/
theorem omegaD_pow_self {d : ℕ} (hd : d ≠ 0) : omegaD d ^ d = 1 := by
  unfold omegaD
  rw [← Complex.exp_nat_mul]
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h : (d : ℂ) * (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hd']
  rw [h]
  exact Complex.exp_two_pi_mul_I

/-- For `0 < k < d`, `omegaD d ^ k ≠ 1`. -/
theorem omegaD_pow_ne_one {d k : ℕ} (hk0 : 0 < k) (hkd : k < d) : omegaD d ^ k ≠ 1 := by
  unfold omegaD
  rw [← Complex.exp_nat_mul]
  intro h
  have hre := congrArg Complex.re h
  have harg : (k : ℂ) * (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (k : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_trans hk0 hkd)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 * Real.pi := by
    rw [show θ = 2 * Real.pi * ((k : ℝ) / (d : ℝ)) by ring]
    have hkd' : (k : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (Nat.cast_lt.mpr hkd)
    nlinarith
  have hcos_lt : Real.cos θ < 1 := by
    by_cases hle : θ ≤ Real.pi
    · calc Real.cos θ < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, hpi_pos.le⟩ ⟨hθ_pos.le, hle⟩ hθ_pos
        _ = 1 := Real.cos_zero
    · have hlt : Real.pi < θ := not_le.mp hle
      have hsub_pos : 0 < 2 * Real.pi - θ := by linarith
      have hsub_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
      rw [← Real.cos_two_pi_sub θ]
      calc Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, hpi_pos.le⟩ ⟨hsub_pos.le, hsub_le⟩ hsub_pos
        _ = 1 := Real.cos_zero
  linarith

/-- Additive Fourier character `χ_b(a) = ω_d^{b · a}` on `ZMod d`. -/
noncomputable def zmodChar (d : ℕ) (b a : ZMod d) : ℂ :=
  omegaD d ^ (b.val * a.val)

/-- Every character value has unit modulus. -/
theorem norm_zmodChar (d : ℕ) (b a : ZMod d) : ‖zmodChar d b a‖ = 1 := by
  unfold zmodChar
  rw [norm_pow, norm_omegaD, one_pow]

/-- Trivial character `χ_0(a) = 1`. -/
theorem zmodChar_zero_left (d : ℕ) (a : ZMod d) : zmodChar d 0 a = 1 := by
  simp [zmodChar]

/-- `χ_b(0) = 1`. -/
theorem zmodChar_zero_right (d : ℕ) (b : ZMod d) : zmodChar d b 0 = 1 := by
  simp [zmodChar]

/-- Powers of `omegaD d` depend only on the exponent modulo `d`. -/
theorem omegaD_pow_mod {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    omegaD d ^ (m % d) = omegaD d ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, omegaD_pow_self hd, one_pow, one_mul]

/-- Character expression `χ_b(a) = ω_d^{(b * a).val}` for `[NeZero d]`. -/
theorem zmodChar_eq_mul_val {d : ℕ} [NeZero d] (b a : ZMod d) :
    zmodChar d b a = omegaD d ^ (b * a).val := by
  unfold zmodChar
  rw [ZMod.val_mul, omegaD_pow_mod (NeZero.ne d)]

/-- Characters are group homomorphisms: `χ_b(a₁ + a₂) = χ_b(a₁) * χ_b(a₂)`. -/
theorem zmodChar_add {d : ℕ} [NeZero d] (b a₁ a₂ : ZMod d) :
    zmodChar d b (a₁ + a₂) = zmodChar d b a₁ * zmodChar d b a₂ := by
  unfold zmodChar
  rw [ZMod.val_add, ← omegaD_pow_mod (NeZero.ne d) (b.val * ((a₁.val + a₂.val) % d)),
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, omegaD_pow_mod (NeZero.ne d), mul_add, pow_add]

/-- Characters multiply over finite sums: `χ_b(∑ i, f i) = ∏ i, χ_b(f i)`. -/
theorem zmodChar_sum {d : ℕ} [NeZero d] {ι : Type*} (s : Finset ι) (b : ZMod d) (f : ι → ZMod d) :
    zmodChar d b (∑ i ∈ s, f i) = ∏ i ∈ s, zmodChar d b (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zmodChar_zero_right]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodChar_add, ih]

/-- Symmetry of characters: `χ_b(a) = χ_a(b)`. -/
theorem zmodChar_comm (d : ℕ) (b a : ZMod d) : zmodChar d b a = zmodChar d a b := by
  simp [zmodChar, mul_comm]

/-- Complex conjugation of a character negates the frequency: `conj (χ_b(a)) = χ_{-b}(a)`. -/
theorem star_zmodChar {d : ℕ} [NeZero d] (b a : ZMod d) :
    star (zmodChar d b a) = zmodChar d (-b) a := by
  have hprod : zmodChar d (-b) a * zmodChar d b a = 1 := by
    rw [zmodChar_comm d (-b) a, zmodChar_comm d b a, ← zmodChar_add, neg_add_cancel,
      zmodChar_zero_right]
  have hunit : star (zmodChar d b a) * zmodChar d b a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_zmodChar]
    simp
  have hne : zmodChar d b a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hunit; exact zero_ne_one hunit
  exact mul_right_cancel₀ hne (hunit.trans hprod.symm)

/-- **Orthogonality of additive characters over `ZMod d`:**
`∑ a : ZMod d, χ_b(a) = d` if `b = 0`, and `0` otherwise. -/
theorem sum_zmodChar {d : ℕ} [NeZero d] (b : ZMod d) :
    ∑ a : ZMod d, zmodChar d b a = if b = 0 then (d : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp [zmodChar_zero_left]
  · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 => hb ((ZMod.val_eq_zero b).mp h0))
    have hb_lt : b.val < d := b.val_lt
    have hshift : ∑ a : ZMod d, zmodChar d b (a + 1) = ∑ a : ZMod d, zmodChar d b a :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ (fun _ => rfl)
    have hmul : zmodChar d b 1 * ∑ a : ZMod d, zmodChar d b a =
        ∑ a : ZMod d, zmodChar d b a := by
      rw [Finset.mul_sum]
      calc ∑ a : ZMod d, zmodChar d b 1 * zmodChar d b a
          = ∑ a : ZMod d, zmodChar d b (a + 1) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [zmodChar_add, mul_comm]
        _ = ∑ a : ZMod d, zmodChar d b a := hshift
    have hne1 : zmodChar d b 1 ≠ 1 := by
      rw [zmodChar_eq_mul_val, mul_one]
      exact omegaD_pow_ne_one hb_pos hb_lt
    have h0 : (zmodChar d b 1 - 1) * ∑ a : ZMod d, zmodChar d b a = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

/-- **Parseval identity over `ZMod d`:**
`∑ b : ZMod d, ‖∑ a : ZMod d, χ_b(a) * f a‖² = d * ∑ a : ZMod d, ‖f a‖²`. -/
theorem zmod_parseval {d : ℕ} [NeZero d] (f : ZMod d → ℂ) :
    ∑ b : ZMod d, ‖∑ a : ZMod d, zmodChar d b a * f a‖ ^ 2 =
      (d : ℝ) * ∑ a : ZMod d, ‖f a‖ ^ 2 := by
  have hC : ((∑ b : ZMod d, ‖∑ a : ZMod d, zmodChar d b a * f a‖ ^ 2 : ℝ) : ℂ) =
      ((d : ℝ) * ∑ a : ZMod d, ‖f a‖ ^ 2 : ℝ) := by
    have hlhs : ((∑ b : ZMod d, ‖∑ a : ZMod d, zmodChar d b a * f a‖ ^ 2 : ℝ) : ℂ) =
        ∑ b : ZMod d, star (∑ a : ZMod d, zmodChar d b a * f a) *
          (∑ a' : ZMod d, zmodChar d b a' * f a') := by
      push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [hlhs]
    have hexpand : ∑ b : ZMod d,
          star (∑ a : ZMod d, zmodChar d b a * f a) *
            (∑ a' : ZMod d, zmodChar d b a' * f a') =
        ∑ a : ZMod d, ∑ a' : ZMod d,
          (star (f a) * f a') * ∑ b : ZMod d, zmodChar d (a' - a) b := by
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [star_mul, star_zmodChar, zmodChar_comm d (-b) a, zmodChar_comm d b a',
        sub_eq_add_neg, zmodChar_comm d (a' + -a) b, zmodChar_add,
        zmodChar_comm d b a', zmodChar_comm d b (-a)]
      have hneg : zmodChar d (-a) b = zmodChar d a (-b) := by
        rw [← star_zmodChar, zmodChar_comm d a b, star_zmodChar, zmodChar_comm d (-b) a]
      rw [hneg]
      ring
    rw [hexpand]
    have hdiag : ∑ a : ZMod d, ∑ a' : ZMod d,
          (star (f a) * f a') * ∑ b : ZMod d, zmodChar d (a' - a) b =
        (d : ℂ) * ∑ a : ZMod d, star (f a) * f a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∑ a' : ZMod d, (star (f a) * f a') * ∑ b : ZMod d, zmodChar d (a' - a) b =
          (star (f a) * f a) * (d : ℂ) := by
        have hcongr : ∀ a' : ZMod d,
            (star (f a) * f a') * ∑ b : ZMod d, zmodChar d (a' - a) b =
            if a' = a then (star (f a) * f a) * (d : ℂ) else 0 := by
          intro a'
          rw [sum_zmodChar]
          by_cases h : a' = a
          · subst h; simp
          · have hsub : a' - a ≠ 0 := sub_ne_zero.mpr h
            simp [h, hsub]
        simp_rw [hcongr]
        simp
      rw [hinner, mul_comm]
    rw [hdiag]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  exact Complex.ofReal_injective hC

/-- **Information-Theoretic XOR Lemma (`TZ '24`, Lemma 2.1 / Goldreich):**
for any two distributions (or real functions) `p₁, p₂` on `ZMod d`, if every character bias
`‖∑ a, χ_b(a) * (p₁ a - p₂ a)‖ ≤ M` (`M ≥ 0`), then `tvDist p₁ p₂ ≤ (√d / 2) * M`. -/
theorem tz24_lemma_2_1_xor {d : ℕ} [NeZero d] (p₁ p₂ : ZMod d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbias : ∀ b : ZMod d, ‖∑ a : ZMod d, zmodChar d b a * ((p₁ a - p₂ a : ℝ) : ℂ)‖ ≤ M) :
    tvDist p₁ p₂ ≤ (Real.sqrt (d : ℝ) / 2) * M := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hcs : (∑ a : ZMod d, |p₁ a - p₂ a|) ^ 2 ≤ (d : ℝ) * ∑ a : ZMod d, (p₁ a - p₂ a) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod d))
      (fun _ => (1 : ℝ)) (fun a => |p₁ a - p₂ a|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, sq_abs] at h
    exact h
  have hpars := zmod_parseval (d := d) (fun a => ((p₁ a - p₂ a : ℝ) : ℂ))
  have hnorm_eq : ∑ a : ZMod d, ‖((p₁ a - p₂ a : ℝ) : ℂ)‖ ^ 2 =
      ∑ a : ZMod d, (p₁ a - p₂ a) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq] at hpars
  have hsum_le : ∑ b : ZMod d, ‖∑ a : ZMod d, zmodChar d b a * ((p₁ a - p₂ a : ℝ) : ℂ)‖ ^ 2 ≤
      (d : ℝ) * M ^ 2 := by
    calc ∑ b : ZMod d, ‖∑ a : ZMod d, zmodChar d b a * ((p₁ a - p₂ a : ℝ) : ℂ)‖ ^ 2
        ≤ ∑ _b : ZMod d, M ^ 2 :=
          Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hbias b) 2
      _ = (d : ℝ) * M ^ 2 := by simp [ZMod.card]
  have hsq : (∑ a : ZMod d, |p₁ a - p₂ a|) ^ 2 ≤ (Real.sqrt (d : ℝ) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]
    linarith
  have hL1 : ∑ a : ZMod d, |p₁ a - p₂ a| ≤ Real.sqrt (d : ℝ) * M := by
    have hnn : 0 ≤ ∑ a : ZMod d, |p₁ a - p₂ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn' : 0 ≤ Real.sqrt (d : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM
    nlinarith
  unfold tvDist
  linarith

/-- **Remark 2.1 (`TZ '24`, p. 9):** for probability distributions (`∑ p₁ = ∑ p₂`), the trivial
character `b = 0` contributes `0`, so bounding only nontrivial characters `b ≠ 0` suffices. -/
theorem tz24_lemma_2_1_xor_nontrivial {d : ℕ} [NeZero d] (p₁ p₂ : ZMod d → ℝ)
    (hsum : ∑ a : ZMod d, p₁ a = ∑ a : ZMod d, p₂ a) {M : ℝ} (hM : 0 ≤ M)
    (hbias : ∀ b : ZMod d, b ≠ 0 →
      ‖∑ a : ZMod d, zmodChar d b a * ((p₁ a - p₂ a : ℝ) : ℂ)‖ ≤ M) :
    tvDist p₁ p₂ ≤ (Real.sqrt (d : ℝ) / 2) * M := by
  apply tz24_lemma_2_1_xor p₁ p₂ hM
  intro b
  by_cases hb : b = 0
  · subst hb
    have h0 : ∑ a : ZMod d, zmodChar d 0 a * ((p₁ a - p₂ a : ℝ) : ℂ) = 0 := by
      simp only [zmodChar_zero_left, one_mul, Complex.ofReal_sub, Finset.sum_sub_distrib]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hsum, sub_self]
    rw [h0, norm_zero]
    exact hM
  · exact hbias b hb

end ZModXOR

end PNP.TZ24FlowMatrixCalculusCore
