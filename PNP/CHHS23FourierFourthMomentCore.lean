/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.CHHS23PointLineCRTProtocolCore

/-!
# Additive `ZMod p` Fourier Projection & 4th-Moment Spectral Norm Core (`CHHS '23`)

This module formalizes the finite-field Fourier analysis and spectral-norm fourth-moment bounds
from Sections 2.1, 3, and 5 (`Lemma 16` and `Lemma 17`) of Tsun-Ming Cheung, Hamed Hatami,
Kaave Hosseini, and Morgan Shirley (*Separation of the Factorization Norm and Randomized
Communication Complexity*, *38th CCC*, LIPIcs Vol. 264, pp. 1:1–1:16, 2023,
`https://doi.org/10.4230/LIPIcs.CCC.2023.1`):

1. **Roots of Unity & `ZMod p` Fourier Orthogonality (`Section 1`):**
   - Defines `zmodRoot p a` (`ω_p^a` on `ZMod p`) and proves unit-norm, additive homomorphism,
     conjugation-inversion (`zmodRoot_neg`), and full geometric character orthogonality
     (`sum_zmodRoot_mul`).
2. **Negation-Closed Frequency Projections & Non-Symmetry Counterexample (`Section 2`):**
   - Defines the subspace projection `piMatC p S` on `G p := ZMod p × ZMod p` onto characters
     with second frequency `β ∈ S`, its real counterpart `piMatReal p S`, and the negation-closure
     predicate `IsNegClosed S` (`∀ b ∈ S, -b ∈ S`).
   - Proves that `IsNegClosed S` makes `piMatC p S` purely real, symmetric, and idempotent, whereas
     non-negation-closed `S_bad = {1} ⊆ ZMod 5` produces complex entries (`negControl_piMatC_nonreal`).
3. **Ambient Matrix `MReal`, Projected Matrix `MSReal`, & Exact Frobenius Mass (`Lemma 16`):**
   - Embeds `[q] × ZMod p` into `G p` (`embedQ`), defines `MReal q p` (`x y ≡ x' + y' (mod p)`),
     and sets `MSReal q p S := (piMatReal p S)ᵀ * MReal q p * piMatReal p S`.
   - Establishes the closed-form Fourier entry identity for `MSReal` and proves `Lemma 16`:
     `∑ a b, (MSReal q p S a b)^2 = q^2 * S.card` whenever `IsNegClosed S`.
4. **SVD-Free 4th-Moment Bound & Markov Existence (`Lemma 17`):**
   - Avoids singular-value and spectral-theorem machinery completely via a direct two-step complex
     Cauchy–Schwarz 4th-moment bound bounded by the exponential sum `rVal q p β`.
   - Proves the `8`-tuple collision bound `≤ 2 * q^7 - q^6` and extracts by Markov's inequality a
     negation-closed `S ⊆ ZMod p` with `p < 2 * S.card` and `matOpNorm (MSReal q p S)^8 < 4 * q^7`.
-/

set_option autoImplicit false

namespace PNP.CHHS23FourierFourthMomentCore

open scoped BigOperators Matrix
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq matOpNorm matOpNorm_nonneg
  matOpNorm_le_of_bilinear)
open PNP.CHHS23PointLineCRTProtocolCore (plCoord plCoord_le one_le_plCoord)

/-! ## Section 1: Roots of Unity and `ZMod p` Fourier Orthogonality -/

/-- Primitive `p`-th root of unity `ω_p = exp(2πi / p)` in `ℂ`. -/
noncomputable def primRoot (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

/-- `primRoot p` has complex norm `1`. -/
theorem norm_primRoot (p : ℕ) : ‖primRoot p‖ = 1 := by
  dsimp only [primRoot]
  have harg : (2 * Real.pi * Complex.I / (p : ℂ)) =
      ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- `(primRoot p) ^ p = 1` for every `p > 0`. -/
theorem primRoot_pow_self {p : ℕ} (hp : 0 < p) : primRoot p ^ p = 1 := by
  dsimp only [primRoot]
  rw [← Complex.exp_nat_mul]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- Reduction modulo `p` in the exponent of `primRoot p`. -/
theorem primRoot_pow_mod {p : ℕ} (hp : 0 < p) (k : ℕ) :
    primRoot p ^ (k % p) = primRoot p ^ k := by
  have hk : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  conv_rhs => rw [hk, pow_add, pow_mul, primRoot_pow_self hp, one_pow, one_mul]

/-- Character value `ω_p^a` for `a : ZMod p`. -/
noncomputable def zmodRoot (p : ℕ) (a : ZMod p) : ℂ :=
  (primRoot p) ^ a.val

/-- `zmodRoot p a` has complex norm `1`. -/
theorem norm_zmodRoot (p : ℕ) (a : ZMod p) : ‖zmodRoot p a‖ = 1 := by
  dsimp only [zmodRoot]
  rw [norm_pow, norm_primRoot, one_pow]

/-- `Complex.normSq (zmodRoot p a) = 1`. -/
theorem normSq_zmodRoot (p : ℕ) (a : ZMod p) : Complex.normSq (zmodRoot p a) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_zmodRoot, one_pow]

/-- `zmodRoot p a` is nonzero. -/
theorem zmodRoot_ne_zero (p : ℕ) (a : ZMod p) : zmodRoot p a ≠ 0 := by
  intro h
  have h1 := norm_zmodRoot p a
  rw [h, norm_zero] at h1
  norm_num at h1

/-- `zmodRoot p 0 = 1`. -/
theorem zmodRoot_zero (p : ℕ) : zmodRoot p 0 = 1 := by
  simp [zmodRoot]

/-- Additive homomorphism: `zmodRoot p (a + b) = zmodRoot p a * zmodRoot p b`. -/
theorem zmodRoot_add {p : ℕ} (hp : 0 < p) (a b : ZMod p) :
    zmodRoot p (a + b) = zmodRoot p a * zmodRoot p b := by
  have : NeZero p := ⟨hp.ne'⟩
  dsimp only [zmodRoot]
  rw [ZMod.val_add, primRoot_pow_mod hp, pow_add]

/-- Negation equals complex conjugation: `zmodRoot p (-a) = starRingEnd ℂ (zmodRoot p a)`. -/
theorem zmodRoot_neg {p : ℕ} (hp : 0 < p) (a : ZMod p) :
    zmodRoot p (-a) = starRingEnd ℂ (zmodRoot p a) := by
  have h1 : zmodRoot p a * zmodRoot p (-a) = 1 := by
    rw [← zmodRoot_add hp, add_neg_cancel, zmodRoot_zero]
  have h2 : zmodRoot p a * starRingEnd ℂ (zmodRoot p a) = 1 := by
    rw [Complex.mul_conj, normSq_zmodRoot]
    norm_num
  exact mul_left_cancel₀ (zmodRoot_ne_zero p a) (h1.trans h2.symm)

/-- Subtraction formula: `zmodRoot p (a - b) = zmodRoot p a * starRingEnd ℂ (zmodRoot p b)`. -/
theorem zmodRoot_sub {p : ℕ} (hp : 0 < p) (a b : ZMod p) :
    zmodRoot p (a - b) = zmodRoot p a * starRingEnd ℂ (zmodRoot p b) := by
  rw [sub_eq_add_neg, zmodRoot_add hp, zmodRoot_neg hp]

/-- Non-trivial characters take value different from `1` (`a ≠ 0 → zmodRoot p a ≠ 1`). -/
theorem zmodRoot_ne_one_of_ne_zero {p : ℕ} (hp : 0 < p) {a : ZMod p} (ha : a ≠ 0) :
    zmodRoot p a ≠ 1 := by
  have : NeZero p := ⟨hp.ne'⟩
  have ha_pos : 0 < a.val := by
    by_contra h0
    have hz : a.val = 0 := by omega
    have hac : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
    rw [hz, Nat.cast_zero] at hac
    exact ha hac.symm
  have ha_lt : a.val < p := ZMod.val_lt a
  dsimp only [zmodRoot, primRoot]
  rw [← Complex.exp_nat_mul]
  intro heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : (a.val : ℂ) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (p : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 := congrArg (· * (p : ℂ)) hk
    have h2 : (a.val : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) * (p : ℂ) =
        (a.val : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hp0]
    rw [h2] at h1
    calc (a.val : ℂ) * (2 * Real.pi * Complex.I)
        = (k : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := h1
      _ = (k : ℂ) * (p : ℂ) * (2 * Real.pi * Complex.I) := by ring
  have hc : (a.val : ℂ) = (((k * (p : ℤ) : ℤ)) : ℂ) := by
    have hca : (a.val : ℂ) = (k : ℂ) * (p : ℂ) := mul_right_cancel₀ hpiI hmul
    push_cast
    exact hca
  have hz : (a.val : ℤ) = k * (p : ℤ) := by
    exact_mod_cast hc
  have h1 : 0 < (a.val : ℤ) := by omega
  have h2 : (a.val : ℤ) < (p : ℤ) := by omega
  rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith

/-- Full additive character orthogonality on `ZMod p`:
`∑ x : ZMod p, zmodRoot p (k * x) = if k = 0 then p else 0`. -/
theorem sum_zmodRoot_mul {p : ℕ} [NeZero p] (k : ZMod p) :
    (∑ x : ZMod p, zmodRoot p (k * x)) = if k = 0 then (p : ℂ) else 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  by_cases hk : k = 0
  · subst hk
    simp [zmodRoot_zero]
  · simp only [hk, ↓reduceIte]
    let S : ℂ := ∑ x : ZMod p, zmodRoot p (k * x)
    have hshift : S = zmodRoot p k * S := by
      calc S = ∑ x : ZMod p, zmodRoot p (k * (x + 1)) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
              (fun x => zmodRoot p (k * x))).symm
        _ = ∑ x : ZMod p, zmodRoot p k * zmodRoot p (k * x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, mul_one, add_comm, zmodRoot_add hp]
        _ = zmodRoot p k * S := (Finset.mul_sum _ _ _).symm
    have hmul0 : (1 - zmodRoot p k) * S = 0 := by
      calc (1 - zmodRoot p k) * S = S - zmodRoot p k * S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    have hne : 1 - zmodRoot p k ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (zmodRoot_ne_one_of_ne_zero hp hk))
    exact (mul_eq_zero.mp hmul0).resolve_left hne

/-! ## Section 2: Negation-Closed Projections on `ZMod p × ZMod p` & Negative Control -/

/-- Index group `G_p := ZMod p × ZMod p`. -/
abbrev G (p : ℕ) : Type := ZMod p × ZMod p

/-- Negation-closure condition `S = -S` required so `π_S` is real and symmetric. -/
def IsNegClosed {p : ℕ} (S : Finset (ZMod p)) : Prop :=
  ∀ b, b ∈ S → -b ∈ S

/-- Complex orthogonal projection onto the subspace spanned by characters `χ_{α, β}`
with `α ∈ ZMod p` and `β ∈ S`. -/
noncomputable def piMatC (p : ℕ) (S : Finset (ZMod p)) : Matrix (G p) (G p) ℂ :=
  fun a b =>
    if a.1 = b.1 then ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (a.2 - b.2)) else 0

/-- Real projection matrix `π_S = Re(piMatC p S)` on `G p`. -/
noncomputable def piMatReal (p : ℕ) (S : Finset (ZMod p)) : Matrix (G p) (G p) ℝ :=
  fun a b => (piMatC p S a b).re

/-- When `S` is negation-closed (`S = -S`), `∑ β ∈ S, zmodRoot p (β * d)` has zero imaginary
part (`star z = z`). -/
theorem sum_zmodRoot_negClosed_im {p : ℕ} (hp : 0 < p) {S : Finset (ZMod p)}
    (hS : IsNegClosed S) (d : ZMod p) :
    (∑ β ∈ S, zmodRoot p (β * d)).im = 0 := by
  have hconj : starRingEnd ℂ (∑ β ∈ S, zmodRoot p (β * d)) =
      ∑ β ∈ S, zmodRoot p (β * d) := by
    rw [map_sum]
    have hrew : ∀ β : ZMod p, starRingEnd ℂ (zmodRoot p (β * d)) = zmodRoot p ((-β) * d) := by
      intro β
      rw [neg_mul, zmodRoot_neg hp]
    simp_rw [hrew]
    refine Finset.sum_bij (fun β _ => -β) (fun β hβ => hS β hβ) ?_ ?_ (fun _ _ => rfl)
    · intro β₁ _ β₂ _ h
      exact neg_inj.mp h
    · intro β hβ
      exact ⟨-β, hS β hβ, neg_neg β⟩
  exact Complex.conj_eq_iff_im.mp hconj

/-- For negation-closed `S`, every entry of `piMatC p S` is real and equals `piMatReal p S`. -/
theorem piMatC_eq_ofReal_of_negClosed {p : ℕ} (hp : 0 < p) {S : Finset (ZMod p)}
    (hS : IsNegClosed S) (a b : G p) :
    piMatC p S a b = ((piMatReal p S a b : ℝ) : ℂ) := by
  dsimp only [piMatReal]
  refine Complex.ext rfl ?_
  simp only [Complex.ofReal_im]
  dsimp only [piMatC]
  split_ifs with h
  · have hpinv : ((p : ℂ)⁻¹).im = 0 := by
      have : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    simp [Complex.mul_im, hpinv, sum_zmodRoot_negClosed_im hp hS]
  · simp

/-- Negation-closure ensures `piMatReal p S` is symmetric: `(piMatReal p S)ᵀ = piMatReal p S`. -/
theorem piMatReal_symm {p : ℕ} (_hp : 0 < p) {S : Finset (ZMod p)} (hS : IsNegClosed S) :
    (piMatReal p S)ᵀ = piMatReal p S := by
  ext a b
  dsimp only [Matrix.transpose_apply, piMatReal, piMatC]
  by_cases h : a.1 = b.1
  · have hb : b.1 = a.1 := h.symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have heq : (∑ β ∈ S, zmodRoot p (β * (b.2 - a.2))) =
        ∑ β ∈ S, zmodRoot p (β * (a.2 - b.2)) := by
      have hsub : ∀ β : ZMod p, β * (b.2 - a.2) = (-β) * (a.2 - b.2) := fun β => by ring
      simp_rw [hsub]
      refine Finset.sum_bij (fun β _ => -β) (fun β hβ => hS β hβ) ?_ ?_ (fun _ _ => rfl)
      · intro β₁ _ β₂ _ heq'; exact neg_inj.mp heq'
      · intro β hβ; exact ⟨-β, hS β hβ, neg_neg β⟩
    rw [heq]
  · have hb : b.1 ≠ a.1 := fun e => h e.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- `piMatC p S` is idempotent: `piMatC p S * piMatC p S = piMatC p S`. -/
theorem piMatC_idem {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    piMatC p S * piMatC p S = piMatC p S := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  ext a b
  rw [Matrix.mul_apply]
  dsimp only [piMatC]
  by_cases hab : a.1 = b.1
  · have hR : (if a.1 = b.1 then ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (a.2 - b.2)) else 0) =
        ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (a.2 - b.2)) := by simp [hab]
    rw [hR]
    have hcollapse : (∑ c : G p,
        (if a.1 = c.1 then ((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c.2)) else 0) *
        (if c.1 = b.1 then ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c.2 - b.2)) else 0)) =
        ∑ c2 : ZMod p, (((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c2))) *
          (((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c2 - b.2))) := by
      calc (∑ c : G p,
          (if a.1 = c.1 then ((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c.2)) else 0) *
          (if c.1 = b.1 then ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c.2 - b.2)) else 0))
          = ∑ x : ZMod p, ∑ c2 : ZMod p,
              (if a.1 = x then ((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c2)) else 0) *
              (if x = b.1 then ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c2 - b.2)) else 0) :=
            Fintype.sum_prod_type _
        _ = ∑ c2 : ZMod p,
              (if a.1 = a.1 then ((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c2)) else 0) *
              (if a.1 = b.1 then ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c2 - b.2)) else 0) := by
            refine Finset.sum_eq_single a.1 ?_ (fun ha => absurd (Finset.mem_univ a.1) ha)
            intro x _ hx
            refine Finset.sum_eq_zero fun c2 _ => ?_
            simp [hx.symm]
        _ = ∑ c2 : ZMod p, (((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c2))) *
              (((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c2 - b.2))) := by
            refine Finset.sum_congr rfl fun c2 _ => ?_
            simp [hab]
    rw [hcollapse]
    have hexpand : ∀ c2 : ZMod p,
        (((p : ℂ)⁻¹) * ∑ α ∈ S, zmodRoot p (α * (a.2 - c2))) *
        (((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (c2 - b.2))) =
        ((p : ℂ)⁻¹) * ((p : ℂ)⁻¹) * ∑ α ∈ S, ∑ β ∈ S,
          zmodRoot p (α * a.2 - β * b.2) * zmodRoot p ((β - α) * c2) := by
      intro c2
      rw [mul_mul_mul_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [← zmodRoot_add hp]
      congr 1
      ring
    simp_rw [hexpand, ← Finset.mul_sum]
    have hswap : (∑ c2 : ZMod p, ∑ α ∈ S, ∑ β ∈ S,
        zmodRoot p (α * a.2 - β * b.2) * zmodRoot p ((β - α) * c2)) =
        ∑ α ∈ S, ∑ β ∈ S, zmodRoot p (α * a.2 - β * b.2) *
          ∑ c2 : ZMod p, zmodRoot p ((β - α) * c2) := by
      calc (∑ c2 : ZMod p, ∑ α ∈ S, ∑ β ∈ S,
            zmodRoot p (α * a.2 - β * b.2) * zmodRoot p ((β - α) * c2))
          = ∑ α ∈ S, ∑ c2 : ZMod p, ∑ β ∈ S,
              zmodRoot p (α * a.2 - β * b.2) * zmodRoot p ((β - α) * c2) := Finset.sum_comm
        _ = ∑ α ∈ S, ∑ β ∈ S, ∑ c2 : ZMod p,
              zmodRoot p (α * a.2 - β * b.2) * zmodRoot p ((β - α) * c2) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α ∈ S, ∑ β ∈ S, zmodRoot p (α * a.2 - β * b.2) *
              ∑ c2 : ZMod p, zmodRoot p ((β - α) * c2) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hdiag : (∑ α ∈ S, ∑ β ∈ S, zmodRoot p (α * a.2 - β * b.2) *
        ∑ c2 : ZMod p, zmodRoot p ((β - α) * c2)) =
        (p : ℂ) * ∑ β ∈ S, zmodRoot p (β * (a.2 - b.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hinner : (∑ β ∈ S, zmodRoot p (α * a.2 - β * b.2) *
          ∑ c2 : ZMod p, zmodRoot p ((β - α) * c2)) =
          (p : ℂ) * zmodRoot p (α * (a.2 - b.2)) := by
        calc (∑ β ∈ S, zmodRoot p (α * a.2 - β * b.2) *
              ∑ c2 : ZMod p, zmodRoot p ((β - α) * c2))
            = zmodRoot p (α * a.2 - α * b.2) * ∑ c2 : ZMod p, zmodRoot p ((α - α) * c2) := by
              refine Finset.sum_eq_single α ?_ (fun hna => absurd hα hna)
              intro β _ hne
              simp [sum_zmodRoot_mul, sub_ne_zero.mpr hne]
          _ = (p : ℂ) * zmodRoot p (α * (a.2 - b.2)) := by
              simp [zmodRoot_zero]
              ring
      exact hinner
    rw [hdiag]
    field_simp [hp0]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hac : a.1 = c.1
    · have hcb : c.1 ≠ b.1 := fun h => hab (hac.trans h)
      simp [hac, hcb]
    · simp [hac]

/-- `piMatReal p S` is idempotent whenever `S` is negation-closed. -/
theorem piMatReal_idem {p : ℕ} [NeZero p] {S : Finset (ZMod p)} (hS : IsNegClosed S) :
    piMatReal p S * piMatReal p S = piMatReal p S := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  ext a b
  have hc := congrFun (congrFun (piMatC_idem S) a) b
  have hcast : (( (piMatReal p S * piMatReal p S) a b : ℝ) : ℂ) =
      (piMatC p S * piMatC p S) a b := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.ofReal_mul, piMatC_eq_ofReal_of_negClosed hp hS a c,
      piMatC_eq_ofReal_of_negClosed hp hS c b]
  rw [← hcast, piMatC_eq_ofReal_of_negClosed hp hS a b] at hc
  exact Complex.ofReal_injective hc

/-- Explicit negative-control set `S_bad = {1} ⊆ ZMod 5` violating negation closure (`1 ≠ -1`),
demonstrating why projection symmetry/reality fails without `S = -S`. -/
def negControl_S_bad_5 : Finset (ZMod 5) := {1}

/-- `negControl_S_bad_5` fails `IsNegClosed`. -/
theorem negControl_not_negClosed : ¬ IsNegClosed negControl_S_bad_5 := by
  intro h
  have hmem : (-1 : ZMod 5) ∈ negControl_S_bad_5 := h 1 (Finset.mem_singleton_self 1)
  revert hmem
  decide

/-- Without negation closure (`S_bad = {1} ⊆ ZMod 5`), `piMatC` fails to be real-valued:
`(piMatC 5 {1} (0, 0) (0, 1)).im ≠ 0`. -/
theorem negControl_piMatC_nonreal :
    (piMatC 5 negControl_S_bad_5 (0, 0) (0, 1)).im ≠ 0 := by
  dsimp only [piMatC, negControl_S_bad_5]
  simp only [↓reduceIte, Finset.sum_singleton]
  have harg : ((1 : ZMod 5) * ((0 : ZMod 5) - (1 : ZMod 5))).val = 4 := by decide
  have hexp : zmodRoot 5 ((1 : ZMod 5) * ((0 : ZMod 5) - (1 : ZMod 5))) =
      Complex.exp (((8 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    dsimp only [zmodRoot, primRoot]
    rw [harg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp]
  have h5 : ((5 : ℕ) : ℂ)⁻¹ = (((5 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
  have him : (((5 : ℕ) : ℂ)⁻¹ * Complex.exp (((8 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)).im =
      (5 : ℝ)⁻¹ * Real.sin (8 * Real.pi / 5) := by
    rw [h5, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  change (((5 : ℕ) : ℂ)⁻¹ * Complex.exp (((8 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)).im ≠ 0
  rw [him]
  have hsin : Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
    have hpi : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
    rw [hpi, Real.sin_two_pi_sub]
  rw [hsin]
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hpos.ne')

/-! ## Section 3: Ambient Matrix `MReal`, Projected `MSReal`, & `Lemma 16` -/

/-- Natural embedding `embedQ : Fin q → ZMod p` mapping `i` to `(i + 1 : ZMod p)`. -/
def embedQ {q p : ℕ} (i : Fin q) : ZMod p :=
  ((plCoord i : ℕ) : ZMod p)

/-- When `q ≤ p`, `embedQ : Fin q → ZMod p` is injective. -/
theorem embedQ_injective {q p : ℕ} (hqp : q ≤ p) : Function.Injective (@embedQ q p) := by
  intro i j hij
  dsimp only [embedQ, plCoord] at hij
  have hi : i.val < p := lt_of_lt_of_le i.isLt hqp
  have hj : j.val < p := lt_of_lt_of_le j.isLt hqp
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hi
  have : NeZero p := ⟨hp.ne'⟩
  have hij0 : ((i.val : ℕ) : ZMod p) = ((j.val : ℕ) : ZMod p) := by
    have h1 : ((i.val : ℕ) : ZMod p) + 1 = ((j.val : ℕ) : ZMod p) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using hij
    exact add_right_cancel h1
  have hv := congrArg ZMod.val hij0
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv
  exact Fin.ext hv

/-- Ambient `(ZMod p × ZMod p) × (ZMod p × ZMod p)` matrix `M[(x, x'), (y, y')] = 1` iff
`x, y ∈ embedQ([q])` and `x * y ≡ x' + y' (mod p)` (Section 5). -/
noncomputable def MReal (q p : ℕ) : Matrix (G p) (G p) ℝ := by
  classical
  exact fun a b =>
    if ∃ (i j : Fin q), a.1 = embedQ i ∧ b.1 = embedQ j ∧ embedQ i * embedQ j = a.2 + b.2
    then 1 else 0

/-- Evaluation of `MReal` on embedded coordinates `(embedQ i, x')`, `(embedQ j, y')`. -/
theorem MReal_entry_embed {q p : ℕ} (hqp : q ≤ p) (i j : Fin q) (x' y' : ZMod p) :
    MReal q p (embedQ i, x') (embedQ j, y') =
      if embedQ i * embedQ j = x' + y' then 1 else 0 := by
  classical
  dsimp only [MReal]
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨i', j', hi', hj', heq⟩ := h1
    have hi : i = i' := embedQ_injective hqp hi'
    have hj : j = j' := embedQ_injective hqp hj'
    subst hi; subst hj
    exact absurd heq h2
  · exact absurd ⟨i, j, rfl, rfl, h2⟩ h1
  · rfl

/-- `MReal` vanishes outside the embedded image `embedQ([q])`. -/
theorem MReal_eq_zero_of_not_fst {q p : ℕ} {a b : G p} (h : ∀ i : Fin q, a.1 ≠ embedQ i) :
    MReal q p a b = 0 := by
  classical
  dsimp only [MReal]
  split_ifs with hex
  · obtain ⟨i, _, hi, _⟩ := hex
    exact absurd hi (h i)
  · rfl

/-- `MReal` vanishes when the column's first coordinate is outside `embedQ([q])`. -/
theorem MReal_eq_zero_of_not_snd {q p : ℕ} {a b : G p} (h : ∀ j : Fin q, b.1 ≠ embedQ j) :
    MReal q p a b = 0 := by
  classical
  dsimp only [MReal]
  split_ifs with hex
  · obtain ⟨_, j, _, hj, _⟩ := hex
    exact absurd hj (h j)
  · rfl

/-- Projected matrix `M_S := π_Sᵀ * M * π_S` on `G p × G p`. -/
noncomputable def MSReal (q p : ℕ) [NeZero p] (S : Finset (ZMod p)) : Matrix (G p) (G p) ℝ :=
  (piMatReal p S)ᵀ * MReal q p * piMatReal p S

/-- `MSReal` vanishes outside `embedQ([q])` in the row coordinate. -/
theorem MSReal_eq_zero_of_not_fst {q p : ℕ} [NeZero p] (S : Finset (ZMod p)) {a b : G p}
    (h : ∀ i : Fin q, a.1 ≠ embedQ i) :
    MSReal q p S a b = 0 := by
  dsimp only [MSReal]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Matrix.mul_apply]
  have hleft : (∑ d : G p, (piMatReal p S)ᵀ a d * MReal q p d c) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases had : a.1 = d.1
    · have hnd : ∀ i : Fin q, d.1 ≠ embedQ i := fun i hd => h i (had.trans hd)
      rw [MReal_eq_zero_of_not_fst hnd, mul_zero]
    · have hpi : (piMatReal p S)ᵀ a d = 0 := by
        dsimp only [Matrix.transpose_apply, piMatReal, piMatC]
        have hda : d.1 ≠ a.1 := fun hd => had hd.symm
        simp [hda]
      rw [hpi, zero_mul]
  rw [hleft, zero_mul]

/-- `MSReal` vanishes outside `embedQ([q])` in the column coordinate. -/
theorem MSReal_eq_zero_of_not_snd {q p : ℕ} [NeZero p] (S : Finset (ZMod p)) {a b : G p}
    (h : ∀ j : Fin q, b.1 ≠ embedQ j) :
    MSReal q p S a b = 0 := by
  dsimp only [MSReal]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hcb : c.1 = b.1
  · have hnc : ∀ j : Fin q, c.1 ≠ embedQ j := fun j hc => h j (hcb.symm.trans hc)
    have hleft : ((piMatReal p S)ᵀ * MReal q p) a c = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [MReal_eq_zero_of_not_snd hnc, mul_zero]
    rw [hleft, zero_mul]
  · have hpi : piMatReal p S c b = 0 := by
      dsimp only [piMatReal, piMatC]
      simp [hcb]
    rw [hpi, mul_zero]

/-- Exact complex Fourier entry formula for `MSReal` on embedded coordinates when `S = -S`:
`MSReal q p S (embedQ i, x') (embedQ j, y') = p⁻¹ * ∑ β ∈ S, ω_p^{β (i j - x' - y')}`. -/
theorem MSReal_entry_embed_complex {q p : ℕ} [NeZero p] (hqp : q ≤ p)
    {S : Finset (ZMod p)} (hS : IsNegClosed S) (i j : Fin q) (x' y' : ZMod p) :
    ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) =
      ((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (embedQ i * embedQ j - x' - y')) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  dsimp only [MSReal]
  rw [piMatReal_symm hp hS]
  have hcast : (( (piMatReal p S * MReal q p * piMatReal p S)
      (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) =
      ∑ c : G p, ∑ d : G p,
        piMatC p S (embedQ i, x') d * ((MReal q p d c : ℝ) : ℂ) * piMatC p S c (embedQ j, y') := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    have hleft : ∀ c : G p, (((piMatReal p S * MReal q p) (embedQ i, x') c *
        piMatReal p S c (embedQ j, y') : ℝ) : ℂ) =
        ∑ d : G p, piMatC p S (embedQ i, x') d * ((MReal q p d c : ℝ) : ℂ) *
          piMatC p S c (embedQ j, y') := by
      intro c
      rw [Matrix.mul_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.ofReal_mul, piMatC_eq_ofReal_of_negClosed hp hS,
        piMatC_eq_ofReal_of_negClosed hp hS]
    simp_rw [hleft]
  rw [hcast]
  have hcol : (∑ c : G p, ∑ d : G p,
      piMatC p S (embedQ i, x') d * ((MReal q p d c : ℝ) : ℂ) * piMatC p S c (embedQ j, y')) =
      ∑ w' : ZMod p, ∑ z' : ZMod p,
        piMatC p S (embedQ i, x') (embedQ i, z') *
          ((MReal q p (embedQ i, z') (embedQ j, w') : ℝ) : ℂ) *
          piMatC p S (embedQ j, w') (embedQ j, y') := by
    calc (∑ c : G p, ∑ d : G p,
          piMatC p S (embedQ i, x') d * ((MReal q p d c : ℝ) : ℂ) * piMatC p S c (embedQ j, y'))
        = ∑ y : ZMod p, ∑ w' : ZMod p, ∑ d : G p,
            piMatC p S (embedQ i, x') d * ((MReal q p d (y, w') : ℝ) : ℂ) *
              piMatC p S (y, w') (embedQ j, y') := Fintype.sum_prod_type _
      _ = ∑ w' : ZMod p, ∑ d : G p,
            piMatC p S (embedQ i, x') d * ((MReal q p d (embedQ j, w') : ℝ) : ℂ) *
              piMatC p S (embedQ j, w') (embedQ j, y') := by
          refine Finset.sum_eq_single (embedQ j) ?_ (fun hj => absurd (Finset.mem_univ _) hj)
          intro y _ hy
          refine Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun d _ => ?_
          have hpi : piMatC p S (y, w') (embedQ j, y') = 0 := by dsimp only [piMatC]; simp [hy]
          rw [hpi, mul_zero]
      _ = ∑ w' : ZMod p, ∑ x : ZMod p, ∑ z' : ZMod p,
            piMatC p S (embedQ i, x') (x, z') * ((MReal q p (x, z') (embedQ j, w') : ℝ) : ℂ) *
              piMatC p S (embedQ j, w') (embedQ j, y') := by
          refine Finset.sum_congr rfl fun w' _ => Fintype.sum_prod_type _
      _ = ∑ w' : ZMod p, ∑ z' : ZMod p,
            piMatC p S (embedQ i, x') (embedQ i, z') *
              ((MReal q p (embedQ i, z') (embedQ j, w') : ℝ) : ℂ) *
              piMatC p S (embedQ j, w') (embedQ j, y') := by
          refine Finset.sum_congr rfl fun w' _ => ?_
          refine Finset.sum_eq_single (embedQ i) ?_ (fun hi => absurd (Finset.mem_univ _) hi)
          intro x _ hx
          refine Finset.sum_eq_zero fun z' _ => ?_
          have hpi : piMatC p S (embedQ i, x') (x, z') = 0 := by
            dsimp only [piMatC]; simp [hx.symm]
          rw [hpi, zero_mul, zero_mul]
  rw [hcol]
  have hcol2 : (∑ w' : ZMod p, ∑ z' : ZMod p,
      piMatC p S (embedQ i, x') (embedQ i, z') *
        ((MReal q p (embedQ i, z') (embedQ j, w') : ℝ) : ℂ) *
        piMatC p S (embedQ j, w') (embedQ j, y')) =
      ∑ z' : ZMod p,
        piMatC p S (embedQ i, x') (embedQ i, z') *
        piMatC p S (embedQ j, embedQ i * embedQ j - z') (embedQ j, y') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    calc (∑ w' : ZMod p,
          piMatC p S (embedQ i, x') (embedQ i, z') *
            ((MReal q p (embedQ i, z') (embedQ j, w') : ℝ) : ℂ) *
            piMatC p S (embedQ j, w') (embedQ j, y'))
        = piMatC p S (embedQ i, x') (embedQ i, z') *
            ((MReal q p (embedQ i, z') (embedQ j, embedQ i * embedQ j - z') : ℝ) : ℂ) *
            piMatC p S (embedQ j, embedQ i * embedQ j - z') (embedQ j, y') := by
          refine Finset.sum_eq_single (embedQ i * embedQ j - z') ?_
            (fun hn => absurd (Finset.mem_univ _) hn)
          intro w' _ hne
          rw [MReal_entry_embed hqp]
          have heq' : ¬ embedQ i * embedQ j = z' + w' := by
            intro h; exact hne (eq_sub_of_add_eq' h.symm)
          simp [heq']
      _ = piMatC p S (embedQ i, x') (embedQ i, z') *
            piMatC p S (embedQ j, embedQ i * embedQ j - z') (embedQ j, y') := by
          have heq_sub : embedQ i * embedQ j = z' + (embedQ i * embedQ j - z') := by ring
          rw [MReal_entry_embed hqp, ite_eq_left_of_eq_true _ _ (eq_true heq_sub)]
          simp
  rw [hcol2]
  have hexp : ∀ z' : ZMod p,
      piMatC p S (embedQ i, x') (embedQ i, z') *
        piMatC p S (embedQ j, embedQ i * embedQ j - z') (embedQ j, y') =
      ((p : ℂ)⁻¹) * ((p : ℂ)⁻¹) * ∑ α ∈ S, ∑ β ∈ S,
        zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) *
        zmodRoot p ((-(α + β)) * z') := by
    intro z'
    dsimp only [piMatC]
    simp only [↓reduceIte]
    rw [mul_mul_mul_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp_rw [← zmodRoot_add hp]
    congr 1
    ring
  simp_rw [hexp, ← Finset.mul_sum]
  have hswap2 : (∑ z' : ZMod p, ∑ α ∈ S, ∑ β ∈ S,
      zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) * zmodRoot p ((-(α + β)) * z')) =
      ∑ β ∈ S, ∑ α ∈ S, zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) *
        ∑ z' : ZMod p, zmodRoot p ((-(α + β)) * z') := by
    calc (∑ z' : ZMod p, ∑ α ∈ S, ∑ β ∈ S,
          zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) * zmodRoot p ((-(α + β)) * z'))
        = ∑ α ∈ S, ∑ z' : ZMod p, ∑ β ∈ S,
            zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) * zmodRoot p ((-(α + β)) * z') :=
          Finset.sum_comm
      _ = ∑ α ∈ S, ∑ β ∈ S, ∑ z' : ZMod p,
            zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) * zmodRoot p ((-(α + β)) * z') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ β ∈ S, ∑ α ∈ S, ∑ z' : ZMod p,
            zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) * zmodRoot p ((-(α + β)) * z') :=
          Finset.sum_comm
      _ = ∑ β ∈ S, ∑ α ∈ S, zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) *
            ∑ z' : ZMod p, zmodRoot p ((-(α + β)) * z') := by
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          exact (Finset.mul_sum _ _ _).symm
  rw [hswap2]
  have hcollapse2 : (∑ β ∈ S, ∑ α ∈ S, zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) *
      ∑ z' : ZMod p, zmodRoot p ((-(α + β)) * z')) =
      (p : ℂ) * ∑ β ∈ S, zmodRoot p (β * (embedQ i * embedQ j - x' - y')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hinner : (∑ α ∈ S, zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) *
        ∑ z' : ZMod p, zmodRoot p ((-(α + β)) * z')) =
        (p : ℂ) * zmodRoot p (β * (embedQ i * embedQ j - x' - y')) := by
      calc (∑ α ∈ S, zmodRoot p (α * x' + β * (embedQ i * embedQ j - y')) *
            ∑ z' : ZMod p, zmodRoot p ((-(α + β)) * z'))
          = zmodRoot p ((-β) * x' + β * (embedQ i * embedQ j - y')) *
              ∑ z' : ZMod p, zmodRoot p ((-(-β + β)) * z') := by
            refine Finset.sum_eq_single (-β) ?_ (fun hna => absurd (hS β hβ) hna)
            intro α _ hne
            have hnz : -(α + β) ≠ 0 := by
              intro h0
              apply hne
              exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h0)
            rw [sum_zmodRoot_mul, ite_eq_right_of_eq_false _ _ (eq_false hnz), mul_zero]
        _ = (p : ℂ) * zmodRoot p (β * (embedQ i * embedQ j - x' - y')) := by
            have harg : (-β) * x' + β * (embedQ i * embedQ j - y') =
                β * (embedQ i * embedQ j - x' - y') := by ring
            rw [harg]
            simp [zmodRoot_zero]
            ring
    exact hinner
  rw [hcollapse2]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp [hp0]

/-- **Lemma 16 (Exact Frobenius Mass of `M_S`):**
For any prime (or positive `p`), `q ≤ p`, and negation-closed `S ⊆ ZMod p`,
`‖MSReal q p S‖_F^2 = q^2 * |S|`. -/
theorem frobSq_MSReal {q p : ℕ} [NeZero p] (hqp : q ≤ p) {S : Finset (ZMod p)}
    (hS : IsNegClosed S) :
    ∑ a : G p, ∑ b : G p, (MSReal q p S a b) ^ 2 = (q : ℝ) ^ 2 * (S.card : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hC : ((∑ a : G p, ∑ b : G p, (MSReal q p S a b) ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) ^ 2 * (S.card : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have heq_row : (∑ a : G p, ((∑ b : G p, (MSReal q p S a b) ^ 2 : ℝ) : ℂ)) =
        ∑ i : Fin q, ∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p,
          ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) ^ 2 := by
      have hsub1 : ∀ a : G p, ((∑ b : G p, (MSReal q p S a b) ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin q, ∑ y' : ZMod p, ((MSReal q p S a (embedQ j, y') : ℝ) : ℂ) ^ 2 := by
        intro a
        rw [Complex.ofReal_sum, Fintype.sum_prod_type]
        simp_rw [Complex.ofReal_pow]
        have hsum_j : (∑ y : ZMod p, ∑ y' : ZMod p, ((MSReal q p S a (y, y') : ℝ) : ℂ) ^ 2) =
            ∑ y ∈ Finset.univ.image (@embedQ q p),
              ∑ y' : ZMod p, ((MSReal q p S a (y, y') : ℝ) : ℂ) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hnot : ∀ j : Fin q, y ≠ embedQ j := fun j hj =>
            hny (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
          rw [MSReal_eq_zero_of_not_snd S hnot]
          simp
        rw [hsum_j, Finset.sum_image]
        intro x _ y _ hxy; exact embedQ_injective hqp hxy
      simp_rw [hsub1]
      rw [Fintype.sum_prod_type]
      have hsum_i : (∑ x : ZMod p, ∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p,
            ((MSReal q p S (x, x') (embedQ j, y') : ℝ) : ℂ) ^ 2) =
          ∑ x ∈ Finset.univ.image (@embedQ q p), ∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p,
            ((MSReal q p S (x, x') (embedQ j, y') : ℝ) : ℂ) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
        refine Finset.sum_eq_zero fun x' _ => ?_
        refine Finset.sum_eq_zero fun j _ => ?_
        refine Finset.sum_eq_zero fun y' _ => ?_
        have hnot : ∀ i : Fin q, x ≠ embedQ i := fun i hi => hnx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
        rw [MSReal_eq_zero_of_not_fst S hnot]
        simp
      rw [hsum_i, Finset.sum_image]
      intro x _ y _ hxy; exact embedQ_injective hqp hxy
    rw [heq_row]
    have hpair : ∀ i j : Fin q, (∑ x' : ZMod p, ∑ y' : ZMod p,
        ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) ^ 2) = (S.card : ℂ) := by
      intro i j
      have hsq : ∀ x' y' : ZMod p,
          ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) ^ 2 =
          ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) *
          starRingEnd ℂ ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) := by
        intro x' y'
        rw [Complex.conj_ofReal, sq]
      simp_rw [hsq, MSReal_entry_embed_complex hqp hS]
      have hterm : ∀ x' y' : ZMod p,
          (((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (embedQ i * embedQ j - x' - y'))) *
          starRingEnd ℂ (((p : ℂ)⁻¹) * ∑ γ ∈ S, zmodRoot p (γ * (embedQ i * embedQ j - x' - y'))) =
          ((p : ℂ)⁻¹) * ((p : ℂ)⁻¹) * ∑ β ∈ S, ∑ γ ∈ S,
            zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
            zmodRoot p ((γ - β) * x') *
            zmodRoot p ((γ - β) * y') := by
        intro x' y'
        have hp_conj : starRingEnd ℂ ((p : ℂ)⁻¹) = ((p : ℂ)⁻¹) := by
          have : (p : ℂ)⁻¹ = (((p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.conj_ofReal]
        rw [map_mul, hp_conj, map_sum]
        rw [mul_mul_mul_comm]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← zmodRoot_neg hp]
        simp_rw [← zmodRoot_add hp]
        congr 1
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hswap : (∑ x' : ZMod p, ∑ y' : ZMod p, ∑ β ∈ S, ∑ γ ∈ S,
          zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
          zmodRoot p ((γ - β) * x') *
          zmodRoot p ((γ - β) * y')) =
          ∑ β ∈ S, ∑ γ ∈ S,
            zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
            (∑ x' : ZMod p, zmodRoot p ((γ - β) * x')) *
            (∑ y' : ZMod p, zmodRoot p ((γ - β) * y')) := by
        calc ∑ x' : ZMod p, ∑ y' : ZMod p, ∑ β ∈ S, ∑ γ ∈ S,
              zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
              zmodRoot p ((γ - β) * x') *
              zmodRoot p ((γ - β) * y')
            = ∑ x' : ZMod p, ∑ β ∈ S, ∑ y' : ZMod p, ∑ γ ∈ S,
                zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                zmodRoot p ((γ - β) * x') *
                zmodRoot p ((γ - β) * y') := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β ∈ S, ∑ x' : ZMod p, ∑ y' : ZMod p, ∑ γ ∈ S,
                zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                zmodRoot p ((γ - β) * x') *
                zmodRoot p ((γ - β) * y') := Finset.sum_comm
          _ = ∑ β ∈ S, ∑ γ ∈ S, ∑ x' : ZMod p, ∑ y' : ZMod p,
                zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                zmodRoot p ((γ - β) * x') *
                zmodRoot p ((γ - β) * y') := by
              refine Finset.sum_congr rfl fun β _ => ?_
              calc ∑ x' : ZMod p, ∑ y' : ZMod p, ∑ γ ∈ S,
                    zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                    zmodRoot p ((γ - β) * x') *
                    zmodRoot p ((γ - β) * y')
                  = ∑ x' : ZMod p, ∑ γ ∈ S, ∑ y' : ZMod p,
                      zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                      zmodRoot p ((γ - β) * x') *
                      zmodRoot p ((γ - β) * y') :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ γ ∈ S, ∑ x' : ZMod p, ∑ y' : ZMod p,
                      zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                      zmodRoot p ((γ - β) * x') *
                      zmodRoot p ((γ - β) * y') := Finset.sum_comm
          _ = ∑ β ∈ S, ∑ γ ∈ S,
                zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                (∑ x' : ZMod p, zmodRoot p ((γ - β) * x')) *
                (∑ y' : ZMod p, zmodRoot p ((γ - β) * y')) := by
              refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
              have hx1 : ∀ x' : ZMod p, (∑ y' : ZMod p,
                  zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                  zmodRoot p ((γ - β) * x') *
                  zmodRoot p ((γ - β) * y')) =
                  (zmodRoot p ((β - γ) * (embedQ i * embedQ j)) * zmodRoot p ((γ - β) * x')) *
                    ∑ y' : ZMod p, zmodRoot p ((γ - β) * y') := fun x' => by
                rw [← Finset.mul_sum]
              simp_rw [hx1, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hswap]
      have hdiag : (∑ β ∈ S, ∑ γ ∈ S,
          zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
          (∑ x' : ZMod p, zmodRoot p ((γ - β) * x')) *
          (∑ y' : ZMod p, zmodRoot p ((γ - β) * y'))) =
          (p : ℂ) * (p : ℂ) * (S.card : ℂ) := by
        have hconst : (∑ β ∈ S, ∑ γ ∈ S,
            zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
            (∑ x' : ZMod p, zmodRoot p ((γ - β) * x')) *
            (∑ y' : ZMod p, zmodRoot p ((γ - β) * y'))) =
            ∑ _β ∈ S, ((p : ℂ) * (p : ℂ)) := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          calc (∑ γ ∈ S,
                zmodRoot p ((β - γ) * (embedQ i * embedQ j)) *
                (∑ x' : ZMod p, zmodRoot p ((γ - β) * x')) *
                (∑ y' : ZMod p, zmodRoot p ((γ - β) * y')))
              = zmodRoot p ((β - β) * (embedQ i * embedQ j)) *
                  (∑ x' : ZMod p, zmodRoot p ((β - β) * x')) *
                  (∑ y' : ZMod p, zmodRoot p ((β - β) * y')) := by
                refine Finset.sum_eq_single β ?_ (fun hn => absurd hβ hn)
                intro γ _ hne
                simp [sum_zmodRoot_mul, sub_ne_zero.mpr hne]
            _ = (p : ℂ) * (p : ℂ) := by
                simp [zmodRoot_zero]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hdiag]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      field_simp [hp0]
    have hsum_pair : (∑ i : Fin q, ∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p,
        ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) ^ 2) =
        ∑ i : Fin q, ∑ j : Fin q, ∑ x' : ZMod p, ∑ y' : ZMod p,
          ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsum_pair]
    simp_rw [hpair]
    simp
    ring
  exact Complex.ofReal_injective hC

/-! ## Section 4: SVD-Free 4th-Moment Bound & Markov Existence (`Lemma 17`) -/

/-- Four-tuple phase polynomial `φ(u₁, u₂, u₃, u₄) = (u₁ - u₃)(u₂ - u₄) ∈ ZMod p`. -/
def phi4 (q p : ℕ) (u : Fin q × Fin q × Fin q × Fin q) : ZMod p :=
  (embedQ u.1 - embedQ u.2.2.1) * (embedQ u.2.1 - embedQ u.2.2.2)

/-- Fourth-moment exponential sum `r(β) = ∑_{u ∈ [q]^4} ω_p^{β · φ(u)}` bounding `‖F_β‖_{S_4}^4`. -/
noncomputable def rVal (q p : ℕ) (β : ZMod p) : ℂ :=
  ∑ u : Fin q × Fin q × Fin q × Fin q, zmodRoot p (β * phi4 q p u)

/-- Exact identity equating `rVal q p β` to the squared Frobenius norm of the `q × q`
Gram matrix `F_βᴴ F_β`: hence `rVal q p β` is real and nonnegative. -/
theorem rVal_eq_sum_gramNormSq (q : ℕ) {p : ℕ} (hp : 0 < p) (β : ZMod p) :
    rVal q p β = ∑ j₁ : Fin q, ∑ j₂ : Fin q,
      (Complex.normSq (∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ j₁ - embedQ j₂))) : ℂ) := by
  have hterm : ∀ j₁ j₂ : Fin q,
      (Complex.normSq (∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ j₁ - embedQ j₂))) : ℂ) =
      ∑ i₁ : Fin q, ∑ i₂ : Fin q,
        zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂)) := by
    intro j₁ j₂
    rw [← Complex.mul_conj]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [← zmodRoot_neg hp, ← zmodRoot_add hp]
    congr 1
    ring
  simp_rw [hterm]
  dsimp only [rVal, phi4]
  rw [Fintype.sum_prod_type]
  calc ∑ u1 : Fin q, ∑ x : Fin q × Fin q × Fin q,
        zmodRoot p (β * ((embedQ u1 - embedQ x.2.1) * (embedQ x.1 - embedQ x.2.2)))
      = ∑ i₁ : Fin q, ∑ j₁ : Fin q, ∑ i₂ : Fin q, ∑ j₂ : Fin q,
          zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂)) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        congr 1; ring
    _ = ∑ j₁ : Fin q, ∑ i₁ : Fin q, ∑ i₂ : Fin q, ∑ j₂ : Fin q,
          zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂)) := Finset.sum_comm
    _ = ∑ j₁ : Fin q, ∑ j₂ : Fin q, ∑ i₁ : Fin q, ∑ i₂ : Fin q,
          zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂)) := by
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        calc ∑ i₁ : Fin q, ∑ i₂ : Fin q, ∑ j₂ : Fin q,
              zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂))
            = ∑ i₁ : Fin q, ∑ j₂ : Fin q, ∑ i₂ : Fin q,
                zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j₂ : Fin q, ∑ i₁ : Fin q, ∑ i₂ : Fin q,
                zmodRoot p (β * (embedQ i₁ - embedQ i₂) * (embedQ j₁ - embedQ j₂)) := Finset.sum_comm

/-- `(rVal q p β).im = 0` for `0 < p`. -/
theorem rVal_im_zero (q : ℕ) {p : ℕ} (hp : 0 < p) (β : ZMod p) : (rVal q p β).im = 0 := by
  rw [rVal_eq_sum_gramNormSq q hp β]
  simp

/-- `0 ≤ (rVal q p β).re` for `0 < p`. -/
theorem rVal_re_nonneg (q : ℕ) {p : ℕ} (hp : 0 < p) (β : ZMod p) : 0 ≤ (rVal q p β).re := by
  rw [rVal_eq_sum_gramNormSq q hp β]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Negation invariance: `rVal q p (-β) = rVal q p β`. -/
theorem rVal_neg (q : ℕ) {p : ℕ} (hp : 0 < p) (β : ZMod p) :
    rVal q p (-β) = rVal q p β := by
  have hconj : rVal q p (-β) = starRingEnd ℂ (rVal q p β) := by
    dsimp only [rVal]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [neg_mul, zmodRoot_neg hp]
  rw [hconj, Complex.conj_eq_iff_im.mpr (rVal_im_zero q hp β)]

/-- Exact collision identity:
`∑ β : ZMod p, (rVal q p β).re^2 = p * #{(u, v) : phi4 u = phi4 v}`. -/
theorem rVal_normSq_sum (q : ℕ) {p : ℕ} [NeZero p] :
    ∑ β : ZMod p, (rVal q p β).re ^ 2 = (p : ℝ) *
      ((Finset.univ.filter fun uv : (Fin q × Fin q × Fin q × Fin q) ×
          (Fin q × Fin q × Fin q × Fin q) => phi4 q p uv.1 = phi4 q p uv.2).card : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hC : ((∑ β : ZMod p, (rVal q p β).re ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ((Finset.univ.filter fun uv : (Fin q × Fin q × Fin q × Fin q) ×
          (Fin q × Fin q × Fin q × Fin q) =>
          phi4 q p uv.1 = phi4 q p uv.2).card : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hsq : ∀ β : ZMod p, ((rVal q p β).re : ℂ) ^ 2 =
        rVal q p β * starRingEnd ℂ (rVal q p β) := by
      intro β
      have hr : (((rVal q p β).re : ℝ) : ℂ) = rVal q p β :=
        Complex.ext rfl (by simp [rVal_im_zero q hp β])
      rw [hr, Complex.conj_eq_iff_im.mpr (rVal_im_zero q hp β), sq]
    simp_rw [Complex.ofReal_pow, hsq]
    dsimp only [rVal]
    have hexpand : ∀ β : ZMod p,
        (∑ u : Fin q × Fin q × Fin q × Fin q, zmodRoot p (β * phi4 q p u)) *
        starRingEnd ℂ (∑ v : Fin q × Fin q × Fin q × Fin q, zmodRoot p (β * phi4 q p v)) =
        ∑ u : Fin q × Fin q × Fin q × Fin q, ∑ v : Fin q × Fin q × Fin q × Fin q,
          zmodRoot p ((phi4 q p u - phi4 q p v) * β) := by
      intro β
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← zmodRoot_neg hp, ← zmodRoot_add hp]
      congr 1
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : (∑ u : Fin q × Fin q × Fin q × Fin q, ∑ β : ZMod p,
        ∑ v : Fin q × Fin q × Fin q × Fin q, zmodRoot p ((phi4 q p u - phi4 q p v) * β)) =
        ∑ u : Fin q × Fin q × Fin q × Fin q, ∑ v : Fin q × Fin q × Fin q × Fin q,
          ∑ β : ZMod p, zmodRoot p ((phi4 q p u - phi4 q p v) * β) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [hswap]
    have hfilt : (∑ u : Fin q × Fin q × Fin q × Fin q, ∑ v : Fin q × Fin q × Fin q × Fin q,
        ∑ β : ZMod p, zmodRoot p ((phi4 q p u - phi4 q p v) * β)) =
        ∑ u : Fin q × Fin q × Fin q × Fin q, ∑ v : Fin q × Fin q × Fin q × Fin q,
          if phi4 q p u = phi4 q p v then (p : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [sum_zmodRoot_mul, sub_eq_zero]
    have hprod : (∑ uv : (Fin q × Fin q × Fin q × Fin q) × (Fin q × Fin q × Fin q × Fin q),
        if phi4 q p uv.1 = phi4 q p uv.2 then (p : ℂ) else 0) =
        ∑ u : Fin q × Fin q × Fin q × Fin q, ∑ v : Fin q × Fin q × Fin q × Fin q,
          if phi4 q p u = phi4 q p v then (p : ℂ) else 0 :=
      Fintype.sum_prod_type _
    rw [hfilt, ← hprod]
    have hcard : (∑ uv : (Fin q × Fin q × Fin q × Fin q) × (Fin q × Fin q × Fin q × Fin q),
        if phi4 q p uv.1 = phi4 q p uv.2 then (p : ℂ) else 0) =
        (p : ℂ) * ((Finset.univ.filter fun uv : (Fin q × Fin q × Fin q × Fin q) ×
          (Fin q × Fin q × Fin q × Fin q) => phi4 q p uv.1 = phi4 q p uv.2).card : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard]
    push_cast
    rfl
  exact Complex.ofReal_injective hC

/-- Fiber cardinality bound for `phi4`: for every prime `p`, `1 ≤ q ≤ p`, and `z : ZMod p`,
at most `2 * q ^ 3 - q ^ 2` tuples `u ∈ [q]^4` satisfy `phi4 q p u = z`. -/
theorem phi4_fiber_card_le {q p : ℕ} (hp : p.Prime) (hq1 : 1 ≤ q) (hqp : q ≤ p) (z : ZMod p) :
    (Finset.univ.filter fun u : Fin q × Fin q × Fin q × Fin q => phi4 q p u = z).card ≤
      2 * q ^ 3 - q ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  let S := Finset.univ.filter fun u : Fin q × Fin q × Fin q × Fin q => phi4 q p u = z
  let S_eq := S.filter fun u => u.2.1 = u.2.2.2
  let S_ne := S.filter fun u => u.2.1 ≠ u.2.2.2
  have hsplit : S.card = S_eq.card + S_ne.card := by
    symm
    exact Finset.card_filter_add_card_filter_not (s := S) (p := fun u => u.2.1 = u.2.2.2)
  have hSeq_le : S_eq.card ≤ q ^ 3 := by
    let f : Fin q × Fin q × Fin q × Fin q → Fin q × Fin q × Fin q := fun u => (u.1, u.2.1, u.2.2.1)
    have hinj : ∀ a ∈ S_eq, ∀ b ∈ S_eq, f a = f b → a = b := by
      intro a ha b hb hfab
      have ha_eq : a.2.1 = a.2.2.2 := (Finset.mem_filter.mp ha).2
      have hb_eq : b.2.1 = b.2.2.2 := (Finset.mem_filter.mp hb).2
      have h1 : a.1 = b.1 := congrArg (fun t : Fin q × Fin q × Fin q => t.1) hfab
      have h2 : a.2.1 = b.2.1 := congrArg (fun t : Fin q × Fin q × Fin q => t.2.1) hfab
      have h3 : a.2.2.1 = b.2.2.1 := congrArg (fun t : Fin q × Fin q × Fin q => t.2.2) hfab
      have h4 : a.2.2.2 = b.2.2.2 := ha_eq.symm.trans (h2.trans hb_eq)
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    have himg : S_eq.card ≤ (S_eq.image f).card := by
      rw [Finset.card_image_of_injOn hinj]
    calc S_eq.card ≤ (S_eq.image f).card := himg
      _ ≤ (Finset.univ : Finset (Fin q × Fin q × Fin q)).card := Finset.card_le_univ _
      _ = q ^ 3 := by simp [Fintype.card_prod]; ring
  have hSne_le : S_ne.card ≤ q ^ 3 - q ^ 2 := by
    let g : Fin q × Fin q × Fin q × Fin q → Fin q × Fin q × Fin q := fun u => (u.2.1, u.2.2.1, u.2.2.2)
    let nonDiag := (Finset.univ : Finset (Fin q × Fin q × Fin q)).filter fun t => t.1 ≠ t.2.2
    have hinj : ∀ a ∈ S_ne, ∀ b ∈ S_ne, g a = g b → a = b := by
      intro a ha b hb hgab
      have ha_mem := Finset.mem_filter.mp ha
      have hb_mem := Finset.mem_filter.mp hb
      have ha_phi : phi4 q p a = z := (Finset.mem_filter.mp ha_mem.1).2
      have hb_phi : phi4 q p b = z := (Finset.mem_filter.mp hb_mem.1).2
      have ha_ne : a.2.1 ≠ a.2.2.2 := ha_mem.2
      have h2 : a.2.1 = b.2.1 := congrArg (fun t : Fin q × Fin q × Fin q => t.1) hgab
      have h3 : a.2.2.1 = b.2.2.1 := congrArg (fun t : Fin q × Fin q × Fin q => t.2.1) hgab
      have h4 : a.2.2.2 = b.2.2.2 := congrArg (fun t : Fin q × Fin q × Fin q => t.2.2) hgab
      have hdiff_ne : embedQ (p := p) a.2.1 - embedQ (p := p) a.2.2.2 ≠ (0 : ZMod p) := by
        intro h0
        exact ha_ne (embedQ_injective hqp (sub_eq_zero.mp h0))
      have hmul_eq : (embedQ (p := p) a.1 - embedQ (p := p) a.2.2.1) *
            (embedQ (p := p) a.2.1 - embedQ (p := p) a.2.2.2) =
          (embedQ (p := p) b.1 - embedQ (p := p) a.2.2.1) *
            (embedQ (p := p) a.2.1 - embedQ (p := p) a.2.2.2) := by
        calc (embedQ (p := p) a.1 - embedQ (p := p) a.2.2.1) *
              (embedQ (p := p) a.2.1 - embedQ (p := p) a.2.2.2)
            = phi4 q p a := rfl
          _ = phi4 q p b := ha_phi.trans hb_phi.symm
          _ = (embedQ (p := p) b.1 - embedQ (p := p) a.2.2.1) *
              (embedQ (p := p) a.2.1 - embedQ (p := p) a.2.2.2) := by
              dsimp only [phi4]; rw [h2, h3, h4]
      have hsub_eq := mul_right_cancel₀ hdiff_ne hmul_eq
      have h1 : a.1 = b.1 := embedQ_injective hqp (sub_left_inj.mp hsub_eq)
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    have hsub : S_ne.image g ⊆ nonDiag := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    have hdiag_card : ((Finset.univ : Finset (Fin q × Fin q × Fin q)).filter
        fun t => t.1 = t.2.2).card = q ^ 2 := by
      let d : Fin q × Fin q → Fin q × Fin q × Fin q := fun s => (s.1, s.2, s.1)
      have heq : (Finset.univ : Finset (Fin q × Fin q)).image d =
          (Finset.univ : Finset (Fin q × Fin q × Fin q)).filter fun t => t.1 = t.2.2 := by
        ext t
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, d]
        constructor
        · rintro ⟨s, rfl⟩; rfl
        · intro ht; exact ⟨(t.1, t.2.1), Prod.ext rfl (Prod.ext rfl ht)⟩
      rw [← heq, Finset.card_image_of_injective]
      · simp [Fintype.card_prod]; ring
      · intro s₁ s₂ hs
        exact Prod.ext (congrArg (fun t : Fin q × Fin q × Fin q => t.1) hs)
          (congrArg (fun t : Fin q × Fin q × Fin q => t.2.1) hs)
    have hnonDiag : nonDiag.card = q ^ 3 - q ^ 2 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin q × Fin q × Fin q))) (p := fun t => t.1 = t.2.2)
      have huniv : (Finset.univ : Finset (Fin q × Fin q × Fin q)).card = q ^ 3 := by
        simp [Fintype.card_prod]; ring
      rw [hdiag_card, huniv] at htot
      change q ^ 2 + nonDiag.card = q ^ 3 at htot
      omega
    calc S_ne.card = (S_ne.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ nonDiag.card := Finset.card_le_card hsub
      _ = q ^ 3 - q ^ 2 := hnonDiag
  have hq_sq_le : q ^ 2 ≤ q ^ 3 := by
    rw [show q ^ 3 = q ^ 2 * q by ring]
    exact Nat.le_mul_of_pos_right _ hq1
  change S.card ≤ 2 * q ^ 3 - q ^ 2
  omega

/-- Full 8-tuple collision bound: `|{(u, v) : phi4 u = phi4 v}| ≤ 2 * q^7 - q^6`. -/
theorem phi4_eq_card_le {q p : ℕ} (hp : p.Prime) (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    (Finset.univ.filter fun uv : (Fin q × Fin q × Fin q × Fin q) ×
        (Fin q × Fin q × Fin q × Fin q) => phi4 q p uv.1 = phi4 q p uv.2).card ≤
      2 * q ^ 7 - q ^ 6 := by
  let P := Finset.univ.filter fun uv : (Fin q × Fin q × Fin q × Fin q) ×
      (Fin q × Fin q × Fin q × Fin q) => phi4 q p uv.1 = phi4 q p uv.2
  let fiber := fun v : Fin q × Fin q × Fin q × Fin q =>
    (Finset.univ.filter fun u : Fin q × Fin q × Fin q × Fin q => phi4 q p u = phi4 q p v).map
      ⟨fun u => (u, v), fun u₁ u₂ h => congrArg Prod.fst h⟩
  have hsub : P ⊆ Finset.univ.biUnion fiber := by
    intro uv huv
    have heq := (Finset.mem_filter.mp huv).2
    refine Finset.mem_biUnion.mpr ⟨uv.2, Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
    exact ⟨uv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, rfl⟩
  have hle : P.card ≤ ∑ v : Fin q × Fin q × Fin q × Fin q, (fiber v).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hfib : ∀ v : Fin q × Fin q × Fin q × Fin q, (fiber v).card ≤ 2 * q ^ 3 - q ^ 2 := by
    intro v
    rw [Finset.card_map]
    exact phi4_fiber_card_le hp hq1 hqp (phi4 q p v)
  have hsum := le_trans hle (Finset.sum_le_sum fun v _ => hfib v)
  have hcard4 : (Finset.univ : Finset (Fin q × Fin q × Fin q × Fin q)).card = q ^ 4 := by
    simp [Fintype.card_prod]; ring
  rw [Finset.sum_const, hcard4, nsmul_eq_mul] at hsum
  have hsum' : P.card ≤ q ^ 4 * (2 * q ^ 3 - q ^ 2) := by
    simpa using hsum
  have hmul : q ^ 4 * (2 * q ^ 3 - q ^ 2) = 2 * q ^ 7 - q ^ 6 := by
    rw [Nat.mul_sub_left_distrib]
    congr 1 <;> ring
  rw [hmul] at hsum'
  exact hsum'

/-- Finite complex Cauchy–Schwarz inequality on `Finset.univ`. -/
private theorem complex_normSq_sum_mul_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    Complex.normSq (∑ i : ι, a i * b i) ≤
      (∑ i : ι, Complex.normSq (a i)) * (∑ i : ι, Complex.normSq (b i)) := by
  have htri : ‖∑ i : ι, a i * b i‖ ≤ ∑ i : ι, ‖a i‖ * ‖b i‖ := by
    calc ‖∑ i : ι, a i * b i‖ ≤ ∑ i : ι, ‖a i * b i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖a i‖ * ‖b i‖ := by simp_rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => ‖a i‖) (fun i => ‖b i‖)
  have hsq : ‖∑ i : ι, a i * b i‖ ^ 2 ≤ (∑ i : ι, ‖a i‖ * ‖b i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcomb := hsq.trans hcs
  simpa [Complex.normSq_eq_norm_sq] using hcomb

/-- SVD-free 4th-moment spectral-norm bound: if `(rVal q p β).re ^ 2 ≤ M ^ 8` for every `β ∈ S`,
then `matOpNorm (MSReal q p S) ≤ M`. -/
theorem matOpNorm_MSReal_le_of_rVal {q p : ℕ} [NeZero p] (hqp : q ≤ p)
    {S : Finset (ZMod p)} (hS : IsNegClosed S) {M : ℝ} (hM : 0 ≤ M)
    (hS_bound : ∀ β ∈ S, (rVal q p β).re ^ 2 ≤ M ^ 8) :
    matOpNorm (MSReal q p S) ≤ M := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  refine matOpNorm_le_of_bilinear hM fun u v hu hv => ?_
  let uHat : Fin q → ZMod p → ℂ := fun i β =>
    ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ∑ x' : ZMod p, (u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')
  let vHat : Fin q → ZMod p → ℂ := fun j β =>
    ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ∑ y' : ZMod p, (v (embedQ j, y') : ℂ) * zmodRoot p (-β * y')
  have hpsqrt_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hpsqrt_sq : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hp_inv : ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((Real.sqrt (p : ℝ) : ℂ)⁻¹) = ((p : ℂ)⁻¹) := by
    rw [← mul_inv, hpsqrt_sq]
  have hconj_inv : starRingEnd ℂ ((Real.sqrt (p : ℝ) : ℂ)⁻¹) = ((Real.sqrt (p : ℝ) : ℂ)⁻¹) := by
    have : ((Real.sqrt (p : ℝ) : ℂ)⁻¹) = (((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.conj_ofReal]
  have hparseval : ∀ (w : G p → ℝ) (hw : vecNormSq w = 1),
      ∑ β : ZMod p, ∑ i : Fin q, Complex.normSq (((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
        ∑ x' : ZMod p, (w (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) ≤ 1 := by
    intro w hw
    have hid : ∀ i : Fin q, (∑ β : ZMod p, (Complex.normSq (((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
        ∑ x' : ZMod p, (w (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) : ℂ)) =
        ∑ x' : ZMod p, ((w (embedQ i, x') ^ 2 : ℝ) : ℂ) := by
      intro i
      have hterm : ∀ β : ZMod p, (Complex.normSq (((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
          ∑ x' : ZMod p, (w (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) : ℂ) =
          ((p : ℂ)⁻¹) * ∑ x₁ : ZMod p, ∑ x₂ : ZMod p,
            ((w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ)) * zmodRoot p ((x₂ - x₁) * β) := by
        intro β
        rw [← Complex.mul_conj, map_mul, hconj_inv, map_sum]
        rw [mul_mul_mul_comm, hp_inv]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← zmodRoot_neg hp]
        calc (w (embedQ i, x₁) : ℂ) * zmodRoot p (-β * x₁) *
              ((w (embedQ i, x₂) : ℂ) * zmodRoot p (-(-β * x₂)))
            = (w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ) *
                (zmodRoot p (-β * x₁) * zmodRoot p (-(-β * x₂))) := by ring
          _ = (w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ) *
                zmodRoot p ((x₂ - x₁) * β) := by
              rw [← zmodRoot_add hp]
              congr 1; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : (∑ x₁ : ZMod p, ∑ β : ZMod p, ∑ x₂ : ZMod p,
          ((w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ)) * zmodRoot p ((x₂ - x₁) * β)) =
          ∑ x₁ : ZMod p, ∑ x₂ : ZMod p,
            ((w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ)) *
              ∑ β : ZMod p, zmodRoot p ((x₂ - x₁) * β) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have hdiag : (∑ x₁ : ZMod p, ∑ x₂ : ZMod p,
          ((w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ)) *
            ∑ β : ZMod p, zmodRoot p ((x₂ - x₁) * β)) =
          (p : ℂ) * ∑ x₁ : ZMod p, ((w (embedQ i, x₁) ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        calc (∑ x₂ : ZMod p,
              ((w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₂) : ℂ)) *
                ∑ β : ZMod p, zmodRoot p ((x₂ - x₁) * β))
            = ((w (embedQ i, x₁) : ℂ) * (w (embedQ i, x₁) : ℂ)) *
                ∑ β : ZMod p, zmodRoot p ((x₁ - x₁) * β) := by
              refine Finset.sum_eq_single x₁ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
              intro x₂ _ hne
              simp [sum_zmodRoot_mul, sub_ne_zero.mpr hne]
          _ = (p : ℂ) * ((w (embedQ i, x₁) ^ 2 : ℝ) : ℂ) := by
              simp [zmodRoot_zero, sq]
              ring
      rw [hdiag]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      field_simp [hp0]
    have hsumR : ∑ i : Fin q, ∑ β : ZMod p, Complex.normSq (((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
        ∑ x' : ZMod p, (w (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) =
        ∑ i : Fin q, ∑ x' : ZMod p, w (embedQ i, x') ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hC := hid i
      rw [← Complex.ofReal_sum, ← Complex.ofReal_sum] at hC
      exact Complex.ofReal_injective hC
    rw [Finset.sum_comm, hsumR]
    have hle_tot : (∑ i : Fin q, ∑ x' : ZMod p, w (embedQ i, x') ^ 2) ≤ vecNormSq w := by
      dsimp only [vecNormSq]
      rw [Fintype.sum_prod_type]
      have himg : (∑ i : Fin q, ∑ x' : ZMod p, w (embedQ i, x') ^ 2) =
          ∑ x ∈ Finset.univ.image (@embedQ q p), ∑ x' : ZMod p, w (x, x') ^ 2 := by
        symm
        refine Finset.sum_image fun x _ y _ hxy => embedQ_injective hqp hxy
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hu_parseval : ∑ β ∈ S, ∑ i : Fin q, Complex.normSq (uHat i β) ≤ 1 :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg fun β =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (hparseval u hu)
  have hv_parseval : ∑ β ∈ S, ∑ j : Fin q, Complex.normSq (vHat j β) ≤ 1 :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg fun β =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (hparseval v hv)
  have hbil_C : ((u ⬝ᵥ (MSReal q p S *ᵥ v) : ℝ) : ℂ) =
      ∑ β ∈ S, ∑ i : Fin q, uHat i β *
        (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
    simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have houter : ∀ a : G p, ((u a : ℝ) : ℂ) * ∑ b : G p,
        ((MSReal q p S a b : ℝ) : ℂ) * ((v b : ℝ) : ℂ) =
        ∑ b : G p, ((u a : ℝ) : ℂ) * ((MSReal q p S a b : ℝ) : ℂ) * ((v b : ℝ) : ℂ) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
    simp_rw [houter]
    rw [Fintype.sum_prod_type]
    have hrow : (∑ x : ZMod p, ∑ x' : ZMod p, ∑ b : G p,
        ((u (x, x') : ℝ) : ℂ) * ((MSReal q p S (x, x') b : ℝ) : ℂ) * ((v b : ℝ) : ℂ)) =
        ∑ i : Fin q, ∑ x' : ZMod p, ∑ b : G p,
          ((u (embedQ i, x') : ℝ) : ℂ) * ((MSReal q p S (embedQ i, x') b : ℝ) : ℂ) *
            ((v b : ℝ) : ℂ) := by
      have himg : (∑ x : ZMod p, ∑ x' : ZMod p, ∑ b : G p,
          ((u (x, x') : ℝ) : ℂ) * ((MSReal q p S (x, x') b : ℝ) : ℂ) * ((v b : ℝ) : ℂ)) =
          ∑ x ∈ Finset.univ.image (@embedQ q p), ∑ x' : ZMod p, ∑ b : G p,
            ((u (x, x') : ℝ) : ℂ) * ((MSReal q p S (x, x') b : ℝ) : ℂ) * ((v b : ℝ) : ℂ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun b _ => ?_
        have hnot : ∀ i : Fin q, x ≠ embedQ i := fun i hi => hnx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
        rw [MSReal_eq_zero_of_not_fst S hnot]
        simp
      rw [himg, Finset.sum_image]
      intro a _ b _ hab; exact embedQ_injective hqp hab
    rw [hrow]
    have hcol : ∀ i : Fin q, (∑ x' : ZMod p, ∑ b : G p,
        ((u (embedQ i, x') : ℝ) : ℂ) * ((MSReal q p S (embedQ i, x') b : ℝ) : ℂ) *
          ((v b : ℝ) : ℂ)) =
        ∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p,
          ((u (embedQ i, x') : ℝ) : ℂ) * ((MSReal q p S (embedQ i, x') (embedQ j, y') : ℝ) : ℂ) *
            ((v (embedQ j, y') : ℝ) : ℂ) := by
      intro i
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Fintype.sum_prod_type]
      have himg : (∑ y : ZMod p, ∑ y' : ZMod p,
          ((u (embedQ i, x') : ℝ) : ℂ) * ((MSReal q p S (embedQ i, x') (y, y') : ℝ) : ℂ) *
            ((v (y, y') : ℝ) : ℂ)) =
          ∑ y ∈ Finset.univ.image (@embedQ q p), ∑ y' : ZMod p,
            ((u (embedQ i, x') : ℝ) : ℂ) * ((MSReal q p S (embedQ i, x') (y, y') : ℝ) : ℂ) *
              ((v (y, y') : ℝ) : ℂ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
        refine Finset.sum_eq_zero fun y' _ => ?_
        have hnot : ∀ j : Fin q, y ≠ embedQ j := fun j hj => hny (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
        rw [MSReal_eq_zero_of_not_snd S hnot]
        simp
      rw [himg, Finset.sum_image]
      intro a _ b _ hab; exact embedQ_injective hqp hab
    simp_rw [hcol, MSReal_entry_embed_complex hqp hS]
    have hfac : ∀ i : Fin q, (∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p,
        ((u (embedQ i, x') : ℝ) : ℂ) *
          (((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (embedQ i * embedQ j - x' - y'))) *
          ((v (embedQ j, y') : ℝ) : ℂ)) =
        ∑ β ∈ S, uHat i β * (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
      intro i
      have hexp : ∀ x' : ZMod p, ∀ j : Fin q, ∀ y' : ZMod p,
          ((u (embedQ i, x') : ℝ) : ℂ) *
            (((p : ℂ)⁻¹) * ∑ β ∈ S, zmodRoot p (β * (embedQ i * embedQ j - x' - y'))) *
            ((v (embedQ j, y') : ℝ) : ℂ) =
          ∑ β ∈ S, ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
            zmodRoot p (β * embedQ i * embedQ j) *
            (((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y'))) := by
        intro x' j y'
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        have harg : zmodRoot p (β * (embedQ i * embedQ j - x' - y')) =
            zmodRoot p (-β * x') * zmodRoot p (β * embedQ i * embedQ j) * zmodRoot p (-β * y') := by
          simp_rw [← zmodRoot_add hp]
          congr 1; ring
        rw [harg]
        calc (u (embedQ i, x') : ℂ) * ((p : ℂ)⁻¹ *
              (zmodRoot p (-β * x') * zmodRoot p (β * embedQ i * embedQ j) * zmodRoot p (-β * y'))) *
              (v (embedQ j, y') : ℂ)
            = ((p : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
                zmodRoot p (β * embedQ i * embedQ j) *
                ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y')) := by ring
          _ = ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
                ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
                zmodRoot p (β * embedQ i * embedQ j) *
                ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y')) := by rw [hp_inv]
          _ = _ := by ring
      simp_rw [hexp]
      have h_inner_x : ∀ x' : ZMod p, ∀ β ∈ S, ∀ j : Fin q, (∑ y' : ZMod p,
          ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
            zmodRoot p (β * embedQ i * embedQ j) *
            (((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y')))) =
          ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
            (zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
        intro x' β _ j
        have hf1 : ∀ y' : ZMod p, ((Real.sqrt (p : ℝ) : ℂ)⁻¹) *
            ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
            zmodRoot p (β * embedQ i * embedQ j) *
            (((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y'))) =
            (((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
              zmodRoot p (β * embedQ i * embedQ j) * ((Real.sqrt (p : ℝ) : ℂ)⁻¹)) *
              ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y')) := by
          intro y'; ring
        simp_rw [hf1]
        rw [← Finset.mul_sum]
        dsimp only [vHat]
        ring
      calc ∑ x' : ZMod p, ∑ j : Fin q, ∑ y' : ZMod p, ∑ β ∈ S,
            ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
              zmodRoot p (β * embedQ i * embedQ j) *
              (((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((v (embedQ j, y') : ℂ) * zmodRoot p (-β * y')))
          = ∑ x' : ZMod p, ∑ β ∈ S, ∑ j : Fin q,
              ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
                (zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            calc ∑ j : Fin q, ∑ y' : ZMod p, ∑ β ∈ S, _
                = ∑ j : Fin q, ∑ β ∈ S, ∑ y' : ZMod p, _ := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ β ∈ S, ∑ j : Fin q, ∑ y' : ZMod p, _ := Finset.sum_comm
              _ = ∑ β ∈ S, ∑ j : Fin q, _ := by
                  refine Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun j _ =>
                    h_inner_x x' β hβ j
        _ = ∑ β ∈ S, ∑ x' : ZMod p, ∑ j : Fin q,
              ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
                (zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := Finset.sum_comm
        _ = ∑ β ∈ S, uHat i β * (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
            refine Finset.sum_congr rfl fun β _ => ?_
            calc ∑ x' : ZMod p, ∑ j : Fin q,
                  ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x')) *
                    (zmodRoot p (β * embedQ i * embedQ j) * vHat j β)
                = ∑ x' : ZMod p,
                    (((Real.sqrt (p : ℝ) : ℂ)⁻¹) * ((u (embedQ i, x') : ℂ) * zmodRoot p (-β * x'))) *
                    (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
                  refine Finset.sum_congr rfl fun x' _ => (Finset.mul_sum _ _ _).symm
              _ = uHat i β * (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β) := by
                  rw [← Finset.sum_mul]
                  dsimp only [uHat]
                  rw [← Finset.mul_sum]
    simp_rw [hfac]
    exact Finset.sum_comm
  have hterm_le : ∀ β ∈ S,
      ‖∑ i : Fin q, uHat i β * (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β)‖ ≤
      M * (((∑ i : Fin q, Complex.normSq (uHat i β)) +
        (∑ j : Fin q, Complex.normSq (vHat j β))) / 2) := by
    intro β hβ
    let w : Fin q → ℂ := fun i => ∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β
    let uB : ℝ := ∑ i : Fin q, Complex.normSq (uHat i β)
    let vB : ℝ := ∑ j : Fin q, Complex.normSq (vHat j β)
    have huB_nn : 0 ≤ uB := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hvB_nn : 0 ≤ vB := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hcs1 : ‖∑ i : Fin q, uHat i β * w i‖ ^ 2 ≤ uB * ∑ i : Fin q, Complex.normSq (w i) := by
      simpa [Complex.normSq_eq_norm_sq, uB] using complex_normSq_sum_mul_le (fun i => uHat i β) w
    have hw_expand : (∑ i : Fin q, (Complex.normSq (w i) : ℂ)) =
        ∑ j₁ : Fin q, ∑ j₂ : Fin q,
          (∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ j₁ - embedQ j₂))) *
            (vHat j₁ β * starRingEnd ℂ (vHat j₂ β)) := by
      have hw1 : ∀ i : Fin q, (Complex.normSq (w i) : ℂ) =
          ∑ j₁ : Fin q, ∑ j₂ : Fin q, zmodRoot p (β * embedQ i * (embedQ j₁ - embedQ j₂)) *
            (vHat j₁ β * starRingEnd ℂ (vHat j₂ β)) := by
        intro i
        dsimp only [w]
        rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [map_mul, ← zmodRoot_neg hp]
        calc zmodRoot p (β * embedQ i * embedQ j₁) * vHat j₁ β *
              (zmodRoot p (-(β * embedQ i * embedQ j₂)) * starRingEnd ℂ (vHat j₂ β))
            = (zmodRoot p (β * embedQ i * embedQ j₁) * zmodRoot p (-(β * embedQ i * embedQ j₂))) *
                (vHat j₁ β * starRingEnd ℂ (vHat j₂ β)) := by ring
          _ = zmodRoot p (β * embedQ i * (embedQ j₁ - embedQ j₂)) *
                (vHat j₁ β * starRingEnd ℂ (vHat j₂ β)) := by
              rw [← zmodRoot_add hp]; congr 1; ring
      simp_rw [hw1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [← Finset.sum_mul]
    have hw_sq_le : (∑ i : Fin q, Complex.normSq (w i)) ^ 2 ≤ (rVal q p β).re * vB ^ 2 := by
      have hsq_c : ((∑ i : Fin q, Complex.normSq (w i)) ^ 2 : ℝ) =
          Complex.normSq (∑ i : Fin q, (Complex.normSq (w i) : ℂ)) := by
        rw [← Complex.ofReal_sum, Complex.normSq_ofReal, sq]
      have hprod_sum : (∑ p' : Fin q × Fin q,
          (∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ p'.1 - embedQ p'.2))) *
            (vHat p'.1 β * starRingEnd ℂ (vHat p'.2 β))) =
          ∑ j₁ : Fin q, ∑ j₂ : Fin q,
            (∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ j₁ - embedQ j₂))) *
              (vHat j₁ β * starRingEnd ℂ (vHat j₂ β)) :=
        Fintype.sum_prod_type _
      rw [hsq_c, hw_expand, ← hprod_sum]
      have hcs2 := complex_normSq_sum_mul_le
        (fun p' : Fin q × Fin q => ∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ p'.1 - embedQ p'.2)))
        (fun p' : Fin q × Fin q => vHat p'.1 β * starRingEnd ℂ (vHat p'.2 β))
      have hr : (∑ p' : Fin q × Fin q, Complex.normSq
          (∑ i : Fin q, zmodRoot p (β * embedQ i * (embedQ p'.1 - embedQ p'.2)))) = (rVal q p β).re := by
        rw [Fintype.sum_prod_type]
        have hC := congrArg Complex.re (rVal_eq_sum_gramNormSq q hp β)
        simpa [Complex.re_sum] using hC.symm
      have hv2 : (∑ p' : Fin q × Fin q, Complex.normSq (vHat p'.1 β * starRingEnd ℂ (vHat p'.2 β))) =
          vB ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Complex.normSq_mul, Complex.normSq_conj, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [vB]
        ring
      rw [hr, hv2] at hcs2
      exact hcs2
    have hr_le : (rVal q p β).re ≤ M ^ 4 := by
      have h8 := hS_bound β hβ
      have hr_nn := rVal_re_nonneg q hp β
      have hM4_nn : 0 ≤ M ^ 4 := by positivity
      have hsq : (rVal q p β).re ^ 2 ≤ (M ^ 4) ^ 2 := by
        calc (rVal q p β).re ^ 2 ≤ M ^ 8 := h8
          _ = (M ^ 4) ^ 2 := by ring
      nlinarith
    have hw_le : ∑ i : Fin q, Complex.normSq (w i) ≤ M ^ 2 * vB := by
      have hw_nn : 0 ≤ ∑ i : Fin q, Complex.normSq (w i) :=
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hM2v_nn : 0 ≤ M ^ 2 * vB := by positivity
      have hsq : (∑ i : Fin q, Complex.normSq (w i)) ^ 2 ≤ (M ^ 2 * vB) ^ 2 := by
        calc (∑ i : Fin q, Complex.normSq (w i)) ^ 2
            ≤ (rVal q p β).re * vB ^ 2 := hw_sq_le
          _ ≤ M ^ 4 * vB ^ 2 := mul_le_mul_of_nonneg_right hr_le (sq_nonneg _)
          _ = (M ^ 2 * vB) ^ 2 := by ring
      nlinarith
    have h4 : ‖∑ i : Fin q, uHat i β * w i‖ ^ 2 ≤ (M * ((uB + vB) / 2)) ^ 2 := by
      calc ‖∑ i : Fin q, uHat i β * w i‖ ^ 2
          ≤ uB * ∑ i : Fin q, Complex.normSq (w i) := hcs1
        _ ≤ uB * (M ^ 2 * vB) := mul_le_mul_of_nonneg_left hw_le huB_nn
        _ = M ^ 2 * (uB * vB) := by ring
        _ ≤ M ^ 2 * ((uB + vB) / 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
            nlinarith [sq_nonneg (uB - vB)]
        _ = (M * ((uB + vB) / 2)) ^ 2 := by ring
    have hnorm_nn : 0 ≤ ‖∑ i : Fin q, uHat i β * w i‖ := norm_nonneg _
    have hR_nn : 0 ≤ M * ((uB + vB) / 2) := by positivity
    nlinarith
  have hreal : u ⬝ᵥ (MSReal q p S *ᵥ v) ≤ |u ⬝ᵥ (MSReal q p S *ᵥ v)| := le_abs_self _
  have hnorm_eq : |u ⬝ᵥ (MSReal q p S *ᵥ v)| = ‖((u ⬝ᵥ (MSReal q p S *ᵥ v) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hbil_C] at hreal
  have hsum_tri : ‖∑ β ∈ S, ∑ i : Fin q, uHat i β *
      (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β)‖ ≤
      ∑ β ∈ S, ‖∑ i : Fin q, uHat i β *
        (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β)‖ :=
    norm_sum_le _ _
  have hsum_bd : (∑ β ∈ S, ‖∑ i : Fin q, uHat i β *
      (∑ j : Fin q, zmodRoot p (β * embedQ i * embedQ j) * vHat j β)‖) ≤
      ∑ β ∈ S, M * (((∑ i : Fin q, Complex.normSq (uHat i β)) +
        (∑ j : Fin q, Complex.normSq (vHat j β))) / 2) :=
    Finset.sum_le_sum fun β hβ => hterm_le β hβ
  have hfin : (∑ β ∈ S, M * (((∑ i : Fin q, Complex.normSq (uHat i β)) +
      (∑ j : Fin q, Complex.normSq (vHat j β))) / 2)) =
      (M / 2) * ((∑ β ∈ S, ∑ i : Fin q, Complex.normSq (uHat i β)) +
        (∑ β ∈ S, ∑ j : Fin q, Complex.normSq (vHat j β))) := by
    calc (∑ β ∈ S, M * (((∑ i : Fin q, Complex.normSq (uHat i β)) +
          (∑ j : Fin q, Complex.normSq (vHat j β))) / 2))
        = (∑ β ∈ S, (M / 2) * ((∑ i : Fin q, Complex.normSq (uHat i β)) +
            (∑ j : Fin q, Complex.normSq (vHat j β)))) := by
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = (M / 2) * ∑ β ∈ S, ((∑ i : Fin q, Complex.normSq (uHat i β)) +
            (∑ j : Fin q, Complex.normSq (vHat j β))) := (Finset.mul_sum _ _ _).symm
      _ = (M / 2) * ((∑ β ∈ S, ∑ i : Fin q, Complex.normSq (uHat i β)) +
            (∑ β ∈ S, ∑ j : Fin q, Complex.normSq (vHat j β))) := by
          rw [Finset.sum_add_distrib]
  rw [hfin] at hsum_bd
  have h2 : (M / 2) * ((∑ β ∈ S, ∑ i : Fin q, Complex.normSq (uHat i β)) +
      (∑ β ∈ S, ∑ j : Fin q, Complex.normSq (vHat j β))) ≤ M := by
    have hadd : (∑ β ∈ S, ∑ i : Fin q, Complex.normSq (uHat i β)) +
        (∑ β ∈ S, ∑ j : Fin q, Complex.normSq (vHat j β)) ≤ 2 := by linarith
    calc (M / 2) * _ ≤ (M / 2) * 2 := mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = M := by ring
  linarith

/-- **Lemma 17 (Existence of Large Negation-Closed Subspace with Small Spectral Norm):**
For every prime `p` and `1 ≤ q ≤ p`, there exists a negation-closed subset `S ⊆ ZMod p` such that
`|S| > p / 2` and `matOpNorm (MSReal q p S) ^ 8 < 4 * q ^ 7` (i.e., `‖MS‖ < 2^{1/4} q^{7/8} < 2 q^{7/8}`). -/
theorem exists_negClosed_S_opNorm_lt {q p : ℕ} [NeZero p] (hp : p.Prime)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    ∃ S : Finset (ZMod p), IsNegClosed S ∧ p < 2 * S.card ∧
      matOpNorm (MSReal q p S) ^ 8 < 4 * (q : ℝ) ^ 7 := by
  classical
  have hp_pos : 0 < p := hp.pos
  let T : ℝ := 4 * (q : ℝ) ^ 7 - (q : ℝ) ^ 6
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hT_pos : 0 < T := by
    have hq6 : (0 : ℝ) < (q : ℝ) ^ 6 := by positivity
    have h4q : T = (q : ℝ) ^ 6 * (4 * (q : ℝ) - 1) := by dsimp only [T]; ring
    rw [h4q]
    exact mul_pos hq6 (by linarith)
  let M : ℝ := Real.sqrt (Real.sqrt (Real.sqrt T))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM8 : M ^ 8 = T := by
    have h2 : M ^ 2 = Real.sqrt (Real.sqrt T) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h4 : M ^ 4 = Real.sqrt T := by
      calc M ^ 4 = (M ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (Real.sqrt T)) ^ 2 := by rw [h2]
        _ = Real.sqrt T := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc M ^ 8 = (M ^ 4) ^ 2 := by ring
      _ = (Real.sqrt T) ^ 2 := by rw [h4]
      _ = T := Real.sq_sqrt hT_pos.le
  let Bad : Finset (ZMod p) := Finset.univ.filter fun β => T ≤ (rVal q p β).re ^ 2
  let S : Finset (ZMod p) := Finset.univ \ Bad
  have hS_closed : IsNegClosed S := by
    intro β hβ
    rw [Finset.mem_sdiff] at hβ ⊢
    refine ⟨Finset.mem_univ _, fun hneg => hβ.2 ?_⟩
    rw [Finset.mem_filter] at hneg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [rVal_neg q hp_pos β] using hneg.2
  have hBad_sum : (Bad.card : ℝ) * T ≤ ∑ β : ZMod p, (rVal q p β).re ^ 2 := by
    calc (Bad.card : ℝ) * T
        = ∑ _β ∈ Bad, T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ β ∈ Bad, (rVal q p β).re ^ 2 :=
          Finset.sum_le_sum fun β hβ => (Finset.mem_filter.mp hβ).2
      _ ≤ ∑ β : ZMod p, (rVal q p β).re ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hsum_le : ∑ β : ZMod p, (rVal q p β).re ^ 2 ≤
      (p : ℝ) * ((2 * q ^ 7 - q ^ 6 : ℕ) : ℝ) := by
    rw [rVal_normSq_sum q]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact_mod_cast phi4_eq_card_le hp hq1 hqp
  have h2K_lt : 2 * ((2 * q ^ 7 - q ^ 6 : ℕ) : ℝ) < T := by
    have hq67 : q ^ 6 ≤ 2 * q ^ 7 := by
      have h1 : q ^ 6 ≤ q ^ 6 * q := Nat.le_mul_of_pos_right _ hq1
      have h2 : q ^ 6 * q = q ^ 7 := by ring
      omega
    have hcast : ((2 * q ^ 7 - q ^ 6 : ℕ) : ℝ) = 2 * (q : ℝ) ^ 7 - (q : ℝ) ^ 6 := by
      rw [Nat.cast_sub hq67]
      push_cast
      ring
    rw [hcast]
    have hq6_pos : (0 : ℝ) < (q : ℝ) ^ 6 := by positivity
    dsimp only [T]
    linarith
  have hBad_lt : 2 * Bad.card < p := by
    have hmul : (2 * (Bad.card : ℝ)) * T < (p : ℝ) * T := by
      calc (2 * (Bad.card : ℝ)) * T = 2 * ((Bad.card : ℝ) * T) := by ring
        _ ≤ 2 * ((p : ℝ) * ((2 * q ^ 7 - q ^ 6 : ℕ) : ℝ)) := by linarith
        _ = (p : ℝ) * (2 * ((2 * q ^ 7 - q ^ 6 : ℕ) : ℝ)) := by ring
        _ < (p : ℝ) * T := mul_lt_mul_of_pos_left h2K_lt (Nat.cast_pos.mpr hp_pos)
    have hlt_real : 2 * (Bad.card : ℝ) < (p : ℝ) := lt_of_mul_lt_mul_right hmul hT_pos.le
    exact_mod_cast hlt_real
  have hS_card : p < 2 * S.card := by
    have hs : S.card + Bad.card = p := by
      have h1 : Bad ⊆ Finset.univ := Finset.subset_univ _
      have h2 := Finset.card_sdiff_add_card_eq_card h1
      simpa [S, ZMod.card] using h2
    omega
  have hS_bd : ∀ β ∈ S, (rVal q p β).re ^ 2 ≤ M ^ 8 := by
    intro β hβ
    rw [hM8]
    rw [Finset.mem_sdiff, Finset.mem_filter] at hβ
    by_contra hgt
    push Not at hgt
    exact hβ.2 ⟨Finset.mem_univ _, hgt.le⟩
  have hop : matOpNorm (MSReal q p S) ≤ M :=
    matOpNorm_MSReal_le_of_rVal hqp hS_closed hM_nn hS_bd
  have hop8 : matOpNorm (MSReal q p S) ^ 8 < 4 * (q : ℝ) ^ 7 := by
    have hpow : matOpNorm (MSReal q p S) ^ 8 ≤ M ^ 8 :=
      pow_le_pow_left₀ (matOpNorm_nonneg _) hop 8
    rw [hM8] at hpow
    have hq6_pos : (0 : ℝ) < (q : ℝ) ^ 6 := by positivity
    dsimp only [T] at hpow
    linarith
  exact ⟨S, hS_closed, hS_card, hop8⟩

end PNP.CHHS23FourierFourthMomentCore
