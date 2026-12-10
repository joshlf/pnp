/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHL20SignRankThreeHardDistCore
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Hatami–Hosseini–Lovett (2020): `ZMod p` Fourier Analysis, Repaired Lemma 11, & Lemma 8

This module develops the complete discrete Fourier analysis and exponential-sum machinery over
`ZMod p` for Hamed Hatami, Kaave Hosseini, and Shachar Lovett, *"Sign Rank vs Discrepancy"*,
*35th Computational Complexity Conference (CCC 2020)*, LIPIcs Vol. 169, Art. 18, pp. 18:1–18:14
(`doi:10.4230/LIPIcs.CCC.2020.18`; ECCC `TR19-067`), unconditionally in Lean 4 using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite Fourier Analysis over `ZMod p` (`Section 1`):**
   - Defines additive characters `ep p x = exp(2πi x / p)` and `chi p a x = ep p (-(a * x))`,
     Fourier coefficients `fourierCoeff p f a`, cyclic convolution `zpConv`, and proves
     orthogonality (`sum_ep_mul`), convolution-to-product (`fourierCoeff_conv`), Fourier inversion
     (`fourier_inversion`), Parseval's identity (`fourier_parseval`), and shift modulation
     (`fourierCoeff_shift`).
2. **Exact Trigonometric Enclosure & Geometric Series (`Section 2`):**
   - Defines cyclic distance `zpDist p t = min t.val (p - t.val)`, proves the exact modulus
     identity `‖ep p t - 1‖ = 2 * sin(π ‖t‖_p / p)` and two-sided enclosure
     `4 ‖t‖_p / p ≤ ‖ep p t - 1‖ ≤ 7 ‖t‖_p / p` via Jordan's inequality (`Real.mul_le_sin`).
   - Proves the exact geometric series formula (`geom_sum_ep`) and **Lemma 9**
     (`hhl20_lemma9_nuXB_fourierCoeff`) computing `ν̂_x^B(a)`.
3. **Summation by Parts (`Claim 12`), Counting `|S_k|`, & Repaired `Lemma 11` (`Section 3`):**
   - Proves summation by parts (`hhl20_claim12_summation_by_parts`) and harmonic-sum bounds
     (`harmonicSum_le_one_add_log`).
   - Proves the exact counting bound `|S_k| ≤ 3 N k / p + 4 k / ‖a‖_p` for `‖a‖_p ≤ k ≤ p`
     (`card_smallResidueSet_le`), together with a machine-checked witness
     (`published_lemma11_slip_counterexample`) showing that the published paper's relaxation to
     `i < ‖a‖_p` fails at `N = 5, p = 179, a = 60, k = 1`.
   - Applies `Claim 12` to `r'(y) = max (‖ay‖_p) M` (so all terms with `i < M` vanish and `|S_i|`
     is evaluated strictly for `i ≥ M ≥ ‖a‖_p`), yielding both the repaired paper ratio bound
     (`hhl20_lemma11_zp_ratio_sum`) and the tightened geometric-sum bounds
     (`hhl20_lemma11_geom_bound_general`, `hhl20_lemma11_geom_bound_tight`).
4. **Product-Set Uniformity (`Lemma 13`, `Lemma 10`) & Translation Invariance (`Lemma 8`, `Section 4`):**
   - Proves **Lemma 13** (`hhl20_lemma13_product_set_uniformity`) for arbitrary dimension `d ≥ 1`
     and prime `p ≥ N²`, **Lemma 10** (`hhl20_lemma10_EaB_tight`) for `d = 2` and
     `6N² + 1 ≤ p ≤ 12N²`, and explicit-constant **Lemma 8** (`hhl20_lemma8_shift_tv_bound` with
     verified integer constant `C₀ = 635`, and corollary `C₀ = 2257`).
-/

set_option autoImplicit false

namespace PNP.HHL20ZpExponentialSumCore

open scoped BigOperators
open PNP.HHL20SignRankThreeHardDistCore (HHLVec HHLBob hhlPos hhlPos_bounds hhlInner nuXB)

/-! ## Section 1: Additive Characters, Fourier Transform, Convolution, & Parseval over `ZMod p` -/

/-- Integer-indexed additive character `n ↦ exp(2πi n / p)` modulo `p`. -/
noncomputable def epInt (p : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ))

/-- Additive character `x ↦ exp(2πi x.val / p)` on `ZMod p`. -/
noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  epInt p (x.val : ℤ)

/-- Dual Fourier character `χ_a(x) = ep p (-(a * x))` on `ZMod p`. -/
noncomputable def chi (p : ℕ) (a x : ZMod p) : ℂ :=
  ep p (-(a * x))

/-- Periodicity of `epInt p`: shifting by a multiple of `p` leaves `epInt p` unchanged. -/
theorem epInt_add_mul {p : ℕ} [NeZero p] (n q : ℤ) :
    epInt p (n + (p : ℤ) * q) = epInt p n := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  dsimp only [epInt]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((n + (p : ℤ) * q : ℤ) : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (p : ℂ) +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hp]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Compatibility of `ep p` with integer casts `(n : ZMod p)`. -/
theorem ep_intCast {p : ℕ} [NeZero p] (n : ℤ) :
    ep p (n : ZMod p) = epInt p n := by
  have hmod : ((n : ZMod p).val : ℤ) = n % (p : ℤ) := ZMod.val_intCast n
  have hdiv : n % (p : ℤ) + (p : ℤ) * (n / (p : ℤ)) = n := Int.emod_add_mul_ediv n (p : ℤ)
  dsimp only [ep]
  rw [hmod]
  have hper := epInt_add_mul (p := p) (n % (p : ℤ)) (n / (p : ℤ))
  rw [hdiv] at hper
  exact hper.symm

/-- Compatibility of `ep p` with natural casts `(n : ZMod p)`. -/
theorem ep_natCast {p : ℕ} [NeZero p] (n : ℕ) :
    ep p (n : ZMod p) = epInt p (n : ℤ) := by
  simpa using ep_intCast (p := p) (n : ℤ)

/-- `ep p 0 = 1`. -/
theorem ep_zero (p : ℕ) : ep p 0 = 1 := by
  dsimp only [ep, epInt]
  simp

/-- Multiplicativity of `ep p`: `ep p (x + y) = ep p x * ep p y`. -/
theorem ep_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    ep p (x + y) = ep p x * ep p y := by
  have hxy : (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod p) = x + y := by
    push_cast; simp
  rw [← hxy, ep_intCast]
  dsimp only [ep, epInt]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Unit norm `‖ep p x‖ = 1`. -/
theorem norm_ep (p : ℕ) (x : ZMod p) : ‖ep p x‖ = 1 := by
  dsimp only [ep, epInt]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℤ) : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Negation identity `ep p (-x) = (ep p x)⁻¹`. -/
theorem ep_neg {p : ℕ} [NeZero p] (x : ZMod p) : ep p (-x) = (ep p x)⁻¹ := by
  have h := ep_add (p := p) x (-x)
  rw [add_neg_cancel, ep_zero] at h
  have hne : ep p x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact one_ne_zero h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Conjugate identity `star (ep p x) = ep p (-x)`. -/
theorem star_ep {p : ℕ} [NeZero p] (x : ZMod p) : star (ep p x) = ep p (-x) := by
  rw [ep_neg]
  have hmul : ep p x * star (ep p x) = 1 := by
    change ep p x * starRingEnd ℂ (ep p x) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- Subtraction identity `ep p (x - y) = ep p x * (ep p y)⁻¹`. -/
theorem ep_sub {p : ℕ} [NeZero p] (x y : ZMod p) :
    ep p (x - y) = ep p x * (ep p y)⁻¹ := by
  rw [sub_eq_add_neg, ep_add, ep_neg]

/-- Natural-multiple power identity `ep p (n * x) = (ep p x) ^ n`. -/
theorem ep_nat_mul {p : ℕ} [NeZero p] (n : ℕ) (x : ZMod p) :
    ep p ((n : ZMod p) * x) = (ep p x) ^ n := by
  induction n with
  | zero => simp [ep_zero]
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ep_add, ih, pow_succ]

/-- For every nonzero `a : ZMod p`, `ep p a ≠ 1`. -/
theorem ep_ne_one_of_ne_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    ep p a ≠ 1 := by
  intro heq
  dsimp only [ep, epInt] at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hratio : ((a.val : ℤ) : ℂ) / (p : ℂ) = (k : ℂ) := by
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((a.val : ℤ) : ℂ) / (p : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (((a.val : ℤ) : ℂ) / (p : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℤ) : ℂ) / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    exact mul_left_cancel₀ h2piI hmul
  have hre := congrArg Complex.re hratio
  have hreal : (a.val : ℝ) / (p : ℝ) = (k : ℝ) := by
    have h1 : (((a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((a.val : ℤ) : ℂ) / (p : ℂ) := by push_cast; rfl
    rw [← h1, Complex.ofReal_re] at hre
    simpa using hre
  have ha_pos : 0 < a.val :=
    Nat.pos_of_ne_zero fun h0 => ha (ZMod.val_injective p (by simpa using h0))
  have ha_lt : a.val < p := ZMod.val_lt a
  have h0lt : (0 : ℝ) < (k : ℝ) := by
    rw [← hreal]; exact div_pos (Nat.cast_pos.mpr ha_pos) hp_pos
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hreal, div_lt_one hp_pos]; exact_mod_cast ha_lt
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast h0lt
  have hk_lt : k < 1 := by exact_mod_cast hlt1
  omega

/-- Orthogonality of additive characters on `ZMod p`. -/
theorem sum_ep_mul {p : ℕ} [NeZero p] (a : ZMod p) :
    (∑ x : ZMod p, ep p (a * x)) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ep_zero]
  · simp only [ha, ↓reduceIte]
    have hshift : ep p a * (∑ x : ZMod p, ep p (a * x)) = ∑ x : ZMod p, ep p (a * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod p, ep p a * ep p (a * x)
          = ∑ x : ZMod p, ep p (a * (x + 1)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, mul_one, ep_add, mul_comm]
        _ = ∑ y : ZMod p, ep p (a * y) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hzero : (ep p a - 1) * (∑ x : ZMod p, ep p (a * x)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (ep_ne_one_of_ne_zero ha))

/-- Normalized discrete Fourier coefficient `f̂(a) = (1 / p) ∑_{x ∈ ZMod p} f(x) ep(a x)`. -/
noncomputable def fourierCoeff (p : ℕ) [NeZero p] (f : ZMod p → ℂ) (a : ZMod p) : ℂ :=
  (1 / (p : ℂ)) * ∑ x : ZMod p, f x * ep p (a * x)

/-- Normalized cyclic convolution `(f * g)(z) = (1 / p) ∑_{x ∈ ZMod p} f(x) g(z - x)`. -/
noncomputable def zpConv (p : ℕ) [NeZero p] (f g : ZMod p → ℂ) (z : ZMod p) : ℂ :=
  (1 / (p : ℂ)) * ∑ x : ZMod p, f x * g (z - x)

/-- Convolution theorem: `fourierCoeff p (zpConv p f g) a = fourierCoeff p f a * fourierCoeff p g a`. -/
theorem fourierCoeff_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (a : ZMod p) :
    fourierCoeff p (zpConv p f g) a = fourierCoeff p f a * fourierCoeff p g a := by
  dsimp only [fourierCoeff, zpConv]
  have hlhs :
      (1 / (p : ℂ)) * ∑ z : ZMod p, ((1 / (p : ℂ)) * ∑ x : ZMod p, f x * g (z - x)) * ep p (a * z) =
      ∑ x : ZMod p, ∑ z : ZMod p, (1 / (p : ℂ)) * (1 / (p : ℂ)) * (f x * g (z - x) * ep p (a * z)) := by
    rw [Finset.mul_sum]
    have h2 : ∀ z : ZMod p,
        (1 / (p : ℂ)) * (((1 / (p : ℂ)) * ∑ x : ZMod p, f x * g (z - x)) * ep p (a * z)) =
        ∑ x : ZMod p, (1 / (p : ℂ)) * (1 / (p : ℂ)) * (f x * g (z - x) * ep p (a * z)) := by
      intro z
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [h2]
    exact Finset.sum_comm
  have hrhs :
      ((1 / (p : ℂ)) * ∑ x : ZMod p, f x * ep p (a * x)) *
        ((1 / (p : ℂ)) * ∑ y : ZMod p, g y * ep p (a * y)) =
      ∑ x : ZMod p, ∑ y : ZMod p,
        (1 / (p : ℂ)) * (1 / (p : ℂ)) * (f x * ep p (a * x) * (g y * ep p (a * y))) := by
    calc ((1 / (p : ℂ)) * ∑ x : ZMod p, f x * ep p (a * x)) *
          ((1 / (p : ℂ)) * ∑ y : ZMod p, g y * ep p (a * y))
        = (1 / (p : ℂ)) * (1 / (p : ℂ)) *
            ((∑ x : ZMod p, f x * ep p (a * x)) * ∑ y : ZMod p, g y * ep p (a * y)) := by ring
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
            (1 / (p : ℂ)) * (1 / (p : ℂ)) * (f x * ep p (a * x) * (g y * ep p (a * y))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
  change (1 / (p : ℂ)) * (1 / (p : ℂ)) * (f x * g (z - x) * ep p (a * z)) =
    (1 / (p : ℂ)) * (1 / (p : ℂ)) * (f x * ep p (a * x) * (g (z - x) * ep p (a * (z - x))))
  have hz : a * z = a * x + a * (z - x) := by ring
  rw [hz, ep_add]
  ring

/-- Fourier inversion on `ZMod p`: `f(x) = ∑_{a ∈ ZMod p} f̂(a) χ_a(x)`. -/
theorem fourier_inversion {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (x : ZMod p) :
    f x = ∑ a : ZMod p, fourierCoeff p f a * chi p a x := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  dsimp only [fourierCoeff, chi]
  have h1 :
      (∑ a : ZMod p, (1 / (p : ℂ)) * (∑ y : ZMod p, f y * ep p (a * y)) * ep p (-(a * x))) =
      (1 / (p : ℂ)) * ∑ y : ZMod p, f y * ∑ a : ZMod p, ep p ((y - x) * a) := by
    calc ∑ a : ZMod p, (1 / (p : ℂ)) * (∑ y : ZMod p, f y * ep p (a * y)) * ep p (-(a * x))
        = ∑ a : ZMod p, ∑ y : ZMod p, (1 / (p : ℂ)) * (f y * ep p ((y - x) * a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have harg : (y - x) * a = a * y + -(a * x) := by ring
          rw [harg, ep_add]; ring
      _ = ∑ y : ZMod p, ∑ a : ZMod p, (1 / (p : ℂ)) * (f y * ep p ((y - x) * a)) := Finset.sum_comm
      _ = (1 / (p : ℂ)) * ∑ y : ZMod p, f y * ∑ a : ZMod p, ep p ((y - x) * a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [h1]
  have hsum : (∑ y : ZMod p, f y * ∑ a : ZMod p, ep p ((y - x) * a)) = f x * (p : ℂ) := by
    rw [Finset.sum_eq_single x]
    · rw [sub_self, sum_ep_mul]; simp
    · intro y _ hyx
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
      rw [sum_ep_mul, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsum]
  field_simp [hp]

/-- Parseval's identity on `ZMod p`: `(1 / p) ∑_x ‖f(x)‖² = ∑_a ‖f̂(a)‖²`. -/
theorem fourier_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (1 / (p : ℝ)) * ∑ x : ZMod p, ‖f x‖ ^ 2 = ∑ a : ZMod p, ‖fourierCoeff p f a‖ ^ 2 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hcomplex :
      (∑ a : ZMod p, fourierCoeff p f a * star (fourierCoeff p f a)) =
      (1 / (p : ℂ)) * ∑ x : ZMod p, f x * star (f x) := by
    have hexp : ∀ a : ZMod p,
        fourierCoeff p f a * star (fourierCoeff p f a) =
        (1 / ((p : ℂ) * (p : ℂ))) *
          ∑ x : ZMod p, ∑ y : ZMod p, f x * star (f y) * ep p ((x - y) * a) := by
      intro a
      dsimp only [fourierCoeff]
      have hstar_p : star (1 / (p : ℂ)) = 1 / (p : ℂ) := by simp
      rw [star_mul', hstar_p, star_sum]
      simp_rw [star_mul', star_ep]
      calc (1 / (p : ℂ)) * (∑ x : ZMod p, f x * ep p (a * x)) *
            ((1 / (p : ℂ)) * ∑ y : ZMod p, star (f y) * ep p (-(a * y)))
          = (1 / ((p : ℂ) * (p : ℂ))) *
              ((∑ x : ZMod p, f x * ep p (a * x)) *
                ∑ y : ZMod p, star (f y) * ep p (-(a * y))) := by ring
        _ = (1 / ((p : ℂ) * (p : ℂ))) *
              ∑ x : ZMod p, ∑ y : ZMod p, f x * star (f y) * ep p ((x - y) * a) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have harg : (x - y) * a = a * x + -(a * y) := by ring
            rw [harg, ep_add]; ring
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsw :
        (∑ x : ZMod p, ∑ a : ZMod p, ∑ y : ZMod p, f x * star (f y) * ep p ((x - y) * a)) =
        ∑ x : ZMod p, ∑ y : ZMod p, f x * star (f y) * ∑ a : ZMod p, ep p ((x - y) * a) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [hsw]
    have hdiag : ∀ x : ZMod p,
        (∑ y : ZMod p, f x * star (f y) * ∑ a : ZMod p, ep p ((x - y) * a)) =
        f x * star (f x) * (p : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [sub_self, sum_ep_mul]; simp
      · intro y _ hyx
        have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
        rw [sum_ep_mul, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hdiag, ← Finset.sum_mul]
    field_simp [hp]
  have hre := congrArg Complex.re hcomplex
  have hmul_star_re : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    change (z * starRingEnd ℂ z).re = ‖z‖ ^ 2
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hlhs : (∑ a : ZMod p, fourierCoeff p f a * star (fourierCoeff p f a)).re =
      ∑ a : ZMod p, ‖fourierCoeff p f a‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => hmul_star_re _
  have hrhs : ((1 / (p : ℂ)) * ∑ x : ZMod p, f x * star (f x)).re =
      (1 / (p : ℝ)) * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
    have hcast : ((1 / (p : ℝ) : ℝ) : ℂ) = 1 / (p : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hmul_star_re _
  linarith

/-- Translation modulation on `ZMod p`: `fourierCoeff p (w ↦ f(w + s)) a = f̂(a) ep(-(a s))`. -/
theorem fourierCoeff_shift {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (s a : ZMod p) :
    fourierCoeff p (fun w => f (w + s)) a = fourierCoeff p f a * ep p (-(a * s)) := by
  dsimp only [fourierCoeff]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun w => ?_
  change f (w + s) * ep p (a * w) = f (w + s) * ep p (a * (w + s)) * ep p (-(a * s))
  have harg : a * w = a * (w + s) + -(a * s) := by ring
  rw [harg, ep_add]
  ring

/-- Difference of shifts modulation: `fourierCoeff p (w ↦ f(w) - f(w + s)) a = f̂(a) (1 - ep(-(a s)))`. -/
theorem fourierCoeff_shift_sub {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (s a : ZMod p) :
    fourierCoeff p (fun w => f w - f (w + s)) a =
      fourierCoeff p f a * (1 - ep p (-(a * s))) := by
  have hsub : fourierCoeff p (fun w => f w - f (w + s)) a =
      fourierCoeff p f a - fourierCoeff p (fun w => f (w + s)) a := by
    dsimp only [fourierCoeff]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [hsub, fourierCoeff_shift]
  ring

/-! ## Section 2: Cyclic Distance `‖t‖_p`, Trig Enclosure, & Geometric Sum (`Lemma 9`) -/

/-- Distance `‖t‖_p = min(t.val, p - t.val)` to the nearest multiple of `p`. -/
def zpDist (p : ℕ) (t : ZMod p) : ℕ :=
  min t.val (p - t.val)

/-- `2 * zpDist p t ≤ p`. -/
theorem two_mul_zpDist_le {p : ℕ} [NeZero p] (t : ZMod p) : 2 * zpDist p t ≤ p := by
  dsimp only [zpDist]
  have hlt : t.val < p := ZMod.val_lt t
  omega

/-- `0 < zpDist p t ↔ t ≠ 0`. -/
theorem zpDist_pos_iff {p : ℕ} [NeZero p] (t : ZMod p) : 0 < zpDist p t ↔ t ≠ 0 := by
  dsimp only [zpDist]
  have hlt : t.val < p := ZMod.val_lt t
  constructor
  · intro hpos h0
    subst h0
    simp at hpos
  · intro hne
    have hv : 0 < t.val := Nat.pos_of_ne_zero fun h0 => hne (ZMod.val_injective p (by simpa using h0))
    omega

/-- Negation invariance `zpDist p (-t) = zpDist p t`. -/
theorem zpDist_neg {p : ℕ} [NeZero p] (t : ZMod p) : zpDist p (-t) = zpDist p t := by
  by_cases ht : t = 0
  · subst ht; simp [zpDist]
  · have hv_pos : 0 < t.val :=
      Nat.pos_of_ne_zero fun h0 => ht (ZMod.val_injective p (by simpa using h0))
    have hv_lt : t.val < p := ZMod.val_lt t
    have hneg : (-t).val = p - t.val := by
      have h1 := ZMod.neg_val t
      rw [ite_eq_right_iff.mpr (fun h => absurd h ht)] at h1
      exact h1
    dsimp only [zpDist]
    rw [hneg]
    have h2 : p - (p - t.val) = t.val := by omega
    rw [h2, min_comm]

/-- For `2 * d ≤ p`, `zpDist p (d : ZMod p) = d`. -/
theorem zpDist_natCast_of_two_mul_le {p d : ℕ} [NeZero p] (hd : 2 * d ≤ p) :
    zpDist p (d : ZMod p) = d := by
  have hlt : d < p := by
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    omega
  dsimp only [zpDist]
  rw [ZMod.val_natCast_of_lt hlt]
  omega

/-- Distance bound for any integer lift: `zpDist p (z : ZMod p) ≤ z.natAbs`. -/
theorem zpDist_intCast_le_natAbs {p : ℕ} [NeZero p] (z : ℤ) :
    zpDist p (z : ZMod p) ≤ z.natAbs := by
  by_cases hnn : 0 ≤ z
  · lift z to ℕ using hnn
    dsimp only [zpDist]
    rw [Int.natAbs_natCast, Int.cast_natCast, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le z p)
  · have hpos : 0 ≤ -z := by omega
    rw [← zpDist_neg, ← Int.cast_neg]
    have h1 : zpDist p ((-z : ℤ) : ZMod p) ≤ (-z).natAbs := by
      lift (-z) to ℕ using hpos with n hn
      dsimp only [zpDist]
      rw [Int.natAbs_natCast, Int.cast_natCast, ZMod.val_natCast]
      exact (min_le_left _ _).trans (Nat.mod_le n p)
    simpa [Int.natAbs_neg] using h1

/-- Every residue `t : ZMod p` lifts to an integer `z` with `z.natAbs = zpDist p t`. -/
theorem exists_int_eq_zpDist {p : ℕ} [NeZero p] (t : ZMod p) :
    ∃ z : ℤ, (z : ZMod p) = t ∧ z.natAbs = zpDist p t := by
  have hlt : t.val < p := ZMod.val_lt t
  by_cases hle : t.val ≤ p - t.val
  · refine ⟨(t.val : ℤ), by simp, ?_⟩
    dsimp only [zpDist]
    rw [Int.natAbs_natCast, min_eq_left hle]
  · refine ⟨-((p - t.val : ℕ) : ℤ), ?_, ?_⟩
    · have hsub : (p : ZMod p) - (t.val : ZMod p) = -t := by simp
      push_cast
      rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, neg_neg]
      exact ZMod.natCast_zmod_val t
    · dsimp only [zpDist]
      rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge hle)]

/-- Submultiplicativity under natural scaling: `zpDist p ((m : ZMod p) * t) ≤ m * zpDist p t`. -/
theorem zpDist_nat_mul_le {p : ℕ} [NeZero p] (m : ℕ) (t : ZMod p) :
    zpDist p ((m : ZMod p) * t) ≤ m * zpDist p t := by
  obtain ⟨z, hz, habs⟩ := exists_int_eq_zpDist t
  have hcast : (((m : ℤ) * z : ℤ) : ZMod p) = (m : ZMod p) * t := by
    push_cast; rw [hz]
  rw [← hcast]
  calc zpDist p (((m : ℤ) * z : ℤ) : ZMod p)
      ≤ ((m : ℤ) * z).natAbs := zpDist_intCast_le_natAbs _
    _ = m * z.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ = m * zpDist p t := by rw [habs]

/-- Odd-modulus signed pairing of all nonzero residues `a : ZMod p`: every nonzero residue is
uniquely `+(d : ZMod p)` or `-(d : ZMod p)` for `d ∈ Finset.Icc 1 (p / 2)`. -/
theorem sum_nonzero_zmod_odd {p : ℕ} [NeZero p] (hodd : p % 2 = 1) (g : ZMod p → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), g a) =
      ∑ d ∈ Finset.Icc 1 (p / 2), (g (d : ZMod p) + g (-(d : ZMod p))) := by
  have hp_eq : 2 * (p / 2) + 1 = p := by omega
  let Spos : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => 0 < a.val ∧ a.val ≤ p / 2
  let Sneg : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => p / 2 < a.val
  have hpart : (Finset.univ.filter fun a : ZMod p => a ≠ 0) = Spos ∪ Sneg := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Spos, Sneg]
    constructor
    · intro hne
      have hv : 0 < a.val :=
        Nat.pos_of_ne_zero fun h0 => hne (ZMod.val_injective p (by simpa using h0))
      by_cases hle : a.val ≤ p / 2
      · exact Or.inl ⟨hv, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨hv, _⟩ | hgt)
      · intro h0; subst h0; simp at hv
      · intro h0; subst h0; simp at hgt
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_filter.mp ha1).2.2
    have h2 := (Finset.mem_filter.mp ha2).2
    omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      exact Finset.mem_Icc.mpr ⟨h.1, h.2⟩
    · intro a₁ _ a₂ _ heq; exact ZMod.val_injective p heq
    · intro d hd
      have h := Finset.mem_Icc.mp hd
      have hd_lt : d < p := by omega
      refine ⟨(d : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.val_natCast_of_lt hd_lt⟩
      rw [ZMod.val_natCast_of_lt hd_lt]; omega
    · intro a _; simp
  · refine Finset.sum_bij (fun a _ => p - a.val) ?_ ?_ ?_ ?_
    · intro a ha
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := ZMod.val_lt a
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := ZMod.val_lt a₁
      have h2 := ZMod.val_lt a₂
      exact ZMod.val_injective p (by omega)
    · intro d hd
      have h := Finset.mem_Icc.mp hd
      have hd_lt : d < p := by omega
      have hne : (d : ZMod p) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hv
        omega
      have hneg_val : (-(d : ZMod p)).val = p - d := by
        have h1 := ZMod.neg_val (d : ZMod p)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ZMod.val_natCast_of_lt hd_lt] at h1
        exact h1
      refine ⟨-(d : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hneg_val]; omega
      · rw [hneg_val]; omega
    · intro a ha
      have h1 := ZMod.val_lt a
      have h2 : a = -((p - a.val : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt h1), ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_zmod_val]
      conv_lhs => rw [h2]

/-- Exact modulus identity `‖Complex.exp (θ * I) - 1‖ = 2 * |Real.sin (θ / 2)|`. -/
private theorem norm_exp_mul_I_sub_one_eq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1) =
        ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    rw [hre, Complex.normSq_add_mul_I]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h1
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [mul_pow, sq_abs]
    calc (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) + 1 - 2 * Real.cos θ := by ring
      _ = 2 ^ 2 * Real.sin (θ / 2) ^ 2 := by rw [hsc, hcos]; ring
  have h1 : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

/-- Exact trigonometric modulus formula `‖ep p t - 1‖ = 2 * Real.sin (π * ‖t‖_p / p)`. -/
theorem norm_ep_sub_one_eq_two_sin {p : ℕ} [NeZero p] (t : ZMod p) :
    ‖ep p t - 1‖ = 2 * Real.sin (Real.pi * (zpDist p t : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have harg :
      ep p t = Complex.exp (((2 * Real.pi * (t.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ep, epInt]; congr 1; push_cast; ring
  rw [harg, norm_exp_mul_I_sub_one_eq]
  have hhalf : (2 * Real.pi * (t.val : ℝ) / (p : ℝ)) / 2 = Real.pi * (t.val : ℝ) / (p : ℝ) := by
    ring
  rw [hhalf]
  have hsin_eq : Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ)) =
      Real.sin (Real.pi * (zpDist p t : ℝ) / (p : ℝ)) := by
    have hlt : t.val < p := ZMod.val_lt t
    dsimp only [zpDist]
    by_cases hle : t.val ≤ p - t.val
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), Nat.cast_sub (le_of_lt hlt)]
      have hpi : Real.pi * ((p : ℝ) - (t.val : ℝ)) / (p : ℝ) =
          Real.pi - Real.pi * (t.val : ℝ) / (p : ℝ) := by
        field_simp [hp_pos.ne']
      rw [hpi, Real.sin_pi_sub]
  rw [hsin_eq]
  have hnn : 0 ≤ Real.sin (Real.pi * (zpDist p t : ℝ) / (p : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have h2 : 2 * (zpDist p t : ℝ) ≤ (p : ℝ) := by exact_mod_cast two_mul_zpDist_le t
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_le_iff₀ hp_pos]
    nlinarith
  rw [abs_of_nonneg hnn]

/-- Exact two-sided trigonometric enclosure `4 ‖t‖_p / p ≤ ‖ep p t - 1‖ ≤ 7 ‖t‖_p / p`. -/
theorem norm_ep_sub_one_bounds {p : ℕ} [NeZero p] (t : ZMod p) :
    4 * (zpDist p t : ℝ) / (p : ℝ) ≤ ‖ep p t - 1‖ ∧
      ‖ep p t - 1‖ ≤ 7 * (zpDist p t : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [norm_ep_sub_one_eq_two_sin]
  set θ : ℝ := Real.pi * (zpDist p t : ℝ) / (p : ℝ)
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    have h2 : 2 * (zpDist p t : ℝ) ≤ (p : ℝ) := by exact_mod_cast two_mul_zpDist_le t
    dsimp only [θ]
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  constructor
  · have hj := Real.mul_le_sin hθ_nn hθ_le
    have hlhs : 2 * (2 / Real.pi * θ) = 4 * (zpDist p t : ℝ) / (p : ℝ) := by
      dsimp only [θ]
      field_simp [Real.pi_ne_zero, hp_pos.ne']
      ring
    linarith
  · have hup := Real.sin_le hθ_nn
    have hpi : Real.pi < 7 / 2 := lt_trans Real.pi_lt_d2 (by norm_num)
    have hmul : 2 * θ ≤ 7 * (zpDist p t : ℝ) / (p : ℝ) := by
      dsimp only [θ]
      have hd_nn : 0 ≤ (zpDist p t : ℝ) / (p : ℝ) := by positivity
      calc 2 * (Real.pi * (zpDist p t : ℝ) / (p : ℝ))
          = (2 * Real.pi) * ((zpDist p t : ℝ) / (p : ℝ)) := by ring
        _ ≤ 7 * ((zpDist p t : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hd_nn
        _ = 7 * (zpDist p t : ℝ) / (p : ℝ) := by ring
    linarith

/-- Uniform modulus upper bound `‖ep p t - 1‖ ≤ 2`. -/
theorem norm_ep_sub_one_le_two (p : ℕ) (t : ZMod p) : ‖ep p t - 1‖ ≤ 2 := by
  calc ‖ep p t - 1‖
      ≤ ‖ep p t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_ep, norm_one]; norm_num

/-- Exact geometric sum formula on `ZMod p`: for `t ≠ 0`,
`∑_{k=1}^N ep(k t) = ep(t) * (ep(N t) - 1) / (ep(t) - 1)`. -/
theorem geom_sum_ep {p : ℕ} [NeZero p] (N : ℕ) {t : ZMod p} (ht : t ≠ 0) :
    (∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * t)) =
      ep p t * ((ep p ((N : ZMod p) * t) - 1) / (ep p t - 1)) := by
  have hne : ep p t - 1 ≠ 0 := sub_ne_zero.mpr (ep_ne_one_of_ne_zero ht)
  have hmul :
      (ep p t - 1) * (∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * t)) =
      ep p t * (ep p ((N : ZMod p) * t) - 1) := by
    induction N with
    | zero => simp [ep_zero]
    | succ m ih =>
        rw [Fin.sum_univ_castSucc, mul_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hstep : ep p (((m + 1 : ℕ) : ZMod p) * t) =
            ep p t * ep p ((m : ZMod p) * t) := by
          rw [Nat.cast_succ, add_mul, one_mul, ep_add, mul_comm]
        rw [hstep]
        ring
  rw [mul_div_assoc', eq_div_iff hne, mul_comm]
  exact hmul

/-- Two-regime modulus bound on the partial geometric sum `∑_{k=1}^N ep(k t)`:
both `≤ N` (triangle inequality) and `≤ p / (2 ‖t‖_p)` (via `‖ep(Nt) - 1‖ ≤ 2` and Jordan). -/
theorem norm_geom_sum_ep_bounds {p : ℕ} [NeZero p] (N : ℕ) {t : ZMod p} (ht : t ≠ 0) :
    ‖∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * t)‖ ≤ (N : ℝ) ∧
    ‖∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * t)‖ ≤
      (p : ℝ) / (2 * (zpDist p t : ℝ)) := by
  constructor
  · calc ‖∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * t)‖
        ≤ ∑ k : Fin N, ‖ep p (((k.val + 1 : ℕ) : ZMod p) * t)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [norm_ep]
  · rw [geom_sum_ep N ht, norm_mul, norm_ep, one_mul, norm_div]
    have hd_pos : (0 : ℝ) < (zpDist p t : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff t).mpr ht)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
    have hlb : 4 * (zpDist p t : ℝ) / (p : ℝ) ≤ ‖ep p t - 1‖ := (norm_ep_sub_one_bounds t).1
    have hlb_pos : 0 < 4 * (zpDist p t : ℝ) / (p : ℝ) := by positivity
    have hnum : ‖ep p ((N : ZMod p) * t) - 1‖ ≤ 2 := norm_ep_sub_one_le_two p _
    calc ‖ep p ((N : ZMod p) * t) - 1‖ / ‖ep p t - 1‖
        ≤ 2 / (4 * (zpDist p t : ℝ) / (p : ℝ)) :=
          div_le_div₀ (by norm_num) hnum hlb_pos hlb
      _ = (p : ℝ) / (2 * (zpDist p t : ℝ)) := by
          field_simp [hp_pos.ne', hd_pos.ne']
          ring

/-- Factored Fourier coefficient of `nuXB N p B x` valid for every `a : ZMod p`. -/
theorem fourierCoeff_nuXB_factored {N p : ℕ} [NeZero p] (hN : 1 ≤ N)
    (B : Finset (HHLBob N)) (hB : B.Nonempty) (x : HHLVec N) (a : ZMod p) :
    fourierCoeff p (fun w => (nuXB N p B x w : ℂ)) a =
      (1 / (p : ℂ)) *
        ((1 / (N : ℂ)) * ∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * a)) ^ 2 *
        ((1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))) := by
  have hB_ne0 : B.card ≠ 0 := hB.card_pos.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_ne0
  dsimp only [fourierCoeff, nuXB]
  simp only [hB_ne0, ↓reduceIte]
  have hpush : ∀ w : ZMod p,
      (((1 / ((B.card : ℝ) * (N : ℝ) ^ 2)) *
          ∑ y ∈ B, ∑ k : HHLVec N,
            if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = w)
            then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (1 / ((B.card : ℂ) * (N : ℂ) ^ 2)) *
        ∑ y ∈ B, ∑ k : HHLVec N,
          if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = w)
          then (1 : ℂ) else 0 := by
    intro w
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [hpush]
  -- Swap `∑ w` inside `∑ y, ∑ k` and collapse the delta function at `w = ⟨x, y⟩ + k₁ + k₂`.
  have hsum_w :
      (∑ w : ZMod p,
        ((1 / ((B.card : ℂ) * (N : ℂ) ^ 2)) *
          ∑ y ∈ B, ∑ k : HHLVec N,
            if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = w)
            then (1 : ℂ) else 0) * ep p (a * w)) =
      (1 / ((B.card : ℂ) * (N : ℂ) ^ 2)) *
        ∑ y ∈ B, ∑ k : HHLVec N,
          ep p (a * ((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p)) := by
    have h1 : ∀ w : ZMod p,
        ((1 / ((B.card : ℂ) * (N : ℂ) ^ 2)) *
          ∑ y ∈ B, ∑ k : HHLVec N,
            if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = w)
            then (1 : ℂ) else 0) * ep p (a * w) =
        (1 / ((B.card : ℂ) * (N : ℂ) ^ 2)) *
          ∑ y ∈ B, ∑ k : HHLVec N,
            if (((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p) = w)
            then ep p (a * w) else 0 := by
      intro w
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [hsum_w]
  -- Factor `ep(a * (⟨x, y⟩ + k₁ + k₂)) = ep(a ⟨x, y⟩) * ep(a k₁) * ep(a k₂)`.
  have hfac :
      (∑ y ∈ B, ∑ k : HHLVec N,
        ep p (a * ((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p))) =
      (∑ k₁ : Fin N, ep p (((k₁.val + 1 : ℕ) : ZMod p) * a)) ^ 2 *
        (∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))) := by
    have hpt : ∀ (y : HHLBob N) (k₁ k₂ : Fin N),
        ep p (a * ((hhlInner x y + hhlPos k₁ + hhlPos k₂ : ℤ) : ZMod p)) =
        ep p (a * (hhlInner x y : ZMod p)) *
          (ep p (((k₁.val + 1 : ℕ) : ZMod p) * a) *
            ep p (((k₂.val + 1 : ℕ) : ZMod p) * a)) := by
      intro y k₁ k₂
      have harg : a * ((hhlInner x y + hhlPos k₁ + hhlPos k₂ : ℤ) : ZMod p) =
          a * (hhlInner x y : ZMod p) +
            (((k₁.val + 1 : ℕ) : ZMod p) * a + ((k₂.val + 1 : ℕ) : ZMod p) * a) := by
        dsimp only [hhlPos]; push_cast; ring
      rw [harg, ep_add, ep_add]
    have hinner : ∀ y : HHLBob N,
        (∑ k : HHLVec N, ep p (a * ((hhlInner x y + hhlPos k.1 + hhlPos k.2 : ℤ) : ZMod p))) =
        ep p (a * (hhlInner x y : ZMod p)) *
          (∑ k₁ : Fin N, ep p (((k₁.val + 1 : ℕ) : ZMod p) * a)) ^ 2 := by
      intro y
      rw [Fintype.sum_prod_type]
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      rw [sq, Finset.sum_mul]
    simp_rw [hinner, ← Finset.sum_mul]
    ring
  rw [hfac]
  field_simp [hN_ne, hB_ne]

/-- **HHL '20 Lemma 9 (`hhl20_lemma9_nuXB_fourierCoeff`):**
For every `a ≠ 0` in `ZMod p` and nonempty `B ⊆ [N]²`,
`ν̂_x^B(a) = (1 / p) · ep(2a) · ((ep(Na) - 1) / (N (ep(a) - 1)))² · E_{y ∼ B}[ep(a ⟨x, y⟩)]`. -/
theorem hhl20_lemma9_nuXB_fourierCoeff {N p : ℕ} [NeZero p] (hN : 1 ≤ N)
    (B : Finset (HHLBob N)) (hB : B.Nonempty) (x : HHLVec N) {a : ZMod p} (ha : a ≠ 0) :
    fourierCoeff p (fun w => (nuXB N p B x w : ℂ)) a =
      (1 / (p : ℂ)) * ep p (2 * a) *
        ((ep p ((N : ZMod p) * a) - 1) / ((N : ℂ) * (ep p a - 1))) ^ 2 *
        ((1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : ep p a - 1 ≠ 0 := sub_ne_zero.mpr (ep_ne_one_of_ne_zero ha)
  rw [fourierCoeff_nuXB_factored hN B hB x a, geom_sum_ep N ha]
  have h2a : ep p (2 * a) = ep p a ^ 2 := by
    have h := ep_nat_mul (p := p) 2 a
    simpa using h
  rw [h2a]
  field_simp [hN_ne, hne]

/-! ## Section 3: Summation by Parts (`Claim 12`), `|S_k|`, & Repaired `Lemma 11` -/

/-- Harmonic number `H_n = ∑_{j=1}^n (1 / j)`. -/
noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ))

/-- `harmonicSum n ≥ 1` whenever `1 ≤ n`. -/
theorem one_le_harmonicSum {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonicSum n := by
  dsimp only [harmonicSum]
  calc (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / (j : ℝ)) :=
      Finset.single_le_sum (f := fun j : ℕ => 1 / (j : ℝ))
        (fun j _ => by positivity) (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)

/-- Standard upper bound `H_n ≤ 1 + log n` for all `n ≥ 1`. -/
theorem harmonicSum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicSum n ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          dsimp only [harmonicSum]
          simp
      | succ k =>
          have hk1 : 1 ≤ k + 1 := by omega
          have hih := ih hk1
          have hstep : harmonicSum (k + 2) = harmonicSum (k + 1) + 1 / ((k + 2 : ℕ) : ℝ) := by
            dsimp only [harmonicSum]
            have hset : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hset, Finset.sum_insert (by simp), add_comm]
          rw [hstep]
          have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hlog_step : 1 / ((k + 2 : ℕ) : ℝ) ≤
              Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
            have hr_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := div_pos hpos1 hpos2
            have h1 := Real.log_le_sub_one_of_pos hr_pos
            rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
            have hdiff : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 =
                -(1 / ((k + 2 : ℕ) : ℝ)) := by
              push_cast
              field_simp [show ((k : ℝ) + 2) ≠ 0 by positivity]
              ring
            linarith
          linarith

/-- **HHL '20 Claim 12 (Summation by Parts):** For any finite `S`, integer-valued `r : α → ℕ`
in `[1, K]` (`1 ≤ K`), and real weight `g : ℕ → ℝ`,
`∑_{y ∈ S} g(r y) = |S| g(K) + ∑_{i=1}^{K-1} (g(i) - g(i+1)) · |{y ∈ S : r y ≤ i}|`. -/
theorem hhl20_claim12_summation_by_parts {α : Type*} [DecidableEq α] (S : Finset α)
    (r : α → ℕ) (K : ℕ) (hK : 1 ≤ K) (hr : ∀ y ∈ S, 1 ≤ r y ∧ r y ≤ K) (g : ℕ → ℝ) :
    (∑ y ∈ S, g (r y)) =
      (S.card : ℝ) * g K +
        ∑ i ∈ Finset.Icc 1 (K - 1),
          (g i - g (i + 1)) * ((S.filter fun y => r y ≤ i).card : ℝ) := by
  have htel : ∀ m : ℕ, 1 ≤ m → m ≤ K →
      g m = g K + ∑ i ∈ Finset.Icc 1 (K - 1), if m ≤ i then g i - g (i + 1) else 0 := by
    intro m hm1 hmK
    have hsplit :
        (∑ i ∈ Finset.Icc 1 (K - 1), if m ≤ i then g i - g (i + 1) else 0) =
        ∑ i ∈ Finset.Icc m (K - 1), (g i - g (i + 1)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsplit]
    have htele : ∀ n : ℕ, m ≤ n → (∑ i ∈ Finset.Icc m (n - 1), (g i - g (i + 1))) = g m - g n := by
      intro n hmn
      induction n with
      | zero => omega
      | succ t iht =>
          by_cases heq : m = t + 1
          · subst heq
            have hemp : Finset.Icc (t + 1) t = ∅ := by
              ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [Nat.add_sub_cancel, hemp, Finset.sum_empty, sub_self]
          · have hmt : m ≤ t := by omega
            have hih := iht hmt
            have hset : Finset.Icc m t = insert t (Finset.Icc m (t - 1)) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnm : t ∉ Finset.Icc m (t - 1) := by
              simp only [Finset.mem_Icc]; omega
            rw [Nat.add_sub_cancel, hset, Finset.sum_insert hnm, hih]
            ring
    rw [htele K hmK]
    ring
  calc (∑ y ∈ S, g (r y))
      = ∑ y ∈ S, (g K + ∑ i ∈ Finset.Icc 1 (K - 1), if r y ≤ i then g i - g (i + 1) else 0) :=
        Finset.sum_congr rfl fun y hy => htel (r y) (hr y hy).1 (hr y hy).2
    _ = (S.card : ℝ) * g K +
          ∑ y ∈ S, ∑ i ∈ Finset.Icc 1 (K - 1), if r y ≤ i then g i - g (i + 1) else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (S.card : ℝ) * g K +
          ∑ i ∈ Finset.Icc 1 (K - 1),
            (g i - g (i + 1)) * ((S.filter fun y => r y ≤ i).card : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The small-residue set `S_k = {y ∈ [N] : ‖a y‖_p ≤ k}`. -/
def smallResidueSet (N p : ℕ) (a : ZMod p) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun y : Fin N => zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ k

/-- **Machine-checked counterexample to the published `HHL '20` Lemma 11 `i < ‖a‖_p` slip:**
at `N = 5, p = 179, a = 60, k = 1`, `y = 3` gives `60 · 3 = 180 ≡ 1 (mod 179)`, so
`|S_1| ≥ 1 > 3 · 5 · 1 / 179 + 6 · 1 / 60 = 329 / 1790`. -/
theorem published_lemma11_slip_counterexample :
    1 ≤ (smallResidueSet 5 179 (60 : ZMod 179) 1).card ∧
      3 * (5 : ℝ) * 1 / 179 + 6 * 1 / (zpDist 179 (60 : ZMod 179) : ℝ) < 1 := by
  have hy : (⟨2, by omega⟩ : Fin 5) ∈ smallResidueSet 5 179 (60 : ZMod 179) 1 := by
    dsimp only [smallResidueSet, zpDist]
    decide
  refine ⟨Finset.card_pos.mpr ⟨_, hy⟩, ?_⟩
  have hd : zpDist 179 (60 : ZMod 179) = 60 := by
    dsimp only [zpDist]; decide
  rw [hd]
  norm_num

/-- **Repaired Counting Bound on `|S_k|` (`card_smallResidueSet_le`):**
For any nonzero `a : ZMod p` and `‖a‖_p ≤ k ≤ p`,
`|S_k| ≤ 3 N k / p + 4 k / ‖a‖_p` (hence also `≤ 3 N k / p + 6 k / ‖a‖_p`). -/
theorem card_smallResidueSet_le {N p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0)
    {k : ℕ} (hk_lo : zpDist p a ≤ k) (hk_hi : k ≤ p) :
    ((smallResidueSet N p a k).card : ℝ) ≤
      3 * (N : ℝ) * (k : ℝ) / (p : ℝ) + 4 * (k : ℝ) / (zpDist p a : ℝ) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  set a0 : ℕ := zpDist p a
  have ha0_pos : 0 < a0 := (zpDist_pos_iff a).mpr ha
  have ha0R : (0 : ℝ) < (a0 : ℝ) := Nat.cast_pos.mpr ha0_pos
  -- Reduce `a` to `(a0 : ZMod p)` using `zpDist (-t) = zpDist t`.
  have ha_eq : ∀ y : Fin N,
      zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) =
      zpDist p (((a0 * (y.val + 1) : ℕ) : ZMod p)) := by
    intro y
    have hlt : a.val < p := ZMod.val_lt a
    by_cases hle : a.val ≤ p - a.val
    · have ha_val : a0 = a.val := min_eq_left hle
      have ha_cast : (a0 : ZMod p) = a := by rw [ha_val, ZMod.natCast_zmod_val]
      rw [Nat.cast_mul, ha_cast]
    · have ha_val : a0 = p - a.val := min_eq_right (le_of_not_ge hle)
      have ha_cast : (a0 : ZMod p) = -a := by
        rw [ha_val, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [Nat.cast_mul, ha_cast, neg_mul, zpDist_neg]
  -- Each `y ∈ S_k` belongs to a fiber `F h = {y : Fin N | |a0 * (y + 1) - p * h| ≤ k}` for `0 ≤ h ≤ H`.
  let H : ℕ := (N * a0 + k) / p
  let F : ℕ → Finset (Fin N) := fun h =>
    Finset.univ.filter fun y : Fin N =>
      |((a0 * (y.val + 1) : ℕ) : ℤ) - ((p * h : ℕ) : ℤ)| ≤ (k : ℤ)
  have hcover : smallResidueSet N p a k ⊆ F 0 ∪ (Finset.Icc 1 H).biUnion F := by
    intro y hy
    have hdist : zpDist p (((a0 * (y.val + 1) : ℕ) : ZMod p)) ≤ k := by
      rw [← ha_eq y]
      exact (Finset.mem_filter.mp hy).2
    set m : ℕ := a0 * (y.val + 1)
    have hm_le : m ≤ N * a0 := by
      have hy_le : y.val + 1 ≤ N := y.isLt
      dsimp only [m]
      calc a0 * (y.val + 1) ≤ a0 * N := Nat.mul_le_mul_left a0 hy_le
        _ = N * a0 := Nat.mul_comm _ _
    have hval : ((m : ZMod p)).val = m % p := ZMod.val_natCast (n := p) m
    dsimp only [zpDist] at hdist
    rw [hval] at hdist
    have hex_h : ∃ h : ℕ, h ≤ H ∧ |((m : ℤ) - ((p * h : ℕ) : ℤ))| ≤ (k : ℤ) := by
      have hdiv := Nat.div_add_mod m p
      have hdiv_z : ((p * (m / p) : ℕ) : ℤ) + ((m % p : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hdiv
      rcases le_or_gt (m % p) (p - m % p) with hcase | hcase
      · rw [min_eq_left hcase] at hdist
        have hdist_z : ((m % p : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hdist
        refine ⟨m / p, Nat.div_le_div_right (by omega), ?_⟩
        rw [abs_le]
        constructor <;> omega
      · rw [min_eq_right (le_of_lt hcase)] at hdist
        have hrem_lt : m % p < p := Nat.mod_lt m hp_pos
        have hdiff : (p * (m / p + 1) : ℕ) = m + (p - m % p) := by
          rw [Nat.mul_add, mul_one]; omega
        have hph_le : p * (m / p + 1) ≤ N * a0 + k := by omega
        refine ⟨m / p + 1, (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [Nat.mul_comm]; exact hph_le), ?_⟩
        rw [abs_le]
        have hdiff_z : ((p * (m / p + 1) : ℕ) : ℤ) = (m : ℤ) + ((p - m % p : ℕ) : ℤ) := by
          exact_mod_cast hdiff
        have hdist_z : ((p - m % p : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hdist
        constructor <;> omega
    obtain ⟨h, hhH, hband⟩ := hex_h
    by_cases hh0 : h = 0
    · subst hh0
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hband⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨by omega, hhH⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hband⟩
  -- Bound `|F 0| ≤ k / a0`.
  have hF0 : ((F 0).card : ℝ) ≤ (k : ℝ) / (a0 : ℝ) := by
    have hsub : (F 0).image Fin.val ⊆ Finset.range (k / a0) := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have hband := (Finset.mem_filter.mp hy).2
      simp only [Nat.mul_zero, Nat.cast_zero, sub_zero] at hband
      have hle : a0 * (y.val + 1) ≤ k := by
        have h1 := (abs_le.mp hband).2
        exact_mod_cast h1
      have hlt : y.val + 1 ≤ k / a0 := (Nat.le_div_iff_mul_le ha0_pos).mpr (by rw [Nat.mul_comm]; exact hle)
      exact Finset.mem_range.mpr (by omega)
    have hcard_nat : (F 0).card ≤ k / a0 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
      exact h1
    have hdiv_le : ((k / a0 : ℕ) : ℝ) ≤ (k : ℝ) / (a0 : ℝ) := by
      rw [le_div_iff₀ ha0R]
      exact_mod_cast Nat.div_mul_le_self k a0
    exact (Nat.cast_le.mpr hcard_nat).trans hdiv_le
  -- Bound `|F h| ≤ 3 * k / a0` for every `h`.
  have hFh : ∀ h : ℕ, ((F h).card : ℝ) ≤ 3 * (k : ℝ) / (a0 : ℝ) := by
    intro h
    by_cases hemp : (F h).Nonempty
    · obtain ⟨yMin, hyMin, hmin⟩ := Finset.exists_min_image (F h) Fin.val hemp
      have hsub : (F h).image (fun y => y.val - yMin.val) ⊆ Finset.range (2 * k / a0 + 1) := by
        intro d hd
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
        have hy_ge : yMin.val ≤ y.val := hmin y hy
        have hb1 := (abs_le.mp (Finset.mem_filter.mp hyMin).2)
        have hb2 := (abs_le.mp (Finset.mem_filter.mp hy).2)
        have hdiff_int : ((a0 * (y.val - yMin.val) : ℕ) : ℤ) ≤ 2 * (k : ℤ) := by
          have hsub_eq : a0 * (y.val - yMin.val) + a0 * (yMin.val + 1) = a0 * (y.val + 1) := by
            have : (y.val - yMin.val) + (yMin.val + 1) = y.val + 1 := by omega
            rw [← Nat.mul_add, this]
          have hsub_z : ((a0 * (y.val - yMin.val) : ℕ) : ℤ) =
              ((a0 * (y.val + 1) : ℕ) : ℤ) - ((a0 * (yMin.val + 1) : ℕ) : ℤ) := by omega
          linarith
        have hdiff_nat : (y.val - yMin.val) * a0 ≤ 2 * k := by
          rw [Nat.mul_comm]
          exact_mod_cast hdiff_int
        have hlt : y.val - yMin.val ≤ 2 * k / a0 := (Nat.le_div_iff_mul_le ha0_pos).mpr hdiff_nat
        exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun y : Fin N => y.val - yMin.val) (F h) := by
        intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        have h1 : yMin.val ≤ y₁.val := hmin y₁ hy₁
        have h2 : yMin.val ≤ y₂.val := hmin y₂ hy₂
        exact Fin.ext (by omega)
      have hcard_nat : (F h).card ≤ 2 * k / a0 + 1 := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
        exact h1
      have hdiv_le : ((2 * k / a0 : ℕ) : ℝ) ≤ 2 * (k : ℝ) / (a0 : ℝ) := by
        rw [le_div_iff₀ ha0R]
        exact_mod_cast Nat.div_mul_le_self (2 * k) a0
      have hone_le : (1 : ℝ) ≤ (k : ℝ) / (a0 : ℝ) := by
        rw [one_le_div ha0R]
        exact_mod_cast hk_lo
      calc ((F h).card : ℝ)
          ≤ ((2 * k / a0 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ = ((2 * k / a0 : ℕ) : ℝ) + 1 := by push_cast; rfl
        _ ≤ 2 * (k : ℝ) / (a0 : ℝ) + (k : ℝ) / (a0 : ℝ) := add_le_add hdiv_le hone_le
        _ = 3 * (k : ℝ) / (a0 : ℝ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      simp; positivity
  -- Combine `F 0` and `Finset.Icc 1 H` using `H ≤ N * a0 / p + 1`.
  have hH_le : (H : ℝ) ≤ (N : ℝ) * (a0 : ℝ) / (p : ℝ) + 1 := by
    have h1 : (H : ℝ) ≤ ((N * a0 + k : ℕ) : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpR]
      exact_mod_cast Nat.div_mul_le_self (N * a0 + k) p
    have hkp : (k : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hpR).mpr (by exact_mod_cast hk_hi)
    calc (H : ℝ)
        ≤ ((N * a0 + k : ℕ) : ℝ) / (p : ℝ) := h1
      _ = (N : ℝ) * (a0 : ℝ) / (p : ℝ) + (k : ℝ) / (p : ℝ) := by push_cast; ring
      _ ≤ (N : ℝ) * (a0 : ℝ) / (p : ℝ) + 1 := by linarith
  have hcard_union :
      (smallResidueSet N p a k).card ≤ (F 0).card + ∑ h ∈ Finset.Icc 1 H, (F h).card := by
    calc (smallResidueSet N p a k).card
        ≤ (F 0 ∪ (Finset.Icc 1 H).biUnion F).card := Finset.card_le_card hcover
      _ ≤ (F 0).card + ((Finset.Icc 1 H).biUnion F).card := Finset.card_union_le _ _
      _ ≤ (F 0).card + ∑ h ∈ Finset.Icc 1 H, (F h).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hcard_real :
      ((smallResidueSet N p a k).card : ℝ) ≤
        ((F 0).card : ℝ) + ∑ h ∈ Finset.Icc 1 H, ((F h).card : ℝ) := by
    exact_mod_cast hcard_union
  calc ((smallResidueSet N p a k).card : ℝ)
      ≤ ((F 0).card : ℝ) + ∑ h ∈ Finset.Icc 1 H, ((F h).card : ℝ) := hcard_real
    _ ≤ (k : ℝ) / (a0 : ℝ) + ∑ _h ∈ Finset.Icc 1 H, (3 * (k : ℝ) / (a0 : ℝ)) :=
        add_le_add hF0 (Finset.sum_le_sum fun h _ => hFh h)
    _ = (k : ℝ) / (a0 : ℝ) + (H : ℝ) * (3 * (k : ℝ) / (a0 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) / (a0 : ℝ) + ((N : ℝ) * (a0 : ℝ) / (p : ℝ) + 1) * (3 * (k : ℝ) / (a0 : ℝ)) := by
        gcongr
    _ = 3 * (N : ℝ) * (k : ℝ) / (p : ℝ) + 4 * (k : ℝ) / (a0 : ℝ) := by
        field_simp [hpR.ne', ha0R.ne']
        ring

/-- **Repaired Reciprocal Tail Sum (`[HHL20-LEM11-FIX]`):**
Applying `Claim 12` to `r'(y) = max ‖ay‖_p M` ensures every nonzero summand evaluates `|S_i|`
strictly at `i ≥ M ≥ ‖a‖_p`, bounding `∑_{y ∈ [N] \ S_M} 1 / ‖ay‖_p ≤ (3N/p + 4/‖a‖_p) H_p`. -/
theorem sum_inv_zpDist_outside_le {N p M : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) (hNp : N < p)
    {a : ZMod p} (ha : a ≠ 0) (hM_lo : zpDist p a ≤ M) (hM_hi : M ≤ p) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
      (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ))) ≤
      (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * harmonicSum p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : 0 < p := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have ha0_pos : 0 < zpDist p a := (zpDist_pos_iff a).mpr ha
  have ha0R : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ha0_pos
  have hM_pos : 1 ≤ M := le_trans ha0_pos hM_lo
  -- For every `y : Fin N`, `a * (y + 1) ≠ 0` in the field `ZMod p`.
  have hay_ne : ∀ y : Fin N, a * ((y.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro y h0
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rcases mul_eq_zero.mp h0 with ha0 | hy0
    · exact ha ha0
    · have hy_lt : y.val + 1 < p := lt_of_le_of_lt y.isLt hNp
      have hv := congrArg ZMod.val hy0
      rw [ZMod.val_natCast_of_lt hy_lt, ZMod.val_zero] at hv
      omega
  let r' : Fin N → ℕ := fun y => max (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))) M
  have hr'_bounds : ∀ y ∈ (Finset.univ : Finset (Fin N)), 1 ≤ r' y ∧ r' y ≤ p := by
    intro y _
    dsimp only [r']
    have h1 : zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ p := by
      have := two_mul_zpDist_le (a * ((y.val + 1 : ℕ) : ZMod p)); omega
    exact ⟨le_trans hM_pos (le_max_right _ _), max_le h1 hM_hi⟩
  -- Compare the sum outside `S_M` to `∑_{y ∈ [N]} 1 / r'(y)`.
  have hle_r' :
      (∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
        (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ))) ≤
      ∑ y : Fin N, (1 / (r' y : ℝ)) := by
    have hcongr :
        (∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
          (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ))) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
          (1 / (r' y : ℝ)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hgt := (Finset.mem_filter.mp hy).2
      dsimp only [r']
      rw [max_eq_left (le_of_lt hgt)]
    rw [hcongr]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
  -- Apply Claim 12 to `r'` on `Finset.univ : Finset (Fin N)`.
  have hc12 := hhl20_claim12_summation_by_parts (Finset.univ : Finset (Fin N)) r' p hp_pos
    hr'_bounds (fun i => 1 / (i : ℝ))
  have hterm_bound : ∀ i ∈ Finset.Icc 1 (p - 1),
      (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) *
        ((Finset.univ.filter fun y : Fin N => r' y ≤ i).card : ℝ) ≤
      (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * (1 / ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hip : i ≤ p - 1 := (Finset.mem_Icc.mp hi).2
    have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
    have hi1R : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hdiff_eq : 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) = 1 / ((i : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hiR.ne', show ((i : ℝ) + 1) ≠ 0 by positivity]; ring
    by_cases hlt : i < M
    · -- Key `[HHL20-LEM11-FIX]` step: for `i < M`, `r' y ≥ M > i`, so the filter is empty!
      have hemp : (Finset.univ.filter fun y : Fin N => r' y ≤ i) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, r']
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
    · -- For `i ≥ M ≥ ‖a‖_p`, `{y | r' y ≤ i} = S_i` and `card_smallResidueSet_le` applies cleanly!
      have hiM : M ≤ i := not_lt.mp hlt
      have hfilt_eq : (Finset.univ.filter fun y : Fin N => r' y ≤ i) = smallResidueSet N p a i := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, smallResidueSet, r', max_le_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, hiM⟩⟩
      rw [hfilt_eq, hdiff_eq]
      have hSk := card_smallResidueSet_le (N := N) (p := p) ha (le_trans hM_lo hiM) (by omega)
      calc (1 / ((i : ℝ) * ((i + 1 : ℕ) : ℝ))) * ((smallResidueSet N p a i).card : ℝ)
          ≤ (1 / ((i : ℝ) * ((i + 1 : ℕ) : ℝ))) *
              (3 * (N : ℝ) * (i : ℝ) / (p : ℝ) + 4 * (i : ℝ) / (zpDist p a : ℝ)) :=
            mul_le_mul_of_nonneg_left hSk (by positivity)
        _ = (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * (1 / ((i + 1 : ℕ) : ℝ)) := by
            field_simp [hiR.ne', hi1R.ne', hpR.ne', ha0R.ne']
  have hsum_harm : (∑ i ∈ Finset.Icc 1 (p - 1), (1 / ((i + 1 : ℕ) : ℝ))) = harmonicSum p - 1 := by
    have hbij : (∑ i ∈ Finset.Icc 1 (p - 1), (1 / ((i + 1 : ℕ) : ℝ))) =
        ∑ j ∈ Finset.Icc 2 p, (1 / (j : ℝ)) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i₁ _ i₂ _ heq; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; rfl
    rw [hbij]
    dsimp only [harmonicSum]
    have hsplit : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    norm_num
  have hN_card : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
  calc (∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
        (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)))
      ≤ ∑ y : Fin N, (1 / (r' y : ℝ)) := hle_r'
    _ = (N : ℝ) * (1 / (p : ℝ)) +
          ∑ i ∈ Finset.Icc 1 (p - 1),
            (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) *
              ((Finset.univ.filter fun y : Fin N => r' y ≤ i).card : ℝ) := by
        rw [hc12, hN_card]
    _ ≤ (N : ℝ) * (1 / (p : ℝ)) +
          ∑ i ∈ Finset.Icc 1 (p - 1),
            (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * (1 / ((i + 1 : ℕ) : ℝ)) :=
        add_le_add (le_refl _) (Finset.sum_le_sum hterm_bound)
    _ = (N : ℝ) / (p : ℝ) + (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * (harmonicSum p - 1) := by
        rw [← Finset.mul_sum, hsum_harm]; ring
    _ ≤ (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * 1 +
          (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * (harmonicSum p - 1) := by
        have h1 : (N : ℝ) / (p : ℝ) ≤ 3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ) := by
          have h2 : (0 : ℝ) ≤ 2 * ((N : ℝ) / (p : ℝ)) + 4 / (zpDist p a : ℝ) := by positivity
          rw [mul_div_assoc]
          linarith
        linarith
    _ = (3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * harmonicSum p := by ring

/-- Helper: splitting the 1D exponential sum `N + 2 ∑_{y=1}^N ‖∑_{x=1}^N ep(a x y)‖` at cutoff `M`. -/
private theorem oneD_exp_sum_split {N p M : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) (hNp : N < p)
    {a : ZMod p} (ha : a ≠ 0) (hM_lo : zpDist p a ≤ M) (hM_hi : M ≤ p) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (N : ℝ) + 2 * ∑ y : Fin N,
        ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ ≤
      (N : ℝ) + 2 * (N : ℝ) * (3 * (N : ℝ) * (M : ℝ) / (p : ℝ) + 4 * (M : ℝ) / (zpDist p a : ℝ)) +
        (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : 0 < p := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hay_ne : ∀ y : Fin N, a * ((y.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro y h0
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rcases mul_eq_zero.mp h0 with ha0 | hy0
    · exact ha ha0
    · have hy_lt : y.val + 1 < p := lt_of_le_of_lt y.isLt hNp
      have hv := congrArg ZMod.val hy0
      rw [ZMod.val_natCast_of_lt hy_lt, ZMod.val_zero] at hv
      omega
  have hrew : ∀ y : Fin N,
      ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ =
      ‖∑ x : Fin N, ep p (((x.val + 1 : ℕ) : ZMod p) * (a * ((y.val + 1 : ℕ) : ZMod p)))‖ := by
    intro y
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; push_cast; ring
  simp_rw [hrew]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun y : Fin N => zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ M)
    (fun y : Fin N => ‖∑ x : Fin N, ep p (((x.val + 1 : ℕ) : ZMod p) * (a * ((y.val + 1 : ℕ) : ZMod p)))‖)
  rw [← hsplit]
  have hpart1 :
      (∑ y ∈ smallResidueSet N p a M,
        ‖∑ x : Fin N, ep p (((x.val + 1 : ℕ) : ZMod p) * (a * ((y.val + 1 : ℕ) : ZMod p)))‖) ≤
      (N : ℝ) * (3 * (N : ℝ) * (M : ℝ) / (p : ℝ) + 4 * (M : ℝ) / (zpDist p a : ℝ)) := by
    calc (∑ y ∈ smallResidueSet N p a M,
            ‖∑ x : Fin N, ep p (((x.val + 1 : ℕ) : ZMod p) * (a * ((y.val + 1 : ℕ) : ZMod p)))‖)
        ≤ ∑ _y ∈ smallResidueSet N p a M, (N : ℝ) :=
          Finset.sum_le_sum fun y _ => (norm_geom_sum_ep_bounds N (hay_ne y)).1
      _ = ((smallResidueSet N p a M).card : ℝ) * (N : ℝ) := by simp [Finset.sum_const]
      _ ≤ (3 * (N : ℝ) * (M : ℝ) / (p : ℝ) + 4 * (M : ℝ) / (zpDist p a : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (card_smallResidueSet_le ha hM_lo hM_hi) (by positivity)
      _ = (N : ℝ) * (3 * (N : ℝ) * (M : ℝ) / (p : ℝ) + 4 * (M : ℝ) / (zpDist p a : ℝ)) := by ring
  have hpart2 :
      (∑ y ∈ Finset.univ.filter (fun y : Fin N => ¬ zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ M),
        ‖∑ x : Fin N, ep p (((x.val + 1 : ℕ) : ZMod p) * (a * ((y.val + 1 : ℕ) : ZMod p)))‖) ≤
      ((p : ℝ) / 2) * ((3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * harmonicSum p) := by
    have hfilt : (Finset.univ.filter fun y : Fin N => ¬ zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ M) =
        Finset.univ.filter fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) := by
      ext y; simp [not_le]
    rw [hfilt]
    calc (∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
            ‖∑ x : Fin N, ep p (((x.val + 1 : ℕ) : ZMod p) * (a * ((y.val + 1 : ℕ) : ZMod p)))‖)
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
            (p : ℝ) / (2 * (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) :=
          Finset.sum_le_sum fun y _ => (norm_geom_sum_ep_bounds N (hay_ne y)).2
      _ = ((p : ℝ) / 2) *
            ∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
              (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ((p : ℝ) / 2) * ((3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * harmonicSum p) :=
          mul_le_mul_of_nonneg_left (sum_inv_zpDist_outside_le hp hN hNp ha hM_lo hM_hi) (by positivity)
  have hmul2 :
      2 * (((p : ℝ) / 2) * ((3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * harmonicSum p)) =
      (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p := by
    field_simp [hpR.ne']
  change (N : ℝ) + 2 * ((∑ y ∈ smallResidueSet N p a M, _) + _) ≤ _
  linarith

/-- **Repaired `HHL '20` Lemma 11 (General Prime `p ≥ N²` Geometric-Sum Form):**
For any prime `p ≥ N²`, `N ≥ 2`, and `a ≠ 0`,
`N + 2 ∑_{y=1}^N ‖∑_{x=1}^N ep(a x y)‖ ≤ 22 * max(‖a‖_p, p / ‖a‖_p) * H_p`. -/
theorem hhl20_lemma11_geom_bound_general {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hpN2 : N ^ 2 ≤ p) {a : ZMod p} (ha : a ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (N : ℝ) + 2 * ∑ y : Fin N,
        ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ ≤
      22 * max (zpDist p a : ℝ) ((p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha0_pos : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff a).mpr ha)
  have hN2p : (N : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hpN2
  have hH1 : 1 ≤ harmonicSum p := one_le_harmonicSum hp.one_le
  set K : ℝ := max (zpDist p a : ℝ) ((p : ℝ) / (zpDist p a : ℝ))
  have hKa : (zpDist p a : ℝ) ≤ K := le_max_left _ _
  have hKpa : (p : ℝ) / (zpDist p a : ℝ) ≤ K := le_max_right _ _
  by_cases hcase : N ≤ zpDist p a
  · -- Case 1: `‖a‖_p ≥ N`, cutoff `M = ‖a‖_p`.
    have hM_hi : zpDist p a ≤ p := by have := two_mul_zpDist_le a; omega
    have hsp := oneD_exp_sum_split hp (by omega) hNp ha (le_refl _) hM_hi
    have hNR : (N : ℝ) ≤ (zpDist p a : ℝ) := by exact_mod_cast hcase
    have h1 : (N : ℝ) ^ 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hN2p
    have hterm1 : 2 * (N : ℝ) * (3 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) +
        4 * (zpDist p a : ℝ) / (zpDist p a : ℝ)) ≤ 14 * (zpDist p a : ℝ) := by
      have hdiv : 4 * (zpDist p a : ℝ) / (zpDist p a : ℝ) = 4 := by field_simp [ha0_pos.ne']
      rw [hdiv]
      have heq : 2 * (N : ℝ) * (3 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) + 4) =
          6 * ((N : ℝ) ^ 2 / (p : ℝ)) * (zpDist p a : ℝ) + 8 * (N : ℝ) := by ring
      rw [heq]; nlinarith
    have hleft : (N : ℝ) + 14 * (zpDist p a : ℝ) ≤ 15 * K * harmonicSum p := by
      have : (N : ℝ) + 14 * (zpDist p a : ℝ) ≤ 15 * K := by linarith
      nlinarith
    have hright : (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p ≤
        7 * K * harmonicSum p := by
      have h34 : 3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ) ≤ 7 * K := by
        rw [mul_div_assoc]; linarith
      nlinarith
    linarith
  · -- Case 2: `‖a‖_p < N`, cutoff `M = N`.
    have ha_lt : zpDist p a < N := not_le.mp hcase
    have hsp := oneD_exp_sum_split hp (by omega) hNp ha (le_of_lt ha_lt) (le_of_lt hNp)
    have hNR_lt : (zpDist p a : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt ha_lt
    have hN_le_pa : (N : ℝ) ≤ (p : ℝ) / (zpDist p a : ℝ) := by
      rw [le_div_iff₀ ha0_pos]; nlinarith
    have hN2a_le_pa : (N : ℝ) ^ 2 / (zpDist p a : ℝ) ≤ (p : ℝ) / (zpDist p a : ℝ) :=
      div_le_div_of_nonneg_right hN2p ha0_pos.le
    have hN3p_le : (N : ℝ) ^ 3 / (p : ℝ) ≤ (p : ℝ) / (zpDist p a : ℝ) := by
      have h1 : (N : ℝ) ^ 3 / (p : ℝ) = ((N : ℝ) ^ 2 / (p : ℝ)) * (N : ℝ) := by ring
      have h2 : (N : ℝ) ^ 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hN2p
      rw [h1]; nlinarith
    have hterm1 : 2 * (N : ℝ) * (3 * (N : ℝ) * (N : ℝ) / (p : ℝ) +
        4 * (N : ℝ) / (zpDist p a : ℝ)) ≤ 14 * ((p : ℝ) / (zpDist p a : ℝ)) := by
      have heq : 2 * (N : ℝ) * (3 * (N : ℝ) * (N : ℝ) / (p : ℝ) +
          4 * (N : ℝ) / (zpDist p a : ℝ)) =
          6 * ((N : ℝ) ^ 3 / (p : ℝ)) + 8 * ((N : ℝ) ^ 2 / (zpDist p a : ℝ)) := by ring
      rw [heq]; linarith
    have hleft : (N : ℝ) + 14 * ((p : ℝ) / (zpDist p a : ℝ)) ≤ 15 * K * harmonicSum p := by
      have : (N : ℝ) + 14 * ((p : ℝ) / (zpDist p a : ℝ)) ≤ 15 * K := by linarith
      nlinarith
    have hright : (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p ≤
        7 * K * harmonicSum p := by
      have h34 : 3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ) ≤ 7 * K := by
        rw [mul_div_assoc]; linarith
      nlinarith
    linarith

/-- **Tightened Repaired `HHL '20` Lemma 11 (`6N² + 1 ≤ p ≤ 12N²`):**
Yields `≤ 61 ‖a‖_p H_p` for `‖a‖_p ≥ N` and `≤ 7 (p / ‖a‖_p) H_p` for `‖a‖_p < N`. -/
theorem hhl20_lemma11_geom_bound_tight {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hp_lo : 6 * N ^ 2 + 1 ≤ p) (hp_hi : p ≤ 12 * N ^ 2) {a : ZMod p} (ha : a ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (N ≤ zpDist p a →
      (N : ℝ) + 2 * ∑ y : Fin N,
          ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ ≤
        61 * (zpDist p a : ℝ) * harmonicSum p) ∧
    (zpDist p a < N →
      (N : ℝ) + 2 * ∑ y : Fin N,
          ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ ≤
        7 * ((p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha0_pos : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff a).mpr ha)
  have h6N2 : 6 * (N : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast (show 6 * N ^ 2 ≤ p by omega)
  have hp12 : (p : ℝ) ≤ 12 * (N : ℝ) ^ 2 := by exact_mod_cast hp_hi
  have hH1 : 1 ≤ harmonicSum p := one_le_harmonicSum hp.one_le
  constructor
  · intro hge
    have hM_hi : zpDist p a ≤ p := by have := two_mul_zpDist_le a; omega
    have hsp := oneD_exp_sum_split hp (by omega) hNp ha (le_refl _) hM_hi
    have hNR : (N : ℝ) ≤ (zpDist p a : ℝ) := by exact_mod_cast hge
    have hpa : (p : ℝ) / (zpDist p a : ℝ) ≤ 12 * (zpDist p a : ℝ) := by
      rw [div_le_iff₀ ha0_pos]; nlinarith
    have h6p : 6 * (N : ℝ) ^ 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr h6N2
    have hterm1 : 2 * (N : ℝ) * (3 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) +
        4 * (zpDist p a : ℝ) / (zpDist p a : ℝ)) ≤ 9 * (zpDist p a : ℝ) := by
      have hdiv : 4 * (zpDist p a : ℝ) / (zpDist p a : ℝ) = 4 := by field_simp [ha0_pos.ne']
      rw [hdiv]
      have h1 : 2 * (N : ℝ) * (3 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) + 4) =
          (6 * (N : ℝ) ^ 2 / (p : ℝ)) * (zpDist p a : ℝ) + 8 * (N : ℝ) := by ring
      rw [h1]; nlinarith
    have h34 : 3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ) ≤ 51 * (zpDist p a : ℝ) := by
      rw [mul_div_assoc]; linarith
    nlinarith
  · intro hlt
    have hsp := oneD_exp_sum_split hp (by omega) hNp ha (le_of_lt hlt) (le_of_lt hNp)
    have hNR_lt : (zpDist p a : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hlt
    have hN_le : (N : ℝ) ≤ (1 / 6 : ℝ) * ((p : ℝ) / (zpDist p a : ℝ)) := by
      rw [show (1 / 6 : ℝ) * ((p : ℝ) / (zpDist p a : ℝ)) = (p : ℝ) / (6 * (zpDist p a : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith
    have h6p : 6 * (N : ℝ) ^ 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr h6N2
    have hN2a : (N : ℝ) ^ 2 / (zpDist p a : ℝ) ≤ (1 / 6 : ℝ) * ((p : ℝ) / (zpDist p a : ℝ)) := by
      rw [show (1 / 6 : ℝ) * ((p : ℝ) / (zpDist p a : ℝ)) = (p : ℝ) / (6 * (zpDist p a : ℝ)) by ring,
        div_le_div_iff₀ ha0_pos (by positivity)]
      nlinarith
    have hterm1 : 2 * (N : ℝ) * (3 * (N : ℝ) * (N : ℝ) / (p : ℝ) +
        4 * (N : ℝ) / (zpDist p a : ℝ)) ≤ (3 / 2 : ℝ) * ((p : ℝ) / (zpDist p a : ℝ)) := by
      have h1 : 2 * (N : ℝ) * (3 * (N : ℝ) * (N : ℝ) / (p : ℝ) +
          4 * (N : ℝ) / (zpDist p a : ℝ)) =
          (6 * (N : ℝ) ^ 2 / (p : ℝ)) * (N : ℝ) + 8 * ((N : ℝ) ^ 2 / (zpDist p a : ℝ)) := by ring
      rw [h1]; nlinarith
    have h34 : 3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ) ≤
        (9 / 2 : ℝ) * ((p : ℝ) / (zpDist p a : ℝ)) := by
      rw [mul_div_assoc]; linarith
    have hpos_pa : 0 ≤ (p : ℝ) / (zpDist p a : ℝ) := by positivity
    nlinarith

/-- **Repaired `HHL '20` Lemma 11 (Original `‖Nay‖_p / ‖ay‖_p` Ratio Statement):**
For any prime `p ≥ N²`, `N ≥ 2`, and `a ≠ 0`,
`∑_{y ∈ [N]} ‖Nay‖_p / ‖ay‖_p ≤ 14 * max(‖a‖_p + p / N, p / ‖a‖_p) * H_p`. -/
theorem hhl20_lemma11_zp_ratio_sum {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hpN2 : N ^ 2 ≤ p) {a : ZMod p} (ha : a ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∑ y : Fin N,
      (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
        (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) ≤
      14 * max ((zpDist p a : ℝ) + (p : ℝ) / (N : ℝ)) ((p : ℝ) / (zpDist p a : ℝ)) *
        harmonicSum p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha0_pos : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff a).mpr ha)
  have hN2p : (N : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hpN2
  have hH1 : 1 ≤ harmonicSum p := one_le_harmonicSum hp.one_le
  have hay_ne : ∀ y : Fin N, a * ((y.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro y h0
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rcases mul_eq_zero.mp h0 with ha0 | hy0
    · exact ha ha0
    · have hy_lt : y.val + 1 < p := lt_of_le_of_lt y.isLt hNp
      have hv := congrArg ZMod.val hy0
      rw [ZMod.val_natCast_of_lt hy_lt, ZMod.val_zero] at hv
      omega
  have hratio_le_N : ∀ y : Fin N,
      (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
        (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) ≤ (N : ℝ) := by
    intro y
    have hd_pos : (0 : ℝ) < (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) :=
      Nat.cast_pos.mpr ((zpDist_pos_iff _).mpr (hay_ne y))
    rw [div_le_iff₀ hd_pos, mul_assoc]
    exact_mod_cast zpDist_nat_mul_le N (a * ((y.val + 1 : ℕ) : ZMod p))
  have hratio_le_p : ∀ y : Fin N,
      (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
        (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) ≤
        (p : ℝ) * (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) := by
    intro y
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h2 := two_mul_zpDist_le ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p))
    exact_mod_cast (show zpDist p _ ≤ p by omega)
  have hsplit_M : ∀ M : ℕ, zpDist p a ≤ M → M ≤ p →
      (∑ y : Fin N,
        (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
          (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) ≤
      (N : ℝ) * (3 * (N : ℝ) * (M : ℝ) / (p : ℝ) + 4 * (M : ℝ) / (zpDist p a : ℝ)) +
        (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p := by
    intro M hMlo hMhi
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun y : Fin N => zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ M)
      (fun y : Fin N =>
        (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
          (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ))
    rw [← hsp]
    have h1 : (∑ y ∈ smallResidueSet N p a M,
        (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
          (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) ≤
        (N : ℝ) * (3 * (N : ℝ) * (M : ℝ) / (p : ℝ) + 4 * (M : ℝ) / (zpDist p a : ℝ)) := by
      calc _ ≤ ∑ _y ∈ smallResidueSet N p a M, (N : ℝ) := Finset.sum_le_sum fun y _ => hratio_le_N y
        _ = ((smallResidueSet N p a M).card : ℝ) * (N : ℝ) := by simp [Finset.sum_const]
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (card_smallResidueSet_le (N := N) ha hMlo hMhi)
            (Nat.cast_nonneg N)
          linarith
    have h2 : (∑ y ∈ Finset.univ.filter (fun y : Fin N =>
            ¬ zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ M),
        (zpDist p ((N : ZMod p) * a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ) /
          (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) ≤
        (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p := by
      have hfilt : (Finset.univ.filter fun y : Fin N =>
            ¬ zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) ≤ M) =
          Finset.univ.filter fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) := by
        ext y; simp [not_le]
      rw [hfilt]
      calc _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
              (p : ℝ) * (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) :=
            Finset.sum_le_sum fun y _ => hratio_le_p y
        _ = (p : ℝ) * ∑ y ∈ Finset.univ.filter (fun y : Fin N => M < zpDist p (a * ((y.val + 1 : ℕ) : ZMod p))),
              (1 / (zpDist p (a * ((y.val + 1 : ℕ) : ZMod p)) : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (p : ℝ) * ((3 * (N : ℝ) / (p : ℝ) + 4 / (zpDist p a : ℝ)) * harmonicSum p) :=
            mul_le_mul_of_nonneg_left (sum_inv_zpDist_outside_le hp (by omega) hNp ha hMlo hMhi) hp_pos.le
        _ = (3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p := by
            field_simp [hp_pos.ne']
    exact add_le_add h1 h2
  set K : ℝ := max ((zpDist p a : ℝ) + (p : ℝ) / (N : ℝ)) ((p : ℝ) / (zpDist p a : ℝ))
  have hK1 : (zpDist p a : ℝ) + (p : ℝ) / (N : ℝ) ≤ K := le_max_left _ _
  have hK2 : (p : ℝ) / (zpDist p a : ℝ) ≤ K := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hcase : N ≤ zpDist p a
  · have hM_hi : zpDist p a ≤ p := by have := two_mul_zpDist_le a; omega
    have hsp := hsplit_M (zpDist p a) (le_refl _) hM_hi
    have hNR : (N : ℝ) ≤ (zpDist p a : ℝ) := by exact_mod_cast hcase
    have hN2 : (N : ℝ) ^ 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hN2p
    have hpa : (p : ℝ) / (zpDist p a : ℝ) ≤ (p : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_left hp_pos.le hN_pos hNR
    have h1 : (N : ℝ) * (3 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) +
        4 * (zpDist p a : ℝ) / (zpDist p a : ℝ)) ≤ 7 * (zpDist p a : ℝ) := by
      have hdiv : 4 * (zpDist p a : ℝ) / (zpDist p a : ℝ) = 4 := by field_simp [ha0_pos.ne']
      rw [hdiv]
      have heq : (N : ℝ) * (3 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) + 4) =
          3 * ((N : ℝ) ^ 2 / (p : ℝ)) * (zpDist p a : ℝ) + 4 * (N : ℝ) := by ring
      rw [heq]; nlinarith
    have hK_nn : 0 ≤ K := le_trans (by positivity) hK2
    have h2 : 3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ) ≤ 7 * K := by
      rw [mul_div_assoc]; linarith
    have ha_le_K : (zpDist p a : ℝ) ≤ K := by
      have : (0 : ℝ) ≤ (p : ℝ) / (N : ℝ) := by positivity
      linarith
    nlinarith
  · have ha_lt : zpDist p a < N := not_le.mp hcase
    have hsp := hsplit_M N (le_of_lt ha_lt) (le_of_lt hNp)
    have hNR_lt : (zpDist p a : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt ha_lt
    have hN_le : (N : ℝ) ≤ (p : ℝ) / (zpDist p a : ℝ) := by rw [le_div_iff₀ ha0_pos]; nlinarith
    have hN2a : (N : ℝ) ^ 2 / (zpDist p a : ℝ) ≤ (p : ℝ) / (zpDist p a : ℝ) :=
      div_le_div_of_nonneg_right hN2p ha0_pos.le
    have hN3p : (N : ℝ) ^ 3 / (p : ℝ) ≤ (p : ℝ) / (zpDist p a : ℝ) := by
      have h1 : (N : ℝ) ^ 3 / (p : ℝ) = ((N : ℝ) ^ 2 / (p : ℝ)) * (N : ℝ) := by ring
      have h2 : (N : ℝ) ^ 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hN2p
      rw [h1]; nlinarith
    have h1 : (N : ℝ) * (3 * (N : ℝ) * (N : ℝ) / (p : ℝ) +
        4 * (N : ℝ) / (zpDist p a : ℝ)) ≤ 7 * ((p : ℝ) / (zpDist p a : ℝ)) := by
      have heq : (N : ℝ) * (3 * (N : ℝ) * (N : ℝ) / (p : ℝ) +
          4 * (N : ℝ) / (zpDist p a : ℝ)) =
          3 * ((N : ℝ) ^ 3 / (p : ℝ)) + 4 * ((N : ℝ) ^ 2 / (zpDist p a : ℝ)) := by ring
      rw [heq]; linarith
    have h2 : 3 * (N : ℝ) + 4 * (p : ℝ) / (zpDist p a : ℝ) ≤ 7 * K := by
      rw [mul_div_assoc]; linarith
    have hK_nn : 0 ≤ K := le_trans (by positivity) hK2
    nlinarith

/-! ## Section 4: Product-Set Uniformity (`Lemma 13`, `Lemma 10`) & Translation Invariance (`Lemma 8`) -/

/-- Helper: 1D symmetric difference sum equals `N + 2 ∑_{y=1}^N ‖∑_{x=1}^N ep(a x y)‖`. -/
private theorem sum_Icc_neg_pos_exp {N p : ℕ} [NeZero p] (a : ZMod p) :
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖∑ x : Fin N, ep p (a * (((hhlPos x) * d : ℤ) : ZMod p))‖) =
      (N : ℝ) + 2 * ∑ y : Fin N,
        ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let Spos : Finset ℤ := Finset.Icc 1 (N : ℤ)
  let Sneg : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
  have hpart : Finset.Icc (-(N : ℤ)) (N : ℤ) = insert 0 (Spos ∪ Sneg) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Spos, Sneg]; omega
  have h0_nmem : (0 : ℤ) ∉ Spos ∪ Sneg := by
    simp only [Finset.mem_union, Finset.mem_Icc, Spos, Sneg]; omega
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Icc, Spos, Sneg] at h1 h2; omega
  rw [hpart, Finset.sum_insert h0_nmem, Finset.sum_union hdisj]
  have hzero : ‖∑ x : Fin N, ep p (a * (((hhlPos x) * (0 : ℤ) : ℤ) : ZMod p))‖ = (N : ℝ) := by
    simp [ep_zero]
  have hpos_eq :
      (∑ d ∈ Spos, ‖∑ x : Fin N, ep p (a * (((hhlPos x) * d : ℤ) : ZMod p))‖) =
      ∑ y : Fin N, ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ := by
    refine Finset.sum_bij (fun d hd => ⟨(d - 1).toNat, by
        have h := Finset.mem_Icc.mp hd; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Finset.mem_Icc.mp hd₁
      have h2 := Finset.mem_Icc.mp hd₂
      have hv := congrArg Fin.val heq
      dsimp only at hv; omega
    · intro y _
      refine ⟨(y.val + 1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
      dsimp only; omega
    · intro d hd
      have h := Finset.mem_Icc.mp hd
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 2
      dsimp only [hhlPos]
      have hd_eq : (((d - 1).toNat + 1 : ℕ) : ℤ) = d := by omega
      have hd_mod : (((d - 1).toNat : ZMod p) + 1) = (d : ZMod p) := by
        have h1 : ((((d - 1).toNat + 1 : ℕ) : ℤ) : ZMod p) = (d : ZMod p) := by rw [hd_eq]
        simpa [Nat.cast_add, Nat.cast_one] using h1
      push_cast; rw [hd_mod]
  have hneg_eq :
      (∑ d ∈ Sneg, ‖∑ x : Fin N, ep p (a * (((hhlPos x) * d : ℤ) : ZMod p))‖) =
      ∑ d ∈ Spos, ‖∑ x : Fin N, ep p (a * (((hhlPos x) * d : ℤ) : ZMod p))‖ := by
    refine Finset.sum_bij (fun d _ => -d) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc, Spos, Sneg] at hd ⊢; omega
    · intro d₁ _ d₂ _ heq; omega
    · intro d hd; exact ⟨-d, by simp only [Finset.mem_Icc, Spos, Sneg] at hd ⊢; omega, neg_neg d⟩
    · intro d _
      have hstar : (∑ x : Fin N, ep p (a * (((hhlPos x) * (-d) : ℤ) : ZMod p))) =
          star (∑ x : Fin N, ep p (a * (((hhlPos x) * d : ℤ) : ZMod p))) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_ep]
        congr 1; push_cast; ring
      rw [hstar, norm_star]
  rw [hzero, hneg_eq, hpos_eq]
  ring

/-- Core `d`-dimensional product-set exponential sum reduction: for any `B ⊆ [N]^d` (nonempty),
`E_{x ∈ [N]^d} |E_{y ∈ B} ep(a ⟨x, y⟩)|² ≤ (1 / (|B| N^d)) · (N + 2 ∑_{y=1}^N ‖∑_{x=1}^N ep(a x y)‖)^d`. -/
private theorem product_set_exp_sum_reduction {d N p : ℕ} [NeZero p] (hN : 1 ≤ N)
    (B : Finset (Fin d → Fin N)) (hB : B.Nonempty) (a : ZMod p) :
    (1 / (N : ℝ) ^ d) *
        ∑ x : (Fin d → Fin N),
          ‖(1 / (B.card : ℂ)) *
            ∑ y ∈ B, ep p (a * ((∑ i : Fin d, hhlPos (x i) * hhlPos (y i) : ℤ) : ZMod p))‖ ^ 2 ≤
      ((N : ℝ) + 2 * ∑ y : Fin N,
          ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖) ^ d /
        ((B.card : ℝ) * (N : ℝ) ^ d) := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Expand `‖(1 / |B|) ∑_{y ∈ B} ep(a ⟨x, y⟩)‖²` as a double sum over `y', y'' ∈ B`.
  have hsq_re : ∀ x : (Fin d → Fin N),
      ‖(1 / (B.card : ℂ)) *
        ∑ y ∈ B, ep p (a * ((∑ i : Fin d, hhlPos (x i) * hhlPos (y i) : ℤ) : ZMod p))‖ ^ 2 =
      (1 / (B.card : ℝ) ^ 2) *
        (∑ y1 ∈ B, ∑ y2 ∈ B,
          ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))).re := by
    intro x
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]
    congr 1
    set z : ℂ := ∑ y ∈ B, ep p (a * ((∑ i : Fin d, hhlPos (x i) * hhlPos (y i) : ℤ) : ZMod p))
    have hmul : (z * star z).re = ‖z‖ ^ 2 := by
      change (z * starRingEnd ℂ z).re = ‖z‖ ^ 2
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← hmul]
    congr 1
    dsimp only [z]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    rw [star_ep, ← ep_add]
    congr 1
    have hsub :
        (∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i))) =
        (∑ i : Fin d, hhlPos (x i) * hhlPos (y1 i)) -
          (∑ i : Fin d, hhlPos (x i) * hhlPos (y2 i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsub]
    push_cast; ring
  simp_rw [hsq_re, ← Finset.mul_sum]
  rw [← Complex.re_sum]
  -- Swap `∑ x` inside `∑ y1 ∈ B, ∑ y2 ∈ B` and take norms.
  have hswap :
      (∑ x : (Fin d → Fin N), ∑ y1 ∈ B, ∑ y2 ∈ B,
        ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))) =
      ∑ y1 ∈ B, ∑ y2 ∈ B, ∑ x : (Fin d → Fin N),
        ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y1 _ => Finset.sum_comm
  rw [hswap]
  let Box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let G : (Fin d → ℤ) → ℝ := fun v =>
    ‖∑ x : (Fin d → Fin N), ep p (a * ((∑ i : Fin d, hhlPos (x i) * v i : ℤ) : ZMod p))‖
  have hre_le :
      (∑ y1 ∈ B, ∑ y2 ∈ B, ∑ x : (Fin d → Fin N),
        ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))).re ≤
      (B.card : ℝ) * ∑ v ∈ Box, G v := by
    calc (∑ y1 ∈ B, ∑ y2 ∈ B, ∑ x : (Fin d → Fin N),
            ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))).re
        ≤ ‖∑ y1 ∈ B, ∑ y2 ∈ B, ∑ x : (Fin d → Fin N),
            ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ y1 ∈ B, ‖∑ y2 ∈ B, ∑ x : (Fin d → Fin N),
            ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ y1 ∈ B, ∑ y2 ∈ B, G (fun i => hhlPos (y1 i) - hhlPos (y2 i)) :=
          Finset.sum_le_sum fun y1 _ => norm_sum_le _ _
      _ ≤ ∑ _y1 ∈ B, ∑ v ∈ Box, G v := by
          refine Finset.sum_le_sum fun y1 _ => ?_
          let φ : (Fin d → Fin N) → (Fin d → ℤ) := fun y2 i => hhlPos (y1 i) - hhlPos (y2 i)
          have hinj : Set.InjOn φ B := by
            intro u _ w _ heq
            funext i
            have hi := congrFun heq i
            dsimp only [φ, hhlPos] at hi
            exact Fin.ext (by omega)
          have hsub : B.image φ ⊆ Box := by
            intro v hv
            obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp hv
            refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
            have h1 := hhlPos_bounds (y1 i)
            have h2 := hhlPos_bounds (y2 i)
            dsimp only [φ]
            constructor <;> linarith
          calc (∑ y2 ∈ B, G (φ y2))
              = ∑ v ∈ B.image φ, G v := (Finset.sum_image (fun u hu w hw heq => hinj hu hw heq)).symm
            _ ≤ ∑ v ∈ Box, G v := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ = (B.card : ℝ) * ∑ v ∈ Box, G v := by simp [Finset.sum_const]
  -- Factor `G v = ∏_{i : Fin d} ‖∑_{x : Fin N} ep(a * x * v i)‖` and sum over `Box`.
  have hG_prod : ∀ v : Fin d → ℤ,
      G v = ∏ i : Fin d, ‖∑ x : Fin N, ep p (a * ((hhlPos x * v i : ℤ) : ZMod p))‖ := by
    intro v
    dsimp only [G]
    rw [← norm_prod]
    congr 1
    have hpt : ∀ x : (Fin d → Fin N),
        ep p (a * ((∑ i : Fin d, hhlPos (x i) * v i : ℤ) : ZMod p)) =
        ∏ i : Fin d, ep p (a * ((hhlPos (x i) * v i : ℤ) : ZMod p)) := by
      intro x
      have harg : a * ((∑ i : Fin d, hhlPos (x i) * v i : ℤ) : ZMod p) =
          ∑ i : Fin d, a * ((hhlPos (x i) * v i : ℤ) : ZMod p) := by
        rw [Int.cast_sum, Finset.mul_sum]
      rw [harg]
      have hprod : ∀ (S : Finset (Fin d)) (f : Fin d → ZMod p),
          ep p (∑ i ∈ S, f i) = ∏ i ∈ S, ep p (f i) := by
        classical
        intro S f
        induction S using Finset.induction_on with
        | empty => simp [ep_zero]
        | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, ep_add, ih]
      exact hprod Finset.univ _
    simp_rw [hpt]
    exact (Fintype.prod_sum fun (i : Fin d) (xi : Fin N) =>
      ep p (a * ((hhlPos xi * v i : ℤ) : ZMod p))).symm
  have hsum_Box :
      (∑ v ∈ Box, G v) =
      ((N : ℝ) + 2 * ∑ y : Fin N,
        ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖) ^ d := by
    simp_rw [hG_prod]
    have hbox_prod :
        (∑ v ∈ Box, ∏ i : Fin d, ‖∑ x : Fin N, ep p (a * ((hhlPos x * v i : ℤ) : ZMod p))‖) =
        ∏ _i : Fin d, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ‖∑ x : Fin N, ep p (a * ((hhlPos x * m : ℤ) : ZMod p))‖ :=
      (Finset.prod_univ_sum (t := fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))
        (f := fun (_ : Fin d) (m : ℤ) =>
          ‖∑ x : Fin N, ep p (a * ((hhlPos x * m : ℤ) : ZMod p))‖)).symm
    rw [hbox_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_Icc_neg_pos_exp]
  calc (1 / (N : ℝ) ^ d) * ((1 / (B.card : ℝ) ^ 2) *
          (∑ y1 ∈ B, ∑ y2 ∈ B, ∑ x : (Fin d → Fin N),
            ep p (a * ((∑ i : Fin d, hhlPos (x i) * (hhlPos (y1 i) - hhlPos (y2 i)) : ℤ) : ZMod p))).re)
      ≤ (1 / (N : ℝ) ^ d) * ((1 / (B.card : ℝ) ^ 2) * ((B.card : ℝ) * ∑ v ∈ Box, G v)) := by
        gcongr
    _ = (∑ v ∈ Box, G v) / ((B.card : ℝ) * (N : ℝ) ^ d) := by
        field_simp [hB_pos.ne', hN_pos.ne']
    _ = ((N : ℝ) + 2 * ∑ y : Fin N,
          ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖) ^ d /
          ((B.card : ℝ) * (N : ℝ) ^ d) := by
        rw [hsum_Box]

/-- **HHL '20 Lemma 13 (`hhl20_lemma13_product_set_uniformity`):**
For any dimension `d ≥ 1`, `N ≥ 2`, prime `p ≥ N²`, nonempty `B ⊆ [N]^d`, and `a ≠ 0`,
`E_{x ∼ [N]^d} |E_{y ∼ B} ep(a ⟨x, y⟩)|² ≤ (22 · max(‖a‖_p, p / ‖a‖_p) · H_p)^d / (|B| N^d)`. -/
theorem hhl20_lemma13_product_set_uniformity {d N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hpN2 : N ^ 2 ≤ p) (B : Finset (Fin d → Fin N)) (hB : B.Nonempty) {a : ZMod p} (ha : a ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (1 / (N : ℝ) ^ d) *
        ∑ x : (Fin d → Fin N),
          ‖(1 / (B.card : ℂ)) *
            ∑ y ∈ B, ep p (a * ((∑ i : Fin d, hhlPos (x i) * hhlPos (y i) : ℤ) : ZMod p))‖ ^ 2 ≤
      (22 * max (zpDist p a : ℝ) ((p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p) ^ d /
        ((B.card : ℝ) * (N : ℝ) ^ d) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hred := product_set_exp_sum_reduction (by omega) B hB a
  have h11 := hhl20_lemma11_geom_bound_general hp hN hpN2 ha
  have hnn : 0 ≤ (N : ℝ) + 2 * ∑ y : Fin N,
      ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  refine hred.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn h11 d) (by positivity))

/-- Second-moment exponential sum `E_a(B) = E_{x ∼ [N]²} |E_{y ∼ B} ep(a ⟨x, y⟩)|²`. -/
noncomputable def EaB (N p : ℕ) (B : Finset (HHLBob N)) (a : ZMod p) : ℝ :=
  (1 / (N : ℝ) ^ 2) *
    ∑ x : HHLVec N,
      ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))‖ ^ 2

/-- **HHL '20 Lemma 10 (`hhl20_lemma10_EaB_tight`):**
For `N ≥ 2`, prime `p ∈ [6N² + 1, 12N²]`, nonempty `B ⊆ [N]²`, and `a ≠ 0`:
- if `N ≤ ‖a‖_p`, `EaB N p B a ≤ (61 ‖a‖_p H_p)² / (|B| N²)`;
- if `‖a‖_p < N`, `EaB N p B a ≤ (7 (p / ‖a‖_p) H_p)² / (|B| N²)`. -/
theorem hhl20_lemma10_EaB_tight {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hp_lo : 6 * N ^ 2 + 1 ≤ p) (hp_hi : p ≤ 12 * N ^ 2)
    (B : Finset (HHLBob N)) (hB : B.Nonempty) {a : ZMod p} (ha : a ≠ 0) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (N ≤ zpDist p a →
      EaB N p B a ≤ (61 * (zpDist p a : ℝ) * harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 2)) ∧
    (zpDist p a < N →
      EaB N p B a ≤ (7 * ((p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p) ^ 2 /
        ((B.card : ℝ) * (N : ℝ) ^ 2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : HHLVec N ≃ (Fin 2 → Fin N) :=
    { toFun := fun v i => if i.val = 0 then v.1 else v.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun v => by cases v; rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  let B' : Finset (Fin 2 → Fin N) := B.map e.toEmbedding
  have hB'_ne : B'.Nonempty := hB.map
  have hB'_card : B'.card = B.card := Finset.card_map _
  have hEaB_eq : EaB N p B a =
      (1 / (N : ℝ) ^ 2) *
        ∑ x : (Fin 2 → Fin N),
          ‖(1 / (B'.card : ℂ)) *
            ∑ y ∈ B', ep p (a * ((∑ i : Fin 2, hhlPos (x i) * hhlPos (y i) : ℤ) : ZMod p))‖ ^ 2 := by
    dsimp only [EaB]
    congr 1
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [hB'_card]
    congr 3
    dsimp only [B']
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
  have hred := product_set_exp_sum_reduction (d := 2) (by omega) B' hB'_ne a
  rw [← hEaB_eq, hB'_card] at hred
  have h11 := hhl20_lemma11_geom_bound_tight hp hN hp_lo hp_hi ha
  have hnn : 0 ≤ (N : ℝ) + 2 * ∑ y : Fin N,
      ‖∑ x : Fin N, ep p (a * (((x.val + 1) * (y.val + 1) : ℕ) : ZMod p))‖ :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  exact ⟨fun hge => hred.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn (h11.1 hge) 2) (by positivity)),
    fun hlt => hred.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn (h11.2 hlt) 2) (by positivity))⟩

/-- Telescoping tail bound `∑_{d = N}^M (1 / d²) ≤ 3 / (2 N)` for `N ≥ 2`. -/
private theorem sum_inv_sq_tail_le {N M : ℕ} (hN : 2 ≤ N) :
    (∑ d ∈ Finset.Icc N M, (1 / ((d : ℝ) ^ 2))) ≤ 3 / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hNM : M < N
  · have hemp : Finset.Icc N M = ∅ := by
      ext d; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity
  · have hle : N ≤ M := not_lt.mp hNM
    have hsplit : Finset.Icc N M = insert N (Finset.Icc (N + 1) M) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : (∑ d ∈ Finset.Icc (N + 1) M, (1 / ((d : ℝ) ^ 2))) ≤ 1 / (N : ℝ) := by
      have hpt : ∀ d ∈ Finset.Icc (N + 1) M,
          1 / ((d : ℝ) ^ 2) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
        intro d hd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
          have := (Finset.mem_Icc.mp hd).1; exact_mod_cast (show 0 < d - 1 by omega)
        have hsub : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1]; simp
          rw [hcast]; field_simp [hd_pos.ne', show (d : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [hsub]
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hdm1_pos hd_pos) ?_
        have hdm1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        nlinarith
      have htele : ∀ K : ℕ, N ≤ K →
          (∑ d ∈ Finset.Icc (N + 1) K, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ))) =
            1 / (N : ℝ) - 1 / (K : ℝ) := by
        intro K hNK
        induction K with
        | zero => omega
        | succ t iht =>
            by_cases heq : N = t + 1
            · subst heq
              have hemp : Finset.Icc (t + 2) (t + 1) = ∅ := by
                ext d; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty, sub_self]
            · have hNt : N ≤ t := by omega
              have hset : Finset.Icc (N + 1) (t + 1) = insert (t + 1) (Finset.Icc (N + 1) t) := by
                ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hset, Finset.sum_insert (by simp), iht hNt, Nat.add_sub_cancel]
              ring
      calc (∑ d ∈ Finset.Icc (N + 1) M, (1 / ((d : ℝ) ^ 2)))
          ≤ ∑ d ∈ Finset.Icc (N + 1) M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = 1 / (N : ℝ) - 1 / (M : ℝ) := htele M hle
        _ ≤ 1 / (N : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
            linarith
    have hN2 : 1 / ((N : ℝ) ^ 2) ≤ 1 / (2 * (N : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have heq : 1 / (2 * (N : ℝ)) + 1 / (N : ℝ) = 3 / (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne']; ring
    linarith

/-- **HHL '20 Lemma 8 (Explicit Sharp Constant `C₀ = 635`):**
For `N ≥ 2`, prime `p ∈ [6N² + 1, 12N²]`, and nonempty `B ⊆ [N]²`,
`E_{x ∼ [N]², w ∼ ZMod p} |ν_x^B(w) - ν_x^B(w + 2N)| ≤ 635 · H_p / √(|B| N³)`. -/
theorem hhl20_lemma8_shift_tv_bound {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hp_lo : 6 * N ^ 2 + 1 ≤ p) (hp_hi : p ≤ 12 * N ^ 2)
    (B : Finset (HHLBob N)) (hB : B.Nonempty) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
        ∑ x : HHLVec N, ∑ w : ZMod p,
          |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))| ≤
      635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hodd : p % 2 = 1 := by
    have hgt2 : 2 < p := by nlinarith
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set s : ℝ :=
    (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
      ∑ x : HHLVec N, ∑ w : ZMod p,
        |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))|
  have hs_nn : 0 ≤ s :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- Step 1: Cauchy–Schwarz over `(x, w) ∈ HHLVec N × ZMod p`.
  have hcs :
      s ^ 2 ≤ (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
        ∑ x : HHLVec N, ∑ w : ZMod p,
          (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (HHLVec N × ZMod p)))
      (f := fun p' => |nuXB N p B p'.1 p'.2 - nuXB N p B p'.1 (p'.2 + ((2 * N : ℕ) : ZMod p))|)
    have hcard : ((Finset.univ : Finset (HHLVec N × ZMod p)).card : ℝ) = (N : ℝ) ^ 2 * (p : ℝ) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      push_cast; ring
    rw [hcard] at h1
    have hsum1 :
        (∑ p' : HHLVec N × ZMod p,
          |nuXB N p B p'.1 p'.2 - nuXB N p B p'.1 (p'.2 + ((2 * N : ℕ) : ZMod p))|) =
        ∑ x : HHLVec N, ∑ w : ZMod p,
          |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))| :=
      Fintype.sum_prod_type _
    have hsum2 :
        (∑ p' : HHLVec N × ZMod p,
          |nuXB N p B p'.1 p'.2 - nuXB N p B p'.1 (p'.2 + ((2 * N : ℕ) : ZMod p))| ^ 2) =
        ∑ x : HHLVec N, ∑ w : ZMod p,
          (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2 := by
      simp_rw [sq_abs]
      exact Fintype.sum_prod_type _
    rw [hsum1, hsum2] at h1
    dsimp only [s]
    rw [mul_pow, div_pow, one_pow]
    have hden_pos : (0 : ℝ) < ((N : ℝ) ^ 2 * (p : ℝ)) ^ 2 := by positivity
    calc (1 / ((N : ℝ) ^ 2 * (p : ℝ)) ^ 2) *
          (∑ x : HHLVec N, ∑ w : ZMod p,
            |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))|) ^ 2
        ≤ (1 / ((N : ℝ) ^ 2 * (p : ℝ)) ^ 2) *
          (((N : ℝ) ^ 2 * (p : ℝ)) *
            ∑ x : HHLVec N, ∑ w : ZMod p,
              (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
          ∑ x : HHLVec N, ∑ w : ZMod p,
            (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2 := by
          field_simp [hN_pos.ne', hp_pos.ne']
  -- Step 2: Apply Parseval and Lemma 9 for each `x`.
  let W : ZMod p → ℝ := fun a =>
    ‖(1 / (N : ℂ)) * ∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * a)‖ ^ 4 *
      ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖ ^ 2
  have hparseval :
      (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
        ∑ x : HHLVec N, ∑ w : ZMod p,
          (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2 =
      (1 / (p : ℝ) ^ 2) *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB N p B a * W a := by
    have hper_x : ∀ x : HHLVec N,
        (1 / (p : ℝ)) * ∑ w : ZMod p,
          (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2 =
        (1 / (p : ℝ) ^ 2) *
          ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
            ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))‖ ^ 2 * W a := by
      intro x
      have hpv := fourier_parseval (p := p)
        (fun w => (nuXB N p B x w : ℂ) - (nuXB N p B x (w + ((2 * N : ℕ) : ZMod p)) : ℂ))
      have hlhs :
          (∑ w : ZMod p,
            ‖(nuXB N p B x w : ℂ) - (nuXB N p B x (w + ((2 * N : ℕ) : ZMod p)) : ℂ)‖ ^ 2) =
          ∑ w : ZMod p, (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hlhs] at hpv
      rw [hpv]
      have hterm : ∀ a : ZMod p,
          ‖fourierCoeff p (fun w => (nuXB N p B x w : ℂ) -
              (nuXB N p B x (w + ((2 * N : ℕ) : ZMod p)) : ℂ)) a‖ ^ 2 =
          (1 / (p : ℝ) ^ 2) *
            (‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))‖ ^ 2 * W a) := by
        intro a
        rw [fourierCoeff_shift_sub, fourierCoeff_nuXB_factored (by omega) B hB x a]
        have hdiff_norm : ‖1 - ep p (-(a * ((2 * N : ℕ) : ZMod p)))‖ =
            ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖ := by
          have h1 : 1 - ep p (-(a * ((2 * N : ℕ) : ZMod p))) =
              ep p (-(a * ((2 * N : ℕ) : ZMod p))) *
                (ep p (((2 * N : ℕ) : ZMod p) * a) - 1) := by
            rw [mul_sub, mul_one, ← ep_add]
            have h0 : -(a * ((2 * N : ℕ) : ZMod p)) + ((2 * N : ℕ) : ZMod p) * a = 0 := by ring
            rw [h0, ep_zero]
          rw [h1, norm_mul, norm_ep, one_mul]
        rw [norm_mul, norm_mul, norm_mul, hdiff_norm, norm_div, norm_one, Complex.norm_natCast,
          norm_pow]
        dsimp only [W]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hzero_a :
          ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p ((0 : ZMod p) * (hhlInner x y : ZMod p))‖ ^ 2 *
            W 0 = 0 := by
        dsimp only [W]; simp [ep_zero]
      rw [← Finset.sum_subset (Finset.filter_subset (fun a : ZMod p => a ≠ 0) Finset.univ)]
      intro a _ ha_nmem
      have ha0 : a = 0 := by
        by_contra hne
        exact ha_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      subst ha0; exact hzero_a
    calc (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
          ∑ x : HHLVec N, ∑ w : ZMod p,
            (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2
        = (1 / (N : ℝ) ^ 2) * ∑ x : HHLVec N,
            ((1 / (p : ℝ)) * ∑ w : ZMod p,
              (nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (1 / (N : ℝ) ^ 2) * ∑ x : HHLVec N,
            ((1 / (p : ℝ) ^ 2) *
              ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0),
                ‖(1 / (B.card : ℂ)) * ∑ y ∈ B, ep p (a * (hhlInner x y : ZMod p))‖ ^ 2 * W a) := by
          congr 1; exact Finset.sum_congr rfl fun x _ => hper_x x
      _ = (1 / (p : ℝ) ^ 2) *
            ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB N p B a * W a := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (N : ℝ) ^ 2), mul_assoc]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [EaB]
          rw [← Finset.sum_mul, mul_assoc]
  -- Step 3: Bound `EaB N p B a * W a` in the two regimes `‖a‖_p < N` and `‖a‖_p ≥ N`.
  have hlow : ∀ a : ZMod p, a ≠ 0 → zpDist p a < N →
      EaB N p B a * W a ≤ 9604 * (harmonicSum p) ^ 2 / (B.card : ℝ) := by
    intro a ha hlt
    have hd_pos : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff a).mpr ha)
    have hE := (hhl20_lemma10_EaB_tight hp hN hp_lo hp_hi B hB ha).2 hlt
    have hgeom1 : ‖(1 / (N : ℂ)) * ∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * a)‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h1 := (norm_geom_sum_ep_bounds N ha).1
      rw [one_div, inv_mul_le_iff₀ hN_pos, mul_one]
      exact h1
    have hshift : ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖ ≤
        14 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) := by
      have h1 := (norm_ep_sub_one_bounds (((2 * N : ℕ) : ZMod p) * a)).2
      have h2 : (zpDist p (((2 * N : ℕ) : ZMod p) * a) : ℝ) ≤ 2 * (N : ℝ) * (zpDist p a : ℝ) := by
        have := zpDist_nat_mul_le (2 * N) a
        exact_mod_cast this
      calc ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖
          ≤ 7 * (zpDist p (((2 * N : ℕ) : ZMod p) * a) : ℝ) / (p : ℝ) := h1
        _ ≤ 7 * (2 * (N : ℝ) * (zpDist p a : ℝ)) / (p : ℝ) := by gcongr
        _ = 14 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ) := by ring
    have hW : W a ≤ (14 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ)) ^ 2 := by
      dsimp only [W]
      have hp4 : ‖(1 / (N : ℂ)) * ∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * a)‖ ^ 4 ≤ 1 := by
        calc _ ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hgeom1 4
          _ = 1 := one_pow 4
      have hp2 : ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖ ^ 2 ≤
          (14 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hshift 2
      nlinarith [sq_nonneg ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖]
    have hE_nn : 0 ≤ EaB N p B a :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hW_nn : 0 ≤ W a := by dsimp only [W]; positivity
    calc EaB N p B a * W a
        ≤ ((7 * ((p : ℝ) / (zpDist p a : ℝ)) * harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 2)) *
            (14 * (N : ℝ) * (zpDist p a : ℝ) / (p : ℝ)) ^ 2 :=
          mul_le_mul hE hW hW_nn (by positivity)
      _ = 9604 * (harmonicSum p) ^ 2 / (B.card : ℝ) := by
          field_simp [hp_pos.ne', hN_pos.ne', hB_pos.ne', hd_pos.ne']
          ring
  have hhigh : ∀ a : ZMod p, a ≠ 0 → N ≤ zpDist p a →
      EaB N p B a * W a ≤
        (3721 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 6)) *
          (1 / ((zpDist p a : ℝ) ^ 2)) := by
    intro a ha hge
    have hd_pos : (0 : ℝ) < (zpDist p a : ℝ) := Nat.cast_pos.mpr ((zpDist_pos_iff a).mpr ha)
    have hE := (hhl20_lemma10_EaB_tight hp hN hp_lo hp_hi B hB ha).1 hge
    have hgeom2 : ‖(1 / (N : ℂ)) * ∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * a)‖ ≤
        (p : ℝ) / (2 * (N : ℝ) * (zpDist p a : ℝ)) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h2 := (norm_geom_sum_ep_bounds N ha).2
      calc (1 / (N : ℝ)) * ‖∑ k : Fin N, ep p (((k.val + 1 : ℕ) : ZMod p) * a)‖
          ≤ (1 / (N : ℝ)) * ((p : ℝ) / (2 * (zpDist p a : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (p : ℝ) / (2 * (N : ℝ) * (zpDist p a : ℝ)) := by ring
    have hshift2 : ‖ep p (((2 * N : ℕ) : ZMod p) * a) - 1‖ ^ 2 ≤ 4 := by
      calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_ep_sub_one_le_two p _) 2
        _ = 4 := by norm_num
    have hW : W a ≤ ((p : ℝ) / (2 * (N : ℝ) * (zpDist p a : ℝ))) ^ 4 * 4 := by
      dsimp only [W]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hgeom2 4) hshift2 (sq_nonneg _) (by positivity)
    have hW_nn : 0 ≤ W a := by dsimp only [W]; positivity
    calc EaB N p B a * W a
        ≤ ((61 * (zpDist p a : ℝ) * harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 2)) *
            (((p : ℝ) / (2 * (N : ℝ) * (zpDist p a : ℝ))) ^ 4 * 4) :=
          mul_le_mul hE hW hW_nn (by positivity)
      _ = (3721 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 6)) *
            (1 / ((zpDist p a : ℝ) ^ 2)) := by
          field_simp [hp_pos.ne', hN_pos.ne', hB_pos.ne', hd_pos.ne']
          ring
  -- Step 4: Pair `±d` for `d ∈ Icc 1 (p / 2)`, split at `N`, and sum both halves.
  have hN_le_half : N ≤ p / 2 := by
    have h2N : 2 * N ≤ p := by nlinarith
    omega
  have hsum_all :
      (∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB N p B a * W a) ≤
      19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ) +
        (11163 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7)) := by
    rw [sum_nonzero_zmod_odd hodd]
    have hsplit_Icc : Finset.Icc 1 (p / 2) = Finset.Icc 1 (N - 1) ∪ Finset.Icc N (p / 2) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 (N - 1)) (Finset.Icc N (p / 2)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc]
    have hd_props : ∀ d ∈ Finset.Icc 1 (p / 2),
        (d : ZMod p) ≠ 0 ∧ (-(d : ZMod p)) ≠ 0 ∧
          zpDist p (d : ZMod p) = d ∧ zpDist p (-(d : ZMod p)) = d := by
      intro d hd
      have h := Finset.mem_Icc.mp hd
      have h2d : 2 * d ≤ p := by omega
      have hzp : zpDist p (d : ZMod p) = d := zpDist_natCast_of_two_mul_le h2d
      have hne : (d : ZMod p) ≠ 0 := (zpDist_pos_iff _).mp (by rw [hzp]; omega)
      exact ⟨hne, neg_ne_zero.mpr hne, hzp, by rw [zpDist_neg, hzp]⟩
    have hlow_sum :
        (∑ d ∈ Finset.Icc 1 (N - 1),
          (EaB N p B (d : ZMod p) * W (d : ZMod p) + EaB N p B (-(d : ZMod p)) * W (-(d : ZMod p)))) ≤
        19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ) := by
      calc _ ≤ ∑ _d ∈ Finset.Icc 1 (N - 1),
              (2 * (9604 * (harmonicSum p) ^ 2 / (B.card : ℝ))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hdp := hd_props d (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, by
              have := (Finset.mem_Icc.mp hd).2; omega⟩)
            have hdlt : d < N := by have := (Finset.mem_Icc.mp hd).2; omega
            have h1 := hlow (d : ZMod p) hdp.1 (by rw [hdp.2.2.1]; exact hdlt)
            have h2 := hlow (-(d : ZMod p)) hdp.2.1 (by rw [hdp.2.2.2]; exact hdlt)
            linarith
        _ = ((N - 1 : ℕ) : ℝ) * (2 * (9604 * (harmonicSum p) ^ 2 / (B.card : ℝ))) := by
            simp [Finset.sum_const]
        _ ≤ (N : ℝ) * (2 * (9604 * (harmonicSum p) ^ 2 / (B.card : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
        _ = 19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ) := by ring
    have hhigh_sum :
        (∑ d ∈ Finset.Icc N (p / 2),
          (EaB N p B (d : ZMod p) * W (d : ZMod p) + EaB N p B (-(d : ZMod p)) * W (-(d : ZMod p)))) ≤
        (11163 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7)) := by
      calc _ ≤ ∑ d ∈ Finset.Icc N (p / 2),
              (2 * ((3721 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 6)))) *
                (1 / ((d : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hdp := hd_props d (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hd).1; omega,
              (Finset.mem_Icc.mp hd).2⟩)
            have hdge : N ≤ d := (Finset.mem_Icc.mp hd).1
            have h1 := hhigh (d : ZMod p) hdp.1 (by rw [hdp.2.2.1]; exact hdge)
            have h2 := hhigh (-(d : ZMod p)) hdp.2.1 (by rw [hdp.2.2.2]; exact hdge)
            rw [hdp.2.2.1] at h1; rw [hdp.2.2.2] at h2
            linarith
        _ = (2 * ((3721 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 6)))) *
              ∑ d ∈ Finset.Icc N (p / 2), (1 / ((d : ℝ) ^ 2)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * ((3721 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 6)))) *
              (3 / (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hN) (by positivity)
        _ = (11163 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7)) := by
            field_simp [hN_pos.ne', hB_pos.ne']; ring
    exact add_le_add hlow_sum hhigh_sum
  -- Step 5: Divide by `p²`, apply `6 N² ≤ p ≤ 12 N²`, and take square roots.
  have h6N2 : 6 * (N : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast (show 6 * N ^ 2 ≤ p by omega)
  have hp12 : (p : ℝ) ≤ 12 * (N : ℝ) ^ 2 := by exact_mod_cast hp_hi
  have hp2_lo : 36 * (N : ℝ) ^ 4 ≤ (p : ℝ) ^ 2 := by nlinarith
  have hp2_hi : (p : ℝ) ^ 2 ≤ 144 * (N : ℝ) ^ 4 := by nlinarith
  have hterm1 :
      (1 / (p : ℝ) ^ 2) * (19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ)) ≤
      534 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
    have h1 : (1 / (p : ℝ) ^ 2) ≤ 1 / (36 * (N : ℝ) ^ 4) :=
      one_div_le_one_div_of_le (by positivity) hp2_lo
    calc (1 / (p : ℝ) ^ 2) * (19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ))
        ≤ (1 / (36 * (N : ℝ) ^ 4)) * (19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (19208 / 36 : ℝ) * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
          field_simp [hN_pos.ne', hB_pos.ne']
      _ ≤ 534 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hterm2 :
      (1 / (p : ℝ) ^ 2) *
        ((11163 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7))) ≤
      401868 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
    have heq :
        (1 / (p : ℝ) ^ 2) *
          ((11163 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7))) =
        (11163 / 4 : ℝ) * (p : ℝ) ^ 2 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7)) := by
      field_simp [hp_pos.ne', hN_pos.ne', hB_pos.ne']
    rw [heq]
    calc (11163 / 4 : ℝ) * (p : ℝ) ^ 2 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7))
        ≤ (11163 / 4 : ℝ) * (144 * (N : ℝ) ^ 4) *
            ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7)) := by gcongr
      _ = 401868 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
          field_simp [hN_pos.ne', hB_pos.ne']; ring
  have hs_sq : s ^ 2 ≤ (635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3)) ^ 2 := by
    have hmain : s ^ 2 ≤ 402402 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
      calc s ^ 2
          ≤ (1 / (p : ℝ) ^ 2) *
              ∑ a ∈ Finset.univ.filter (fun a : ZMod p => a ≠ 0), EaB N p B a * W a := by
            rw [← hparseval]; exact hcs
        _ ≤ (1 / (p : ℝ) ^ 2) *
              (19208 * (N : ℝ) * (harmonicSum p) ^ 2 / (B.card : ℝ) +
                (11163 / 4 : ℝ) * ((p : ℝ) ^ 4 * (harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 7))) :=
            mul_le_mul_of_nonneg_left hsum_all (by positivity)
        _ ≤ 534 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) +
              401868 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
            rw [mul_add]; exact add_le_add hterm1 hterm2
        _ = 402402 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by ring
    have hrhs_sq :
        (635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3)) ^ 2 =
        403225 * ((harmonicSum p) ^ 2 / ((B.card : ℝ) * (N : ℝ) ^ 3)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hrhs_sq]
    have h402 : (402402 : ℝ) ≤ 403225 := by norm_num
    exact hmain.trans (mul_le_mul_of_nonneg_right h402 (by positivity))
  have hrhs_nn : 0 ≤ 635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) := by
    have := one_le_harmonicSum hp.one_le
    positivity
  nlinarith

/-- **HHL '20 Lemma 8 (Explicit `C₀ = 2257` Bound):** Direct weakening of
`hhl20_lemma8_shift_tv_bound` matching the explicit constant `C₀ = 2257`. -/
theorem hhl20_lemma8_shift_tv_bound_2257 {N p : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hp_lo : 6 * N ^ 2 + 1 ≤ p) (hp_hi : p ≤ 12 * N ^ 2)
    (B : Finset (HHLBob N)) (hB : B.Nonempty) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (1 / ((N : ℝ) ^ 2 * (p : ℝ))) *
        ∑ x : HHLVec N, ∑ w : ZMod p,
          |nuXB N p B x w - nuXB N p B x (w + ((2 * N : ℕ) : ZMod p))| ≤
      2257 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 := hhl20_lemma8_shift_tv_bound hp hN hp_lo hp_hi B hB
  have hH : 0 ≤ harmonicSum p := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_harmonicSum hp.one_le)
  have h2 : 635 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) ≤
      2257 * harmonicSum p / Real.sqrt ((B.card : ℝ) * (N : ℝ) ^ 3) := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith
  exact h1.trans h2

end PNP.HHL20ZpExponentialSumCore
